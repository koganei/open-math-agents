"""Stage the signed native source proof and the project graph library together."""
from pathlib import Path
import re
import sys
from prepare_native_graph import graph_stage

root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
native=out/'native-source'
native.mkdir(parents=True,exist_ok=True)
graph_stage(root,native)
mod=out/'CookBridge'
mod.mkdir(exist_ok=True)
order='Machine Alphabet Frame Unframe Blocks CLRSDefs Interoperability BinarySource NativeAnchor GraphFacts ListCNF CNFSize NativeDecode DecodeMachine NativeGraph NormalizeCNF NamedTriples RecordMachine RecordCall RecordPhases RecordRuns RecordPoly RecordNative ClauseRecords ClauseWidth ClauseSelect StrictCNF SharedNAE TagMachine SplitMachine NamedGraph CanonicalSourceHardness'.split()
renamed='BlockCode Interop ThreeCNF'.split()
for name in order:
    if name in 'Machine Alphabet Frame RecordMachine RecordCall RecordPhases RecordRuns RecordPoly'.split():
        source='import H1Candidate\n'
    elif name=='RecordNative':
        source='import H1Candidate\nimport CookBridge.NativeAnchor\n'
    elif name=='GraphFacts':
        source='import OfficialGraphFacts\n'
    else:
        p=(root if name=='CanonicalSourceHardness' else native)/(name+'.lean')
        source=p.read_text()
        source=source.replace('.GeneralClique.Completeness','.ThreeCNFSourceHardness')
        if name=='ClauseSelect':
            source=source.replace('inductive SelectMode','set_option backward.isDefEq.respectTransparency false in\ninductive SelectMode')
        for ns in renamed:
            source=source.replace('PathExtension.'+ns,'CookSource.'+ns)
        source=re.sub(r'(?m)^import (\w+)\s*$',lambda m:'import '+('CookBridge.' if m[1] in order else '')+m[1]+'\n',source)
        if name in ('NativeGraph','NamedGraph','CanonicalSourceHardness'):
            source='import OfficialGraphFacts\n'+source
        pos=source.find('\nnamespace ')
        if pos>=0:
            source=source[:pos]+'\nopen PathExtension\n'+source[pos:]
    target=mod/(name+'.lean')
    if not target.exists() or target.read_text()!=source:
        target.write_text(source)
(out/'modules.txt').write_text('\n'.join('CookBridge/'+n for n in order)+'\n')
joint=out/'JointGraph.lean'
joint.write_text("""import CookBridge.CanonicalSourceHardness
import CanonicalReduction
namespace PathExtension
open OMA.S_mo_267038
theorem project_hardness : OMA.R_mo_267038_R2.H2 :=
  CanonicalNAE.registered_of_nae CookSource.ThreeCNF.BinaryNAE.source_hard
theorem project_np_complete : InNP Recognition ∧ NPHard Recognition :=
  OMA.R_mo_267038_R2.main PathMembership.registered_membership project_hardness project_equivalence PathTranscript.short_witness
end PathExtension
#print axioms PathExtension.project_np_complete
#print axioms PathExtension.project_hardness
""")

