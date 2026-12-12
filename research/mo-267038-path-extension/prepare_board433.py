"""Stage the graph writer over the registered graph facts and independent word machines."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
def source(name):
    return (root/(name+'.lean')).read_text()
def local(s):
    s='\n'.join(l for l in s.splitlines() if not l.startswith('import '))
    return (s.replace('open CLRS.Chapter34.Turing.PolyBuilder\n','')
        .replace('CLRS.Chapter34.Turing.PolyBuilder.','').replace(' CLRS.Chapter34.Turing.PolyBuilder','')
        .replace('ThreeCNF.SharedNAE','WordProgram')
        .replace('TM2Comp.TM2ComputableInPolyTime.comp_scratch','WordProgram.composition')
        .replace('rewriteStatefulFlatMapFrom','Stream.runFrom').replace('rewriteStatefulFlatMap','Stream.run')
        .replace('StatefulFlatMapSpec','Stream.Spec').replace('statefulFlatMap_computableInPolyTime','Stream.compiler'))
parts=['import H1Candidate\nimport OfficialGraphFacts\n']
for name in ['BoardAccess','BoardIndex','BoardAdj','BoardBits','BoardRequests','BoardWriter','RectGrid','RectWriter','RecordSelect','FialaRing','FialaCoordinates','FiniteChoice']:
    s=source(name)
    if name=='BoardAccess':
        s=s[:s.index('def prefixSpec')]+s[s.index('theorem prefix_run'):]
        s=s[:s.index('noncomputable def identity')]+s[s.index('noncomputable def dimAt'):]
    if name=='BoardWriter':
        a=s.index('    change [decide (q.2.val=labelNat')
        b=s.index('/-- The complete',a)
        s=s[:a]+'''    simp only [GraphLayout.Layout.label,layout,Option.elim_some]
    have h := GraphView.label_decisions (n:=total q.1.1) q.2 (request q.1.1 q.1.2 j)
    erw [request_index] at h
    exact congrArg List.singleton h

'''+s[b:]
    if name=='RectGrid':
        s=s[:s.index('noncomputable def compose')]+s[s.index('noncomputable def cellPresent'):]
    parts.append(local(s))
(Path(sys.argv[1]) if len(sys.argv)>1 else root/'Board433.lean').write_text('\n\n'.join(parts)+'\n')

