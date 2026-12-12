"""Assemble the registered polynomial-time verifier using Mathlib and project-local proofs."""
from pathlib import Path
import argparse

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('output', type=Path)
parser.add_argument('--layers', type=Path, help='also write smaller modules for incremental development')
args = parser.parse_args()
base = args.source
layers = []

def source(name):
    return (base / (name+'.lean')).read_text()

def span(s, start, end):
    return s[s.index(start):s.index(end,s.index(start))]

def package(name, text):
    lines = [line for line in text.splitlines() if not line.startswith('import ')]
    body = '\n'.join(lines).strip()+'\n'
    layers.append((name,body))

def module(name):
    package(name, source(name))

def namespace(name, text):
    return 'namespace PathExtension.'+name+'\n'+text.strip()+'\nend PathExtension.'+name+'\n'

def local_names(s):
    s = s.replace('open CLRS.Chapter34.Turing.PolyBuilder\n', '').replace(' CLRS.Chapter34.Turing.PolyBuilder','')
    for a,b in [('rewriteStatefulFlatMapFrom','Stream.runFrom'),('rewriteStatefulFlatMap','Stream.run'),
                ('StatefulFlatMapSpec','Stream.Spec'),('statefulFlatMap_computableInPolyTime','Stream.compiler'),
                ('ThreeCNF.SharedNAE','WordProgram'),
                ('TM2Comp.TM2ComputableInPolyTime.comp_scratch','WordProgram.composition')]:
        s = s.replace(a,b)
    return s

entry = 'import OMAReductions.R_mo_267038_R2\nimport Mathlib\n'
h4 = (base/'proofs/mo-267038.R2.H4.lean').read_text()
from_registered = {}
for ns,names in [('Records','RecordMachine RecordCall RecordPhases RecordRuns RecordPoly'),
                 ('Focus','FocusMachine FocusPhases FocusRows FocusPoly FocusIndex'),
                 ('IterMachine','IterMachine IterPhases IterRuns IterPoly')]:
    original_ns='PathTranscript.'+ns
    chunks=h4.split('\nnamespace '+original_ns+'\n')[1:]
    assert len(chunks)>=len(names.split())
    for name,chunk in zip(names.split(),chunks):
        body,closing,_=chunk.partition('\nend '+original_ns)
        assert closing
        from_registered[name]='namespace PathExtension.'+ns+'\n'+body.replace('PathTranscript.','PathExtension.')+'\nend PathExtension.'+ns

package('Transcript', h4.split('namespace PathTranscript.PairMachine')[0])
package('Timed',namespace('PairMachine','open StateTransition\n'+span(h4,'def oneStep','def readCount')))
for name in 'Frame Alphabet RecordMachine RecordCall RecordPhases RecordRuns RecordPoly FocusMachine FocusPhases FocusRows FocusPoly FocusIndex IterMachine IterPhases IterRuns IterPoly StackGrowth StreamMachine StreamPoly Subroutine Twin Pipeline PipelineTransfer PipelinePoly Fork ForkSteps ForkRuns CompareWords ComparePoly'.split():
    if name in from_registered:
        package(name,from_registered[name])
    else:
        module(name)

tag = source('TagMachine')
reindex = span(source('Interoperability'), 'def reindex ', 'theorem ordinary_binary')
package('Words', namespace('Interop','open Turing\n'+reindex)+namespace('WordProgram',
    'open Turing\n'+span(tag,'noncomputable def uniform','noncomputable def thenWord')+
    '''theorem composition {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (M : TM2ComputableInPolyTime ea eb f) (N : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := ⟨Pipeline.compose M N⟩
'''+local_names(span(tag,'noncomputable def thenWord','noncomputable def literalMachine')+
                span(tag,'/-- A symbolwise substitution','def dots'))))
rec = span(source('RecordNative'),'noncomputable def mapPolynomial','  let k :=')
package('RecordOutput',namespace('Records','open Turing\n'+rec+
    '  exact mapMachine M (StackGrowth.sizePolynomial M) (StackGrowth.size_bound M)\n'))
ops = source('WordOps')
body = span(ops,'noncomputable def append','  let put')+'  exact Fork.append M N\n\n'+ops[ops.index('/-- Drop outer record boundaries'):ops.index('end PathExtension.WordOps')]
package('WordOps',namespace('WordOps','open Turing\nopen WordProgram (uniform thenWord substitute)\n'+local_names(body)))
for name in 'WordChoice PointQuery BoundedRows BoundedLoop UnaryOps UnaryLogic UnaryArithmetic WordLookup ArrayLookup RankSelect GraphLayout LayoutWriter'.split():
    s=source(name)
    if name=='UnaryOps':
        a=s.index('  let paired :')
        b=s.index('  exact {both with outputsFun := both.outputsFun}',a)
        s=s[:a]+'''  let align := uniform enc (g:=fun d => CompareWords.encoding Y (f d,g d)) (fun d => by
    change ((f d).map some++[none])++(g d).map some=_
    simp [CompareWords.encoding,List.append_assoc])
  let paired : TM2ComputableInPolyTime e (CompareWords.encoding Y) (fun d => (f d,g d)) :=
    {align with outputsFun := align.outputsFun}
  let both := Pipeline.compose paired (CompareWords.compiler Y)
'''+s[b:]
    if name in ('BoundedLoop','ArrayLookup'):
        s=s.replace('rw [List.getElem_append_left','erw [List.getElem_append_left').replace('rw [List.getElem_append_right','erw [List.getElem_append_right')
    package(name,local_names(s))
board = source('BoardAccess')
package('GraphHelpers',namespace('BoardAccess','open Turing BoundedRows WordOps\n'+local_names(
    span(board,'def prefixSpec','theorem prefix_run')+span(board,'noncomputable def identity','noncomputable def dimAt')))+
    namespace('RectGrid','open Turing BoundedRows WordOps UnaryOps\nopen WordProgram (uniform)\n'+local_names(
        span(source('RectGrid'),'noncomputable def compose','noncomputable def cellPresent'))))
for name in 'WordArrays ArrayProofs GraphView FiniteTests PathTests IndexedTranscript PathQueries Coverage GraphLayer DepthSearch BridgeSearch Membership'.split():
    s = source(name)
    if name=='ArrayProofs':
        s=s.replace('open OMA.S_mo_267038 (encode)','open OMA.S_mo_267038 (encode)\nopen PathTranscript (matrix bitLabel bitPath dissect code_length path_size matrix_length)')
    if name=='GraphView':
        s=s.replace('simp only [pathsAt,List.getElem_map,List.getElem_finRange]','unfold pathsAt\n    erw [List.getElem_map,List.getElem_finRange]')
        s=s.replace('noncomputable def queries :',"""theorem label_decisions {n : ℕ} (a b : Fin n) :
    decide (a.val=b.val)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

noncomputable def queries :""")
        pos=s.index('    change [decide (d.2.val=chosen')
        stop=s.index('\n\nnoncomputable def render',pos)
        s=s[:pos]+"""    simp only [GraphLayout.Layout.label,layout,Option.elim_some]
    exact congrArg List.singleton (label_decisions (n:=order d.1.1) d.2 (pathAt d.1.1.2 (order d.1.1) d.1.2 j))
"""+s[stop:]
    if name=='Membership':
        s=s[:s.index('theorem recognition_inNP')]+'end PathExtension.PathMembership\n'
    package(name,local_names(s))
package('Verdict','theorem OMA.solution : OMA.R_mo_267038_R2.H1 := PathExtension.PathMembership.registered_membership')
assert all('CLRS.' not in text and 'sorry' not in text for _,text in layers)
intro='/-! A finite-alphabet polynomial-time verifier for the registered path transcript.\nThe machine library, word comparisons and bounded graph search below use Mathlib. -/\n'
args.output.parent.mkdir(parents=True,exist_ok=True)
args.output.write_text(entry+'\n'+intro+'\n'.join(body for name,body in layers))
if args.layers:
    args.layers.mkdir(parents=True,exist_ok=True)
    prior=entry
    for name,body in layers:
        module_name='H1'+name
        text=prior+body
        dest=args.layers/(module_name+'.lean')
        if not dest.exists() or dest.read_text()!=text:
            dest.write_text(text)
        prior='import '+module_name+'\n'
    (args.layers/'modules.txt').write_text('\n'.join('H1'+n for n,_ in layers)+'\n')

