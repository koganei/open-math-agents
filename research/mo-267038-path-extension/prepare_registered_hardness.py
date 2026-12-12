"""Rebuild both project-checkable leaves of the signed-NAE hardness reduction."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path, help='original upstream mo-156324.R1.H2 proof')
parser.add_argument('output', type=Path, help='directory for the two Lean proof files')
args = parser.parse_args()
def read(name):
    return (root/name).read_text()
def body(source):
    return '\n'.join(line for line in source.splitlines()
                     if not line.startswith(('import ','#print axioms '))).strip()
def save(index, title, sections, final):
    header = 'import OMAReductions.R_mo_267038_R2_H2_R1\nimport Mathlib\n\n'
    sections = ['section\n'+body(s)+'\nend\n' for s in sections]
    result = header + '/-! '+title+' -/\n\n' + '\n'.join(sections) + '\n' + final
    assert len(result.encode()) <= 512 * 1024
    (args.output/('mo-267038.R2.H2.R1.H'+str(index)+'.lean')).write_text(result)
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    for script, inputs, result in [
        ('prepare_board433.py', [], 'Board433'),
        ('prepare_canonical_grid.py', [], 'CanonicalGrid'),
        ('prepare_paper_source.py', [args.source.resolve()], 'PaperSource')]:
        subprocess.run([sys.executable, root/script, *inputs, work/(result+'.lean')],check=True)
    membership = read('proofs/mo-267038.R2.H1.lean')
    machines = membership[membership.index('namespace PathExtension.PairMachine'):
                          membership.index('namespace PathExtension.WordArrays')]
    label = membership[membership.index('theorem label_decisions'):].split('\n\n',1)[0]
    machines += '\nnamespace PathExtension.GraphView\n'+label+'\nend PathExtension.GraphView\n'
    graph = read('proofs/mo-267038.R2.H3.lean').split('/-- Once machine hardness')[0]
    base = [read(name+'.lean') for name in ('CanonicalData','CanonicalParser','CanonicalLanguage')]
    args.output.mkdir(exist_ok=True,parents=True)
    common = """namespace PathExtension.Clause
def nae (x y z : Bool) : Bool := !((x==y) && (y==z))
end PathExtension.Clause
namespace PathExtension.Formula
abbrev Lit := ℕ × Bool
abbrev Triple := Lit × Lit × Lit
def truth (σ : ℕ → Bool) (l : Lit) : Bool := if l.2 then σ l.1 else !(σ l.1)
def localNae (σ : ℕ → Bool) (u : Triple) :=
  Clause.nae (truth σ u.1) (truth σ u.2.1) (truth σ u.2.2)=true
end PathExtension.Formula"""
    save(1, 'Cook–Levin and monotone NAE-3-SAT imply hardness of the registered signed Boolean language. '
         'The source library below is adapted from @jonradoff and Google DeepMind’s formal-papers. '
         'Credit: @koganei for the canonical encoding and bridge.',
         [common,*base,(work/'PaperSource.lean').read_text(),read('PaperBridge.lean')],
         'theorem OMA.solution : OMA.R_mo_267038_R2_H2_R1.H1 :=\n  PathExtension.PaperBridge.canonical_hard\n')
    sections = [machines,graph,(work/'Board433.lean').read_text(),*base]
    sections += [read(name+'.lean') for name in ('CanonicalBits','CanonicalAccess')]
    sections += [(work/'CanonicalGrid.lean').read_text(),read('CanonicalReduction.lean')]
    save(2, 'A finite-alphabet polynomial-time reduction from raw signed NAE-3-SAT words to cubic bipartite '
         'path-extension instances, including malformed words. Fiala supplied the original precoloring gadgets. '
         '@grp06 gave the earlier two-block substitution. Credit: @koganei for the graph machine and its proofs.',
         sections, """open PathExtension PathExtension.CanonicalNAE OMA.S_mo_267038 in
theorem OMA.solution : OMA.R_mo_267038_R2_H2_R1.H2 := by
  refine ⟨toGraph,?_,?_⟩
  · intro f cost
    obtain ⟨M⟩ := FiniteAlphabet.poly_iff.mp cost
    exact FiniteAlphabet.poly_iff.mpr ⟨RectGrid.compose (f:=f) (h:=toGraph) M reductionMachine⟩
  · intro x
    obtain ⟨n,E,qs,reg,rep⟩ := output_family x
    refine ⟨n,E,qs,fun i => ⟨reg.1 i,reg.2 i⟩,rep,?_⟩
    have eq := correct x
    rw [rep,canonical E qs reg] at eq
    exact eq
""")

