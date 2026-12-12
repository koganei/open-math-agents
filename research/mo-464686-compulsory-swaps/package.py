"""Build the four-obligation reduction and the checked correctness proof from modular sources."""
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else src/'official'
(out/'reductions').mkdir(exist_ok=True,parents=True)
(out/'proofs').mkdir(exist_ok=True,parents=True)
def source(name):return (src/(name+'.lean')).read_text().strip()
written=source('NatWriter').split('def written ',1)[1].split('\n\nend OrderedSwaps.Words',1)[0]
local='  let written '+written.replace('\n','\n  ')+'\n'
head='''import OMAStatements.S_mo_464686

/-! The fixed-order source chooses a subsequence of its given transpositions.
The target instead uses every occurrence in an arbitrary order. Two copies of
the source allow the six-swap cleanup blocks to act independently. Each original
yes or no input maps to a well-formed target. The remaining machine obligations
use the finite-alphabet polynomial-time model of the registered question.
Source: https://mathoverflow.net/questions/464686
Credit: @flash631 for the layered construction and cut argument; @koganei for
the paired construction, raw compiler, and full correctness proof.
-/
namespace OMA.R_mo_464686_R1
open OMA.S_mo_464686

/-- A polynomial-time verifier with polynomially bounded witnesses. -/
def H1 : Prop := InNP swapLanguage

/-- Hardness of the fixed-order optional-switch problem (WPPSG2). -/
def H2 : Prop := ∀ A : Language, InNP A → ∃ g : Word → Word, PolyTime id id g ∧
  ∀ x, ∃ t ps, g x=encodeInstance t ps ∧ WellFormed t ps ∧ (∀ p ∈ ps, p.1≠p.2) ∧
    (A x ↔ ∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t)

/-- A polynomial-time binary writer, including a polynomial clock after precomposition. -/
def H3 : Prop :=
'''
cost='''  ∃ f : Word → Word, (∀ g : Word → Word, PolyTime id id g → PolyTime id id (f ∘ g)) ∧
    ∀ t ps, WellFormed t ps → (∀ p ∈ ps, p.1≠p.2) →
      f (encodeInstance t ps) = encodeInstance (written t ps).1 (written t ps).2

/-- Every fixed-order optional instance is equivalent to its compulsory-swap output. -/
def H4 : Prop :=
'''
tail='''  ∀ t ps, WellFormed t ps → (∀ p ∈ ps, p.1≠p.2) →
    ((∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t) ↔
      swapLanguage (encodeInstance (written t ps).1 (written t ps).2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_464686.main := by
  rintro mem hard ⟨f,cost,emits⟩ correct
  refine ⟨mem,?_⟩
  intro A ha
  obtain ⟨g,fast,src⟩ := hard A ha
  refine ⟨f ∘ g,cost g fast,?_⟩
  intro x
  obtain ⟨t,ps,word,valid,ne,reach⟩ := src x
  change A x ↔ swapLanguage (f (g x))
  rw [word,emits t ps valid ne]
  exact reach.trans (correct t ps valid ne)

end OMA.R_mo_464686_R1
'''
(out/'reductions/mo-464686.R1.lean').write_text(head+local+cost+local+tail)
modules='Flow Inventory Network Saturation Layers Slice Rows Switch Target Profile Sound Matching StageEdges Stage Prefix Schedules Correction Duplicate OptionalCopies Cleanup ParseWords WireTable Output RawSource Subsequence NatWriter Enumeration GateArrays NumericTarget NumericMoves Result'.split()
if not (src/'Result.lean').is_file():sys.exit(0)
intro='''import OMAReductions.R_mo_464686_R1
import Mathlib

/-! From optional in-order switches to compulsory swaps in an arbitrary order.
The two saturation cuts and the layer conservation identity apply to every
interleaved ordering. Two copies of the source suffice for all local corrections,
including zero stages. The final theorem concerns the literal binary language.
Credit: @flash631 for the layered switch and cleanup construction and its
saturation argument. @koganei formalized both directions and introduced the
paired cleanup blocks, the total raw compiler and the arithmetic serializer.
-/
'''
blocks=[]
for mod in modules:
    s='\n'.join(line for line in source(mod).splitlines() if not line.startswith('import '))
    blocks.append('section\n'+s.strip()+'\nend\n')
leaf=intro+'\n'.join(blocks)+'''
theorem OMA.solution : OMA.R_mo_464686_R1.H4 := OrderedSwaps.Words.correct_writer
'''
assert len(leaf.encode())<512*1024
(out/'proofs/mo-464686.R1.H4.lean').write_text(leaf)
