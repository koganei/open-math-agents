import PriorComposition
import OMAStatements.S_mo_267038
namespace PathExtension
open OMA.S_mo_267038 Turing Turing.TM2Comp

/-- CLRS-Lean's sum-indexed construction preserves all the stack-alphabet finiteness fields
of the project's definition.  The alphabets on the two summands are the originals. -/
theorem finite_composition {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (first : PolyTime ea eb f) (second : PolyTime eb ec g) :
    PolyTime ea ec (g ∘ f) := by
  obtain ⟨a,fa⟩ := first
  obtain ⟨b,fb⟩ := second
  let composed : TM2ComputableInPolyTime ea ec (g ∘ f) := {
    tm := compMachine a b
    inputAlphabet := compInputAlphabet a b
    outputAlphabet := compOutputAlphabet a b
    time := compTime a b
    outputsFun := comp_outputsFun a b }
  refine ⟨composed,?_⟩
  intro s
  cases s with
  | inl i => exact fa i
  | inr j => exact fb j
end PathExtension
