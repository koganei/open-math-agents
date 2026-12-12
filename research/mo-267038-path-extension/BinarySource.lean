import Interoperability
import Blocks

namespace PathExtension.BlockCode
open OMA.S_mo_267038

/-- The binary language contains exactly the serialized positive instances. -/
def binaryLanguage {A : Type} (c : List (A → Bool)) (S : Set (List A)) : List Bool → Prop :=
  fun bits => ∃ xs, xs ∈ S ∧ word c xs = bits

theorem word_mem {A : Type} (c : List (A → Bool)) (S : Set (List A)) (hc : 0<c.length)
    (hi : Function.Injective (fun a => c.map (fun f => f a))) (xs : List A) :
    binaryLanguage c S (word c xs) ↔ xs ∈ S := by
  constructor
  · rintro ⟨ys,hy,e⟩
    exact injective_word c hc hi e ▸ hy
  · intro h; exact ⟨xs,h,rfl⟩

theorem binary_hard {A : Type} [Fintype A] [Inhabited A] (c : List (A → Bool)) (S : Set (List A))
    (hc : 0<c.length) (hi : Function.Injective (fun a => c.map (fun f => f a)))
    (h : CLRS.Chapter34.NPHard S) : NPHard (binaryLanguage c S) :=
  Interop.transport_hardness S _ h ⟨word c,⟨compiler c⟩,fun x => (word_mem c S hc hi x).symm⟩

end PathExtension.BlockCode
