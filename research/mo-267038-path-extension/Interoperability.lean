import Alphabet
import Unframe
import CLRSDefs

namespace PathExtension.Interop
open Turing OMA.S_mo_267038
open CLRS.Chapter34 (PolyTimeComputable PolyTimeVerifiable PolyTimeReducible)

/-- Changing which argument is named first only reindexes the specification of a machine. -/
def reindex {α β δ A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (u : δ → α) (m : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (ea ∘ u) eb (f ∘ u) :=
  { m with outputsFun := fun z => m.outputsFun (u z) }

theorem ordinary_binary {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) :
    PolyTime ea eb f ↔ PolyTimeComputable ea eb f :=
  FiniteAlphabet.poly_iff

/-- The same certificate words and the same polynomial bound work in both NP definitions. -/
theorem np_iff (L : List Bool → Prop) : InNP L ↔ PolyTimeVerifiable L := by
  constructor
  · rintro ⟨p,v,⟨m,_⟩,h⟩
    obtain ⟨s⟩ := TM2Comp.TM2ComputableInPolyTime.comp_scratch Frame.FromSeparator.compiler m
    exact ⟨fun w x => v (x,w),p,⟨reindex Prod.swap s⟩,h⟩
  · rintro ⟨V,p,⟨m⟩,h⟩
    let v : List Bool × List Bool → Bool := fun z => V z.2 z.1
    let u : TM2ComputableInPolyTime Frame.separated (fun b : Bool => [b]) v := reindex Prod.swap m
    obtain ⟨s⟩ := TM2Comp.TM2ComputableInPolyTime.comp_scratch Frame.ToSeparator.compiler u
    exact ⟨p,v,FiniteAlphabet.poly_iff.mpr ⟨s⟩,h⟩

theorem reductions_iff (L M : List Bool → Prop) :
    (∃ f : List Bool → List Bool, PolyTime id id f ∧ (∀ x, L x ↔ M (f x))) ↔
      PolyTimeReducible L M := by
  constructor
  · rintro ⟨f,h,e⟩
    exact ⟨f,FiniteAlphabet.poly_iff.mp h,e⟩
  · rintro ⟨f,h,e⟩
    exact ⟨f,FiniteAlphabet.poly_iff.mpr h,e⟩

/-- A hardness source can retain its own alphabet. Only the final graph output has to be binary. -/
theorem transport_hardness {Γ : Type} (S : CLRS.Chapter34.Language Γ) (L : List Bool → Prop)
    (hard : CLRS.Chapter34.NPHard S) (toGraph : PolyTimeReducible S L) : NPHard L := by
  intro A hp
  obtain ⟨f,⟨m⟩,e⟩ := hard Bool A ((np_iff A).mp hp)
  obtain ⟨g,⟨n⟩,d⟩ := toGraph
  exact ⟨g ∘ f,FiniteAlphabet.poly_iff.mpr (TM2Comp.TM2ComputableInPolyTime.comp_scratch m n),
    fun x => (e x).trans (d (f x))⟩

end PathExtension.Interop
