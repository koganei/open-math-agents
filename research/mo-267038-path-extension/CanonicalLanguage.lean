import CanonicalParser
namespace PathExtension.CanonicalNAE
def satisfiable (ts : List Triple) := ∃ σ, ∀ t ∈ ts, Formula.localNae σ t

/-- The source is a language of raw bits. An incomplete literal or clause is rejected. -/
def language (w : List Bool) := ∃ ts, encode ts=w ∧ satisfiable ts

theorem encode_injective : Function.Injective encode := by
  intro xs ys eq
  simpa only [parse_encode, Option.some.injEq] using congrArg parse eq

theorem language_encode (ts : List Triple) : language (encode ts) ↔ satisfiable ts := by
  constructor
  · rintro ⟨ls,h,hs⟩
    exact encode_injective h ▸ hs
  · exact fun h => ⟨ts,rfl,h⟩

def reject : List Triple := [((0,true),(0,true),(0,true))]

theorem reject_unsat : ¬satisfiable reject := by
  rintro ⟨σ,h⟩
  have v := h ((0,true),(0,true),(0,true)) (by simp [reject])
  simp [Formula.localNae,Clause.nae,Formula.truth] at v

def complete (w : List Bool) : List Triple := (parse w).getD reject

theorem complete_answer (w : List Bool) : language w ↔ satisfiable (complete w) := by
  cases h : parse w with
  | some ts =>
    have eq := encode_of_parse w ts h
    simpa only [complete,h,Option.getD_some,eq] using language_encode ts
  | none =>
    simp only [complete,h,Option.getD_none]
    constructor
    · rintro ⟨ts,rfl,_⟩
      simp [parse_encode] at h
    · exact fun r => (reject_unsat r).elim

end PathExtension.CanonicalNAE
