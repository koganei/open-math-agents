import NativeDecode
import ListCNF

namespace PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym Literal ThreeCNFSat decodeCNF evalLit IsThreeCNF CnfSatisfiable)
open OMA.S_mo_267038

def toLit : Literal → Formula.Lit
  | .pos i => (i,true)
  | .neg i => (i,false)

def toCNF (f : CLRS.Chapter34.CNF) : Formula.CNF := f.map (List.map toLit)

theorem toLit_exact (σ : ℕ → Bool) (l : Literal) : Formula.truth σ (toLit l)=true ↔ evalLit σ l := by
  cases l <;> simp [toLit,Formula.truth,evalLit]

theorem toCNF_exact (f : CLRS.Chapter34.CNF) :
    Formula.language (toCNF f) ↔ IsThreeCNF f ∧ CnfSatisfiable f := by
  unfold Formula.language toCNF IsThreeCNF CnfSatisfiable CLRS.Chapter34.evalCNF CLRS.Chapter34.evalClause
  simp only [List.forall_mem_map,List.length_map]
  apply and_congr_right'
  apply exists_congr
  intro σ
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨l,mem,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact ⟨a,ha,(toLit_exact _ _).mp h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨toLit a,List.mem_map_of_mem ha,(toLit_exact _ _).mpr h⟩

/-- Total reduction on binary words, respecting the upstream decoder on malformed symbol lists. -/
def pathWord (bits : List Bool) : List Bool :=
  match readBits bits with
  | none => compileTable conflict
  | some xs => Formula.cnfWord (toCNF (decodeCNF xs))

theorem path_exact (bits : List Bool) : Recognition (pathWord bits) ↔ binarySAT bits := by
  unfold pathWord
  cases q : readBits bits with
  | none =>
    constructor
    · intro h; exact (conflict_rejected h).elim
    · rintro ⟨xs,_,eq⟩
      rw [← eq,read_word] at q
      cases q
  | some xs =>
    rw [Formula.cnf_recognition,toCNF_exact,← read_sound q,decode_agrees]
    rfl

theorem path_promised (bits : List Bool) : promised (pathWord bits) := by
  unfold pathWord; split
  · exact table_promised _ conflict_cubic
  · exact Formula.cnf_promised _

theorem hard_of_graph_machine (time : PolyTime id id pathWord) : NPHard Recognition := by
  intro P hp
  obtain ⟨f,t,h⟩ := binary_three_cnf_hard P hp
  obtain ⟨mf⟩ := FiniteAlphabet.poly_iff.mp t
  obtain ⟨mg⟩ := FiniteAlphabet.poly_iff.mp time
  exact ⟨pathWord ∘ f,FiniteAlphabet.poly_iff.mpr (Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch mf mg),
    fun x => (h x).trans (path_exact _).symm⟩

end PathExtension.ThreeCNF
