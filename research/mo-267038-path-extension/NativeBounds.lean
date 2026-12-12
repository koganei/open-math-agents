import NativeGraph
import CNFSize
namespace PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym Literal decodeCNFVarIdx decodeLit decodeLits decodeCNF)

theorem idx_bound (i : ℕ) (xs : List CNFSym) : (decodeCNFVarIdx i xs).1 ≤ i + xs.length := by
  induction xs generalizing i with
  | nil => simp [decodeCNFVarIdx]
  | cons s xs ih =>
    cases s <;> simp [decodeCNFVarIdx]
    have h := ih (i+1)
    omega

theorem lit_bound (xs : List CNFSym) : (toLit (decodeLit xs).1).1≤xs.length := by
  unfold decodeLit
  split <;> simp [toLit]
  all_goals rename_i rest; have h := idx_bound 0 rest; omega

theorem lits_bound (xs : List CNFSym) : ∀ l∈(decodeLits xs).1,(toLit l).1≤xs.length := by
  match xs with
  | [] => simp [decodeLits]
  | s::rest =>
    by_cases e : s=CNFSym.clauseMark
    · subst s; simp [decodeLits]
    · rw [decodeLits.eq_3 _ _ e]
      intro l hl
      rcases List.mem_cons.mp hl with rfl|hm
      · exact lit_bound _
      · exact (lits_bound _ _ hm).trans (Nat.le_of_lt (CLRS.Chapter34.decodeLit_suffix_lt s rest))
termination_by xs.length
decreasing_by exact CLRS.Chapter34.decodeLit_suffix_lt _ _

theorem source_bounds (xs : List CNFSym) : (decodeCNF xs).length≤xs.length ∧
    ∀ c∈decodeCNF xs,∀ l∈c,(toLit l).1≤xs.length := by
  match xs with
  | [] => simp [decodeCNF]
  | s::rest =>
    by_cases e : s=CNFSym.clauseMark
    · subst s
      rw [decodeCNF.eq_2]
      have suffix := CLRS.Chapter34.decodeLits_suffix_le rest
      obtain ⟨num,vars⟩ := source_bounds (decodeLits rest).2
      refine ⟨by simp only [List.length_cons]; omega,?_⟩
      intro c hc l hl
      rcases List.mem_cons.mp hc with rfl|hm
      · exact (lits_bound rest _ hl).trans (by simp)
      · exact (vars c hm l hl).trans (by simp; omega)
    · rw [decodeCNF.eq_3 _ _ e]
      have h := source_bounds rest
      exact ⟨h.1.trans (by simp),fun c hc l hl => (h.2 c hc l hl).trans (by simp)⟩
termination_by xs.length
decreasing_by all_goals have h := CLRS.Chapter34.decodeLits_suffix_le rest; simp <;> omega

theorem path_length (bits : List Bool) : (pathWord bits).length≤Formula.outputBound bits.length := by
  unfold pathWord
  cases q : readBits bits with
  | none => rw [conflict_size]; simp [Formula.outputBound]
  | some xs =>
    have ex := read_sound q
    have len := three_bits xs
    rw [ex] at len
    obtain ⟨num,vars⟩ := source_bounds xs
    apply Formula.cnf_length
    · simp only [toCNF,List.length_map]; omega
    · simp only [toCNF,List.forall_mem_map]
      intro c hc l hl
      exact (vars c hc l hl).trans (by omega)

end PathExtension.ThreeCNF
