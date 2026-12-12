import LiteralAccess
import NativeBounds
namespace PathExtension.LiteralAccess
open Turing BoundedRows WordOps UnaryOps ThreeCNF
open ThreeCNF.SharedNAE
open CLRS.Chapter34 (decodeCNF)

def biggest (ts : List Triple) := Formula.largest (ts.map graphTriple)

theorem big_iff (ts : List Triple) (k : ℕ) : k<biggest ts ↔
    ∃ t∈ts,k<(toLit t.a).1 ∨ k<(toLit t.b).1 ∨ k<(toLit t.c).1 := by
  induction ts with
  | nil => simp [biggest,Formula.largest]
  | cons t ts ih =>
    change k < max (toLit t.a).1 (max (toLit t.b).1 (max (toLit t.c).1 (biggest ts))) ↔ _
    simp only [lt_max_iff,ih,List.mem_cons]
    constructor
    · rintro (ha|hb|hc|ht)
      · exact ⟨t,Or.inl rfl,Or.inl ha⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inl hb)⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inr hc)⟩
      · obtain ⟨u,hu,ok⟩ := ht
        exact ⟨u,Or.inr hu,ok⟩
    · rintro ⟨u,(rfl|hu),ok⟩
      · rcases ok with ha|hb|hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr ⟨u,hu,ok⟩))

theorem largest_bound (ts : List Triple) : biggest ts≤(encode ts).length := by
  by_contra! h
  obtain ⟨t,ht,ex⟩ := (big_iff ..).mp h
  have source := (source_bounds (encode ts)).2
  rw [encode,CLRS.Chapter34.decodeCNF_encCNF] at source
  have inClause := source (lits t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  have a := inClause t.a (by simp [lits])
  have b := inClause t.b (by simp [lits])
  have c := inClause t.c (by simp [lits])
  change (toLit t.a).1≤(encode ts).length at a
  change (toLit t.b).1≤(encode ts).length at b
  change (toLit t.c).1≤(encode ts).length at c
  rcases ex with ha|hb|hc <;> omega

noncomputable def above {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (K : Unary e k) :
    Test e (fun d => decide (k d<biggest (s d))) := by
  let n := fun d => (s d).length
  let base := lift n S
  let i := counter e n
  let test (j : ℕ) := lt (lift n K) (indexAt base i (constNat (BoundedRows.inner e n) j))
  let M := existsN (RectGrid.compose S clauses) (orTest (test 0) (orTest (test 1) (test 2)))
  refine uniform M (fun d => ?_)
  apply congrArg List.singleton
  apply Bool.eq_iff_iff.mpr
  change ((List.finRange (s d).length).any (fun c =>
    decide (k d<varNat (s d) c.val 0) || (decide (k d<varNat (s d) c.val 1) || decide (k d<varNat (s d) c.val 2))))=true ↔ _
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,decide_eq_true_eq,big_iff]
  have eq (c : Fin (s d).length) : (k d<varNat (s d) c.val 0 ∨ k d<varNat (s d) c.val 1 ∨ k d<varNat (s d) c.val 2) ↔
      k d<(toLit ((s d).get c).a).1 ∨ k d<(toLit ((s d).get c).b).1 ∨ k d<(toLit ((s d).get c).c).1 := by
    rw [show varNat (s d) c.val 0=_ from valid_index (s d) c 0,
      show varNat (s d) c.val 1=_ from valid_index (s d) c 1,show varNat (s d) c.val 2=_ from valid_index (s d) c 2]
    rfl
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,(s d).get_mem c,(eq c).mp h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨c,(eq c).mpr h⟩

noncomputable def biggestMachine : Unary encode biggest := by
  let b := fun ts => (encode ts).length+1
  let enc := BoundedRows.inner encode b
  let B := succ (size encode)
  let S := outer encode b
  let q := counter encode b
  let aboveQ := above S q
  let previous := above S (sub q (constNat enc 1))
  let p := andTest (notTest aboveQ) (orTest (eqNat q (constNat enc 0)) previous)
  refine findNat B p (fun ts => Nat.lt_succ_of_le (largest_bound ts)) (fun i => ?_)
  change ((!decide (i.2.val<biggest i.1)) && (decide (i.2.val=0) || decide (i.2.val-1<biggest i.1)))=true ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq]
  omega

end PathExtension.LiteralAccess

