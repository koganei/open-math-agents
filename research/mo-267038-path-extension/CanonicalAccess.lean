import CanonicalBits
namespace PathExtension.CanonicalNAE
open Turing BoundedRows WordOps UnaryOps WordProgram

def word (ts : List Triple) (c j : ℕ) :=
  if j=0 then wordAt ts c 0 else if j=1 then wordAt ts c 1 else wordAt ts c 2

noncomputable def readWord {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    TM2ComputableInPolyTime e id (fun d => word (s d) (c d) (j d)) := by
  let M := RectGrid.chooseWord (eqNat J (constNat e 0)) (literalAt S C₁ 0)
    (RectGrid.chooseWord (eqNat J (constNat e 1)) (literalAt S C₁ 1) (literalAt S C₁ 2))
  exact uniform M (fun d => by simp [word])

def varNat (ts : List Triple) (c j : ℕ) := (word ts c j).length-2
def positive (ts : List Triple) (c j : ℕ) := (word ts c j)[0]?.getD false

noncomputable def indexAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    Unary e (fun d => varNat (s d) (c d) (j d)) :=
  sub (RectGrid.compose (readWord S C₁ J) (size id)) (constNat e 2)

noncomputable def signAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    Test e (fun d => positive (s d) (c d) (j d)) :=
  WordLookup.bit (readWord S C₁ J) (constNat e 0)

theorem valid_word (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    word ts c.val j.val=litBits (slot (ts.get c) j) := by
  fin_cases j <;> simp [word,wordAt]

theorem valid_index (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    varNat ts c.val j.val=(slot (ts.get c) j).1 := by simp [varNat,valid_word,litBits]

theorem valid_sign (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    positive ts c.val j.val=(slot (ts.get c) j).2 := by simp [positive,valid_word,litBits]

abbrev biggest := Formula.largest

theorem big_iff (ts : List Triple) (k : ℕ) : k<biggest ts ↔
    ∃ t∈ts,k<t.1.1 ∨ k<t.2.1.1 ∨ k<t.2.2.1 := by
  induction ts with
  | nil => simp [biggest,Formula.largest]
  | cons t ts ih =>
    change k < max t.1.1 (max t.2.1.1 (max t.2.2.1 (biggest ts))) ↔ _
    simp only [lt_max_iff,ih,List.mem_cons]
    constructor
    · rintro (ha|hb|hc|ht)
      · exact ⟨t,Or.inl rfl,Or.inl ha⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inl hb)⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inr hc)⟩
      · obtain ⟨u,hu,h⟩ := ht
        exact ⟨u,Or.inr hu,h⟩
    · rintro ⟨u,(rfl|hu),h⟩
      · rcases h with ha|hb|hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr ⟨u,hu,h⟩))

theorem largest_bound (ts : List Triple) : biggest ts≤(encode ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change max t.1.1 (max t.2.1.1 (max t.2.2.1 (biggest ts))) ≤ (body t++encode ts).length
    simp [body,lits,litBits]
    omega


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
      k d<((s d).get c).1.1 ∨ k d<((s d).get c).2.1.1 ∨ k d<((s d).get c).2.2.1 := by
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

end PathExtension.CanonicalNAE
