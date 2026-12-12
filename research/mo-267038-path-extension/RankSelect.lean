import UnaryArithmetic
namespace PathExtension.RankSelect
open Turing WordOps BoundedRows UnaryOps
open ThreeCNF.SharedNAE (uniform)

def indices (p : ℕ → Bool) (b : ℕ) := (List.range b).filter p
def count (p : ℕ → Bool) (b : ℕ) := (indices p b).length
def nth (p : ℕ → Bool) (b k : ℕ) := (indices p b)[k]?.getD 0

theorem member {p : ℕ → Bool} {b i : ℕ} : i∈indices p b ↔ i<b ∧ p i=true := by
  simp [indices]

theorem rank_hit {p : ℕ → Bool} {i b : ℕ} (hi : i<b) (hp : p i=true) :
    (indices p b)[count p i]?=some i := by
  let k := b-(i+1)
  have split : b=(i+1)+k := by dsimp [k]; omega
  have words : indices p b=indices p i++i::((List.range k).map (i+1+·)).filter p := by
    rw [split,indices,List.range_add,List.range_succ,List.filter_append,List.filter_append]
    simp [indices,hp,List.append_assoc]
  rw [words]
  simp [count]

theorem lookup_iff {p : ℕ → Bool} {b k i : ℕ} :
    (indices p b)[k]?=some i ↔ i<b ∧ p i=true ∧ count p i=k := by
  constructor
  · intro h
    obtain ⟨hi,hp⟩ := member.mp (List.mem_of_getElem? h)
    have eq := (rank_hit hi hp).trans h.symm
    have hk : count p i<(indices p b).length := by
      by_contra! nh
      have no := List.getElem?_eq_none nh
      rw [rank_hit hi hp] at no; cases no
    exact ⟨hi,hp,(List.getElem?_inj hk ((List.nodup_range.filter _))).mp eq⟩
  · rintro ⟨hi,hp,rfl⟩; exact rank_hit hi hp

theorem nth_bound (p : ℕ → Bool) (b k : ℕ) : nth p b k<b+1 := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none => simp
  | some i => exact Nat.lt_succ_of_lt (lookup_iff.mp h).1

theorem nth_spec (p : ℕ → Bool) (b k i : ℕ) :
    (count p b≤k ∧ i=0 ∨ i<b ∧ p i=true ∧ count p i=k) ↔ i=nth p b k := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none =>
    have out : count p b≤k := List.getElem?_eq_none_iff.mp h
    have no : ¬(i<b ∧ p i=true ∧ count p i=k) := by
      intro t; have yes := lookup_iff.mpr t; rw [h] at yes; cases yes
    simp [out,no]
  | some j =>
    have inBounds : k<count p b := by
      by_contra! out
      have no : (indices p b)[k]?=none := List.getElem?_eq_none out
      rw [h] at no; cases no
    rw [←lookup_iff,h]
    simp [Nat.not_le_of_lt inBounds,eq_comm]

/-- A predicate on natural-number positions whose operands may come from any
polynomial-time context. The base projection supplies the original data. -/
structure Mask {D X : Type} (e : D → List X) (p : D → ℕ → Bool) where
  test : ∀ {C A : Type} [Fintype A] {enc : C → List A} {base : C → D} {j : C → ℕ},
    TM2ComputableInPolyTime enc e base → Unary enc j → Test enc (fun c => p (base c) (j c))

noncomputable def prefixCount {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) :
    Unary enc (fun c => count (p (s c)) (b c)) := by
  let test := P.test (lift b S) (counter enc b)
  let M := UnaryOps.count B test
  have eq (c : C) : (List.finRange (b c)).countP (fun i => p (s c) i.val)=count (p (s c)) (b c) := by
    have vals : (List.finRange (b c)).map Fin.val=List.range (b c) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp
    rw [count,indices,← vals,←List.countP_eq_length_filter,List.countP_map]
    rfl
  exact funext eq ▸ M

noncomputable def selectMachine {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b k : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) (K : Unary enc k) :
    Unary enc (fun c => nth (p (s c)) (b c) (k c)) := by
  let bound := fun c => b c+1
  let i := counter enc bound
  let base := lift bound S
  let zero := constNat (BoundedRows.inner enc bound) 0
  let endAt := lift bound B
  let desired := lift bound K
  let missing := andTest (le (prefixCount P base endAt) desired) (eqNat i zero)
  let found := andTest (lt i endAt) (andTest (P.test base i) (eqNat (prefixCount P base i) desired))
  refine findNat (succ B) (orTest missing found) (fun c => nth_bound _ _ _) (fun q => ?_)
  change (decide (count (p (s q.1)) (b q.1)≤k q.1) && decide (q.2.val=0) ||
    (decide (q.2.val<b q.1) && (p (s q.1) q.2.val && decide (count (p (s q.1)) q.2.val=k q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact nth_spec _ _ _ _

end PathExtension.RankSelect

