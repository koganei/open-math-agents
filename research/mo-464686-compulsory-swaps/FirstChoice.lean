import BinaryCost
namespace OrderedSwaps.Search
open OMA.S_mo_464686 Computability OrderedSwaps.Cost P156

def passesUntil (test : ℕ → Bool) (j : ℕ) := (List.range (j+1)).all fun i => !(test i)
def counted (n : ℕ) (test : ℕ → Bool) := ((List.range n).filter (passesUntil test)).length
def pick (n : ℕ) (test : ℕ → Bool) := (List.range n).findIdx test

theorem pick_le (n : ℕ) (test : ℕ → Bool) : pick n test≤n :=
  List.findIdx_le_length.trans List.length_range.le

theorem filterCount (n k : ℕ) (h : k≤n) : ((List.range n).filter (fun i => decide (i<k))).length=k := by
  exact count_range_lt_eq n k h

theorem counted_eq (n : ℕ) (test : ℕ → Bool) : counted n test=pick n test := by
  unfold counted
  rw [←filterCount n (pick n test) (pick_le _ _)]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  simp only [passesUntil,List.all_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
  have bound : j<n := List.mem_range.mp hj
  constructor
  · intro zeros
    by_contra later
    have h : (List.range n).findIdx test < (List.range n).length := by
      change pick n test<_ ; rw [List.length_range]; omega
    have yes : test (pick n test)=true := by simpa only [pick,List.getElem_range] using List.findIdx_getElem (w:=h)
    have no := zeros (pick n test) (by omega)
    rw [yes] at no
    contradiction
  · intro early i hi
    have less : i<(List.range n).findIdx test := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hi) early
    simpa only [List.getElem_range] using List.not_of_lt_findIdx (p:=test) less

theorem pick_at (n k : ℕ) (test : ℕ → Bool) (atK : k<n ∧ test k=true)
    (minK : ∀ q,q<k → ¬(q<n ∧ test q=true)) : pick n test=k := by
  rw [←counted_eq]
  unfold counted
  rw [←filterCount n k atK.1.le]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  simp only [passesUntil,List.all_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro empty
    by_contra notSmall
    have fail := empty k (by omega)
    simp [atK.2] at fail
  · intro lt i hi
    cases good:test i with
    | false => rfl
    | true => exact False.elim (minK i (by omega) ⟨by omega,good⟩)

theorem pick_spec (n : ℕ) (test : ℕ → Bool) (h : ∃ j,j<n ∧ test j=true) :
    pick n test<n ∧ test (pick n test)=true := by
  classical
  have eq := pick_at n (Nat.find h) test (Nat.find_spec h) (fun _ lt => Nat.find_min h lt)
  rw [eq]
  exact Nat.find_spec h

theorem pick_none (n : ℕ) (test : ℕ → Bool) (h : ¬∃ j,j<n ∧ test j=true) : pick n test=n := by
  rw [←counted_eq]
  unfold counted
  rw [List.filter_eq_self.mpr ?_,List.length_range]
  intro j hj
  apply List.all_eq_true.mpr
  intro i hi
  have a := List.mem_range.mp hj
  have b := List.mem_range.mp hi
  cases eq:test i with
  | false => rfl
  | true => exact False.elim (h ⟨i,by omega,eq⟩)

theorem pick_iff (n : ℕ) (test : ℕ → Bool) : pick n test<n ↔ ∃ i,i<n ∧ test i=true := by
  constructor
  · intro yes
    by_contra none
    simp only [pick_none n test none,lt_self_iff_false] at yes
  · intro yes; exact (pick_spec _ _ yes).1

variable {D A : Type} [Finite A] {e : D → List A} {n : D → ℕ} {test : D → ℕ → Bool}
theorem pickM (N : U e n) (P : B (withIndex e) (fun p : D × ℕ => test p.1 p.2)) :
    U e (fun d => pick (n d) (test d)) := by
  let enc := withIndex e
  let index := qsnd (ea:=e) (eb:=unaryUnit)
  let nested := ((qfst (eb:=unaryUnit)).comp (qfst (ea:=e) (eb:=unaryUnit))).prodMk (qsnd (ea:=enc) (eb:=unaryUnit))
  let seen := (qadd index (qconst 1)).forall_lt ((nested.comp P).not)
  exact (N.count_lt seen).of_eq (fun d => counted_eq (n d) (test d))
end OrderedSwaps.Search

