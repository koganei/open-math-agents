import OMAReductions.R_mo_479342_R1

-- Step mo-479342.R1.H2 of Sun's coefficient conjecture.
-- Credit: @koganei
-- uses note #1804190
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225466
-- Source: https://mathoverflow.net/questions/479342


/-!
# Sun's partition polynomials, upper half

The first-column bijection and the reversed boundary identity below are
from sunidhiashtekar's proposed reduction, PR 225466 (commit
2cdaa54505e72cbb6baff1a53ccc6e8856d2803c). Root note 1804190 explains
the comparison and gives an analytic and computational treatment.
Here we prove it by reindexing the contributions of the parts of size one.
The target is H2 of Sudharsan Rajendiran's reduction in PR 182479.

For d = 4n-2-i write h = 2n-d. The coefficient is zero if d < n.
Otherwise set t = d-h. With F_k the generating series for parts at most k
and G_k = (1-q)F_k, the signed boundary at degree t is the sum over a of
p(a) times q^(2a) G_(a+h) - q^(3a+h+2) F_(a+h+1).

Expand the last factor in powers of q from the ones. Regroup the shifts
2c and 2c+3 together. Both cost at most a shift of G_(c+h) by 2c, since
the second one can be realized by adding a part of size 3. For c >= 28
the ordinary partition count p(c) covers both demands for all 3a <= 2c.
The proof marks distinct parts twice for c >= 325. For the finite range,
a base-2^650 encoding certifies the count table by removing all factors
and checking that only the constant term remains.

The short prefix c < 28 is covered separately. Only h = 1,...,5 requires
a finite rational-series certificate. Removing the factors in descending
order and retaining a full nonnegative tail window at every step proves
the bound for all even t, without a size cutoff.
-/

namespace SunUpper

open Finset OMA.S_mo_479342

private theorem succ_sum (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private theorem peel (s : Multiset ℕ) (pos : ∀ x ∈ s, 0 < x) :
    ∃ u : Multiset ℕ, (∀ x ∈ u, 0 < x) ∧ u.card ≤ s.card ∧
      s = u.map Nat.succ + Multiset.replicate (s.card-u.card) 1 := by
  induction s using Multiset.induction with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨u,hpos,hsize,he⟩ := ih (fun y hy => pos y (Multiset.mem_cons_of_mem hy))
    have hx := pos x (Multiset.mem_cons_self _ _)
    by_cases one : x = 1
    · subst x
      refine ⟨u,hpos,by simp; omega,?_⟩
      rw [Multiset.card_cons,show s.card+1-u.card = (s.card-u.card)+1 by omega,
        Multiset.replicate_succ, Multiset.add_cons,← he]
    · refine ⟨(x-1) ::ₘ u,?_,by simpa,?_⟩
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|h
        · omega
        · exact hpos y h
      · simp only [Multiset.card_cons, Nat.add_sub_add_right, Multiset.map_cons,
          Multiset.cons_add]
        rw [←he,show (x-1).succ=x by omega]

/-- Delete the first column of a diagram with k parts. Its remaining positive
rows form an arbitrary partition of a with at most k parts. -/
theorem first_column (a k : ℕ) :
    pnk (a+k) k = ((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card ≤ k)).card := by
  classical
  symm
  unfold pnk
  let extend (p : Nat.Partition a) (h : p.parts.card ≤ k) : Nat.Partition (a+k) :=
    ⟨p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1, by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp h
        omega
      · have := Multiset.eq_of_mem_replicate h
        omega, by simp [p.parts_sum]; omega⟩
  apply card_bij (fun p hp => extend p (mem_filter.mp hp).2)
  · intro p hp
    have h := (mem_filter.mp hp).2
    simp [extend]; omega
  · intro p hp q hq eq
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro x
    by_cases z : x=0
    · subst x
      rw [Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (p.parts_pos h)),Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (q.parts_pos h))]
    · have he := congrArg (fun u : Nat.Partition (a+k) => u.parts.count (x+1)) eq
      have hn : x+1 ≠ 1 := by omega
      change (p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1).count (Nat.succ x) =
        (q.parts.map Nat.succ + Multiset.replicate (k-q.parts.card) 1).count (Nat.succ x) at he
      simp only [Multiset.count_add,Multiset.count_map_eq_count' Nat.succ _ Nat.succ_injective,
        Multiset.count_replicate,if_neg (Ne.symm hn),add_zero] at he
      exact he
  · intro q hq
    have h := (mem_filter.mp hq).2
    obtain ⟨u,pos,sz,he⟩ := peel q.parts (fun _ hx => q.parts_pos hx)
    have sum := congrArg Multiset.sum he
    simp only [q.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
    let p : Nat.Partition a := ⟨u,fun {_} hx => pos _ hx,by omega⟩
    have hpk : p.parts.card ≤ k := sz.trans h.le
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hpk⟩,Nat.Partition.ext (by simpa [extend,p,h] using he.symm)⟩

theorem parts_bound {a : ℕ} (p : Nat.Partition a) : p.parts.card ≤ a := by
  obtain ⟨u,_,hs,he⟩ := peel p.parts (fun _ h => p.parts_pos h)
  have e := congrArg Multiset.sum he
  simp only [p.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  omega

open Polynomial

private theorem entry (m i : ℕ) : (pPoly m).coeff i =
    if i < m then (pnk m (i+1) : ℤ) else 0 := by
  classical
  rw [pPoly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single (i+1)]
    · simp
    · intro b hb hn
      have hb1 := (mem_Icc.mp hb).1
      exact if_neg (by omega)
    · intro hnot
      exact (hnot (mem_Icc.mpr ⟨by omega,by omega⟩)).elim
  · refine sum_eq_zero fun b hb => if_neg ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hb
    omega

private theorem deg (m : ℕ) : (pPoly m).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [entry,if_neg (by omega)]

private theorem rev_entry (m a : ℕ) (hm : 0 < m) :
    ((pPoly m).reflect (m-1)).coeff a =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) := by
  classical
  rw [coeff_reflect,entry]
  by_cases h : a ≤ m-1
  · rw [revAt_le h,if_pos (by omega),show m-1-a+1=m-a by omega]
    have hrow := first_column a (m-a)
    rw [show a+(m-a)=m by omega] at hrow
    rw [hrow]
    congr 2
    ext p
    simp only [mem_filter,mem_univ,true_and]
    omega
  · rw [revAt_eq_self_of_lt (by omega),if_neg (by omega)]
    suffices empty : (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) = ∅ by
      simp [empty]
    apply filter_eq_empty_iff.mpr
    intro p _ hp
    have z : p.parts.card = 0 := by omega
    have empty := Multiset.card_eq_zero.mp z
    have := p.parts_sum
    rw [empty,Multiset.sum_zero] at this
    omega

private theorem layer_diff (m a : ℕ) (hm : 0 < m) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) -
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)).card : ℤ) =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)).card : ℤ) := by
  classical
  let L := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)
  let T := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)
  have he : L ∪ T = (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) := by
    ext p; simp [L,T]; omega
  have hd : Disjoint L T := disjoint_left.mpr (by
    intro p h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega)
  have h := card_union_of_disjoint hd
  rw [he] at h
  dsimp [L,T] at h
  omega

/-- On a sufficiently low pair of defect indices, a nonempty boundary on one
factor makes the other factor an unrestricted partition count. -/
private theorem unrestrict (m b a : ℕ) (hpar : 2*a ≤ m ∨
    ((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card = 0) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) =
    (Fintype.card (Nat.Partition a) : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) := by
  classical
  rcases hpar with small|zero
  · rw [filter_true_of_mem (fun p _ => by have := parts_bound p; omega),card_univ]
  · simp [zero]

/-- Exact signed boundary formula for all upper-half coefficients. -/
theorem upper_coeff (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) =
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, (Fintype.card (Nat.Partition x.1) : ℤ) *
      ((((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n)).card : ℤ) -
       (((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n+1)).card : ℤ))) := by
  classical
  let Q := fun m : ℕ => (pPoly m).reflect (m-1)
  have hm : (2*n-1)-1 + ((2*n+1)-1) = 4*n-2 := by omega
  have he : (2*n-1)+(2*n-1)=4*n-2 := by omega
  have bal : reflect (4*n-2) (pPoly (2*n)^2) = Q (2*n)*Q (2*n) := by
    rw [sq,←he]
    exact reflect_mul _ _ (deg _) (deg _)
  have mix : reflect (4*n-2) (pPoly (2*n-1)*pPoly (2*n+1)) = Q (2*n-1)*Q (2*n+1) := by
    rw [←hm]
    exact reflect_mul _ _ (deg _) (deg _)
  rw [←revAt_le (N := 4*n-2) (i := d) (by omega), ←coeff_reflect,reflect_sub,bal,mix]
  have alg : Q (2*n)*Q (2*n)-Q (2*n-1)*Q (2*n+1) =
      Q (2*n)*(Q (2*n)-Q (2*n-1)) - Q (2*n-1)*(Q (2*n+1)-Q (2*n)) := by ring
  rw [alg,coeff_sub,coeff_mul,coeff_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  simp only [Q,coeff_sub, rev_entry _ _ (show 0<2*n by omega),
    rev_entry _ _ (show 0<2*n-1 by omega),rev_entry _ _ (show 0<2*n+1 by omega)]
  have next := layer_diff (2*n+1) x.2 (by omega)
  simp only [Nat.add_sub_cancel] at next
  rw [layer_diff _ _ (by omega),next,mul_sub]
  congr 1
  · apply unrestrict
    by_cases bound : 2*x.1 ≤ 2*n
    · exact Or.inl bound
    · right
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro p _ hp
      have := parts_bound p
      omega
  · by_cases bound : 2*x.1 ≤ 2*n-1
    · rw [filter_true_of_mem (fun p _ => by have h := parts_bound p; omega),card_univ]
    · have zero : ((univ : Finset (Nat.Partition x.2)).filter
          (fun p => p.parts.card+x.2=2*n+1)).card = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro p _ hp
        have := parts_bound p
        omega
      simp [zero]

end SunUpper

namespace SunUpper
open Finset OMA.S_mo_479342

/-- Partitions with at most k parts. -/
def count (k n : ℕ) : ℕ :=
  ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)).card

def part (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

theorem count_full {n k : ℕ} (h : n ≤ k) : count k n = part n := by
  classical
  unfold count part
  rw [filter_true_of_mem (fun p _ => (parts_bound p).trans h), card_univ]

theorem count_zero (n : ℕ) : count 0 n = if n = 0 then 1 else 0 := by
  classical
  unfold count
  split_ifs with h
  · subst n
    have e : (univ : Finset (Nat.Partition 0)).filter (fun p => p.parts.card ≤ 0) =
        {⟨0, by simp, by simp⟩} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        exact Nat.Partition.ext (Multiset.card_eq_zero.mp (by omega))
      · rintro rfl
        simp
    rw [e, card_singleton]
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro p _ hp
    have := p.parts_sum
    rw [Multiset.card_eq_zero.mp (by omega : p.parts.card = 0), Multiset.sum_zero] at this
    omega

theorem exact_count (k n : ℕ) :
    pnk n k = if k ≤ n then count k (n-k) else 0 := by
  split_ifs with h
  · simpa only [Nat.sub_add_cancel h, count] using first_column (n-k) k
  · unfold pnk
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro p _ hp
    have := parts_bound p
    omega

theorem count_step (k n : ℕ) :
    count (k+1) n = count k n + if k+1 ≤ n then count (k+1) (n-(k+1)) else 0 := by
  classical
  rw [← exact_count]
  unfold count pnk
  rw [← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · apply disjoint_left.mpr
    intro p hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega

theorem count_one (n : ℕ) : count 1 n = 1 := by
  induction n with
  | zero => rw [count_step, count_zero]; simp
  | succ n ih => rw [count_step, count_zero]; simp [ih]

/-- The coefficient of the series with factors of sizes 2 through k. -/
def gap (k n : ℕ) : ℤ := (count k n : ℤ) - if 1 ≤ n then (count k (n-1) : ℤ) else 0

theorem gap_one (n : ℕ) : gap 1 n = if n = 0 then 1 else 0 := by
  unfold gap
  simp only [count_one, Nat.cast_one]
  split_ifs <;> omega

theorem gap_step (k n : ℕ) :
    gap (k+1) n = gap k n + if k+1 ≤ n then gap (k+1) (n-(k+1)) else 0 := by
  unfold gap
  rw [count_step k n, count_step k (n-1), Nat.sub_right_comm n 1 (k+1)]
  split_ifs <;> omega

theorem gap_nonneg (k n : ℕ) (hk : 1 ≤ k) : 0 ≤ gap k n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => rw [gap_one]; split <;> omega
  | succ k hk ih =>
    induction n using Nat.strong_induction_on with
    | h n hn =>
      rw [gap_step]
      apply add_nonneg (ih n)
      split
      · apply hn; omega
      · exact le_rfl

theorem gap_mono {k l : ℕ} (hk : 1 ≤ k) (hl : k ≤ l) (n : ℕ) :
    gap k n ≤ gap l n := by
  induction l, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    rw [gap_step]
    apply ih.trans
    apply le_add_of_nonneg_right
    split
    · exact gap_nonneg _ _ (by omega)
    · exact le_rfl

theorem gap_three {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : gap k n ≤ gap k (n+3) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    rw [gap_step 2 (n+3), if_pos (by omega), Nat.add_sub_cancel]
    exact le_add_of_nonneg_left (gap_nonneg _ _ (by omega))
  | succ k hk ih =>
    induction n using Nat.strong_induction_on with
    | h n hn =>
      rw [gap_step k n, gap_step k (n+3)]
      apply add_le_add (ih n)
      split_ifs with h1 h2
      · rw [show n+3-(k+1) = n-(k+1)+3 by omega]
        exact hn _ (by omega)
      · omega
      · exact gap_nonneg _ _ (by omega)
      · exact le_rfl

end SunUpper

namespace SunUpper
open Finset OMA.S_mo_479342

def sh (b : ℕ) (f : ℕ → ℤ) (t : ℕ) : ℤ := if b ≤ t then f (t-b) else 0
def row (k n : ℕ) : ℤ := count k n
def cut (k A b t : ℕ) : ℤ := if A ≤ b then sh b (gap k) t else 0

theorem sh_gap (k b t : ℕ) :
    sh b (gap k) t = sh b (row k) t - sh (b+1) (row k) t := by
  unfold sh gap row
  rw [Nat.sub_sub]
  split_ifs <;> omega

theorem cut_tel (k A b t : ℕ) :
    cut k A b t = sh (max A b) (row k) t - sh (max A (b+1)) (row k) t := by
  unfold cut
  split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega : A ≤ b+1), sh_gap]
  · rw [max_eq_left (by omega : b ≤ A), max_eq_left (by omega : b+1 ≤ A), sub_self]

/-- Delete all parts of size one. Pair each even shift with the odd shift
three places later. Both can be compared to the even shift without ones. -/
theorem pair_shifts (k A d t : ℕ) (ha : 2 ≤ A) (ht : t ≤ d) :
    sh A (row k) t =
      ∑ c ∈ range (d+1), (cut k A (2*c) t + cut k A (2*c+3) t) := by
  have odd : ∑ c ∈ range (d+1), cut k A (2*c+3) t =
      ∑ c ∈ range (d+1), cut k A (2*c+1) t := by
    let f := fun c => cut k A (2*c+1) t
    have hl : f 0 = 0 := if_neg (by omega : ¬ A ≤ 2*0+1)
    have hr : f (d+1) = 0 := by
      simp only [f, cut, sh, if_neg (show ¬ 2*(d+1)+1 ≤ t by omega), ite_self]
    have step := sum_range_succ' f (d+1)
    rw [sum_range_succ f (d+1), hl, hr, add_zero, add_zero] at step
    simpa only [f,show ∀ c : ℕ, 2*(c+1)+1 = 2*c+3 by intro; omega] using step.symm
  rw [sum_add_distrib, odd, ← sum_add_distrib]
  let v := fun c => sh (max A (2*c)) (row k) t
  have eq : ∀ c, cut k A (2*c) t + cut k A (2*c+1) t = v c - v (c+1) := by
    intro c
    rw [cut_tel,cut_tel, sub_add_sub_cancel,show 2*c+1+1 = 2*(c+1) by omega]
  simp_rw [eq]
  rw [sum_range_sub']
  have endv : v (d+1) = 0 := if_neg (by omega : ¬ max A (2*(d+1)) ≤ t)
  rw [endv, sub_zero]
  simp [v]

def demand (h c a t : ℕ) : ℤ :=
  (part a : ℤ) * (cut (a+h+1) (3*a+h+2) (2*c) t + cut (a+h+1) (3*a+h+2) (2*c+3) t)

def block (h c t : ℕ) : ℤ :=
  (part c : ℤ) * sh (2*c) (gap (c+h)) t - ∑ a ∈ range (c+1), demand h c a t

theorem demand_zero {h c a : ℕ} (hh : 1 ≤ h) (ha : c < a) (t : ℕ) :
    demand h c a t = 0 := by
  simp [demand, cut, show ¬ 3*a+h+2 ≤ 2*c by omega, show ¬ 3*a+h+2 ≤ 2*c+3 by omega]

theorem split_row (h a t : ℕ) :
    sh (2*a) (row (a+h)) t - sh (2*a+1) (row (a+h+1)) t =
    sh (2*a) (gap (a+h)) t - sh (3*a+h+2) (row (a+h+1)) t := by
  rw [sh_gap]
  unfold sh row
  rw [count_step (a+h) (t-(2*a+1)), Nat.sub_sub,
    show 2*a+1+(a+h+1)=3*a+h+2 by omega]
  split_ifs <;> omega

theorem regroup (h d t : ℕ) (hh : 1 ≤ h) (ht : t ≤ d) :
    (∑ a ∈ range (d+1), (part a : ℤ) *
       (sh (2*a) (row (a+h)) t - sh (2*a+1) (row (a+h+1)) t)) =
    ∑ c ∈ range (d+1), block h c t := by
  simp_rw [split_row, mul_sub, block]
  rw [sum_sub_distrib, sum_sub_distrib]
  congr 1
  have hrow (a : ℕ) : (part a : ℤ) * sh (3*a+h+2) (row (a+h+1)) t =
      ∑ c ∈ range (d+1), demand h c a t := by
    rw [pair_shifts _ _ d _ (by omega) ht, mul_sum]
    rfl
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  have := mem_range.mp hc
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro a _ ha
  exact demand_zero hh (by simp only [mem_range] at ha; omega) t

end SunUpper

namespace SunUpper
open Finset

theorem distinct_mass (s : Multiset ℕ) (n : ℕ) :
    (∑ i ∈ range (n+1), if i ∈ s then i else 0) ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    calc
      _ ≤ ∑ i ∈ range (n+1), ((if i = a then i else 0) + (if i ∈ s then i else 0)) := by
        apply sum_le_sum
        intro i _
        simp only [Multiset.mem_cons]
        split_ifs <;> grind
      _ ≤ a + s.sum := by
        rw [sum_add_distrib, sum_ite_eq']
        exact Nat.add_le_add (by split <;> omega) ih

/-- Mark a distinct part i and then delete it. -/
theorem first_mass (n : ℕ) :
    (∑ a ∈ range (n+1), (n-a)*part a) ≤ n * part n := by
  have eq (i : ℕ) (hi : i ∈ range (n+1)) :
      i * part (n-i) = ∑ p : Nat.Partition n, if i ∈ p.parts then i else 0 := by
    by_cases h : i = 0
    · simp [h]
    have hn := mem_range.mp hi
    let e := Nat.Partition.partitionWithPartEquiv (n:=n) (a:=i) (by omega) (by omega)
    rw [← sum_filter, sum_const, smul_eq_mul, ← Fintype.card_subtype,
      Fintype.card_congr e, mul_comm]
    rfl
  rw [← sum_range_reflect (fun a => (n-a)*part a) (n+1)]
  calc
    _ = ∑ i ∈ range (n+1), ∑ p : Nat.Partition n, if i ∈ p.parts then i else 0 := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [Nat.add_sub_cancel, show n-(n-i)=i by omega]
      exact eq i hi
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _p : Nat.Partition n, n := by
          apply sum_le_sum
          intro p _
          exact (distinct_mass _ _).trans p.parts_sum.le
        _ = _ := by simp [part,mul_comm]

theorem triangle_mass (d : ℕ) :
    6 * (∑ i ∈ range (d+1), (d-i)*i) + d = d^3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have step : (∑ i ∈ range (d+1), (d+1-i)*i) =
        (∑ i ∈ range (d+1), (d-i)*i) + ∑ i ∈ range (d+1), i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show d+1-i=d-i+1 by omega, add_mul, one_mul]
    rw [step, Nat.sub_self, zero_mul, add_zero]
    have e := sum_range_id_mul_two (d+1)
    rw [Nat.add_sub_cancel] at e
    nlinarith

theorem mass_lower (n a : ℕ) (hn : 325 ≤ n) (ha : 3*a ≤ 2*n) :
    2*n^2 ≤ ∑ b ∈ range (n+1), (n-b)*(b-a) := by
  let d := n-a
  have hd : n ≤ 3*d := by unfold d; omega
  have hd' : d ≤ n := Nat.sub_le _ _
  have bound : 12*n^2+d ≤ d^3 := by
    have c : 325*n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) hn]
    have e := Nat.pow_le_pow_left hd 3
    nlinarith [show 27*d ≤ n^2 by nlinarith]
  rw [show n+1=a+(d+1) by unfold d; omega, sum_range_add]
  apply le_add_left
  have e : (∑ x ∈ range (d+1), (n-(a+x))*(a+x-a)) =
      ∑ x ∈ range (d+1), (d-x)*x := by
    simp only [← Nat.sub_sub, Nat.add_sub_cancel_left, d]
  rw [e]
  have := triangle_mass d
  omega

theorem two_marks (n : ℕ) :
    (∑ a ∈ range (n+1), (∑ b ∈ range (n+1), (n-b)*(b-a))*part a) ≤ n^2 * part n := by
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ range (n+1), n * ((n-b)*part b) := by
      refine sum_le_sum ?_
      intro b hb
      have h := mem_range.mp hb
      simp_rw [mul_assoc, ← mul_sum]
      have eq : (∑ a ∈ range (n+1), (b-a)*part a) = ∑ a ∈ range (b+1), (b-a)*part a := by
        symm
        refine sum_subset (range_mono (by omega)) ?_
        intro i _ hi
        rw [mem_range] at hi
        rw [Nat.sub_eq_zero_of_le (by omega : b ≤ i), zero_mul]
      rw [eq, mul_left_comm n]
      exact Nat.mul_le_mul_left _ ((first_mass b).trans (Nat.mul_le_mul_right _ (by omega)))
    _ ≤ _ := by
      rw [← mul_sum, sq, mul_assoc]
      exact Nat.mul_le_mul_left n (first_mass n)

def quota (n : ℕ) := if n < 28 then 5 else 0
def sufficient (n : ℕ) : Prop :=
  2*(∑ a ∈ range (n+1), if 3*a+quota n ≤ 2*n then part a else 0) ≤ part n

theorem growth_large (n : ℕ) (hn : 325 ≤ n) : sufficient n := by
  unfold sufficient
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < n by omega) 2)
  apply le_trans _ (two_marks n)
  rw [← mul_assoc, mul_comm (n^2), mul_sum]
  apply sum_le_sum
  intro a _
  split_ifs with h
  · exact Nat.mul_le_mul_right _ (mass_lower n a hn (by omega))
  · simp

end SunUpper

namespace SunUpper
def base : ℕ := 2^650
def width : ℕ := 325
def packNum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + base * packNum xs
def tableNum := packNum [
    1, 1, 2, 3, 5, 7, 11, 15,
    22, 30, 42, 56, 77, 101, 135, 176,
    231, 297, 385, 490, 627, 792, 1002, 1255,
    1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842,
    8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
    147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276,
    526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499,
    1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
    5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650,
    15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673,
    44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
    118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950,
    304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203,
    761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
    1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295,
    4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076,
    10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
    22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582,
    49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555,
    107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
    228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830,
    476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527,
    980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
    1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125,
    3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490,
    7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
    15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615,
    29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712,
    56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
    105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026,
    197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680,
    365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615,
    670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606,
    1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075,
    2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053,
    3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088,
    6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104,
    12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945,
    21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830,
    37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875]
def strip (B N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % B^N
  | k+1, x => strip B N k ((x + B^N - (B^(k+1)*x % B^N)) % B^N)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table_unit : strip base width width tableNum = 1 := by decide +kernel
end SunUpper

namespace SunUpper
open Finset

/-- Pack the first N coefficients in base B. No carry occurs for the
partition rows used here. Multiplication by a power of B is a shift. -/
def packed (B N : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * B^i

theorem packed_add (B N : ℕ) (f g : ℕ → ℕ) :
    packed B N (fun i => f i + g i) = packed B N f + packed B N g := by
  simp only [packed,add_mul,sum_add_distrib]

theorem packed_shift (B N k : ℕ) (f : ℕ → ℕ) :
    packed B N (fun i => if k ≤ i then f (i-k) else 0) =
      B^k * packed B (N-k) f := by
  induction N with
  | zero => simp [packed]
  | succ n ih =>
    unfold packed at *
    rw [sum_range_succ, ih]
    dsimp only
    split_ifs with h
    · rw [show n+1-k=n-k+1 by omega, sum_range_succ, mul_add,
        mul_left_comm (B^k) (f (n-k)), ← pow_add, Nat.add_sub_of_le h]
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k), Nat.sub_eq_zero_of_le (by omega : n+1 ≤ k)]
      simp

theorem packed_split (B N m : ℕ) (hm : m ≤ N) (f : ℕ → ℕ) :
    packed B N f = packed B m f + B^m * packed B (N-m) (fun i => f (m+i)) := by
  unfold packed
  conv_lhs => rw [← Nat.add_sub_of_le hm, sum_range_add]
  rw [mul_sum]
  simp only [pow_add, mul_left_comm (B^m)]

theorem packed_small {B N : ℕ} (_hB : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < B) : packed B N f < B^N := by
  induction N with
  | zero => simp [packed]
  | succ n ih =>
    have e := ih (fun i hi => hf i (by omega))
    unfold packed at *
    rw [sum_range_succ, pow_succ]
    calc
      _ < B^n + f n*B^n := Nat.add_lt_add_right e _
      _ = B^n * (f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hf n (by omega))

theorem packed_digit {B N : ℕ} (hB : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < B) (n : ℕ) (hn : n < N) :
    packed B N f / B^n % B = f n := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, packed_split B N (n+1) hn f,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packed_small hB f (fun i hi => hf i (by omega)))]
  unfold packed
  rw [sum_range_succ, mul_comm (f n), Nat.add_mul_div_left _ _ (pow_pos hB n)]
  exact congrArg (· + f n) (Nat.div_eq_of_lt (packed_small (N:=n) hB f (fun i hi => hf i (by omega)))) |>.trans (zero_add _)

theorem count_bound (k n : ℕ) : count k n ≤ 2^(k+n) := by
  induction k generalizing n with
  | zero => rw [count_zero]; split <;> simp [Nat.one_le_pow]
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n hn =>
      rw [count_step, show k+1+n=k+n+1 by omega, pow_succ, mul_two]
      apply Nat.add_le_add (ih n)
      split_ifs with h
      · exact (hn _ (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.zero_le _

theorem strip_correct (B N : ℕ) (hB : 0 < B) (hN : 0 < N) (k x : ℕ)
    (hx : strip B N k x = 1) :
    (x : ZMod (B^N)) = (packed B N (count k) : ℕ) := by
  induction k generalizing x with
  | zero =>
    rw [strip] at hx
    rw [← ZMod.natCast_mod, hx]
    simp [packed, count_zero, hN]
  | succ k ih =>
    let q : ZMod (B^N) := B
    have q0 : q^N = 0 := by rw [show q = (B : ZMod (B^N)) from rfl, ← Nat.cast_pow, ZMod.natCast_self]
    have nil : IsNilpotent (q^(k+1)) := by
      refine ⟨N, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, q0, zero_pow (by omega : k+1 ≠ 0)]
    have hm : B^(k+1)*x % B^N ≤ x + B^N :=
      le_trans (Nat.mod_lt _ (pow_pos hB N)).le (Nat.le_add_left ..)
    rw [strip] at hx
    have h := ih _ hx
    rw [ZMod.natCast_mod, Nat.cast_sub hm, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] at h
    have hp : packed B N (count (k+1)) = packed B N (count k) +
        B^(k+1) * packed B (N-(k+1)) (count (k+1)) := by
      conv_lhs => rw [show count (k+1) = (fun i => count k i +
        if k+1 ≤ i then count (k+1) (i-(k+1)) else 0) from funext (count_step k)]
      rw [packed_add,packed_shift]
    have cut : q^(k+1) * (packed B N (count (k+1)) : ℕ) =
        q^(k+1) * (packed B (N-(k+1)) (count (k+1)) : ℕ) := by
      rw [packed_split B N (N-(k+1)) (Nat.sub_le _ _) (count (k+1)),
        Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_add]
      have e : q^(k+1) * q^(N-(k+1)) = 0 := by
        rw [← pow_add]
        exact pow_eq_zero_of_le (by omega : N ≤ k+1+(N-(k+1))) q0
      rw [← mul_assoc (q^(k+1)) (↑B ^ (N-(k+1))),e,zero_mul,add_zero]
    apply nil.isUnit_one_sub.mul_right_inj.mp
    rw [sub_mul, one_mul, show q = (B : ZMod (B^N)) from rfl, h, sub_mul, one_mul, cut]
    have hp' := congrArg (fun n : ℕ => (n : ZMod (B^N))) hp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hp'
    rw [hp', add_sub_cancel_right]

end SunUpper

namespace SunUpper
open Finset
def tab (n : ℕ) := tableNum / base^n % base

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => sumTo f a + f a

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_spec {f : ℕ → Bool} {m : ℕ} (h : every f m = true) {i : ℕ}
    (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.2
    · exact ih h.1 lt

def rateOK (n : ℕ) : Bool :=
  decide (2 * sumTo tab (if quota n ≤ 2*n then (2*n-quota n)/3+1 else 0) ≤ tab n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem growth_data : every rateOK 325 = true := by decide +kernel

end SunUpper

namespace SunUpper
open Finset

theorem tab_eq {n : ℕ} (hn : n < 325) : tab n = part n := by
  have hB : 0 < base := pow_pos (by decide : 0 < 2) 650
  have hN : 0 < width := by decide
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (strip_correct base width hB hN
    width tableNum table_unit)
  have hd : n+1 ≤ width := hn
  have he : tableNum % base^(n+1) = packed base width (count width) % base^(n+1) :=
    Nat.ModEq.of_dvd (pow_dvd_pow base hd) h
  have hb : ∀ i < width, count width i < base := by
    intro i hi
    refine lt_of_le_of_lt (count_bound _ _) (Nat.pow_lt_pow_right (by decide) ?_)
    change 325+i < 650
    change i < 325 at hi
    omega
  unfold tab
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, he, pow_succ, Nat.mod_mul_right_div_self,
    packed_digit hB _ hb _ hd, count_full (by omega)]

theorem growth (n : ℕ) : sufficient n := by
  by_cases hn : 325 ≤ n
  · exact growth_large n hn
  have h := every_spec growth_data (Nat.lt_of_not_ge hn)
  unfold rateOK at h
  rw [decide_eq_true_eq, tab_eq (by omega), sumTo_eq] at h
  unfold sufficient
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun a => 3*a+quota n ≤ 2*n) =
      range (if quota n ≤ 2*n then (2*n-quota n)/3+1 else 0) := by
    ext x
    simp only [mem_filter,mem_range]
    split_ifs <;> omega
  rw [he]
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro a ha
  rw [← he] at ha
  have := mem_range.mp (mem_filter.mp ha).1
  rw [tab_eq (by omega)]

end SunUpper

namespace SunUpper
open Finset

theorem sh_nonneg {k : ℕ} (hk : 1 ≤ k) (b t : ℕ) : 0 ≤ sh b (gap k) t := by
  unfold sh
  split
  · exact gap_nonneg _ _ hk
  · exact le_rfl

theorem pay_pair (h c a t : ℕ) (hh : 1 ≤ h) (hc : 28 ≤ c ∨ 6 ≤ h) :
    demand h c a t ≤
      (if 3*a+quota c ≤ 2*c then (part a : ℤ) else 0) * (2 * sh (2*c) (gap (c+h)) t) := by
  have h0 := sh_nonneg (show 1 ≤ c+h by omega) (2*c) t
  by_cases hit : 3*a+h+2 ≤ 2*c+3
  · have h1 : 3*a+quota c ≤ 2*c := by unfold quota; split <;> omega
    have h2 : a+h+1 ≤ c+h := by omega
    have h3 : 3 ≤ c+h := by omega
    unfold demand cut
    rw [if_pos h1, if_pos hit, two_mul (sh _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · split
      · unfold sh
        split
        · apply gap_mono (by omega) h2
        · exact le_rfl
      · exact h0
    · by_cases hb : 2*c+3 ≤ t
      · rw [sh,if_pos hb,sh,if_pos (by omega : 2*c ≤ t)]
        apply (gap_mono (by omega) h2 _).trans
        rw [show t-2*c = t-(2*c+3)+3 by omega]
        exact gap_three h3 _
      · rw [sh,if_neg hb]
        exact h0
  · unfold demand cut
    rw [if_neg hit,if_neg (by omega : ¬ 3*a+h+2 ≤ 2*c),add_zero,mul_zero]
    split <;> positivity

theorem pay (h c t : ℕ) (hh : 1 ≤ h) (hc : 28 ≤ c ∨ 6 ≤ h) : 0 ≤ block h c t := by
  unfold block
  apply sub_nonneg.mpr
  apply le_trans (sum_le_sum (s:=range (c+1)) (fun a _ => pay_pair h c a t hh hc))
  rw [← sum_mul, ← mul_assoc, mul_comm _ (2 : ℤ)]
  apply mul_le_mul_of_nonneg_right _ (sh_nonneg (by omega) _ _)
  have g := growth c
  unfold sufficient at g
  exact_mod_cast g

theorem block_zero {h c t : ℕ} (_hh : 1 ≤ h) (ht : t < 2*c) : block h c t = 0 := by
  simp only [block,demand,cut,sh, if_neg (by omega : ¬ 2*c ≤ t),
    if_neg (by omega : ¬ 2*c+3 ≤ t), ite_self, add_zero,mul_zero,sum_const_zero,sub_zero]

end SunUpper

namespace SunUpper

def earn (c b : ℕ) : ℤ := if b = 2*c then tab c else 0
def spend (h a b : ℕ) : ℤ :=
  if 3*a+h+2 ≤ b ∧ (b < 56 ∨ b = 57) then tab a else 0

def seed (h k b : ℕ) : ℤ :=
  (if h ≤ k ∧ k < h+28 then earn (k-h) b else 0) -
  (if h < k ∧ k ≤ h+28 then spend h (k-(h+1)) b else 0)

/-- A short certificate for the finite set of rational series. All entries
are computed inside Lean, from the ordinary partition table. -/
def readAt (v : List ℤ) (i : ℕ) : ℤ := v[i]?.getD 0

def makeRow (h k : ℕ) (next : List ℤ) : ℕ → List ℤ
  | 0 => []
  | i+1 =>
    let l := makeRow h k next i
    (seed h k i + readAt next i + readAt l (k-1)) :: l

def cascade (h : ℕ) : ℕ → List ℤ
  | 0 => []
  | j+1 => (makeRow h (33-j) (cascade h j) 91).reverse

def value (h k b : ℕ) : ℤ := readAt (cascade h (34-k)) b

def auditRow (h k : ℕ) : Bool := every (fun b =>
  decide (value h k b = seed h k b + value h (k+1) b +
    (if k ≤ b then value h k (b-k) else 0)) &&
    decide (b+k < 91 ∨ 0 ≤ value h k b)) 91

def audit (h : ℕ) : Bool :=
  every (fun i => auditRow h (i+2)) 32 &&
  every (fun i => decide (i%2 ≠ 0 ∨ 0 ≤ seed h 1 i + value h 2 i)) 91

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem audit1 : audit 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem audit2 : audit 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem audit3 : audit 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem audit4 : audit 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem audit5 : audit 5 = true := by decide +kernel

theorem audit_pass {h : ℕ} (hh : 1 ≤ h) (hs : h ≤ 5) : audit h = true := by
  interval_cases h
  · exact audit1
  · exact audit2
  · exact audit3
  · exact audit4
  · exact audit5

end SunUpper

namespace SunUpper
open Finset

def act (k : ℕ) (w : ℕ → ℤ) (t : ℕ) := ∑ i ∈ range 91, w i * sh i (gap k) t

theorem sh_step (k i t : ℕ) :
    sh i (gap (k+1)) t = sh i (gap k) t + sh (i+(k+1)) (gap (k+1)) t := by
  unfold sh
  by_cases hi : i ≤ t
  · rw [if_pos hi, if_pos hi, gap_step, Nat.sub_sub]
    split_ifs <;> omega
  · rw [if_neg hi,if_neg hi,if_neg (by omega : ¬ i+(k+1) ≤ t)]
    simp

/-- Truncating a row at column 90 discards only nonnegative products
provided the final k coefficients are nonnegative. -/
theorem shift_trunc (k t : ℕ) (hk : 1 ≤ k) (hs : k ≤ 91) (w : ℕ → ℤ)
    (tail : ∀ i < 91, 91 ≤ i+k → 0 ≤ w i) :
    act k (sh k w) t ≤ ∑ i ∈ range 91, w i * sh (i+k) (gap k) t := by
  have he : act k (sh k w) t = ∑ i ∈ range (91-k), w i * sh (i+k) (gap k) t := by
    unfold act
    conv_lhs => rw [show 91 = k+(91-k) by omega, sum_range_add]
    rw [sum_eq_zero (s:=range k) (f:=fun i => sh k w i * sh i (gap k) t) (by
      intro i hi
      rw [sh,if_neg (not_le.mpr (mem_range.mp hi)),zero_mul]), zero_add]
    apply sum_congr rfl
    intro i _
    rw [sh, if_pos (by omega : k ≤ k+i), Nat.add_sub_cancel_left, add_comm k i]
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
  intro i hi hx
  rw [mem_range] at hi hx
  exact mul_nonneg (tail i hi (by omega)) (sh_nonneg hk _ _)

theorem act_step (h k t : ℕ) (hk : 1 ≤ k) (hs : k+1 ≤ 33) (ok : audit h = true) :
    act k (value h (k+1)) t - act (k+1) (value h (k+2)) t ≤ act (k+1) (seed h (k+1)) t := by
  rw [audit, Bool.and_eq_true] at ok
  have hr := every_spec ok.1 (show k-1 < 32 by omega)
  rw [show k-1+2=k+1 by omega] at hr
  have spec (i : ℕ) (hi : i < 91) :
      value h (k+1) i = seed h (k+1) i + value h (k+2) i + sh (k+1) (value h (k+1)) i ∧
      (i+(k+1) < 91 ∨ 0 ≤ value h (k+1) i) := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, sh] using every_spec hr hi
  let w := value h (k+1)
  have ht : ∀ i < 91, 91 ≤ i+(k+1) → 0 ≤ w i := by
    intro i hi hi'
    exact (spec i hi).2.resolve_left (not_lt.mpr hi')
  have tr := shift_trunc (k+1) t (by omega) (by omega) w ht
  have step : act (k+1) w t =
      act k w t + ∑ i ∈ range 91, w i * sh (i+(k+1)) (gap (k+1)) t := by
    unfold act
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sh_step k i t, mul_add]
  have bal : act (k+1) w t = act (k+1) (seed h (k+1)) t +
      act (k+1) (value h (k+2)) t + act (k+1) (sh (k+1) w) t := by
    unfold act
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← add_mul, ← add_mul]
    exact congrArg (· * sh i (gap (k+1)) t) (spec i (mem_range.mp hi)).1
  change act k w t - _ ≤ _
  linarith only [tr, step, bal]

theorem low_action (h t : ℕ) (even : t%2=0) (ok : audit h = true) :
    0 ≤ act 1 (seed h 1) t + act 1 (value h 2) t := by
  rw [audit, Bool.and_eq_true] at ok
  unfold act
  rw [← sum_add_distrib]
  apply sum_nonneg
  intro i hi
  rw [← add_mul]
  by_cases he : i = t
  · have hf := every_spec ok.2 (mem_range.mp hi)
    rw [decide_eq_true_eq] at hf
    exact mul_nonneg (hf.resolve_left (by omega)) (sh_nonneg (by omega) _ _)
  · have e : sh i (gap 1) t = 0 := by
      rw [sh,gap_one]
      split_ifs <;> omega
    rw [e,mul_zero]

theorem positive_action (h t : ℕ) (even : t%2 = 0) (ok : audit h = true) :
    0 ≤ ∑ i ∈ range 33, act (i+1) (seed h (i+1)) t := by
  let f := fun i => act (i+1) (value h (i+2)) t
  have last : f 32 = 0 := by
    have e : value h 34 = fun _ => 0 := by
      funext b
      simp [value,cascade,readAt]
    change act 33 (value h 34) t = 0
    rw [e]
    simp [act]
  have g : f 0 - f 32 ≤ ∑ i ∈ range 32, act (i+2) (seed h (i+2)) t := by
    rw [← sum_range_sub' f 32]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact act_step h (i+1) t (by omega) (by omega) ok
  rw [last,sub_zero] at g
  rw [sum_range_succ', add_comm]
  exact (low_action h t even ok).trans (add_le_add le_rfl g)

end SunUpper

namespace SunUpper
open Finset

theorem rebase (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 6) (w : ℕ → ℕ → ℤ) (t : ℕ) :
    (∑ i ∈ range 33, if h ≤ i+1 ∧ i+1 < h+28 then act (i+1) (w (i+1-h)) t else 0) =
      ∑ a ∈ range 28, act (a+h) (w a) t := by
  rw [← sum_filter]
  apply sum_bij (fun i _ => i+1-h)
  · intro i hi
    simp only [mem_filter,mem_range] at *
    omega
  · intro i hi j hj e
    simp only [mem_filter,mem_range] at *
    omega
  · intro a ha
    refine ⟨a+h-1,?_,?_⟩
    · simp only [mem_filter,mem_range] at *
      omega
    · omega
  · intro i hi
    have := (mem_filter.mp hi).2
    rw [Nat.sub_add_cancel (by omega : h ≤ i+1)]

theorem split_seed (h k t : ℕ) :
    act k (seed h k) t =
    (if h ≤ k ∧ k < h+28 then act k (earn (k-h)) t else 0) -
    (if h+1 ≤ k ∧ k < h+1+28 then act k (spend h (k-(h+1))) t else 0) := by
  unfold act seed
  simp only [show (h+1 ≤ k ∧ k < h+1+28) = (h < k ∧ k ≤ h+28) by apply propext; omega]
  split_ifs <;> simp [sub_mul, sum_sub_distrib]

theorem pos_action (h c t : ℕ) (hc : c < 28) :
    act (c+h) (earn c) t = (part c : ℤ) * sh (2*c) (gap (c+h)) t := by
  unfold act earn
  rw [sum_eq_single_of_mem (2*c) (mem_range.mpr (by omega))]
  · simp [tab_eq (by omega : c < 325)]
  · intro b _ hb
    rw [if_neg hb,zero_mul]

theorem pair_range (f : ℕ → ℤ) (hf : f 1 = 0) :
    (∑ b ∈ range 91, if b < 56 ∨ b = 57 then f b else 0) =
    ∑ c ∈ range 28, (f (2*c) + f (2*c+3)) := by
  have he : (range 91).filter (fun b => b < 56 ∨ b = 57) = insert 57 (range 56) := by
    ext b
    simp only [mem_filter, mem_insert,mem_range]
    omega
  have pair (n : ℕ) : ∑ b ∈ range (2*n), f b = ∑ c ∈ range n, (f (2*c) + f (2*c+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, add_assoc]
  have odd := sum_range_succ' (fun c => f (2*c+1)) 28
  rw [sum_range_succ (fun c => f (2*c+1)) 28] at odd
  have op : (∑ c ∈ range 28, f (2*c+1)) + f 57 = ∑ c ∈ range 28, f (2*c+3) := by
    simpa only [show ∀ c : ℕ, 2*(c+1)+1=2*c+3 by intro; omega,
      show 2*0+1=1 by decide, hf, add_zero] using odd
  rw [← sum_filter,he,sum_insert (by decide),show 56=2*28 by decide, pair,
    sum_add_distrib, sum_add_distrib, ← op]
  ring

theorem neg_action (h a t : ℕ) (hh : 1 ≤ h) (ha : a < 28) :
    act (a+(h+1)) (spend h a) t = ∑ c ∈ range 28, demand h c a t := by
  let f := cut (a+h+1) (3*a+h+2)
  have e (b : ℕ) : spend h a b * sh b (gap (a+(h+1))) t =
      (part a : ℤ) * (if b < 56 ∨ b = 57 then f b t else 0) := by
    unfold spend f cut
    rw [tab_eq (by omega : a < 325), ← add_assoc a h 1]
    by_cases hp : 3*a+h+2 ≤ b <;> simp only [hp,true_and,false_and,ite_true,ite_false,
      zero_mul,ite_self,mul_zero]
    split <;> simp
  unfold act
  simp_rw [e]
  rw [← mul_sum, pair_range (fun b => f b t) (by
    exact if_neg (show ¬ 3*a+h+2 ≤ 1 by omega)), mul_sum]
  rfl

theorem prefix_nonneg (h t : ℕ) (hh : 1 ≤ h) (hs : h ≤ 5) (even : t%2 = 0)
    (ok : audit h = true) : 0 ≤ ∑ c ∈ range 28, block h c t := by
  have g := positive_action h t even ok
  simp_rw [split_seed] at g
  rw [sum_sub_distrib, rebase h hh (by omega), rebase (h+1) (by omega) (by omega)] at g
  have eq : (∑ a ∈ range 28, act (a+(h+1)) (spend h a) t) =
      ∑ c ∈ range 28, ∑ a ∈ range (c+1), demand h c a t := by
    calc
      _ = ∑ a ∈ range 28, ∑ c ∈ range 28, demand h c a t :=
        sum_congr rfl (fun a ha => neg_action h a t hh (mem_range.mp ha))
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro c hc
        have := mem_range.mp hc
        symm
        apply sum_subset (range_mono (by omega))
        intro a _ hnot
        rw [mem_range] at hnot
        exact demand_zero hh (by omega) _
  rw [eq] at g
  unfold block
  rw [sum_sub_distrib, ← show (∑ c ∈ range 28, act (c+h) (earn c) t) =
      ∑ c ∈ range 28, (part c : ℤ) * sh (2*c) (gap (c+h)) t from
        sum_congr rfl (fun c hc => pos_action h c t (mem_range.mp hc))]
  exact g

end SunUpper

namespace SunUpper
open Finset OMA.S_mo_479342

theorem all_blocks (h d t : ℕ) (hh : 1 ≤ h) (ht : t ≤ d) (even : t%2 = 0) :
    0 ≤ ∑ c ∈ range (d+1), block h c t := by
  by_cases hu : 6 ≤ h
  · exact sum_nonneg fun c _ => pay h c t hh (.inr hu)
  have small := prefix_nonneg h t hh (by omega) even (audit_pass hh (by omega))
  by_cases hd : 28 ≤ d+1
  · apply small.trans
    apply sum_le_sum_of_subset_of_nonneg (range_mono hd)
    intro c _ hc
    rw [mem_range] at hc
    exact pay h c t hh (.inl (by omega))
  · have eq : (∑ c ∈ range (d+1), block h c t) = ∑ c ∈ range 28, block h c t := by
      apply sum_subset (range_mono (by omega))
      intro c _ hc
      rw [mem_range] at hc
      exact block_zero hh (by omega)
    rw [eq]
    exact small

def layer (m b : ℕ) : ℤ :=
  ((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b=m)).card

theorem layer_eq (m b k : ℕ) (he : m = b+k) : layer m b = sh k (row k) b := by
  have eq : (univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b=m) =
      (univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card=k) := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    omega
  unfold layer
  rw [eq]
  change (pnk b k : ℤ) = _
  rw [exact_count]
  unfold sh row
  split <;> simp

theorem layer_zero {m b : ℕ} (hm : 2*b < m) : layer m b = 0 := by
  unfold layer
  rw [filter_eq_empty_iff.mpr (by
    intro p _ hp
    have := parts_bound p
    omega), card_empty, Nat.cast_zero]

theorem layer_move {n d a h : ℕ} (he : 2*n=d+h) (hd : h ≤ d) (ha : a ≤ d) (r : ℕ) :
    layer (2*n+r) (d-a) = sh (2*a+r) (row (a+h+r)) (d-h) := by
  rw [layer_eq _ _ (a+h+r) (by omega)]
  unfold sh
  rw [show d-a-(a+h+r) = d-h-(2*a+r) by omega]
  split_ifs <;> first | rfl | omega

/-- For a positive middle index 2n, every degree strictly above 2n-2
is nonnegative, including the zero tail in the reversed polynomial. -/
theorem upper (n d : ℕ) (hn : 1 ≤ n) (hd : d < 2*n) :
    0 ≤ (pPoly (2*n)^2 - pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) := by
  rw [upper_coeff n d hn hd.le]
  change 0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
    (part x.1 : ℤ) * (layer (2*n) x.2 - layer (2*n+1) x.2)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (part a : ℤ) * (layer (2*n) b - layer (2*n+1) b))]
  by_cases small : d < n
  · apply sum_nonneg
    intro a _
    rw [layer_zero (by omega : 2*(d-a)<2*n),layer_zero (by omega : 2*(d-a)<2*n+1)]
    simp
  let h := 2*n-d
  have he : 2*n=d+h := by unfold h; omega
  have hh : 1 ≤ h := by omega
  have hl : h ≤ d := by omega
  have g := all_blocks h d (d-h) hh (Nat.sub_le _ _) (by omega)
  rw [← regroup h d (d-h) hh (Nat.sub_le _ _)] at g
  refine le_trans g (le_of_eq ?_)
  apply sum_congr rfl
  intro a ha
  have hau : a ≤ d := Nat.le_of_lt_succ (mem_range.mp ha)
  have e := layer_move he hl hau 0
  simp only [Nat.add_zero] at e
  rw [e,layer_move he hl hau 1]

end SunUpper

theorem OMA.solution : OMA.R_mo_479342_R1.H2 := by
  intro n i hn hi hu
  have bound := SunUpper.upper n (4*n-2-i) (by omega) (by omega)
  rwa [show 4*n-2-(4*n-2-i) = i by omega] at bound
