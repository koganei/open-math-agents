import OMAReductions.R_mo_479342_R1

-- Reduction mo-479342.R1.H1.R1 of step mo-479342.R1.H1
-- Credit: @koganei
-- Source: https://mathoverflow.net/questions/479342

/-!
# Three coefficient tests for Sun's lower range

Let M = 2n and let m = i+2 be the combined number of parts.
The large-size split uses three different ways to handle cancellation.
* At a fixed degree the exact restricted counts are polynomial on each residue
  progression. A finite table of forward differences suffices for the tail.
* At intermediate degrees the integral takes the difference of central and
  adjacent coefficients before any approximation. The cosine projection is exact.
* When m is large we remove ones from one factor. The surviving sum is a
  comparison of consecutive restricted partition counts with both caps retained.

The first-column bijection, parts bound, and entry calculation are adapted from
sunidhiashtekar, PR 225466 at 2cdaa54505e72cbb6baff1a53ccc6e8856d2803c.
Sudharsan Rajendiran's R1 supplies the problem and singleton formula.
Waddlaw's desk work describes the strip/pad recurrence. The low-degree threshold
comes from seionwon's root note 2314885. These are sufficient tests. The three
hypotheses remain to be formalized, including any exceptional finite sizes.
-/

namespace OMA.R_mo_479342_R1_H1_R1
open Finset OMA.S_mo_479342
open scoped fwdDiff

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

theorem entry (m i : ℕ) : (pPoly m).coeff i =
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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182479
private lemma pnk_single (m : ℕ) (hm : 1 ≤ m) : pnk m 1 = 1 := by
  unfold pnk
  let p₀ : Nat.Partition m := {
    parts := {m}
    parts_pos := by
      intro i hi
      simp only [Multiset.mem_singleton] at hi
      omega
    parts_sum := by simp
  }
  have hset : (Finset.univ : Finset (Nat.Partition m)).filter (fun p => p.parts.card = 1) =
      {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard
      have hx_eq : x = m := by
        have hs := p.parts_sum
        rw [hx, Multiset.sum_singleton] at hs
        exact hs
      apply Nat.Partition.ext
      rw [hx, hx_eq]
    · rintro rfl
      simp [p₀]
  rw [hset, Finset.card_singleton]

theorem pnk_step (m k : ℕ) :
    pnk (m+(k+1)) (k+1) = pnk m (k+1) + pnk (m+k) k := by
  classical
  rw [first_column m (k+1), first_column m k]
  unfold pnk
  rw [← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  · apply disjoint_left.mpr
    intro p hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega

theorem zero_above {M k : ℕ} (h : M < k) : pnk M k = 0 := by
  unfold pnk
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro p _ hp
  have := parts_bound p
  omega

theorem coeff_eq (M i : ℕ) : (pPoly M).coeff i = (pnk M (i+1) : ℤ) := by
  rw [entry]
  split
  · rfl
  · rw [zero_above (by omega : M < i+1), Nat.cast_zero]

theorem coeff_without_ones (M i : ℕ) (hm : 2 ≤ M) (hi : i < M) :
    (pPoly M - X * pPoly (M-1)).coeff i = (pnk (M-(i+1)) (i+1) : ℤ) := by
  rw [coeff_sub, coeff_eq]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,pnk_single _ (by omega),pnk_single _ (by omega),sub_zero]
  | succ i =>
    rw [coeff_X_mul,coeff_eq]
    have stepEq := pnk_step (M-(i+1+1)) (i+1)
    rw [Nat.sub_add_cancel (by omega : i+1+1 ≤ M),
      show M-(i+1+1)+(i+1)=M-1 by omega] at stepEq
    rw [stepEq,Nat.cast_add,add_sub_cancel_right]

/-- Signed boundary identity with both caps, including the critical central range. -/
theorem consecutive (n i : ℕ) (hn : 1 ≤ n) (hi : i+2 ≤ 2*n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i =
      ∑ k ∈ Icc 1 (min (i+1) n), ((pnk (2*n) (i+2-k) : ℤ)*pnk (2*n-k) k -
        (pnk (2*n-1) (i+2-k) : ℤ)*pnk (2*n+1-k) k) := by
  let M := 2*n
  let U := fun r => pPoly r - X * pPoly (r-1)
  have hM : M = 2*n := rfl
  have h : pPoly M^2-pPoly (M-1)*pPoly (M+1) =
      U M * pPoly M - U (M+1) * pPoly (M-1) := by
    simp only [U, Nat.add_sub_cancel]
    ring
  rw [h, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (U M).coeff a * (pPoly M).coeff b -
      (U (M+1)).coeff a * (pPoly (M-1)).coeff b)]
  let summand := fun a =>
    (U M).coeff a * (pPoly M).coeff (i-a) - (U (M+1)).coeff a * (pPoly (M-1)).coeff (i-a)
  have high (a : ℕ) (ha : a ≤ i) (ha' : n < a+1) : summand a = 0 := by
    dsimp only [summand,U]
    rw [coeff_without_ones _ _ (by omega) (by omega),
        coeff_without_ones _ _ (by omega) (by omega),
        zero_above (by omega : M-(a+1) < a+1),
        zero_above (by omega : M+1-(a+1) < a+1)]
    simp
  calc
    _ = ∑ a ∈ range (min (i+1) n), summand a := by
      symm
      apply sum_subset (range_mono (by omega))
      intro a ha ha'
      rw [mem_range] at ha ha'
      exact high a (by omega) (by omega)
    _ = _ := by
      apply sum_bij (fun a _ => a+1)
      · intro a ha; simp only [mem_range,mem_Icc] at *; omega
      · intro a _ b _ hab; omega
      · intro k hk
        rw [mem_Icc] at hk
        exact ⟨k-1,mem_range.mpr (by omega),by omega⟩
      · intro a ha
        rw [mem_range] at ha
        simp only [summand,U]
        rw [coeff_without_ones _ _ (by omega) (by omega),
          coeff_without_ones _ _ (by omega) (by omega),coeff_eq,coeff_eq,
          show i+2-(a+1)=i-a+1 by omega]
        change _ = (pnk M (i-a+1) : ℤ) * pnk (M-(a+1)) (a+1) -
          (pnk (M-1) (i-a+1) : ℤ) * pnk (M+1-(a+1)) (a+1)
        ring

theorem diff_sub (f g : ℕ → ℤ) (d : ℕ) :
    Δ_[1] ^[d] (f-g) = Δ_[1] ^[d] f - Δ_[1] ^[d] g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext t
    simp only [fwdDiff, Pi.sub_apply]
    ring

/-- On every progression whose stride is divisible by 1,...,k, the exact
k-part count is polynomial of degree at most k-1 from the first positive input. -/
theorem pnk_degree (k S : ℕ) (hk : 1 ≤ k)
    (hS : ∀ j, 1 ≤ j → j ≤ k → j ∣ S) (b : ℕ) (hb : 1 ≤ b) :
    Δ_[1] ^[k] (fun t : ℕ => (pnk (b + S*t) k : ℤ)) = 0 := by
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    funext t
    simp only [Function.iterate_one, fwdDiff, pnk_single _ (by omega : 1 ≤ b+S*(t+1)),
      pnk_single _ (by omega : 1 ≤ b+S*t), sub_self, Pi.zero_apply]
  | succ k hk ih =>
    let f := fun (z t : ℕ) => (pnk (b + S*t + (k+1)*z) (k+1) : ℤ)
    have eq (z : ℕ) : Δ_[1] ^[k] (f z) = Δ_[1] ^[k] (f 0) := by
      induction z with
      | zero => rfl
      | succ z hz =>
        have step : f (z+1) = f z + (fun t : ℕ => (pnk (b+(k+1)*z+k + S*t) k : ℤ)) := by
          funext t
          simp only [f, Pi.add_apply]
          rw [show b + S*t + (k+1)*(z+1)= b+S*t+(k+1)*z+(k+1) by ring, pnk_step, Nat.cast_add]
          rw [show b+S*t+(k+1)*z+k = b+(k+1)*z+k+S*t by omega]
        rw [step, fwdDiff_iter_add, ih (fun j h jle => hS j h (by omega)) _ (by omega),add_zero,hz]
    obtain ⟨z,hz⟩ := hS (k+1) (by omega) le_rfl
    have e : Δ_[1] (fun t : ℕ => (pnk (b + S*t) (k+1) : ℤ)) = f z - f 0 := by
      funext t
      simp only [f, fwdDiff, Pi.sub_apply, mul_zero, add_zero, Nat.mul_succ, ← add_assoc]
      rw [←hz]
    rw [Function.iterate_succ_apply, e, diff_sub, eq,sub_self]

theorem mul_degree (f g : ℕ → ℤ) (k l d : ℕ) (hf : Δ_[1] ^[k] f = 0)
    (hg : Δ_[1] ^[l] g = 0) (hd : k+l ≤ d+1) : Δ_[1] ^[d] (f*g) = 0 := by
  have z (d : ℕ) : Δ_[1] ^[d] (0 : ℕ → ℤ) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      simp [fwdDiff]
  induction d generalizing f g k l with
  | zero =>
    rcases show k=0 ∨ l=0 by omega with rfl | rfl
    · rw [show f = 0 from hf, zero_mul,z]
    · rw [show g = 0 from hg, mul_zero,z]
  | succ d ih =>
    cases k with
    | zero =>
      rw [show f = 0 from hf,zero_mul,z]
    | succ k =>
      cases l with
      | zero => rw [show g = 0 from hg,mul_zero,z]
      | succ l =>
        have h1 : Δ_[1] (f*g) = (Δ_[1] f)*(fun t => g (t+1)) + f*(Δ_[1] g) := by
          funext t
          simp only [fwdDiff,Pi.mul_apply, Pi.add_apply]
          ring
        have ht : Δ_[1] ^[l+1] (fun t => g (t+1)) = 0 := by
          funext t
          rw [fwdDiff_iter_comp_add,hg]
          rfl
        have hfg := ih (Δ_[1] f) (fun t => g (t+1)) k (l+1) (by rw [Function.iterate_succ_apply] at hf; exact hf) ht (by omega)
        have hgf := ih f (Δ_[1] g) (k+1) l hf (by rw [Function.iterate_succ_apply] at hg; exact hg) (by omega)
        rw [Function.iterate_succ_apply,h1,fwdDiff_iter_add,hfg,hgf,zero_add]

theorem product_degree (i b c S : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hS : ∀ j, 1 ≤ j → j ≤ i+1 → j ∣ S) :
    Δ_[1] ^[i+1] (fun t : ℕ => (pPoly (b+S*t)*pPoly (c+S*t)).coeff i) = 0 := by
  let f := fun a (t : ℕ) => (pnk (b+S*t) (a+1) : ℤ)
  let g := fun a (t : ℕ) => (pnk (c+S*t) (i-a+1) : ℤ)
  have e : (fun t : ℕ => (pPoly (b+S*t)*pPoly (c+S*t)).coeff i) =
      ∑ a ∈ range (i+1), f a * g a := by
    funext t
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a d => (pPoly (b+S*t)).coeff a * (pPoly (c+S*t)).coeff d)]
    simp only [Finset.sum_apply,Pi.mul_apply,f,g,coeff_eq]
  rw [e,fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  apply mul_degree _ _ (a+1) (i-a+1) _ _ _ (by omega)
  · exact pnk_degree _ _ (by omega) (fun j h h' => hS j h (by omega)) _ hb
  · exact pnk_degree _ _ (by omega) (fun j h h' => hS j h (by omega)) _ hc

theorem det_degree (i b S : ℕ) (hb : 1 ≤ b)
    (hS : ∀ j, 1 ≤ j → j ≤ i+1 → j ∣ 2*S) :
    Δ_[1] ^[i+1] (fun t : ℕ =>
      (pPoly (2*(b+S*t))^2 - pPoly (2*(b+S*t)-1)*pPoly (2*(b+S*t)+1)).coeff i) = 0 := by
  have eq : (fun t : ℕ =>
      (pPoly (2*(b+S*t))^2 - pPoly (2*(b+S*t)-1)*pPoly (2*(b+S*t)+1)).coeff i) =
      (fun t : ℕ => (pPoly (2*b+2*S*t)*pPoly (2*b+2*S*t)).coeff i) -
      (fun t : ℕ => (pPoly (2*b-1+2*S*t)*pPoly (2*b+1+2*S*t)).coeff i) := by
    funext t
    rw [Pi.sub_apply,Polynomial.coeff_sub,sq, mul_add, ← mul_assoc,
      show 2*b+2*S*t-1=2*b-1+2*S*t by omega, show 2*b+2*S*t+1=2*b+1+2*S*t by omega]
  rw [eq,diff_sub,product_degree i (2*b) (2*b) (2*S) (by omega) (by omega) hS,
    product_degree i (2*b-1) (2*b+1) (2*S) (by omega) (by omega) hS, sub_self]

theorem newton_nonneg (f : ℕ → ℤ) (i : ℕ) (deg : Δ_[1] ^[i+1] f = 0)
    (cert : ∀ j ≤ i, 0 ≤ Δ_[1] ^[j] f 0) (t : ℕ) : 0 ≤ f t := by
  have eq := shift_eq_sum_fwdDiff_iter (1:ℕ) f t 0
  simp only [smul_eq_mul, mul_one,zero_add] at eq
  rw [eq]
  apply sum_nonneg
  intro j _
  have h : 0 ≤ Δ_[1] ^[j] f 0 := by
    by_cases hj : j ≤ i
    · exact cert _ hj
    have hz : ∀ r : ℕ, Δ_[1] ^[r] (0 : ℕ → ℤ) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply',ih]
        funext u
        simp [fwdDiff]
    rw [show j = j-(i+1)+(i+1) by omega, Function.iterate_add_apply,deg,hz]
    exact le_rfl
  exact nsmul_nonneg h _

/-- A bounded table of forward differences suffices for the entire tail,
starting at any chosen base and with any common stride. -/
theorem certifies_tail (i B S : ℕ) (hb : 1 ≤ B) (hs : 0 < S)
    (hS : ∀ j, 1 ≤ j → j ≤ i+1 → j ∣ 2*S)
    (cert : ∀ r, B ≤ r → r < B+S → ∀ j ≤ i, 0 ≤
      Δ_[1] ^[j] (fun t : ℕ =>
        (pPoly (2*(r+S*t))^2 - pPoly (2*(r+S*t)-1)*pPoly (2*(r+S*t)+1)).coeff i) 0)
    (n : ℕ) (hn : B ≤ n) :
    0 ≤ (pPoly (2*n)^2 - pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  let r := B+(n-B)%S
  have hr : B ≤ r := Nat.le_add_right ..
  have hl : r < B+S := Nat.add_lt_add_left (Nat.mod_lt _ hs) B
  have he : n = r+S*((n-B)/S) := by
    unfold r
    rw [add_assoc,Nat.mod_add_div]
    omega
  have h := newton_nonneg _ i (det_degree i r S (by omega) hS) (cert r hr hl) ((n-B)/S)
  rw [he]
  exact h

open Real

theorem wave (a b : ℕ) : (∫ t in (0:ℝ)..π, cos (((a:ℝ)-b)*t)) =
    if a = b then π else 0 := by
  by_cases he : a = b
  · subst a
    simp
  · have hn : (a:ℝ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have e : sin (((a:ℝ)-b)*π) = 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using sin_int_mul_pi ((a:ℤ)-b)
    rw [if_neg he,intervalIntegral.integral_comp_mul_left cos hn,integral_cos,e]
    simp

theorem kept (s : Finset ℕ) (f : ℕ → ℝ) (r : ℕ) (hr : r ∈ s) :
    (∫ t in (0:ℝ)..π, ∑ a ∈ s, f a * cos (((a:ℝ)-r)*t)) = f r * π := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, wave]
    simp [mul_ite, hr]
  · intro a _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem projection (s : Finset ℕ) (f : ℕ → ℝ) (M : ℕ)
    (hm : 1 ≤ M) (h0 : M ∈ s) (hl : M-1 ∈ s) (hu : M+1 ∈ s) :
    (∫ t in (0:ℝ)..π, (2*(1-cos t)) * ∑ a ∈ s, f a * cos (((a:ℝ)-M)*t)) =
      (2*f M - f (M-1) - f (M+1))*π := by
  let g := fun (r : ℕ) (t : ℝ) => ∑ a ∈ s, f a * cos (((a:ℝ)-r)*t)
  have hg (r : ℕ) : Continuous (g r) := by unfold g; fun_prop
  have e (t : ℝ) : 2*(1-cos t) * g M t =
      2 * g M t - g (M-1) t - g (M+1) t := by
    unfold g
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      show ((a:ℝ)-((M:ℝ)-1))*t = ((a:ℝ)-M)*t+t by ring,
      show ((a:ℝ)-((M:ℝ)+1))*t = ((a:ℝ)-M)*t-t by ring, cos_add, cos_sub]
    ring
  change (∫ t in (0:ℝ)..π, 2*(1-cos t) * g M t) = _
  simp_rw [e]
  have ha : Continuous (fun t => 2*g M t) := continuous_const.mul (hg M)
  rw [intervalIntegral.integral_sub (f:=fun t => 2*g M t - g (M-1) t) ((ha.sub (hg (M-1))).intervalIntegrable _ _)
        ((hg (M+1)).intervalIntegrable _ _),
      intervalIntegral.integral_sub (ha.intervalIntegrable _ _) ((hg (M-1)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  unfold g
  rw [kept s f M h0, kept s f (M-1) hl, kept s f (M+1) hu]
  ring

/-- The flattened area-frequency identity with the central and adjacent
coefficients kept inside one integral. -/
theorem fourier (M i : ℕ) (hm : 2 ≤ M) :
    (∫ t in (0:ℝ)..π, (2*(1-cos t)) *
      ∑ a ∈ range (2*M+1), (((pPoly a*pPoly (2*M-a)).coeff i : ℤ) : ℝ) *
        cos (((a:ℝ)-M)*t)) =
      2*π*(((pPoly M^2-pPoly (M-1)*pPoly (M+1)).coeff i : ℤ) : ℝ) := by
  rw [projection _ _ M (by omega) (mem_range.mpr (by omega))
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega))]
  rw [show 2*M-M=M by omega,show 2*M-(M-1)=M+1 by omega,
    show 2*M-(M+1)=M-1 by omega,mul_comm (pPoly (M+1)) (pPoly (M-1)),
    coeff_sub, Int.cast_sub, sq (pPoly M)]
  ring

/-- A finite table at each fixed degree. The stride can be chosen separately
for each i. It suffices that the shift of the middle index is divisible
by each part count occurring in the coefficient convolution. -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ S : ℕ, 0 < S ∧ (∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) ∧
    ∀ r : ℕ, 2^39*(i+2)^12 ≤ r → r < 2^39*(i+2)^12+S →
    ∀ j ≤ i, 0 ≤ Δ_[1] ^[j] (fun t : ℕ =>
      (pPoly (2*(r+S*t))^2 - pPoly (2*(r+S*t)-1)*pPoly (2*(r+S*t)+1)).coeff i) 0

/-- The intermediate range. The single frequency integral holds the
neighbor subtraction inside the integrand. -/
def H2 : Prop :=
  ∀ n i : ℕ, 3 ≤ n → 1 ≤ i → i+2 ≤ 2*n → n < 2^39*(i+2)^12 →
    (i:ℝ)+2 ≤ 128 * Real.sqrt (2*n) * Real.log (2*n) →
    0 ≤ ∫ t in (0:ℝ)..π, (2*(1-cos t)) *
      ∑ a ∈ range (2*(2*n)+1), (((pPoly a*pPoly (2*(2*n)-a)).coeff i : ℤ) : ℝ) *
        cos (((a:ℝ)-(↑(2*n : ℕ):ℝ))*t)

/-- The remaining large degrees. Each factor is an exact restricted
partition count. No uncapped approximation occurs in the hypothesis. -/
def H3 : Prop :=
  ∀ n i : ℕ, 3 ≤ n → 1 ≤ i → i+2 ≤ 2*n →
    128 * Real.sqrt (2*n) * Real.log (2*n) < (i:ℝ)+2 →
    0 ≤ ∑ k ∈ Icc 1 (min (i+1) n), ((pnk (2*n) (i+2-k) : ℤ)*pnk (2*n-k) k -
        (pnk (2*n-1) (i+2-k) : ℤ)*pnk (2*n+1-k) k)

theorem main : H1 → H2 → H3 → OMA.R_mo_479342_R1.H1 := by
  intro low center high n i hn hi hi'
  have hm : i+2 ≤ 2*n := by omega
  by_cases hd : 2^39*(i+2)^12 ≤ n
  · obtain ⟨S, hs, hdiv, cert⟩ := low i hi
    exact certifies_tail i (2^39*(i+2)^12) S (Nat.succ_le_of_lt (by positivity)) hs hdiv cert n hd
  rcases le_or_gt ((i:ℝ)+2) (128 * Real.sqrt (2*n) * Real.log (2*n)) with mid|big
  · have h := center n i hn hi hm (lt_of_not_ge hd) mid
    rw [fourier (2*n) i (by omega)] at h
    have hp : 0 < 2*π := by positivity
    exact_mod_cast nonneg_of_mul_nonneg_right h hp
  · rw [consecutive n i (by omega) hm]
    exact high n i hn hi hm big

end OMA.R_mo_479342_R1_H1_R1
