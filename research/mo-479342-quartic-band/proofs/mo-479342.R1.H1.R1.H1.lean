import OMAReductions.R_mo_479342_R1_H1_R1
import Mathlib

/-!
# An elementary uniform band for Sun's partition determinant

For every positive degree i and even M at least 2 + 256(i+2)^4, the
coefficient of degree i in P_M² − P_(M−1) P_(M+1) is strictly positive.
This proves H1 in the pending three-way lower-range reduction.

The earlier fixed-degree parity result is due to koganei. Seionwon proved
twelfth-degree and cubic uniform bounds by Fourier waves on paper. Here five
small rows, the coin recurrence, Bernoulli's inequality and Vandermonde
give a quartic bound and a proof in Lean. The parent supplies the exact
partition recurrence and its degree bound; its attribution is retained.
Source: https://mathoverflow.net/questions/479342
Credit: @koganei
-/

/-!
For an integer-valued polynomial sequence which is nonnegative on the
nonnegative integers, every sufficiently large integral stride gives
nonnegative forward differences at every origin. The stride is uniform
in the origin, including the first few terms before monotonicity begins.
-/
namespace NewtonStride
open Finset
open scoped fwdDiff

private def EventuallyPos (f : ℕ → ℤ) : Prop := ∃ N, ∀ t ≥ N, 0 < f t
private def EventuallyNeg (f : ℕ → ℤ) : Prop := ∃ N, ∀ t ≥ N, f t < 0

private theorem grows {f : ℕ → ℤ} {N : ℕ}
    (h : ∀ t ≥ N, 0 < Δ_[1] f t) (a u : ℕ) (ha : N ≤ a) :
    f a + u ≤ f (a+u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have ht := h (a+u) (by omega)
    change 0 < f (a+u+1) - f (a+u) at ht
    rw [Nat.cast_succ, ← Nat.add_assoc]
    omega

private theorem integrate_pos {f : ℕ → ℤ} (h : EventuallyPos (Δ_[1] f)) :
    EventuallyPos f := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + (f N).natAbs + 1, ?_⟩
  intro t ht
  have hg := grows hN N (t-N) le_rfl
  rw [Nat.add_sub_of_le (by omega)] at hg
  have ha := (show -(f N) ≤ ((f N).natAbs : ℤ) by simpa using (Int.le_natAbs (a := -(f N))))
  omega

private theorem integrate_neg {f : ℕ → ℤ} (h : EventuallyNeg (Δ_[1] f)) :
    EventuallyNeg f := by
  obtain ⟨N, hN⟩ := h
  have hp : EventuallyPos (fun t => -f t) := by
    apply integrate_pos
    refine ⟨N, fun t ht => ?_⟩
    have hn := hN t ht
    change f (t+1) - f t < 0 at hn
    change 0 < -f (t+1) - -f t
    omega
  obtain ⟨N', hp⟩ := hp
  exact ⟨N', fun t ht => by have := hp t ht; dsimp at this; omega⟩

private theorem constant_of_diff_zero {f : ℕ → ℤ} (h : Δ_[1] f = 0) :
    ∀ t, f t = f 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hz := congrFun h t
    change f (t+1) - f t = 0 at hz
    omega

private theorem sign_cases (d : ℕ) {f : ℕ → ℤ} (h : Δ_[1] ^[d] f = 0) :
    f = 0 ∨ EventuallyPos f ∨ EventuallyNeg f := by
  induction d generalizing f with
  | zero => exact Or.inl h
  | succ d ih =>
    rw [Function.iterate_succ_apply] at h
    rcases ih h with hz|hp|hn
    · have hc := constant_of_diff_zero hz
      rcases lt_trichotomy (f 0) 0 with neg|zero|pos
      · exact Or.inr (Or.inr ⟨0,fun t _ => (hc t).trans_lt neg⟩)
      · exact Or.inl (funext fun t => (hc t).trans zero)
      · exact Or.inr (Or.inl ⟨0,fun t _ => pos.trans_eq (hc t).symm⟩)
    · exact Or.inr (Or.inl (integrate_pos hp))
    · exact Or.inr (Or.inr (integrate_neg hn))

private theorem integrate_iter_neg (j : ℕ) {f : ℕ → ℤ}
    (hn : EventuallyNeg (Δ_[1] ^[j] f)) : EventuallyNeg f := by
  induction j generalizing f with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply] at hn
    exact integrate_neg (ih hn)

private theorem derivative_sign {f : ℕ → ℤ} {d j : ℕ} (hj : j ≤ d)
    (deg : Δ_[1] ^[d] f = 0) (hf : ∀ a, 0 ≤ f a) :
    Δ_[1] ^[j] f = 0 ∨ EventuallyPos (Δ_[1] ^[j] f) := by
  have hz : Δ_[1] ^[d-j] (Δ_[1] ^[j] f) = 0 := by
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  rcases sign_cases (d-j) hz with z|p|n
  · exact Or.inl z
  · exact Or.inr p
  · obtain ⟨N,hN⟩ := integrate_iter_neg j n
    exact ((hf N).not_gt (hN N le_rfl)).elim

/-- A sequence with strictly positive integral increments after some index
has nonnegative large-stride increments uniformly in its starting index. -/
private theorem big_increment {f : ℕ → ℤ} (h : EventuallyPos (Δ_[1] f)) :
    ∃ K : ℕ, ∀ s ≥ K, ∀ a, 0 ≤ Δ_[s] f a := by
  obtain ⟨N, hN⟩ := h
  let C := ∑ a ∈ range (N+1), (f a).natAbs
  refine ⟨N + 2*C, fun s hs a => ?_⟩
  change 0 ≤ f (a+s) - f a
  by_cases ha : N ≤ a
  · have hg := grows hN a s ha
    omega
  · have bound (b : ℕ) (hb : b ≤ N) : (f b).natAbs ≤ C :=
      single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))
    have hg := grows hN N (a+s-N) le_rfl
    rw [Nat.add_sub_of_le (by omega)] at hg
    have ha' := (Int.le_natAbs (a := f a))
    have hn' := (show -(f N) ≤ ((f N).natAbs : ℤ) by simpa using (Int.le_natAbs (a := -(f N))))
    have := bound a (by omega)
    have := bound N le_rfl
    omega


private theorem telescope (f : ℕ → ℤ) (s a : ℕ) :
    Δ_[s] f a = ∑ u ∈ range s, Δ_[1] f (a+u) := by
  induction s with
  | zero => simp [fwdDiff]
  | succ s ih =>
    rw [sum_range_succ, ← ih]
    simp only [fwdDiff, ← Nat.add_assoc]
    abel

private theorem lift_increment (j s : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, 0 ≤ Δ_[s] (Δ_[1] ^[j] f) a) :
    ∀ a, 0 ≤ Δ_[s] ^[j+1] f a := by
  induction j generalizing f with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    have step := ih (Δ_[1] f) h
    have e : Δ_[s] f = ∑ u ∈ range s, (fun a => Δ_[1] f (a+u)) := by
      funext a
      simpa only [Finset.sum_apply] using telescope f s a
    intro a
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply]
    apply sum_nonneg
    intro u _
    rw [fwdDiff_iter_comp_add]
    exact step (a+u)

/-- Every sufficiently large stride works simultaneously for all orders
through d and at all nonnegative starting indices. -/
theorem large_strides (f : ℕ → ℤ) (d : ℕ) (deg : Δ_[1] ^[d+1] f = 0)
    (hf : ∀ a, 0 ≤ f a) :
    ∃ K : ℕ, ∀ s ≥ K, ∀ j ≤ d, ∀ a, 0 ≤ Δ_[s] ^[j] f a := by
  classical
  have perOrder (j : ℕ) (hj : j ≤ d) :
      ∃ K : ℕ, ∀ s ≥ K, ∀ a, 0 ≤ Δ_[s] ^[j] f a := by
    cases j with
    | zero => exact ⟨0,fun _ _ => hf⟩
    | succ j =>
      rcases derivative_sign (j := j+1) (by omega) deg hf with hz|hp
      · rw [Function.iterate_succ_apply'] at hz
        have hc := constant_of_diff_zero hz
        refine ⟨0,fun s _ => lift_increment j s f (fun a => ?_)⟩
        change 0 ≤ (Δ_[1] ^[j] f) (a+s) - (Δ_[1] ^[j] f) a
        rw [hc (a+s),hc a,sub_self]
      · rw [Function.iterate_succ_apply'] at hp
        obtain ⟨K,hK⟩ := big_increment hp
        exact ⟨K,fun s hs => lift_increment j s f (hK s hs)⟩
  let bound (j : Fin (d+1)) := (perOrder j (by omega)).choose
  refine ⟨∑ j, bound j, fun s hs j hj => ?_⟩
  let a : Fin (d+1) := ⟨j,by omega⟩
  have ha : bound a ≤ ∑ k, bound k :=
    single_le_sum (fun k _ => Nat.zero_le (bound k)) (mem_univ a)
  exact (perOrder a (by omega)).choose_spec s (ha.trans hs)

/-- Pull back a difference table from an arbitrary affine subprogression. -/
theorem affine (f : ℕ → ℤ) (s a j t : ℕ) :
    Δ_[1] ^[j] (fun u => f (a+s*u)) t = Δ_[s] ^[j] f (a+s*t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change Δ_[1] ^[j] (fun u => f (a+s*u)) (t+1) -
      Δ_[1] ^[j] (fun u => f (a+s*u)) t =
      Δ_[s] ^[j] f (a+s*t+s) - Δ_[s] ^[j] f (a+s*t)
    rw [ih,ih,Nat.mul_succ,Nat.add_assoc]

end NewtonStride

namespace SunBand
open Finset OMA.S_mo_479342 OMA.R_mo_479342_R1_H1_R1
open scoped fwdDiff

noncomputable def det (i n : ℕ) : ℤ :=
  (pPoly (2*n)^2 - pPoly (2*n-1)*pPoly (2*n+1)).coeff i

/-- A coarse pointwise inequality suffices for all the Newton tests, with
the same cutoff. The period can be enlarged but the cutoff cannot. -/
theorem table_of_tail (i B : ℕ) (hB : 1 ≤ B) (h : ∀ n ≥ B, 0 ≤ det i n) :
    ∃ S : ℕ, 0 < S ∧ (∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) ∧
      ∀ r ≥ B, ∀ j ≤ i, 0 ≤ Δ_[1] ^[j] (fun t => det i (r+S*t)) 0 := by
  classical
  let P := (i+1).factorial
  have hP : 0 < P := Nat.factorial_pos _
  have divP (k : ℕ) (hk : 1 ≤ k) (hd : k ≤ i+1) : k ∣ 2*P :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hk hd) 2
  let f (a : Fin P) (t : ℕ) := det i (B+a+P*t)
  have bounds (a : Fin P) := NewtonStride.large_strides (f a) i
    (det_degree i (B+a) P (by omega) divP)
    (fun t => h (B+a+P*t) (by omega))
  let Q := (∑ a : Fin P, (bounds a).choose) + 1
  refine ⟨P*Q,Nat.mul_pos hP (Nat.succ_pos _),?_,?_⟩
  · intro k hk hd
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (divP k hk hd) Q
  · intro r hr j hj
    let a : Fin P := ⟨(r-B)%P,Nat.mod_lt _ hP⟩
    let u := (r-B)/P
    have cover : B + (a:ℕ) + P*u = r := by
      change B+(r-B)%P+P*((r-B)/P)=r
      rw [Nat.add_assoc,Nat.mod_add_div]
      omega
    have ha : (bounds a).choose ≤ ∑ e : Fin P, (bounds e).choose :=
      single_le_sum (fun e _ => Nat.zero_le (bounds e).choose) (mem_univ a)
    have good := (bounds a).choose_spec Q (by dsimp [Q]; omega) j hj u
    have e : (fun t => det i (r+P*Q*t)) = (fun t => f a (u+Q*t)) := by
      funext t
      dsimp only [f]
      rw [← cover]
      congr 1
      ring
    rw [e,NewtonStride.affine]
    simpa using good

/-- The exact pointwise band in Sun's question is equivalent to H1. -/
theorem band_iff : OMA.R_mo_479342_R1_H1_R1.H1 ↔
    ∀ i : ℕ, 1 ≤ i → ∀ n ≥ 2^39*(i+2)^12, 0 ≤ det i n := by
  constructor
  · intro h i hi
    obtain ⟨S,hs,hd,cert⟩ := h i hi
    exact certifies_tail i _ S (Nat.succ_le_of_lt (by positivity)) hs hd cert
  · intro h i hi
    obtain ⟨S,hs,hd,cert⟩ := table_of_tail i _ (Nat.succ_le_of_lt (by positivity)) (h i hi)
    exact ⟨S,hs,hd,fun r hr _ => cert r hr⟩

end SunBand

/-!
Restricted partition waves from the strip recurrence. Sequences are indexed
by a shift of one so that every mass is positive, including the first term.
-/
namespace SunBand
open Finset OMA.S_mo_479342 OMA.R_mo_479342_R1_H1_R1
open scoped fwdDiff

noncomputable def A (k m : ℕ) : ℤ := pnk (m+1) k

-- Source: Sudharsan Rajendiran, https://github.com/lefttosolve2/open-math-agents/pull/182479
theorem restricted_one (m : ℕ) (hm : 1 ≤ m) : pnk m 1 = 1 := by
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

theorem A_one (m : ℕ) : A 1 m = 1 := by
  simp [A, restricted_one _ (by omega : 1 ≤ m+1)]

theorem two_count (m : ℕ) : pnk m 2 = m/2 := by
  induction m using Nat.twoStepInduction with
  | zero => rw [zero_above (by decide)]
  | one => rw [zero_above (by decide)]
  | more m h _ =>
    rw [pnk_step m 1,restricted_one _ (by omega),h]
    omega

/-- A full part-count period is a sum of translates of the preceding row. -/
theorem difference_step (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    Δ_[k] (A k) m = A (k-1) (m+(k-1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [fwdDiff,A,Nat.succ_sub_one]
  rw [show m+(l+1)+1 = (m+1)+(l+1) by omega,pnk_step,
    show m+1+l=m+l+1 by omega,Nat.cast_add]
  change (↑(pnk (m+1) (l+1)) : ℤ) + ↑(pnk (m+l+1) l) - ↑(pnk (m+1) (l+1)) = ↑(pnk (m+l+1) l)
  ring

theorem diff_multiple (f : ℕ → ℤ) (h q : ℕ) :
    Δ_[h*q] f = ∑ z ∈ range q, fun m => Δ_[h] f (m+h*z) := by
  funext m
  simp only [Finset.sum_apply]
  induction q with
  | zero => simp [fwdDiff]
  | succ q ih =>
    rw [sum_range_succ,← ih]
    simp only [fwdDiff,Nat.mul_succ, ← Nat.add_assoc]
    ring

theorem part_period (k q : ℕ) (hk : 1 ≤ k) :
    Δ_[k*q] (A k) = ∑ z ∈ range q, fun m => A (k-1) (m+(k*z+(k-1))) := by
  rw [diff_multiple]
  congr 1
  funext z
  funext m
  rw [difference_step k hk, Nat.add_assoc]

theorem diff_comm (h s : ℕ) (f : ℕ → ℤ) :
    Δ_[h] (Δ_[s] f) = Δ_[s] (Δ_[h] f) := by
  funext t
  simp only [fwdDiff]
  rw [show t+h+s=t+s+h by omega]
  ring

theorem iter_comm (s h j : ℕ) (f : ℕ → ℤ) :
    Δ_[s] (Δ_[h] ^[j] f) = Δ_[h] ^[j] (Δ_[s] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diff_comm,ih]

theorem zero_iter (s j : ℕ) : Δ_[s] ^[j] (0 : ℕ → ℤ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; funext t; simp [fwdDiff]

theorem big_comm (s h i j : ℕ) (f : ℕ → ℤ) :
    Δ_[s] ^[i] (Δ_[h] ^[j] f) = Δ_[h] ^[j] (Δ_[s] ^[i] f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,iter_comm]

/-- Transfer a vanishing difference of a row to the next part count. -/
theorem lift_zero (k P q j d : ℕ) (hk : 1 ≤ k) (hP : P = k*q)
    (prev : Δ_[P] ^[d] (Δ_[1] ^[j] (A (k-1))) = 0) :
    Δ_[P] ^[d+1] (Δ_[1] ^[j] (A k)) = 0 := by
  rw [Function.iterate_succ_apply, iter_comm]
  have eq := part_period k q hk
  rw [← hP] at eq
  rw [eq, fwdDiff_iter_finsetSum,fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  intro z _
  funext t
  have e := funext (fwdDiff_iter_comp_add 1 (A (k-1)) (k*z+(k-1)) j)
  rw [e,fwdDiff_iter_comp_add,prev]
  rfl

/-- The exact leading Newton difference on every part period. -/
theorem top_positive (k P : ℕ) (hk : 1 ≤ k) (hp : 0 < P)
    (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    ∀ m, 0 < Δ_[P] ^[k-1] (A k) m := by
  induction k, hk using Nat.le_induction with
  | base => simp [A_one]
  | succ k hk ih =>
    obtain ⟨q,hq⟩ := divs (k+1) (by omega) le_rfl
    have eq := part_period (k+1) q (by omega)
    rw [←hq] at eq
    intro m
    rw [Nat.add_sub_cancel, show k = (k-1)+1 by omega,Function.iterate_succ_apply]
    rw [show k-1+1=k by omega,eq,fwdDiff_iter_finsetSum,Finset.sum_apply]
    apply sum_pos
    · intro z _
      rw [fwdDiff_iter_comp_add,Nat.add_sub_cancel]
      exact ih (fun a ha hb => divs a ha (by omega)) _
    · exact ⟨0,mem_range.mpr ((Nat.pos_of_mul_pos_left (hq ▸ hp)))⟩

end SunBand

namespace SunBand
open Finset
open scoped fwdDiff

theorem first_degree (k P : ℕ) (hk : 1 ≤ k) (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    Δ_[P] ^[k-1] (Δ_[1] (A k)) = 0 := by
  induction k, hk using Nat.le_induction with
  | base => funext m; simp [fwdDiff,A_one]
  | succ k hk ih =>
    obtain ⟨q,hq⟩ := divs (k+1) (by omega) le_rfl
    have e := lift_zero (k+1) P q 1 (k-1) (by omega) hq
    simp only [Function.iterate_one,Nat.add_sub_cancel, Nat.sub_add_cancel hk] at e ⊢
    exact e (ih (fun a ha hb => divs a ha (by omega)))

theorem third_six (m : ℕ) : Δ_[6] (A 3) m = (m:ℤ)+4 := by
  have e := congrFun (part_period 3 2 (by decide)) m
  simp only [Finset.sum_apply,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
  change Δ_[6] (A 3) m = A 2 (m+2)+A 2 (m+5) at e
  rw [e]
  simp only [A,two_count]
  omega

theorem third_second_period : Δ_[6] (Δ_[1] ^[2] (A 3)) = 0 := by
  rw [iter_comm]
  funext t
  change (Δ_[6] (A 3) (t+1+1) - Δ_[6] (A 3) (t+1)) -
    (Δ_[6] (A 3) (t+1) - Δ_[6] (A 3) t) = 0
  simp only [third_six,Nat.cast_add,Nat.cast_one]
  ring

theorem second_degree (k P : ℕ) (hk : 3 ≤ k) (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    Δ_[P] ^[k-2] (Δ_[1] ^[2] (A k)) = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have six : 6 ∣ P := by
      have two := divs 2 (by decide) (by decide)
      have three := divs 3 (by decide) (by decide)
      omega
    obtain ⟨q,hq⟩ := six
    change Δ_[P] (Δ_[1] ^[2] (A 3)) = 0
    rw [hq,diff_multiple,third_second_period]
    apply sum_eq_zero
    intro z _
    rfl
  | succ k hk ih =>
    obtain ⟨q,hq⟩ := divs (k+1) (by omega) le_rfl
    rw [show k+1-2=(k-2)+1 by omega]
    apply lift_zero (k+1) P q 2 (k-2) (by omega) hq
    simpa only [Nat.add_sub_cancel] using ih (fun a ha hb => divs a ha (by omega))

theorem even_second_two (m : ℕ) : Δ_[1] ^[2] (A 2) (2*m) = -1 := by
  change A 2 (2*m+1+1) - A 2 (2*m+1) - (A 2 (2*m+1) - A 2 (2*m)) = -1
  simp only [A,two_count]
  omega

theorem raw_degree (k P : ℕ) (hk : 1 ≤ k) (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    Δ_[P] ^[k] (A k) = 0 := by
  funext m
  have h := congrFun (OMA.R_mo_479342_R1_H1_R1.pnk_degree k P hk divs (m+1) (by omega)) 0
  have e : (fun t => (OMA.S_mo_479342.pnk (m+1+P*t) k : ℤ)) = fun t => A k (m+P*t) := by
    funext t
    simp only [A]
    rw [show m+1+P*t=m+P*t+1 by omega]
  rw [e,NewtonStride.affine] at h
  simpa only [Nat.mul_zero,Nat.add_zero,Pi.zero_apply] using h

end SunBand

namespace SunBand
open Finset
open scoped fwdDiff

def height (P k : ℕ) := ∏ z ∈ range (k-1), P/(z+2)

theorem height_succ (P k : ℕ) (hk : 1 ≤ k) :
    height P (k+1) = height P k * (P/(k+1)) := by
  unfold height
  rw [Nat.add_sub_cancel,show k = (k-1)+1 by omega,prod_range_succ]
  simp only [show k-1+1=k by omega,show k-1+2=k+1 by omega]

theorem height_scaled (k P : ℕ) (hk : 1 ≤ k)
    (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    k.factorial * height P k = P^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => simp [height]
  | succ k hk ih =>
    have h := Nat.div_mul_cancel (divs (k+1) (by omega) le_rfl)
    rw [height_succ P k hk,Nat.factorial_succ,Nat.add_sub_cancel]
    calc
      _ = (k.factorial * height P k) * (P/(k+1)*(k+1)) := by ring
      _ = _ := by rw [h,ih (fun a ha hb => divs a ha (by omega)),← pow_succ,Nat.sub_add_cancel hk]

theorem top_value (k P : ℕ) (hk : 1 ≤ k) (divs : ∀ a, 1 ≤ a → a ≤ k → a ∣ P) :
    ∀ m, Δ_[P] ^[k-1] (A k) m = (height P k : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base => simp [A_one,height]
  | succ k hk ih =>
    obtain ⟨q,hq⟩ := divs (k+1) (by omega) le_rfl
    have eq := part_period (k+1) q (by omega)
    rw [←hq] at eq
    intro m
    rw [height_succ P k hk,Nat.add_sub_cancel,show k=(k-1)+1 by omega,Function.iterate_succ_apply]
    rw [show k-1+1=k by omega,eq,fwdDiff_iter_finsetSum,Finset.sum_apply]
    simp only [fwdDiff_iter_comp_add,Nat.add_sub_cancel,ih (fun a ha hb => divs a ha (by omega))]
    rw [sum_const,card_range,Nat.cast_mul,nsmul_eq_mul]
    have hquot : P/(k+1)=q := by rw [hq,Nat.mul_div_cancel_left _ (by omega)]
    rw [hquot,mul_comm]

end SunBand

namespace SunBand
open Finset OMA.S_mo_479342 OMA.R_mo_479342_R1_H1_R1
open scoped fwdDiff

noncomputable def gap (m i : ℕ) : ℤ :=
  ((pPoly (m+2))^2 - pPoly (m+1)*pPoly (m+3)).coeff i

/-- Writing the determinant as a curvature term and a product of first
increments makes the loss of two degrees visible before summing. -/
theorem split_gap (m i : ℕ) : gap m i =
    (∑ a ∈ range (i+1), Δ_[1] (A (a+1)) m * Δ_[1] (A (i-a+1)) (m+1)) -
    ∑ a ∈ range (i+1), Δ_[1] ^[2] (A (a+1)) m * A (i-a+1) (m+1) := by
  let U := pPoly (m+1)
  let V := pPoly (m+2)
  let W := pPoly (m+3)
  have e : V^2-U*W = (V-U)*(W-V) - ((W-V)-(V-U))*V := by ring
  change (V^2-U*W).coeff i = _
  rw [e,Polynomial.coeff_sub,Polynomial.coeff_mul,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (V-U).coeff a * (W-V).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((W-V)-(V-U)).coeff a * V.coeff b)]
  simp only [U,V,W,Polynomial.coeff_sub, coeff_eq]
  rfl

private theorem sample_zero (P j b : ℕ) (f : ℕ → ℤ) (h : Δ_[P] ^[j] f = 0) :
    Δ_[1] ^[j] (fun t => f (b+P*t)) = 0 := by
  funext t
  rw [NewtonStride.affine,h]
  rfl

def parity (b : ℕ) : ℤ := if b%2=0 then 1 else -1

theorem two_curvature (b S t : ℕ) : Δ_[1] ^[2] (A 2) (b+2*S*t) = - parity b := by
  let m := b+2*(S*t)
  change A 2 (b+2*S*t+1+1) - A 2 (b+2*S*t+1) -
    (A 2 (b+2*S*t+1) - A 2 (b+2*S*t)) = -parity b
  simp only [A,two_count,parity,Nat.mul_assoc]
  split <;> omega

/-- All terms other than the curvature of the two-part row are killed
by the (i-1)-st period difference. -/
theorem leading_wave_both (i b S : ℕ) (hi : 1 ≤ i)
    (divs : ∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) :
    Δ_[1] ^[i-1] (fun t : ℕ => gap (b+2*S*t) i) =
      parity b • Δ_[1] ^[i-1] (fun t : ℕ => A i (b+1+2*S*t)) := by
  let P := 2*S
  let f (k : ℕ) (t : ℕ) := Δ_[1] (A k) (b+P*t)
  let g (k : ℕ) (t : ℕ) := Δ_[1] (A k) (b+1+P*t)
  let v (k : ℕ) (t : ℕ) := A k (b+1+P*t)
  let c (k : ℕ) (t : ℕ) := Δ_[1] ^[2] (A k) (b+P*t)
  let high := fun a => f (a+1) * g (i-a+1)
  let low := fun a => c (a+1) * v (i-a+1)
  have eq : (fun t : ℕ => gap (b+2*S*t) i) =
      (∑ a ∈ range (i+1), high a) - (∑ a ∈ range (i+1),low a) := by
    funext t
    simp only [Pi.sub_apply,Finset.sum_apply,high,low,Pi.mul_apply,f,g,c,v]
    rw [split_gap,show b+P*t+1=b+1+P*t by omega]
  have van1 (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ i+1) (base : ℕ) :=
    sample_zero P (k-1) base _ (first_degree k P hk (fun a ha hb => divs a ha (by omega)))
  have vanhigh (a : ℕ) (ha : a ∈ range (i+1)) :
      Δ_[1] ^[i-1] (high a) = 0 := by
    have h := mem_range.mp ha
    exact mul_degree _ _ _ _ _ (van1 (a+1) (by omega) (by omega) (b))
      (van1 (i-a+1) (by omega) (by omega) (b+1)) (by omega)
  have vanlow (a : ℕ) (ha : a ∈ range (i+1)) (ha' : a ≠ 1) :
      Δ_[1] ^[i-1] (low a) = 0 := by
    have h := mem_range.mp ha
    by_cases z : a = 0
    · subst a
      have hc : c 1 = 0 := by
        funext t
        change (A 1 _ - A 1 _) - (A 1 _ - A 1 _) = 0
        simp only [A_one,sub_self]
      change Δ_[1] ^[i-1] (c 1 * _) = 0
      rw [hc,zero_mul,zero_iter]
    · have d2 := second_degree (a+1) P (by omega) (fun k hk hk' => divs k hk (by omega))
      have d0 := raw_degree (i-a+1) P (by omega) (fun k hk hk' => divs k hk (by omega))
      exact mul_degree _ _ _ _ _ (sample_zero P _ (b) _ d2)
        (sample_zero P _ (b+1) _ d0) (by omega)
  have curv : low 1 = - (parity b • v i) := by
    funext t
    change Δ_[1] ^[2] (A 2) (b+2*S*t) * A (i-1+1) (b+1+2*S*t) =
      -(parity b * A i (b+1+2*S*t))
    rw [two_curvature,Nat.sub_add_cancel hi,neg_mul]
  rw [eq,diff_sub,fwdDiff_iter_finsetSum,fwdDiff_iter_finsetSum,
    sum_eq_zero vanhigh,sum_eq_single 1 (fun a ha h => vanlow a ha h)
      (fun h => (h (mem_range.mpr (by omega))).elim),curv]
  have e := diff_sub (0 : ℕ → ℤ) (parity b • v i) (i-1)
  rw [zero_sub,zero_iter,zero_sub] at e
  rw [e,zero_sub,neg_neg,fwdDiff_iter_const_smul]

theorem leading_wave (i b S : ℕ) (hi : 1 ≤ i)
    (divs : ∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) :
    Δ_[1] ^[i-1] (fun t : ℕ => gap (2*b+2*S*t) i) =
      Δ_[1] ^[i-1] (fun t : ℕ => A i (2*b+1+2*S*t)) := by
  rw [leading_wave_both i (2*b) S hi divs]
  simp [parity]

/-- Exact top difference for every admissible stride, base, and degree.
Multiplication by i! clears the denominator. -/
theorem signed_top (i b S : ℕ) (hi : 1 ≤ i)
    (divs : ∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) (t : ℕ) :
    (i.factorial : ℤ) * Δ_[1] ^[i-1] (fun u : ℕ => gap (b+2*S*u) i) t =
      parity b * (2*(S:ℤ))^(i-1) := by
  rw [leading_wave_both i b S hi divs,Pi.smul_apply,NewtonStride.affine,
    top_value _ _ hi (fun a ha h => divs a ha (by omega))]
  have e := height_scaled i (2*S) hi (fun a ha h => divs a ha (by omega))
  have he : (i.factorial:ℤ) * ↑(height (2*S) i) = (2*(S:ℤ))^(i-1) := by exact_mod_cast e
  change (i.factorial:ℤ) * (parity b * ↑(height (2*S) i)) = _
  rw [← he]
  ring

/-- On each admissible even progression, the top difference is positive
at every point, in every positive degree. -/
theorem top_gap (i b S : ℕ) (hi : 1 ≤ i) (hS : 0 < S)
    (divs : ∀ k, 1 ≤ k → k ≤ i+1 → k ∣ 2*S) (t : ℕ) :
    0 < Δ_[1] ^[i-1] (fun u : ℕ => gap (2*b+2*S*u) i) t := by
  rw [leading_wave i b S hi divs,NewtonStride.affine]
  exact top_positive i _ hi (by positivity) (fun a ha h => divs a ha (by omega)) _

end SunBand

namespace SunBand
open OMA.S_mo_479342 OMA.R_mo_479342_R1_H1_R1

/-- Count at excess n above the smallest possible mass k. -/
noncomputable def excess (k : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (pnk (n.toNat+k) k : ℤ) else 0

noncomputable def row (k : ℕ) : ℕ → ℤ → ℤ
  | 0 => excess k
  | h+1 => fun n => row k h n - row k h (n-1)

theorem row_neg (k h : ℕ) {n : ℤ} (hn : n < 0) : row k h n = 0 := by
  induction h generalizing n with
  | zero => simp [row,excess,if_neg (by omega : ¬0≤n)]
  | succ h ih => simp only [row,ih hn,ih (by omega : n-1 < 0),sub_self]

theorem coin_rec (k h : ℕ) (hk : 1 ≤ k) (n : ℤ) :
    row (k+1) h n = row (k+1) h (n-(k+1:ℕ)) + row k h n := by
  induction h generalizing n with
  | zero =>
    by_cases hn : 0 ≤ n
    · simp only [row,excess,if_pos hn]
      have e := pnk_step n.toNat k
      rw [e,Nat.cast_add]
      split_ifs with hz
      · have eq : (n-(k+1:ℕ)).toNat+(k+1)=n.toNat := by omega
        rw [eq]
      · rw [zero_above (by omega : n.toNat < k+1)]
        simp
    · rw [row_neg _ _ (by omega : n<0),row_neg _ _ (by omega : n-(k+1:ℕ)<0),row_neg _ _ (by omega : n<0),add_zero]
  | succ h ih =>
    simp only [row]
    rw [ih n,ih (n-1),show n-1-(k+1:ℕ)=n-(k+1:ℕ)-1 by ring]
    ring

theorem excess_nat (k n : ℕ) : excess k n = (pnk (n+k) k : ℤ) := by simp [excess]

theorem row_one (n : ℤ) (hn : 0 ≤ n) : row 1 0 n = 1 := by
  simp [row,excess,hn,restricted_one _ (by omega : 1 ≤ n.toNat+1)]

/-- A finite rational generating series for the first few rows is verified
through their recurrence. The recurrence determines every array entry. -/
def agrees {N : ℕ} (v : Fin 6 → Fin N → ℕ) : Prop :=
  (∀ n, v 1 n = 1) ∧
  ∀ k : Fin 5, 0 < k.val → ∀ n : Fin N, v k.succ n = v k.castSucc n +
    if h : k.val+1 ≤ n.val then v k.succ ⟨n.val-(k.val+1),by omega⟩ else 0

instance {N} (v : Fin 6 → Fin N → ℕ) : Decidable (agrees v) := by unfold agrees; infer_instance

theorem agrees_row {N} (v : Fin 6 → Fin N → ℕ) (hv : agrees v) (k : Fin 6)
    (hk : 0 < k.val) (n : Fin N) : row k 0 n = v k n := by
  have go (c : ℕ) (hc : 1 ≤ c) : ∀ (hc6 : c < 6) (m : ℕ) (hm : m < N),
      row c 0 (m:ℤ) = ↑(v ⟨c,hc6⟩ ⟨m,hm⟩) := by
    induction c, hc using Nat.le_induction with
    | base =>
      intro hc6 m hm
      rw [row_one _ (by positivity)]
      exact_mod_cast (hv.1 ⟨m,hm⟩).symm
    | succ c hc ih =>
      intro hc6 m
      induction m using Nat.strong_induction_on with
      | h m prev =>
        intro hm
        let a : Fin 5 := ⟨c,by omega⟩
        have h := hv.2 a hc ⟨m,hm⟩
        change v ⟨c+1,_⟩ ⟨m,hm⟩ = v ⟨c,_⟩ ⟨m,hm⟩ +
          (if h : c+1 ≤ m then v ⟨c+1,_⟩ ⟨m-(c+1),by omega⟩ else 0) at h
        rw [coin_rec c 0 hc,h,ih (by omega) m hm]
        split_ifs with hcm
        · have eq : (m:ℤ)-(c+1:ℕ) = ((m-(c+1):ℕ):ℤ) := by omega
          rw [eq,prev (m-(c+1)) (by omega) (by omega),Nat.cast_add,add_comm]
        · rw [row_neg _ _ (by omega : (m:ℤ)-(c+1:ℕ)<0),zero_add,add_zero]
  exact go k hk k.isLt n n.isLt

end SunBand

namespace SunBand
open Finset OMA.S_mo_479342 OMA.R_mo_479342_R1_H1_R1
open scoped fwdDiff

theorem excess_shift (k t : ℕ) (n : ℤ) (he : (t:ℤ)+1=n+k) :
    excess k n = A k t := by
  unfold excess A
  split_ifs with hn
  · rw [show n.toNat+k=t+1 by omega]
  · rw [zero_above (by omega : t+1<k),Nat.cast_zero]

theorem row_shift (k h : ℕ) (t : ℕ) (n : ℤ) (he : (t:ℤ)+1+h=n+k) :
    row k h n = Δ_[1] ^[h] (A k) t := by
  induction h generalizing n t with
  | zero => exact excess_shift k t n (by omega)
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    change row k h n - row k h (n-1) = Δ_[1] ^[h] (A k) (t+1) - Δ_[1] ^[h] (A k) t
    rw [ih (t+1) n (by omega),ih t (n-1) (by omega)]

theorem row_sample_degree (k h P d r : ℕ) (hk : h+1 ≤ k)
    (deg : Δ_[P] ^[d+1] (Δ_[1] ^[h] (A k)) = 0) :
    Δ_[1] ^[d+1] (fun t : ℕ => row k h ((r+P*t:ℕ):ℤ)) = 0 := by
  have e : (fun t : ℕ => row k h ((r+P*t:ℕ):ℤ)) =
      (fun t => Δ_[1] ^[h] (A k) (r+(k-(h+1))+P*t)) := by
    funext t
    apply row_shift
    push_cast
    omega
  rw [e]
  funext t
  rw [NewtonStride.affine,deg]
  rfl

def lookup {N} (v : Fin 6 → Fin N → ℕ) (k : ℕ) (n : ℤ) : ℤ :=
  if hk : k < 6 then if hn : 0 ≤ n ∧ n.toNat < N then ↑(v ⟨k,hk⟩ ⟨n.toNat,hn.2⟩) else 0 else 0

def tiny {N} (v : Fin 6 → Fin N → ℕ) (k : ℕ) : ℕ → ℤ → ℤ
  | 0 => lookup v k
  | h+1 => fun n => tiny v k h n - tiny v k h (n-1)

theorem tiny_eq {N} (v : Fin 6 → Fin N → ℕ) (hv : agrees v)
    (k h : ℕ) (hk : 0 < k) (hk' : k < 6) (n : ℤ) (hn : n < N) :
    tiny v k h n = row k h n := by
  induction h generalizing n with
  | zero =>
    by_cases hp : 0 ≤ n
    · have nh : n.toNat < N := by omega
      simp only [tiny,lookup,dif_pos hk',dif_pos (And.intro hp nh)]
      have e := agrees_row v hv ⟨k,hk'⟩ hk ⟨n.toNat,nh⟩
      simpa [Int.toNat_of_nonneg hp] using e.symm
    · simp only [tiny,lookup,dif_pos hk',dif_neg (show ¬(0 ≤ n ∧ n.toNat<N) from fun h => hp h.1),row_neg _ _ (by omega : n<0)]
  | succ h ih =>
    simp only [tiny,row,ih n hn,ih (n-1) (by omega)]

theorem compare_local {N} (v : Fin 6 → Fin N → ℕ) (hv : agrees v) (k h d P : ℕ)
    (hk : 0<k) (hk' : k<6) (hp : 0<P) (size : P*(d+1) ≤ N)
    (s : ℤ → ℤ) (z : ℤ)
    (poly : ∀ r, Δ_[1] ^[d+1] (fun t : ℕ => s ((r+P*t:ℕ):ℤ)) = 0)
    (part : ∀ r, Δ_[1] ^[d+1] (fun t : ℕ => row k h ((r+P*t:ℕ):ℤ)) = 0)
    (check : ∀ (r : Fin P) (j : Fin (d+1)), 0 ≤ Δ_[1] ^[j.val]
      (fun t : ℕ => s ((r+P*t:ℕ):ℤ) + z*tiny v k h ((r+P*t:ℕ):ℤ)) 0) :
    ∀ n : ℕ, 0 ≤ s n + z * row k h n := by
  intro n
  let r : Fin P := ⟨n%P,Nat.mod_lt _ hp⟩
  let f := fun t : ℕ => s ((r+P*t:ℕ):ℤ)+z*row k h ((r+P*t:ℕ):ℤ)
  have eq : f = (fun t : ℕ => s ((r+P*t:ℕ):ℤ)) +
      z • (fun t : ℕ => row k h ((r+P*t:ℕ):ℤ)) := rfl
  have deg : Δ_[1] ^[d+1] f = 0 := by
    rw [eq,fwdDiff_iter_add,fwdDiff_iter_const_smul,poly,part,smul_zero,add_zero]
  have cert (j : ℕ) (hj : j≤d) : 0 ≤ Δ_[1] ^[j] f 0 := by
    have c := check r ⟨j,by omega⟩
    apply c.trans_eq
    rw [fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
    apply sum_congr rfl
    intro m hm
    have hum := mem_range.mp hm
    have len : r.val+P*m < N := by
      have hb := Nat.mul_le_mul_left P (show m+1 ≤ d+1 by omega)
      have := r.isLt
      rw [Nat.mul_succ] at hb
      omega
    simp only [nsmul_eq_mul,mul_one,zero_add,f]
    rw [tiny_eq v hv k h hk hk' _ (by exact_mod_cast len)]
  have all := newton_nonneg f d deg cert (n/P)
  dsimp only [f,r] at all
  rwa [Nat.mod_add_div] at all

end SunBand

namespace SunBand
open scoped fwdDiff

-- This small witness table is checked against the coin recurrence before use.
private def smallValues : Array (Array ℕ) := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  #[1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16,17,17,18,18,19,19,20,20,21,21,22,22,23,23,24,24,25,25,26,26,27,27,28,28,29,29,30,30,31,31,32,32,33,33,34,34,35,35,36,36,37,37,38,38,39,39,40,40,41,41,42,42,43,43,44,44,45,45,46,46,47,47,48,48,49,49,50,50,51,51,52,52,53,53,54,54,55,55,56,56,57,57,58,58,59,59,60,60,61,61,62,62,63,63,64,64,65,65,66,66,67,67,68,68,69,69,70,70,71,71,72,72,73,73,74,74,75,75,76,76,77,77,78,78,79,79,80,80,81,81,82,82,83,83,84,84,85,85,86,86,87,87,88,88,89,89,90,90],
  #[1,1,2,3,4,5,7,8,10,12,14,16,19,21,24,27,30,33,37,40,44,48,52,56,61,65,70,75,80,85,91,96,102,108,114,120,127,133,140,147,154,161,169,176,184,192,200,208,217,225,234,243,252,261,271,280,290,300,310,320,331,341,352,363,374,385,397,408,420,432,444,456,469,481,494,507,520,533,547,560,574,588,602,616,631,645,660,675,690,705,721,736,752,768,784,800,817,833,850,867,884,901,919,936,954,972,990,1008,1027,1045,1064,1083,1102,1121,1141,1160,1180,1200,1220,1240,1261,1281,1302,1323,1344,1365,1387,1408,1430,1452,1474,1496,1519,1541,1564,1587,1610,1633,1657,1680,1704,1728,1752,1776,1801,1825,1850,1875,1900,1925,1951,1976,2002,2028,2054,2080,2107,2133,2160,2187,2214,2241,2269,2296,2324,2352,2380,2408,2437,2465,2494,2523,2552,2581,2611,2640,2670,2700,2730,2760],
  #[1,1,2,3,5,6,9,11,15,18,23,27,34,39,47,54,64,72,84,94,108,120,136,150,169,185,206,225,249,270,297,321,351,378,411,441,478,511,551,588,632,672,720,764,816,864,920,972,1033,1089,1154,1215,1285,1350,1425,1495,1575,1650,1735,1815,1906,1991,2087,2178,2280,2376,2484,2586,2700,2808,2928,3042,3169,3289,3422,3549,3689,3822,3969,4109,4263,4410,4571,4725,4894,5055,5231,5400,5584,5760,5952,6136,6336,6528,6736,6936,7153,7361,7586,7803,8037,8262,8505,8739,8991,9234,9495,9747,10018,10279,10559,10830,11120,11400,11700,11990,12300,12600,12920,13230,13561,13881,14222,14553,14905,15246,15609,15961,16335,16698,17083,17457,17854,18239,18647,19044,19464,19872,20304,20724,21168,21600,22056,22500,22969,23425,23906,24375,24869,25350,25857,26351,26871,27378,27911,28431,28978,29511,30071,30618,31192,31752,32340,32914,33516,34104,34720,35322,35953,36569,37214,37845,38505,39150,39825,40485,41175,41850,42555,43245],
  #[1,1,2,3,5,7,10,13,18,23,30,37,47,57,70,84,101,119,141,164,192,221,255,291,333,377,427,480,540,603,674,748,831,918,1014,1115,1226,1342,1469,1602,1747,1898,2062,2233,2418,2611,2818,3034,3266,3507,3765,4033,4319,4616,4932,5260,5608,5969,6351,6747,7166,7599,8056,8529,9027,9542,10083,10642,11229,11835,12470,13125,13811,14518,15257,16019,16814,17633,18487,19366,20282,21224,22204,23212,24260,25337,26455,27604,28796,30020,31289,32591,33940,35324,36756,38225,39744,41301,42910,44559,46262,48006,49806,51649,53550,55496,57501,59553,61667,63829,66055,68331,70673,73067,75529,78045,80631,83273,85987,88759,91606,94512,97495,100540,103664,106852,110121,113456,116875,120362,123935,127578,131310,135114,139009,142979,147042,151182,155418,159733,164147,168642,173238,177918,182702,187572,192548,197613,202787,208052,213429,218899,224484,230165,235963,241860,247877,253995,260236,266581,273052,279629,286335,293150,300097,307156,314349,321657,329103,336666,344370,352194,360162,368253,376491,384855,393369,402012,410808,419736] ]
private def smallTable (k : Fin 6) (n : Fin 180) : ℕ := (smallValues[k.val]!)[n.val]!
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem small_agrees : agrees smallTable := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem base_one_two (n : ℕ) : 0 ≤ (fun _ : ℤ => 0) n + (1) * row 2 1 n := by
  apply compare_local smallTable small_agrees 2 1 0 2 (by decide) (by decide) (by decide)
    (by decide) (fun _ : ℤ => 0) (1) _ _ _ n
  · intro r
    funext t
    simp [fwdDiff]
  · intro r
    apply row_sample_degree 2 1 2 0 r (by decide)
    apply first_degree 2 2 (by decide)
    intro a h ha
    interval_cases a <;> decide
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem base_one_three (n : ℕ) : 0 ≤ (fun n : ℤ => 6-n) n + (6) * row 3 1 n := by
  apply compare_local smallTable small_agrees 3 1 1 6 (by decide) (by decide) (by decide)
    (by decide) (fun n : ℤ => 6-n) (6) _ _ _ n
  · intro r
    funext t
    simp [fwdDiff]; ring
  · intro r
    apply row_sample_degree 3 1 6 1 r (by decide)
    apply first_degree 3 6 (by decide)
    intro a h ha
    interval_cases a <;> decide
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem base_two_three (n : ℕ) : 0 ≤ (fun _ : ℤ => 1) n + (-1) * row 3 2 n := by
  apply compare_local smallTable small_agrees 3 2 0 6 (by decide) (by decide) (by decide)
    (by decide) (fun _ : ℤ => 1) (-1) _ _ _ n
  · intro r
    funext t
    simp [fwdDiff]
  · intro r
    apply row_sample_degree 3 2 6 0 r (by decide)
    apply second_degree 3 6 (by decide)
    intro a h ha
    interval_cases a <;> decide
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem base_two_four (n : ℕ) : 0 ≤ (fun n : ℤ => n+64) n + (-1) * row 4 2 n := by
  apply compare_local smallTable small_agrees 4 2 1 12 (by decide) (by decide) (by decide)
    (by decide) (fun n : ℤ => n+64) (-1) _ _ _ n
  · intro r
    funext t
    simp [fwdDiff]; ring
  · intro r
    apply row_sample_degree 4 2 12 1 r (by decide)
    apply second_degree 4 12 (by decide)
    intro a h ha
    interval_cases a <;> decide
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem base_two_five (n : ℕ) : 0 ≤ (fun n : ℤ => (n+64)^2) n + (-240) * row 5 2 n := by
  apply compare_local smallTable small_agrees 5 2 2 60 (by decide) (by decide) (by decide)
    (by decide) (fun n : ℤ => (n+64)^2) (-240) _ _ _ n
  · intro r
    funext t
    simp [fwdDiff]; ring
  · intro r
    apply row_sample_degree 5 2 60 2 r (by decide)
    apply second_degree 5 60 (by decide)
    intro a h ha
    interval_cases a <;> decide
  · decide +kernel

end SunBand

namespace SunBand

def scale (k d : ℕ) : ℝ := k.factorial * d.factorial

theorem scale_pos (k d : ℕ) : 0 < scale k d := by
  unfold scale
  positivity

theorem scale_step (k d : ℕ) :
    scale (k+1) (d+1) = ((k:ℝ)+1)*((d:ℝ)+1)*scale k d := by
  simp only [scale,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

def Upper (k h d C : ℕ) : Prop := ∀ n : ℕ,
  scale k d * (row k h n : ℝ) ≤ ((n:ℝ)+C)^d

def Lower (k h d C : ℕ) : Prop := ∀ n : ℕ, C ≤ n →
  ((n:ℝ)-C)^d ≤ scale k d * (row k h n : ℝ)

theorem lift_upper (k h d C : ℕ) (hk : 1 ≤ k) (prev : Upper k h d C) :
    Upper (k+1) h (d+1) (C+(k+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let x : ℝ := n+C
    let y : ℝ := (k:ℝ)+1
    have hx : 0 ≤ x := by unfold x; positivity
    have hy : 0 ≤ y := by unfold y; positivity
    have old : scale (k+1) (d+1) * (row (k+1) h ((n:ℤ)-(k+1:ℕ)) : ℝ) ≤ x^(d+1) := by
      by_cases hn : k+1 ≤ n
      · have e : (n:ℤ)-(k+1:ℕ)=((n-(k+1):ℕ):ℤ) := by omega
        have e' : ((n-(k+1):ℕ):ℝ) + ((C+(k+1):ℕ):ℝ) = x := by
          dsimp [x]
          push_cast [hn]
          ring
        rw [e,←e']
        exact ih (n-(k+1)) (by omega)
      · rw [row_neg _ _ (by omega : (n:ℤ)-(k+1:ℕ)<0),Int.cast_zero,mul_zero]
        exact pow_nonneg hx _
    have hn := mul_le_mul_of_nonneg_left (prev n) (show 0≤ y*((d:ℝ)+1) by positivity)
    have slope := pow_add_mul_le_add_pow (a := x) (b := y) hx (by positivity) (d+1)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at slope
    rw [coin_rec k h hk,Int.cast_add,mul_add]
    calc
      _ ≤ x^(d+1) + (y*((d:ℝ)+1))*x^d := by
        apply add_le_add old
        rw [scale_step,mul_assoc]
        exact hn
      _ = x^(d+1) + ((d:ℝ)+1)*x^d*y := by ring
      _ ≤ (x+y)^(d+1) := slope
      _ = _ := by congr 1; dsimp [x,y]; push_cast; ring

theorem lift_lower (k h d C : ℕ) (hk : 1 ≤ k) (prev : Lower k h d C)
    (pos : ∀ n : ℤ, 0 ≤ row (k+1) h n) : Lower (k+1) h (d+1) C := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hC
    let x : ℝ := (n:ℝ)-C
    let y : ℝ := (k:ℝ)+1
    have hx : 0 ≤ x := by dsimp [x]; exact sub_nonneg.mpr (by exact_mod_cast hC)
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have extra : y*((d:ℝ)+1)*x^d ≤ scale (k+1) (d+1) * (row k h n : ℝ) := by
      rw [scale_step]
      calc
        _ ≤ (y*((d:ℝ)+1))*(scale k d * ↑(row k h n)) :=
          mul_le_mul_of_nonneg_left (prev n hC) (by positivity)
        _ = _ := by dsimp [y]; ring
    rw [coin_rec k h hk,Int.cast_add,mul_add]
    by_cases hn : C+(k+1) ≤ n
    · have hkn : k+1 ≤ n := by omega
      have e : (n:ℤ)-(k+1:ℕ)=((n-(k+1):ℕ):ℤ) := by omega
      have e' : ((n-(k+1):ℕ):ℝ) - C = x-y := by
        unfold x y
        push_cast [hkn]
        ring
      have old := ih (n-(k+1)) (by omega) (by omega)
      rw [e'] at old
      have hxy : y ≤ x := by dsimp [y,x]; exact_mod_cast (show (k:ℤ)+1 ≤ (n:ℤ)-C by omega)
      have slope := pow_add_mul_le_add_pow (a := x) (b := -y) hx (by linarith) (d+1)
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,←sub_eq_add_neg] at slope
      rw [e]
      calc
        _ ≤ (x-y)^(d+1) + y*((d:ℝ)+1)*x^d := by linarith only [slope]
        _ ≤ _ := add_le_add old extra
    · have hxy : x ≤ y := by dsimp [x,y]; exact_mod_cast (show (n:ℤ)-C ≤ (k:ℤ)+1 by omega)
      have hy' : x ≤ y*((d:ℝ)+1) :=
        hxy.trans (le_mul_of_one_le_right hy (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      have old : 0 ≤ scale (k+1) (d+1) * (row (k+1) h ((n:ℤ)-(k+1:ℕ)) : ℝ) :=
        mul_nonneg (scale_pos _ _).le (by exact_mod_cast pos _)
      calc
        _ = x*x^d := by change x^(d+1) = _; rw [pow_succ,mul_comm]
        _ ≤ y*((d:ℝ)+1)*x^d := mul_le_mul_of_nonneg_right hy' (pow_nonneg hx _)
        _ ≤ _ := by linarith only [old,extra]

end SunBand

namespace SunBand

theorem raw_nonneg (k : ℕ) (n : ℤ) : 0 ≤ row k 0 n := by
  unfold row excess
  split_ifs <;> positivity

private theorem lift_nonneg (k h : ℕ) (hk : 1 ≤ k) (prev : ∀ n : ℤ, 0 ≤ row k h n) :
    ∀ n : ℤ, 0 ≤ row (k+1) h n := by
  have nat (n : ℕ) : 0 ≤ row (k+1) h n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [coin_rec k h hk]
      apply add_nonneg _ (prev _)
      by_cases hn : k+1 ≤ n
      · rw [show (n:ℤ)-(k+1:ℕ) = ((n-(k+1):ℕ):ℤ) by omega]
        exact ih _ (by omega)
      · rw [row_neg _ _ (by omega : (n:ℤ)-(k+1:ℕ)<0)]
  intro n
  by_cases hn : 0 ≤ n
  · simpa [Int.toNat_of_nonneg hn] using nat n.toNat
  · rw [row_neg _ _ (by omega : n<0)]

theorem d1_nonneg (k : ℕ) (hk : 2 ≤ k) : ∀ n : ℤ, 0 ≤ row k 1 n := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n
    by_cases hn : 0 ≤ n
    · simpa [Int.toNat_of_nonneg hn] using base_one_two n.toNat
    · rw [row_neg _ _ (by omega : n<0)]
  | succ k hk ih => exact lift_nonneg k 1 (by omega) ih

theorem upper_weaken {k h d C E : ℕ} (bound : Upper k h d C) (hCE : C≤E) :
    Upper k h d E := by
  intro n
  apply (bound n).trans
  gcongr

theorem raw_upper (k : ℕ) (hk : 1 ≤ k) : Upper k 0 (k-1) (64+k^2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n
    rw [row_one _ (by positivity)]
    norm_num [scale]
  | succ k hk ih =>
    rw [Nat.add_sub_cancel,show k=(k-1)+1 by omega]
    rw [show k-1+1=k by omega]
    have h := lift_upper k 0 (k-1) (64+k^2) hk ih
    rw [Nat.sub_add_cancel hk] at h
    exact upper_weaken h (by nlinarith)

theorem raw_lower (k : ℕ) (hk : 1 ≤ k) : Lower k 0 (k-1) 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n _
    rw [row_one _ (by positivity)]
    norm_num [scale]
  | succ k hk ih =>
    have h := lift_lower k 0 (k-1) 0 hk ih (raw_nonneg _)
    simpa only [Nat.add_sub_cancel,Nat.sub_add_cancel hk] using h

theorem d1_lower (k : ℕ) (hk : 3 ≤ k) : Lower k 1 (k-2) 6 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    have h := base_one_three n
    norm_num [scale] at h ⊢
    exact_mod_cast (show (n:ℤ) ≤ 6*row 3 1 n+6 by linarith only [h])
  | succ k hk ih =>
    have h := lift_lower k 1 (k-2) 6 (by omega) ih (d1_nonneg _ (by omega))
    rwa [show k+1-2=k-2+1 by omega]

theorem d2_upper (k : ℕ) (hk : 5 ≤ k) : Upper k 2 (k-3) (64+k^2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply upper_weaken (C := 64) _ (by decide)
    intro n
    have h := base_two_five n
    norm_num [scale] at h ⊢
    exact_mod_cast (show 240*row 5 2 n ≤ ((n:ℤ)+64)^2 by linarith only [h])
  | succ k hk ih =>
    have h := lift_upper k 2 (k-3) (64+k^2) (by omega) ih
    rw [show k+1-3=k-3+1 by omega]
    exact upper_weaken h (by nlinarith)

end SunBand

namespace SunBand
open Finset

noncomputable def weight (r a : ℕ) : ℝ := 1 / ((a.factorial:ℝ)*(a+r).factorial)
noncomputable def w := weight 1
noncomputable def first (a : ℕ) : ℝ := a*w a
noncomputable def bend (a : ℕ) : ℝ := a*(a-1:ℕ)*w a

theorem wt_pos (r a : ℕ) : 0 < weight r a := by unfold weight; positivity

@[simp] theorem first_succ (a : ℕ) : first (a+1) = weight 2 a := by
  unfold first w weight
  rw [Nat.factorial_succ a]
  push_cast
  field_simp

@[simp] theorem bend_two (a : ℕ) : bend (a+2) = weight 3 a := by
  unfold bend w weight
  rw [show a+2-1=a+1 by omega, Nat.factorial_succ (a+1),Nat.factorial_succ a]
  push_cast
  field_simp
  ring

private theorem convolution (m r s : ℕ) :
    ((m.factorial:ℝ)*(m+r+s).factorial) *
      (∑ a ∈ range (m+1), weight r a * weight s (m-a)) =
      ((m+(m+r+s)).choose (m+s) : ℝ) := by
  have pair (a : ℕ) (ha : a ≤ m) :
      ((m.factorial:ℝ)*(m+r+s).factorial)*(weight r a*weight s (m-a)) =
        (m.choose a : ℝ)*((m+r+s).choose (m+s-a) : ℝ) := by
    let n := m+r+s
    have h1 := Nat.choose_mul_factorial_mul_factorial ha
    have hk : a+r ≤ n := by dsimp [n]; omega
    have h2 := Nat.choose_mul_factorial_mul_factorial hk
    have he : n-(a+r)=m-a+s := by dsimp [n]; omega
    have he' : n-(a+r)=m+s-a := by dsimp [n]; omega
    rw [he] at h2
    have h1' : (m.choose a:ℝ)*a.factorial*(m-a).factorial = m.factorial := by exact_mod_cast h1
    have h2' : (n.choose (a+r):ℝ)*(a+r).factorial*(m-a+s).factorial = n.factorial := by exact_mod_cast h2
    change ((m.factorial:ℝ)*n.factorial)*(weight r a*weight s (m-a)) =
      (m.choose a:ℝ)*(n.choose (m+s-a):ℝ)
    rw [←he', Nat.choose_symm hk, ←h1',←h2']
    unfold weight
    field_simp
  rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ range (m+1), (m.choose a : ℝ)*((m+r+s).choose (m+s-a) : ℝ) := by
      apply sum_congr rfl
      intro a ha
      exact pair a (by have := mem_range.mp ha; omega)
    _ = ↑(∑ a ∈ range (m+s+1), m.choose a*(m+r+s).choose (m+s-a)) := by
      push_cast
      apply sum_subset (range_mono (by omega))
      intro a _ ha
      rw [mem_range] at ha
      rw [Nat.choose_eq_zero_of_lt (by omega : m<a),Nat.cast_zero,zero_mul]
    _ = _ := by
      rw [Nat.add_choose_eq m (m+r+s) (m+s),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.choose a*(m+r+s).choose b)]

noncomputable def massF (i : ℕ) : ℝ := ∑ a ∈ range (i+1), first a * first (i-a)
noncomputable def massG (i : ℕ) : ℝ := ∑ a ∈ range (i+1), bend a * w (i-a)

private theorem massF_shift (m : ℕ) : massF (m+2) =
    ∑ a ∈ range (m+1), weight 2 a * weight 2 (m-a) := by
  unfold massF
  rw [sum_range_succ',sum_range_succ]
  simp only [first_succ,Nat.sub_self]
  have h0 : first 0 = 0 := by simp [first]
  rw [h0,mul_zero,zero_mul,add_zero,add_zero]
  apply sum_congr rfl
  intro a ha
  have h := mem_range.mp ha
  rw [show m+2-(a+1)=(m-a)+1 by omega,first_succ]

private theorem massG_shift (m : ℕ) : massG (m+2) =
    ∑ a ∈ range (m+1), weight 3 a * weight 1 (m-a) := by
  unfold massG
  rw [sum_range_succ',sum_range_succ']
  simp only [bend_two,Nat.add_sub_add_right,show bend 0=0 by simp [bend],
    show bend 1=0 by simp [bend],zero_mul,add_zero,w]

/-- Smooth positive and negative contributions have exactly the ratio
(i+1) to i. This is the adjacent-binomial form of the smooth moment. -/
theorem smooth_margin (i : ℕ) (hi : 2 ≤ i) :
    ((i:ℝ)+1)*massG i = i*massF i := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hi
  have eq : i=m+2 := by omega
  clear hm
  subst i
  rw [massF_shift,massG_shift]
  have hf := convolution m 2 2
  have hg := convolution m 3 1
  have factors : m+3+1=m+2+2 := by omega
  rw [factors] at hg
  have bc := Nat.choose_succ_right_eq (m+(m+2+2)) (m+1)
  rw [show m+(m+2+2)-(m+1)=m+3 by omega] at bc
  have bcr : (((m+(m+2+2)).choose (m+2):ℕ):ℝ)*(m+2)=
    (((m+(m+2+2)).choose (m+1):ℕ):ℝ)*(m+3) := by exact_mod_cast bc
  have pos : 0 < (m.factorial:ℝ)*(m+2+2).factorial := by positivity
  apply mul_left_cancel₀ (ne_of_gt pos)
  push_cast
  rw [←hf,←hg] at bcr
  linarith only [bcr]

end SunBand

namespace SunBand
open scoped fwdDiff

noncomputable def wave (a h t : ℕ) : ℝ := (Δ_[1] ^[h] (A (a+1)) t : ℤ)
def width (i : ℕ) : ℕ := 80+(i+2)^2
noncomputable def L (i m : ℕ) : ℝ := (m:ℝ)-width i
noncomputable def U (i m : ℕ) : ℝ := (m:ℝ)+width i

theorem at_row (a h t : ℕ) (ht : a ≤ t+h) :
    wave a h t = (row (a+1) h ((t+h-a:ℕ):ℤ) : ℝ) := by
  unfold wave
  rw [row_shift (a+1) h t _ (by omega)]

theorem raw_scale (a : ℕ) : w a = 1/scale (a+1) a := by
  simp [w,weight,scale,mul_comm]

theorem first_scale (a : ℕ) (ha : 1 ≤ a) : first a = 1/scale (a+1) (a-1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  rw [first_succ]
  simp [weight,scale,mul_comm]

theorem bend_scale (a : ℕ) (ha : 2 ≤ a) : bend a = 1/scale (a+1) (a-2) := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha
  have he : a=b+2 := by omega
  rw [he,bend_two]
  simp [weight,scale,mul_comm]

private theorem upper_prod {a b c : ℝ} (hp : 0<c) (h : c*a ≤ b) : a ≤ 1/c*b := by
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
  exact h

private theorem lower_prod {a b c : ℝ} (hp : 0<c) (h : b ≤ c*a) : 1/c*b ≤ a := by
  rw [one_div,←div_eq_inv_mul,div_le_iff₀ hp,mul_comm]
  exact h

theorem width_size (i : ℕ) : i+10 ≤ width i := by unfold width; nlinarith

theorem raw_up (i m a : ℕ) (ha : a ≤ i) (hm : width i ≤ m) :
    wave a 0 (m+1) ≤ w a * U i m ^ a := by
  have sz := width_size i
  rw [at_row _ _ _ (by omega),raw_scale]
  apply upper_prod (scale_pos _ _)
  have h := raw_upper (a+1) (by omega) (m+1+0-a)
  rw [Nat.add_sub_cancel] at h
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold U width
  exact_mod_cast (show m+1+0-a+(64+(a+1)^2) ≤ m+(80+(i+2)^2) by
    have hsq := Nat.pow_le_pow_left (show a+1 ≤ i+2 by omega) 2
    omega)

theorem raw_lo (i m a : ℕ) (ha : a ≤ i) (hm : width i ≤ m) :
    w a * L i m ^ a ≤ wave a 0 (m+1) := by
  have sz := width_size i
  rw [at_row _ _ _ (by omega),raw_scale]
  apply lower_prod (scale_pos _ _)
  have h := raw_lower (a+1) (by omega) (m+1+0-a) (Nat.zero_le _)
  rw [Nat.add_sub_cancel,Nat.cast_zero,sub_zero] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hm))
  change (m:ℝ)-width i ≤ _
  exact_mod_cast (show (m:ℤ)-(width i:ℤ) ≤ (m+1+0-a:ℕ) by omega)

theorem first_lo (i m a c : ℕ) (ha : a ≤ i) (h2 : 2 ≤ a) (hc : c ≤ 1) (hm : width i ≤ m) :
    first a * L i m ^ (a-1) ≤ wave a 1 (m+c) := by
  have sz := width_size i
  rw [at_row _ _ _ (by omega),first_scale a (by omega)]
  apply lower_prod (scale_pos _ _)
  have h := d1_lower (a+1) (by omega) (m+c+1-a) (by omega)
  rw [show a+1-2=a-1 by omega] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hm))
  change (m:ℝ)-width i ≤ _
  exact_mod_cast (show (m:ℤ)-(width i:ℤ) ≤ ((m+c+1-a:ℕ):ℤ)-6 by omega)

theorem bend_up (i m a : ℕ) (ha : a ≤ i) (h4 : 4 ≤ a) (hm : width i ≤ m) :
    wave a 2 m ≤ bend a * U i m ^ (a-2) := by
  have sz := width_size i
  rw [at_row _ _ _ (by omega),bend_scale a (by omega)]
  apply upper_prod (scale_pos _ _)
  have h := d2_upper (a+1) (by omega) (m+2-a)
  rw [show a+1-3=a-2 by omega] at h
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold U width
  exact_mod_cast (show m+2-a+(64+(a+1)^2) ≤ m+(80+(i+2)^2) by
    have hsq := Nat.pow_le_pow_left (show a+1 ≤ i+2 by omega) 2
    omega)

theorem raw_pos (a t : ℕ) : 0 ≤ wave a 0 t := by
  change 0 ≤ ((OMA.S_mo_479342.pnk (t+1) (a+1):ℕ):ℝ)
  positivity

theorem first_pos (a t : ℕ) (ha : a ≤ t+1) : 0 ≤ wave a 1 t := by
  cases a with
  | zero => simp [wave,fwdDiff,A_one]
  | succ a =>
    rw [at_row _ _ _ ha]
    exact_mod_cast d1_nonneg (a+1+1) (by omega) _

theorem small_bend_three (m : ℕ) : wave 2 2 m ≤ 1 := by
  rw [at_row _ _ _ (by omega)]
  have h := base_two_three (m+2-2)
  exact_mod_cast (show row 3 2 (m+2-2:ℕ) ≤ 1 by linarith only [h])

theorem small_bend_four (i m : ℕ) (hm : 1 ≤ m) : wave 3 2 m ≤ U i m := by
  rw [at_row _ _ _ (by omega)]
  have h := base_two_four (m+2-3)
  unfold U
  have hi := width_size i
  have hw : 64 ≤ width i := by unfold width; omega
  exact_mod_cast (show row 4 2 (m+2-3:ℕ) ≤ (m:ℤ)+width i by
    have : row 4 2 (m+2-3:ℕ) ≤ (m+2-3:ℕ)+64 := by linarith only [h]
    omega)

end SunBand

namespace SunBand

def charge (i : ℕ) : ℝ := ((i:ℝ)+1)*i + (i:ℝ)^2 + (i:ℝ)^4

theorem range_bounds (i m : ℕ) (hi : 2 ≤ i) (hm : 256*(i+2)^4 ≤ m) :
    width i ≤ m ∧ 0 < U i m ∧
      ((i:ℝ)+1)*((i-2:ℕ):ℝ)*(U i m-L i m) ≤ U i m ∧
      2*((i-1:ℕ):ℝ)*(U i m-L i m) ≤ U i m ∧ 2*charge i < U i m := by
  have hr : 256*((i:ℝ)+2)^4 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 := Nat.cast_nonneg (α := ℝ) i
  have h2 := pow_nonneg h0 2
  have h3 := pow_nonneg h0 3
  have h4 := pow_nonneg h0 4
  have hw : width i ≤ m := by
    unfold width
    exact_mod_cast (show 80+((i:ℝ)+2)^2 ≤ (m:ℝ) by nlinarith only [hr,h0,h2,h3,h4])
  refine ⟨hw,?_,?_,?_,?_⟩
  · unfold U width
    positivity
  all_goals
    dsimp only [U,L,width,charge]
    push_cast [show 1 ≤ i by omega,hi]
    nlinarith only [hr,h0,h2,h3,h4]

private theorem ratio_pow (x y q : ℝ) (d : ℕ) (hx : 0 ≤ x) (hy : 0 < y)
    (hq : 0 ≤ q) (h : q*(d:ℝ)*(y-x) ≤ y) :
    (q-1)*y^d ≤ q*x^d := by
  have rn : -2 ≤ (x-y)/y := by rw [le_div_iff₀ hy]; linarith
  have br := one_add_mul_le_pow rn d
  have base : 1+(x-y)/y=x/y := by field_simp; ring
  rw [base] at br
  have qbr := mul_le_mul_of_nonneg_left br hq
  have loss : -1 ≤ q*(d:ℝ)*(x-y)/y := by rw [le_div_iff₀ hy]; linarith only [h]
  rw [div_eq_mul_inv] at loss qbr
  have goal : q-1 ≤ q*(x/y)^d := by linarith only [qbr,loss]
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (pow_pos hy _)] at goal
  exact goal

theorem bulk_margin (i m : ℕ) (hi : 2 ≤ i) (hm : 256*(i+2)^4 ≤ m) :
    U i m ^ (i-2) * massG i ≤ L i m ^ (i-2) * massF i := by
  obtain ⟨hw,hu,h,_,_⟩ := range_bounds i m hi hm
  have hl : 0 ≤ L i m := sub_nonneg.mpr (by exact_mod_cast hw)
  have hp := ratio_pow _ _ ((i:ℝ)+1) (i-2) hl hu (by positivity) h
  have hf : 0 ≤ massF i := by
    unfold massF first
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (mul_nonneg (by positivity) (wt_pos 1 a).le)
      (mul_nonneg (by positivity) (wt_pos 1 (i-a)).le)
  apply le_of_mul_le_mul_left (a := (i:ℝ)+1) _ (by positivity)
  calc
    _ = (U i m ^ (i-2))*(((i:ℝ)+1)*massG i) := by ring
    _ = ((i:ℝ)+1-1)*U i m ^ (i-2)*massF i := by rw [smooth_margin i hi]; ring
    _ ≤ (((i:ℝ)+1)*L i m ^ (i-2))*massF i := mul_le_mul_of_nonneg_right hp hf
    _ = _ := by ring

theorem parity_margin (i m : ℕ) (hi : 2 ≤ i) (hm : 256*(i+2)^4 ≤ m) :
    charge i * (w (i-1) * U i m ^ (i-2)) < wave (i-1) 0 (m+1) := by
  obtain ⟨hw,hu,_,h,hc⟩ := range_bounds i m hi hm
  have hl : 0 ≤ L i m := sub_nonneg.mpr (by exact_mod_cast hw)
  have hp := ratio_pow _ _ 2 (i-1) hl hu (by norm_num) h
  norm_num at hp
  have hp' : U i m ^ (i-2) * U i m ≤ 2 * L i m ^ (i-1) := by
    rwa [←pow_succ,show i-2+1=i-1 by omega]
  have hx := mul_lt_mul_of_pos_right hc (pow_pos hu (i-2))
  have strict : charge i * U i m ^ (i-2) < L i m ^ (i-1) := by linarith only [hp',hx]
  calc
    _ = w (i-1) * (charge i * U i m ^ (i-2)) := by ring
    _ < _ := mul_lt_mul_of_pos_left strict (wt_pos 1 _)
    _ ≤ _ := raw_lo i m (i-1) (by omega) hw

end SunBand

namespace SunBand

noncomputable def errorUnit (i m : ℕ) : ℝ := w (i-1) * U i m ^ (i-2)

private theorem nonnegF (a : ℕ) : 0 ≤ first a :=
  mul_nonneg (Nat.cast_nonneg _) (wt_pos 1 _).le

private theorem nonnegG (a : ℕ) : 0 ≤ bend a :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (wt_pos 1 _).le

theorem weight_step (a : ℕ) : w a = ((a:ℝ)+1)*((a:ℝ)+2)*w (a+1) := by
  unfold w weight
  rw [Nat.factorial_succ (a+1),Nat.factorial_succ a]
  push_cast
  field_simp
  ring

theorem weight_one (i : ℕ) (hi : 2 ≤ i) : w (i-2) ≤ (i:ℝ)^2*w (i-1) := by
  rw [weight_step (i-2),show i-2+1=i-1 by omega]
  apply mul_le_mul_of_nonneg_right _ (wt_pos 1 _).le
  push_cast [hi]
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem weight_two (i : ℕ) (hi : 3 ≤ i) : w (i-3) ≤ (i:ℝ)^4*w (i-1) := by
  have h1 := weight_one (i-1) (by omega)
  rw [show i-1-2=i-3 by omega,show i-1-1=i-2 by omega] at h1
  calc
    _ ≤ ((i-1:ℕ):ℝ)^2 * w (i-2) := h1
    _ ≤ (i:ℝ)^2 *((i:ℝ)^2*w (i-1)) := by
      apply mul_le_mul _ (weight_one i (by omega)) (wt_pos 1 _).le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le i 1) _
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem first_product (i m a b : ℕ) (hab : a+b=i) (hi : 2 ≤ i) (hw : width i ≤ m) :
    first a*first b*L i m^(i-2) ≤
      wave a 1 m*wave b 1 (m+1) + (i:ℝ)*errorUnit i m := by
  have sz := width_size i
  have hl : 0 ≤ L i m := sub_nonneg.mpr (by exact_mod_cast hw)
  have hu : 0 ≤ U i m := by dsimp [U]; positivity
  have le : L i m ≤ U i m := by dsimp [L,U]; linarith [Nat.cast_nonneg (α := ℝ) (width i)]
  have actual := mul_nonneg (first_pos a m (by omega)) (first_pos b (m+1) (by omega))
  have cost : 0 ≤ (i:ℝ)*errorUnit i m := by
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (wt_pos 1 _).le (pow_nonneg hu _))
  have miss : first 1*first (i-1)*L i m^(i-2) ≤ (i:ℝ)*errorUnit i m := by
    have h : first 1 ≤ 1 := by norm_num [first,w,weight,Nat.factorial]
    have t : first 1*first (i-1) ≤ (i:ℝ)*w (i-1) := by
      calc
        _ ≤ 1*first (i-1) := mul_le_mul_of_nonneg_right h (nonnegF _)
        _ ≤ _ := by rw [one_mul,first]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1) (wt_pos 1 _).le
    calc
      _ ≤ ((i:ℝ)*w (i-1))*U i m^(i-2) := mul_le_mul t
        (pow_le_pow_left₀ hl le _) (pow_nonneg hl _)
        (mul_nonneg (Nat.cast_nonneg _) (wt_pos 1 _).le)
      _ = _ := by unfold errorUnit; ring
  have f0 : first 0 = 0 := by simp [first]
  by_cases z : a=0 ∨ b=0
  · rcases z with rfl|rfl <;> simpa only [f0,zero_mul,mul_zero] using add_nonneg actual cost
  by_cases one : a=1 ∨ b=1
  · rcases one with rfl|rfl
    · apply le_trans _ (le_add_of_nonneg_left actual)
      simpa only [show b=i-1 by omega] using miss
    · apply le_trans _ (le_add_of_nonneg_left actual)
      rw [show a=i-1 by omega,mul_comm (first (i-1)) (first 1)]
      exact miss
  have h1 := first_lo i m a 0 (by omega) (by omega) (by omega) hw
  have h2 := first_lo i m b 1 (by omega) (by omega) (by omega) hw
  rw [Nat.add_zero] at h1
  apply le_trans _ (le_add_of_nonneg_right cost)
  calc
    _ = (first a * L i m^(a-1))*(first b*L i m^(b-1)) := by
      rw [show i-2=(a-1)+(b-1) by omega,pow_add]
      ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (nonnegF _) (pow_nonneg hl _)) (first_pos a m (by omega))


/-- The two exceptional curvatures have sparse costs. At even middle
indices the two-part row instead gives a full copy of the i-part count. -/
theorem curvature_product (i m a b : ℕ) (hab : a+b=i) (hi : 2 ≤ i) (hm : Even m)
    (hw : width i ≤ m) :
    wave a 2 m * wave b 0 (m+1) +
      (if a=1 then wave (i-1) 0 (m+1) else 0) ≤
    bend a*w b * U i m^(i-2) +
      (if a=2 then (i:ℝ)^2 * errorUnit i m else 0) +
      (if a=3 then (i:ℝ)^4 * errorUnit i m else 0) := by
  have sz := width_size i
  have hu : 0 ≤ U i m := by dsimp [U]; positivity
  have raw := raw_up i m b (by omega) hw
  have smooth : 0 ≤ bend a*w b*U i m^(i-2) :=
    mul_nonneg (mul_nonneg (nonnegG _) (wt_pos 1 _).le) (pow_nonneg hu _)
  by_cases z : a=0
  · subst a
    have e : wave 0 2 m = 0 := by simp [wave,fwdDiff,A_one]
    simpa only [e,zero_mul,if_neg (by decide : (0:ℕ)≠1),if_neg (by decide : (0:ℕ)≠2),
      if_neg (by decide : (0:ℕ)≠3),add_zero] using smooth
  by_cases one : a=1
  · subst a
    obtain ⟨r,hr⟩ := hm
    have e : wave 1 2 m = -1 := by
      unfold wave
      rw [show m=2*r by omega,even_second_two]
      norm_num
    have hb : b=i-1 := by omega
    rw [e,hb,if_pos rfl,if_neg (by decide : (1:ℕ)≠2),if_neg (by decide : (1:ℕ)≠3)]
    simp only [neg_one_mul,neg_add_cancel,add_zero]
    simpa only [hb] using smooth
  rw [if_neg one,add_zero]
  by_cases two : a=2
  · subst a
    rw [if_pos rfl,if_neg (by decide : (2:ℕ)≠3),add_zero]
    apply le_trans _ (le_add_of_nonneg_left smooth)
    have wbound : w b ≤ (i:ℝ)^2*w (i-1) := by rw [show b=i-2 by omega]; exact weight_one i hi
    calc
      _ ≤ 1*wave b 0 (m+1) := mul_le_mul_of_nonneg_right (small_bend_three m) (raw_pos ..)
      _ ≤ w b * U i m^(i-2) := by simpa only [one_mul,show i-2=b by omega] using raw
      _ ≤ ((i:ℝ)^2*w (i-1))*U i m^(i-2) := mul_le_mul_of_nonneg_right wbound (pow_nonneg hu _)
      _ = _ := by unfold errorUnit; ring
  rw [if_neg two,add_zero]
  by_cases three : a=3
  · subst a
    rw [if_pos rfl]
    apply le_trans _ (le_add_of_nonneg_left smooth)
    have wbound : w b ≤ (i:ℝ)^4*w (i-1) := by rw [show b=i-3 by omega]; exact weight_two i (by omega)
    calc
      _ ≤ U i m*wave b 0 (m+1) := mul_le_mul_of_nonneg_right (small_bend_four i m (by omega)) (raw_pos ..)
      _ ≤ U i m*(w b *U i m^b) := mul_le_mul_of_nonneg_left raw hu
      _ = w b*U i m^(i-2) := by rw [show i-2=b+1 by omega,pow_succ]; ring
      _ ≤ ((i:ℝ)^4*w (i-1))*U i m^(i-2) := mul_le_mul_of_nonneg_right wbound (pow_nonneg hu _)
      _ = _ := by unfold errorUnit; ring
  rw [if_neg three,add_zero]
  calc
    _ ≤ (bend a*U i m^(a-2))*wave b 0 (m+1) :=
      mul_le_mul_of_nonneg_right (bend_up i m a (by omega) (by omega) hw) (raw_pos ..)
    _ ≤ (bend a*U i m^(a-2))*(w b * U i m^b) :=
      mul_le_mul_of_nonneg_left raw (mul_nonneg (nonnegG _) (pow_nonneg hu _))
    _ = _ := by rw [show i-2=(a-2)+b by omega,pow_add]; ring

end SunBand

namespace SunBand
open Finset
open scoped fwdDiff

/-- The positive band follows from the real-variable bounds for the three
partition differences and the exact smooth mass identity. -/
theorem quartic_gap (i m : ℕ) (hi : 2 ≤ i) (hm : 256*(i+2)^4 ≤ m) (ev : Even m) :
    0 < gap m i := by
  classical
  let T := range (i+1)
  let X := ∑ a ∈ T, wave a 1 m * wave (i-a) 1 (m+1)
  let Y := ∑ a ∈ T, wave a 2 m * wave (i-a) 0 (m+1)
  have split : (gap m i : ℝ) = X-Y := by
    dsimp only [X,Y,T,wave]
    exact_mod_cast split_gap m i
  have hw := (range_bounds i m hi hm).1
  have hF := sum_le_sum (s := T) (fun a ha => first_product i m a (i-a)
    (Nat.add_sub_of_le (by have := mem_range.mp ha; omega)) hi hw)
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,card_range,
    nsmul_eq_mul,T] at hF
  change massF i * L i m^(i-2) ≤ X + ((i+1:ℕ):ℝ)*(i:ℝ)*errorUnit i m at hF
  have sparse (j : ℕ) (x : ℝ) : (∑ a ∈ T, if a=j then x else 0) = if j < i+1 then x else 0 := by
    simp [T]
  have hG := sum_le_sum (s := T) (fun a ha => curvature_product i m a (i-a)
    (Nat.add_sub_of_le (by have := mem_range.mp ha; omega)) hi ev hw)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,sparse,
    if_pos (by omega : 1 < i+1),if_pos (by omega : 2 < i+1)] at hG
  change Y + wave (i-1) 0 (m+1) ≤ massG i * U i m ^ (i-2) +
    (i:ℝ)^2*errorUnit i m + (if 3 < i+1 then (i:ℝ)^4*errorUnit i m else 0) at hG
  have cpos : 0 ≤ (i:ℝ)^4*errorUnit i m := by
    unfold errorUnit
    exact mul_nonneg (by positivity) (mul_nonneg (wt_pos 1 _).le
      (pow_nonneg (range_bounds i m hi hm).2.1.le _))
  have err : (if 3 < i+1 then (i:ℝ)^4*errorUnit i m else 0) ≤ (i:ℝ)^4*errorUnit i m := by
    split_ifs <;> first | rfl | exact cpos
  have bulk := bulk_margin i m hi hm
  have parityWins := parity_margin i m hi hm
  change charge i * errorUnit i m < _ at parityWins
  unfold charge at parityWins
  push_cast at hF
  have result : (0:ℝ) < ↑(gap m i) := by linarith only [split,hF,hG,err,bulk,parityWins]
  exact_mod_cast result

/-- Every positive degree is strictly positive at any even middle M
with M ≥ 2 + 256(i+2)^4. -/
theorem quartic_even (i n : ℕ) (hi : 1 ≤ i) (hm : 2+256*(i+2)^4 ≤ 2*n) :
    0 < det i n := by
  have hn : 1 ≤ n := by omega
  let m := 2*n-2
  have even : Even m := ⟨n-1,by dsimp [m]; omega⟩
  have g : 0 < gap m i := by
    by_cases h : 2 ≤ i
    · exact quartic_gap i m h (by dsimp [m]; omega) even
    · obtain rfl : i=1 := by omega
      have e := top_gap 1 (n-1) 1 (by decide) (by decide)
        (fun k hk h => by interval_cases k <;> decide) 0
      simpa only [Nat.sub_self,Function.iterate_zero, id_eq,mul_zero,add_zero,
        show 2*(n-1)=m by dsimp [m]; omega] using e
  have e : m+2 = 2*n := by dsimp [m]; omega
  have a : m+1 = 2*n-1 := by omega
  have b : m+3 = 2*n+1 := by omega
  simpa only [gap,det,e,a,b] using g

/-- The first open test in the three-way reduction of the lower range. -/
theorem low_band : OMA.R_mo_479342_R1_H1_R1.H1 := by
  rw [band_iff]
  intro i hi n hn
  apply (quartic_even i n hi _).le
  have hbase : 1 ≤ (i+2)^4 := Nat.succ_le_of_lt (by positivity)
  have h12 : (i+2)^4 ≤ (i+2)^12 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end SunBand

theorem OMA.solution : OMA.R_mo_479342_R1_H1_R1.H1 := SunBand.low_band
