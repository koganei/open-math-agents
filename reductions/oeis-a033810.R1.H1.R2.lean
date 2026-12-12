import OMAReductions.R_oeis_a033810_R1

/-!
# Two-sided local test for the birthday conjecture

For n ≥ 1000 let h = 1 / sqrt (2 n log 2), B be Brink's four-term expression,
and Y = B + C h³ + D h⁴ with C and D as in the theorem true_threshold.
The actual first headcount a n at which a collision has probability at least
one half lies strictly above Y − h⁵/5 and at most at the ceiling of Y + h⁵/5.

Thus the remaining conjecture requires a purely arithmetic exclusion of any
integer in [B,Y − h⁵/5]. A hit there would actually disprove the conjecture.
The only remaining factorial comparisons are in (Y − h⁵/5,Y + h⁵/5).
Both conditions are necessary as well as sufficient.

Sources
* D. Brink, A (probably) exact solution to the Birthday Problem, Ramanujan J.
  28 (2012), 223–238, and https://oeis.org/A033810.
* The earlier jiyongparkphysics reduction in PR 182376 treats the one-sided
  gap h³/50 and uses the first six moments. Its two factorial conversion
  lemmas are credited below. The present calculation keeps both signs and
  two further explicit terms in the threshold with a uniform fifth-power
  error. See also the inverse estimates in desk note 949944.
-/

namespace OMA.R_oeis_a033810_R1_H1_R2
open Finset OMA.S_oeis_a033810

/- Power sums and a one-sided control of the seventh and later logarithm terms. -/
set_option maxHeartbeats 1200000 in
lemma faulhaber (k : ℕ) (D : ℝ) :
    ∑ i ∈ range k, (((i:ℝ)*D)^1/1 + ((i:ℝ)*D)^2/2 + ((i:ℝ)*D)^3/3 + ((i:ℝ)*D)^4/4 + ((i:ℝ)*D)^5/5 + ((i:ℝ)*D)^6/6) =
      D^1 * ((k:ℝ)^2/2 - (k:ℝ)/2) +
      D^2 * ((k:ℝ)^3/6 - (k:ℝ)^2/4 + (k:ℝ)/12) +
      D^3 * ((k:ℝ)^4/12 - (k:ℝ)^3/6 + (k:ℝ)^2/12) +
      D^4 * ((k:ℝ)^5/20 - (k:ℝ)^4/8 + (k:ℝ)^3/12 - (k:ℝ)/120) +
      D^5 * ((k:ℝ)^6/30 - (k:ℝ)^5/10 + (k:ℝ)^4/12 - (k:ℝ)^2/60) +
      D^6 * ((k:ℝ)^7/42 - (k:ℝ)^6/12 + (k:ℝ)^5/12 - (k:ℝ)^3/36 + (k:ℝ)/252) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

set_option maxHeartbeats 1500000 in
lemma faulhaber_mono {x y D : ℝ} (hd : 0 ≤ D) (hx : 2 ≤ x) (hxy : x ≤ y) :
    D^1 * (x^2/2 - x/2) +
      D^2 * (x^3/6 - x^2/4 + x/12) +
      D^3 * (x^4/12 - x^3/6 + x^2/12) +
      D^4 * (x^5/20 - x^4/8 + x^3/12 - x/120) +
      D^5 * (x^6/30 - x^5/10 + x^4/12 - x^2/60) +
      D^6 * (x^7/42 - x^6/12 + x^5/12 - x^3/36 + x/252) ≤
      D^1 * (y^2/2 - y/2) +
      D^2 * (y^3/6 - y^2/4 + y/12) +
      D^3 * (y^4/12 - y^3/6 + y^2/12) +
      D^4 * (y^5/20 - y^4/8 + y^3/12 - y/120) +
      D^5 * (y^6/30 - y^5/10 + y^4/12 - y^2/60) +
      D^6 * (y^7/42 - y^6/12 + y^5/12 - y^3/36 + y/252) := by
  have hx' : 0 ≤ x-2 := by linarith
  have hy' : 0 ≤ y-2 := by linarith
  have hxy' : x-2 ≤ y-2 := by linarith
  calc
    _ = D^1 * ((x-2)^2/2 + 3*(x-2)/2 + 1) +
        D^2 * ((x-2)^3/6 + 3*(x-2)^2/4 + 13*(x-2)/12 + 1/2) +
        D^3 * ((x-2)^4/12 + (x-2)^3/2 + 13*(x-2)^2/12 + (x-2) + 1/3) +
        D^4 * ((x-2)^5/20 + 3*(x-2)^4/8 + 13*(x-2)^3/12 + 3*(x-2)^2/2 + 119*(x-2)/120 + 1/4) +
        D^5 * ((x-2)^6/30 + 3*(x-2)^5/10 + 13*(x-2)^4/12 + 2*(x-2)^3 + 119*(x-2)^2/60 + (x-2) + 1/5) +
        D^6 * ((x-2)^7/42 + (x-2)^6/4 + 13*(x-2)^5/12 + 5*(x-2)^4/2 + 119*(x-2)^3/36 + 5*(x-2)^2/2 + 253*(x-2)/252 + 1/6) := by ring
    _ ≤ D^1 * ((y-2)^2/2 + 3*(y-2)/2 + 1) +
        D^2 * ((y-2)^3/6 + 3*(y-2)^2/4 + 13*(y-2)/12 + 1/2) +
        D^3 * ((y-2)^4/12 + (y-2)^3/2 + 13*(y-2)^2/12 + (y-2) + 1/3) +
        D^4 * ((y-2)^5/20 + 3*(y-2)^4/8 + 13*(y-2)^3/12 + 3*(y-2)^2/2 + 119*(y-2)/120 + 1/4) +
        D^5 * ((y-2)^6/30 + 3*(y-2)^5/10 + 13*(y-2)^4/12 + 2*(y-2)^3 + 119*(y-2)^2/60 + (y-2) + 1/5) +
        D^6 * ((y-2)^7/42 + (y-2)^6/4 + 13*(y-2)^5/12 + 5*(y-2)^4/2 + 119*(y-2)^3/36 + 5*(y-2)^2/2 + 253*(y-2)/252 + 1/6) := by gcongr
    _ = _ := by ring

/-- A one-sided log bound with a remainder small enough for the sixth-order test. -/
lemma log_six {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/20) :
    let P := x^1/1 + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6
    P ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ P + x^7/5 := by
  dsimp only
  have hlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have t := Real.abs_log_sub_add_sum_range_le hlt 7
  rw [abs_of_nonneg hx] at t
  norm_num [Finset.sum_range_succ] at t
  have hu : x^8/(1-x) ≤ x^7/19 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hx 7)]
  have a := abs_le.mp (t.trans hu)
  constructor <;> linarith only [a.1, a.2, pow_nonneg hx 7]

lemma seventh_bound (k : ℕ) (D : ℝ) (hd : 0 ≤ D) :
    ∑ i ∈ range k, ((i:ℝ)*D)^7/5 ≤ (k:ℝ)^8 * D^7/40 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k:ℝ)^8 + 8*(k:ℝ)^7 ≤ ((k:ℝ)+1)^8 := by
      rw [← sub_nonneg]
      ring_nf
      positivity
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right h (pow_nonneg hd 7)]

/- Convert the analytic remainder into uniform bounds on the log survival probability. -/
lemma scale_product {k : ℕ} {h L : ℝ}
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hh : 0 < h ∧ h ≤ 1/37) (hk : (k : ℝ) ≤ 1/h+2) :
    (k:ℝ) * (2*L*h^2) ≤ 1/20 ∧
    (k:ℝ)^8 * (2*L*h^2)^7/40 ≤ 0.42*h^6 := by
  have hp := hh.1
  have hl : 0 < L := by linarith [hL.1]
  have hk' : (k:ℝ)*h ≤ 1.055 := by
    have ht := mul_le_mul_of_nonneg_right hk hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at ht
    linarith [hh.2]
  have hu : 2*L ≤ 1.4 := by linarith [hL.2]
  constructor
  · calc
      _ = ((k:ℝ)*h)*(2*L)*h := by ring
      _ ≤ 1.055*1.4*(1/37) := by gcongr; exact hh.2
      _ ≤ _ := by norm_num
  · calc
      _ = ((k:ℝ)*h)^8 * (2*L)^7/40 * h^6 := by ring
      _ ≤ (1.055:ℝ)^8 * 1.4^7/40 * h^6 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
lemma log_survival {n k : ℕ} {D : ℝ} (hn : 0 < n) (hD : 1/(n:ℝ)=D)
    (hd : 0 ≤ D) (hk : (k:ℝ)*D ≤ 1/20) :
    0 < pDistinct n k ∧
    D^1 * ((k:ℝ)^2/2 - (k:ℝ)/2) +
      D^2 * ((k:ℝ)^3/6 - (k:ℝ)^2/4 + (k:ℝ)/12) +
      D^3 * ((k:ℝ)^4/12 - (k:ℝ)^3/6 + (k:ℝ)^2/12) +
      D^4 * ((k:ℝ)^5/20 - (k:ℝ)^4/8 + (k:ℝ)^3/12 - (k:ℝ)/120) +
      D^5 * ((k:ℝ)^6/30 - (k:ℝ)^5/10 + (k:ℝ)^4/12 - (k:ℝ)^2/60) +
      D^6 * ((k:ℝ)^7/42 - (k:ℝ)^6/12 + (k:ℝ)^5/12 - (k:ℝ)^3/36 + (k:ℝ)/252) ≤ -Real.log (pDistinct n k) ∧
    -Real.log (pDistinct n k) ≤
      D^1 * ((k:ℝ)^2/2 - (k:ℝ)/2) +
      D^2 * ((k:ℝ)^3/6 - (k:ℝ)^2/4 + (k:ℝ)/12) +
      D^3 * ((k:ℝ)^4/12 - (k:ℝ)^3/6 + (k:ℝ)^2/12) +
      D^4 * ((k:ℝ)^5/20 - (k:ℝ)^4/8 + (k:ℝ)^3/12 - (k:ℝ)/120) +
      D^5 * ((k:ℝ)^6/30 - (k:ℝ)^5/10 + (k:ℝ)^4/12 - (k:ℝ)^2/60) +
      D^6 * ((k:ℝ)^7/42 - (k:ℝ)^6/12 + (k:ℝ)^5/12 - (k:ℝ)^3/36 + (k:ℝ)/252) + (k:ℝ)^8*D^7/40 := by
  have hP : pDistinct n k = ∏ i ∈ range k, (1 - (i:ℝ)*D) := by
    unfold pDistinct
    apply prod_congr rfl
    intro i _
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [← hD]
    field_simp
  have ht (i : ℕ) (hi : i ∈ range k) : (i:ℝ)*D ≤ 1/20 := by
    have hki : i ≤ k := (mem_range.mp hi).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hki) hd).trans hk
  have hp (i : ℕ) (hi : i ∈ range k) : 0 < 1 - (i:ℝ)*D := by linarith [ht i hi]
  have hlog : -Real.log (pDistinct n k) =
      ∑ i ∈ range k, -Real.log (1 - (i:ℝ)*D) := by
    rw [hP, Real.log_prod (fun i hi => (hp i hi).ne'), sum_neg_distrib]
  refine ⟨hP.symm ▸ prod_pos hp, ?_⟩
  rw [hlog, ← faulhaber k D]
  constructor
  · exact sum_le_sum (fun i hi => (log_six (by positivity) (ht i hi)).1)
  · refine le_trans (sum_le_sum (fun i hi => (log_six (by positivity) (ht i hi)).2)) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add_right (seventh_bound k D hd) _

lemma collision_log {n k : ℕ} (hp : 0 < pDistinct n k) :
    (1:ℝ)/2 ≤ 1 - pDistinct n k ↔ Real.log 2 ≤ -Real.log (pDistinct n k) := by
  have ht := Real.log_le_log_iff hp (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at ht
  rw [← one_div] at ht
  constructor
  · intro h
    have ht' := ht.mpr (by linarith)
    linarith
  · intro h
    have ht' := ht.mp (by linarith)
    linarith

/- Collect the first five coefficients in the scaled power sums. The variables z, w, v, u and r are successive tails of a polynomial in Horner form. -/
set_option maxHeartbeats 4600000 in
lemma extract_low (L h z w v u r q : ℝ)
    (ez : z = -L/3 + h*w + 1/2)
    (ew : w = -L^2/18 + h*v + 1/8)
    (ev : v = -4*L^3/135 + h*u)
    (eu : u = -23*L^4/1080 + L^2/16 + h*r - 1/128)
    (er : r = -152*L^5/8505 + 13*L^3/135 + h*q) :
    h^1 * (2*L^2/3 + 2*L*z - L) +
     h^2 * (2*L^3/3 + 2*L^2*z - L^2 + L*z^2 - L*z) +
     h^3 * (4*L^4/5 + 8*L^3*z/3 - 4*L^3/3 + 2*L^2*z^2 - 2*L^2*z + L^2/3) +
     h^4 * (16*L^5/15 + 4*L^4*z - 2*L^4 + 4*L^3*z^2 - 4*L^3*z + 2*L^3/3 + 2*L^2*z^3/3 - L^2*z^2 + L^2*z/3) +
     h^5 * (32*L^6/21 + 32*L^5*z/5 - 16*L^5/5 + 8*L^4*z^2 - 8*L^4*z + 4*L^4/3 + 8*L^3*z^3/3 - 4*L^3*z^2 + 4*L^3*z/3) =
    h^6 * (88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + 2*L*q + L*u*w + L*u/8) := by
  have step1 : 2*L^2/3 + 2*L*z - L = h * (2*L*w) := by
    linear_combination (2*L) * ez
  have step2 : 2*L^3/3 + 2*L^2*z - L^2 + 2*L*w + L*z^2 - L*z = h * (4*L^2*w/3 + L*h*w^2 + 2*L*v) := by
    linear_combination (5*L^2/3 + L*h*w + L*z - L/2) * ez +
        (2*L) * ew
  have step3 : 4*L^4/5 + 8*L^3*z/3 - 4*L^3/3 + 4*L^2*w/3 + 2*L^2*z^2 - 2*L^2*z + L^2/3 + L*h*w^2 + 2*L*v = h * (4*L^3*w/3 + 2*L^2*h*w^2 + 4*L^2*v/3 + 2*L*u + L*w^2) := by
    linear_combination (2*L^3 + 2*L^2*h*w + 2*L^2*z - L^2) * ez +
        (4*L^2/3) * ew +
        (2*L) * ev
  have step4 : 16*L^5/15 + 4*L^4*z - 2*L^4 + 4*L^3*w/3 + 4*L^3*z^2 - 4*L^3*z + 2*L^3/3 + 2*L^2*h*w^2 + 4*L^2*v/3 + 2*L^2*z^3/3 - L^2*z^2 + L^2*z/3 + 2*L*u + L*w^2 = h * (14*L^4*w/9 + 10*L^3*h*w^2/3 + 23*L^3*v/18 + 2*L^2*h^2*w^3/3 + 4*L^2*u/3 + 2*L^2*w^2 - L^2*w/6 + 2*L*r + L*v*w + L*v/8) := by
    linear_combination (74*L^4/27 + 32*L^3*h*w/9 + 34*L^3*z/9 - 17*L^3/9 + 2*L^2*h^2*w^2/3 + 2*L^2*h*w*z/3 - L^2*h*w/3 + 2*L^2*z^2/3 - 2*L^2*z/3) * ez +
        (23*L^3/18 + L*w + L/8) * ew +
        (4*L^2/3) * ev +
        (2*L) * eu
  have step5 : 32*L^6/21 + 32*L^5*z/5 - 16*L^5/5 + 14*L^4*w/9 + 8*L^4*z^2 - 8*L^4*z + 4*L^4/3 + 10*L^3*h*w^2/3 + 23*L^3*v/18 + 8*L^3*z^3/3 - 4*L^3*z^2 + 4*L^3*z/3 + 2*L^2*h^2*w^3/3 + 4*L^2*u/3 + 2*L^2*w^2 - L^2*w/6 + 2*L*r + L*v*w + L*v/8 = h * (88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + 2*L*q + L*u*w + L*u/8) := by
    linear_combination (544*L^5/135 + 56*L^4*h*w/9 + 64*L^4*z/9 - 32*L^4/9 + 8*L^3*h^2*w^2/3 + 8*L^3*h*w*z/3 - 4*L^3*h*w/3 + 8*L^3*z^2/3 - 8*L^3*z/3) * ez +
        (13*L^4/9 + 2*L^2*w + L^2/12 - L*h*u + L*v) * ew +
        (11*L^3/9 + L*h*v + L/4) * ev +
        (4*L^2/3) * eu +
        (2*L) * er
  linear_combination h^1 * step1 + h^2 * step2 + h^3 * step3 + h^4 * step4 + h^5 * step5

set_option maxHeartbeats 4800000 in
lemma scaled_sum (L h z : ℝ) (hh : 0 < h) :
    (2*L*h^2)^1 * ((1/h+z)^2/2 - (1/h+z)/2) +
      (2*L*h^2)^2 * ((1/h+z)^3/6 - (1/h+z)^2/4 + (1/h+z)/12) +
      (2*L*h^2)^3 * ((1/h+z)^4/12 - (1/h+z)^3/6 + (1/h+z)^2/12) +
      (2*L*h^2)^4 * ((1/h+z)^5/20 - (1/h+z)^4/8 + (1/h+z)^3/12 - (1/h+z)/120) +
      (2*L*h^2)^5 * ((1/h+z)^6/30 - (1/h+z)^5/10 + (1/h+z)^4/12 - (1/h+z)^2/60) +
      (2*L*h^2)^6 * ((1/h+z)^7/42 - (1/h+z)^6/12 + (1/h+z)^5/12 - (1/h+z)^3/36 + (1/h+z)/252) - L =
    h^1 * (2*L^2/3 + 2*L*z - L) +
     h^2 * (2*L^3/3 + 2*L^2*z - L^2 + L*z^2 - L*z) +
     h^3 * (4*L^4/5 + 8*L^3*z/3 - 4*L^3/3 + 2*L^2*z^2 - 2*L^2*z + L^2/3) +
     h^4 * (16*L^5/15 + 4*L^4*z - 2*L^4 + 4*L^3*z^2 - 4*L^3*z + 2*L^3/3 + 2*L^2*z^3/3 - L^2*z^2 + L^2*z/3) +
     h^5 * (32*L^6/21 + 32*L^5*z/5 - 16*L^5/5 + 8*L^4*z^2 - 8*L^4*z + 4*L^4/3 + 8*L^3*z^3/3 - 4*L^3*z^2 + 4*L^3*z/3) +
     h^6 * (32*L^6*z/3 - 16*L^6/3 + 16*L^5*z^2 - 16*L^5*z + 8*L^5/3 + 8*L^4*z^3 - 12*L^4*z^2 + 4*L^4*z + 2*L^3*z^4/3 - 4*L^3*z^3/3 + 2*L^3*z^2/3) +
     h^7 * (32*L^6*z^2 - 32*L^6*z + 16*L^6/3 + 64*L^5*z^3/3 - 32*L^5*z^2 + 32*L^5*z/3 + 4*L^4*z^4 - 8*L^4*z^3 + 4*L^4*z^2 - 2*L^4/15) +
     h^8 * (160*L^6*z^3/3 - 80*L^6*z^2 + 80*L^6*z/3 + 16*L^5*z^4 - 32*L^5*z^3 + 16*L^5*z^2 - 8*L^5/15 + 4*L^4*z^5/5 - 2*L^4*z^4 + 4*L^4*z^3/3 - 2*L^4*z/15) +
     h^9 * (160*L^6*z^4/3 - 320*L^6*z^3/3 + 160*L^6*z^2/3 - 16*L^6/9 + 32*L^5*z^5/5 - 16*L^5*z^4 + 32*L^5*z^3/3 - 16*L^5*z/15) +
     h^10 * (32*L^6*z^5 - 80*L^6*z^4 + 160*L^6*z^3/3 - 16*L^6*z/3 + 16*L^5*z^6/15 - 16*L^5*z^5/5 + 8*L^5*z^4/3 - 8*L^5*z^2/15) +
     h^11 * (32*L^6*z^6/3 - 32*L^6*z^5 + 80*L^6*z^4/3 - 16*L^6*z^2/3 + 16*L^6/63) +
     h^12 * (32*L^6*z^7/21 - 16*L^6*z^6/3 + 16*L^6*z^5/3 - 16*L^6*z^3/9 + 16*L^6*z/63) := by
  field_simp
  ring

/- Rational enclosures for the remaining coefficients. Each monomial is bounded on the indicated box before summing with its sign. -/
set_option maxHeartbeats 1600000 in
lemma coefLow (L : ℝ) (h : ℝ) (w : ℝ) (v : ℝ) (u : ℝ) (r : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hh : 0 ≤ h ∧ h ≤ 1/37)
    (hw : 0.097 ≤ w ∧ w ≤ 0.099)
    (hv : -0.010 ≤ v ∧ v ≤ -0.009)
    (hu : 0.017 ≤ u ∧ u ≤ 0.019)
    (hr : 0.015 ≤ r ∧ r ≤ 0.043) :
    0.03 ≤ 88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + L*u*w + L*u/8 ∧ 88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + L*u*w + L*u/8 ≤ 0.06 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have w0 : 0 ≤ w := by linarith only [hw.1]
  have u0 : 0 ≤ u := by linarith only [hu.1]
  have r0 : 0 ≤ r := by linarith only [hr.1]
  have h0 := hh.1
  have v0 : 0 ≤ -v := by linarith only [hv.2]
  have vm : 0.009 ≤ -v ∧ -v ≤ 0.010 := by constructor <;> linarith only [hv.1,hv.2]
  have q0 : (0.6931)^5*(0.097) ≤ L^5*w ∧ L^5*w ≤ (0.6932)^5*(0.099) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hw.1 | exact hw.2
  have q1 : (0.6931)^4*(0)*(0.097)^2 ≤ L^4*h*w^2 ∧ L^4*h*w^2 ≤ (0.6932)^4*(1/37)*(0.099)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hh.1 | exact hh.2 | exact hw.1 | exact hw.2
  have q2 : (0.6931)^4*(0.009) ≤ L^4*(-v) ∧ L^4*(-v) ≤ (0.6932)^4*(0.010) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact vm.1 | exact vm.2
  have q3 : (0.6931)^3*(0)^2*(0.097)^3 ≤ L^3*h^2*w^3 ∧ L^3*h^2*w^3 ≤ (0.6932)^3*(1/37)^2*(0.099)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hh.1 | exact hh.2 | exact hw.1 | exact hw.2
  have q4 : (0.6931)^3*(0.017) ≤ L^3*u ∧ L^3*u ≤ (0.6932)^3*(0.019) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hu.1 | exact hu.2
  have q5 : (0.6931)^3*(0.097)^2 ≤ L^3*w^2 ∧ L^3*w^2 ≤ (0.6932)^3*(0.099)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hw.1 | exact hw.2
  have q6 : (0.6931)^3*(0.097) ≤ L^3*w ∧ L^3*w ≤ (0.6932)^3*(0.099) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hw.1 | exact hw.2
  have q7 : (0.6931)^2*(0)*(0.097)^3 ≤ L^2*h*w^3 ∧ L^2*h*w^3 ≤ (0.6932)^2*(1/37)*(0.099)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hh.1 | exact hh.2 | exact hw.1 | exact hw.2
  have q8 : (0.6931)^2*(0.015) ≤ L^2*r ∧ L^2*r ≤ (0.6932)^2*(0.043) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hr.1 | exact hr.2
  have q9 : (0.6931)^2*(0.009)*(0.097) ≤ L^2*(-v)*w ∧ L^2*(-v)*w ≤ (0.6932)^2*(0.010)*(0.099) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hw.1 | exact hw.2 | exact vm.1 | exact vm.2
  have q10 : (0.6931)^2*(0.009) ≤ L^2*(-v) ∧ L^2*(-v) ≤ (0.6932)^2*(0.010) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact vm.1 | exact vm.2
  have q11 : (0.6931)*(0.017)*(0.097) ≤ L*u*w ∧ L*u*w ≤ (0.6932)*(0.019)*(0.099) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hw.1 | exact hw.2 | exact hu.1 | exact hu.2
  have q12 : (0.6931)*(0.017) ≤ L*u ∧ L*u ≤ (0.6932)*(0.019) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hu.1 | exact hu.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2, q11.1, q11.2, q12.1, q12.2]

set_option maxHeartbeats 1600000 in
lemma coef6 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    -0.28 ≤ 32*L^6*z/3 - 16*L^6/3 + 16*L^5*z^2 - 16*L^5*z + 8*L^5/3 + 8*L^4*z^3 - 12*L^4*z^2 + 4*L^4*z + 2*L^3*z^4/3 - 4*L^3*z^3/3 + 2*L^3*z^2/3 ∧ 32*L^6*z/3 - 16*L^6/3 + 16*L^5*z^2 - 16*L^5*z + 8*L^5/3 + 8*L^4*z^3 - 12*L^4*z^2 + 4*L^4*z + 2*L^3*z^4/3 - 4*L^3*z^3/3 + 2*L^3*z^2/3 ≤ -0.23 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268) ≤ L^6*z ∧ L^6*z ≤ (0.6932)^6*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6 ≤ L^6 ∧ L^6 ≤ (0.6932)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  have q2 : (0.6931)^5*(0.268)^2 ≤ L^5*z^2 ∧ L^5*z^2 ≤ (0.6932)^5*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^5*(0.268) ≤ L^5*z ∧ L^5*z ≤ (0.6932)^5*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^5 ≤ L^5 ∧ L^5 ≤ (0.6932)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  have q5 : (0.6931)^4*(0.268)^3 ≤ L^4*z^3 ∧ L^4*z^3 ≤ (0.6932)^4*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q6 : (0.6931)^4*(0.268)^2 ≤ L^4*z^2 ∧ L^4*z^2 ≤ (0.6932)^4*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q7 : (0.6931)^4*(0.268) ≤ L^4*z ∧ L^4*z ≤ (0.6932)^4*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q8 : (0.6931)^3*(0.268)^4 ≤ L^3*z^4 ∧ L^3*z^4 ≤ (0.6932)^3*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q9 : (0.6931)^3*(0.268)^3 ≤ L^3*z^3 ∧ L^3*z^3 ≤ (0.6932)^3*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q10 : (0.6931)^3*(0.268)^2 ≤ L^3*z^2 ∧ L^3*z^2 ≤ (0.6932)^3*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2]

set_option maxHeartbeats 1600000 in
lemma coef7 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    0 ≤ 32*L^6*z^2 - 32*L^6*z + 16*L^6/3 + 64*L^5*z^3/3 - 32*L^5*z^2 + 32*L^5*z/3 + 4*L^4*z^4 - 8*L^4*z^3 + 4*L^4*z^2 - 2*L^4/15 ∧ 32*L^6*z^2 - 32*L^6*z + 16*L^6/3 + 64*L^5*z^3/3 - 32*L^5*z^2 + 32*L^5*z/3 + 4*L^4*z^4 - 8*L^4*z^3 + 4*L^4*z^2 - 2*L^4/15 ≤ 0.1 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^2 ≤ L^6*z^2 ∧ L^6*z^2 ≤ (0.6932)^6*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268) ≤ L^6*z ∧ L^6*z ≤ (0.6932)^6*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6 ≤ L^6 ∧ L^6 ≤ (0.6932)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  have q3 : (0.6931)^5*(0.268)^3 ≤ L^5*z^3 ∧ L^5*z^3 ≤ (0.6932)^5*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^5*(0.268)^2 ≤ L^5*z^2 ∧ L^5*z^2 ≤ (0.6932)^5*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q5 : (0.6931)^5*(0.268) ≤ L^5*z ∧ L^5*z ≤ (0.6932)^5*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q6 : (0.6931)^4*(0.268)^4 ≤ L^4*z^4 ∧ L^4*z^4 ≤ (0.6932)^4*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q7 : (0.6931)^4*(0.268)^3 ≤ L^4*z^3 ∧ L^4*z^3 ≤ (0.6932)^4*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q8 : (0.6931)^4*(0.268)^2 ≤ L^4*z^2 ∧ L^4*z^2 ≤ (0.6932)^4*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q9 : (0.6931)^4 ≤ L^4 ∧ L^4 ≤ (0.6932)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2]

set_option maxHeartbeats 1600000 in
lemma coef8 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    0.2 ≤ 160*L^6*z^3/3 - 80*L^6*z^2 + 80*L^6*z/3 + 16*L^5*z^4 - 32*L^5*z^3 + 16*L^5*z^2 - 8*L^5/15 + 4*L^4*z^5/5 - 2*L^4*z^4 + 4*L^4*z^3/3 - 2*L^4*z/15 ∧ 160*L^6*z^3/3 - 80*L^6*z^2 + 80*L^6*z/3 + 16*L^5*z^4 - 32*L^5*z^3 + 16*L^5*z^2 - 8*L^5/15 + 4*L^4*z^5/5 - 2*L^4*z^4 + 4*L^4*z^3/3 - 2*L^4*z/15 ≤ 0.4 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^3 ≤ L^6*z^3 ∧ L^6*z^3 ≤ (0.6932)^6*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268)^2 ≤ L^6*z^2 ∧ L^6*z^2 ≤ (0.6932)^6*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6*(0.268) ≤ L^6*z ∧ L^6*z ≤ (0.6932)^6*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^5*(0.268)^4 ≤ L^5*z^4 ∧ L^5*z^4 ≤ (0.6932)^5*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^5*(0.268)^3 ≤ L^5*z^3 ∧ L^5*z^3 ≤ (0.6932)^5*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q5 : (0.6931)^5*(0.268)^2 ≤ L^5*z^2 ∧ L^5*z^2 ≤ (0.6932)^5*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q6 : (0.6931)^5 ≤ L^5 ∧ L^5 ≤ (0.6932)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  have q7 : (0.6931)^4*(0.268)^5 ≤ L^4*z^5 ∧ L^4*z^5 ≤ (0.6932)^4*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q8 : (0.6931)^4*(0.268)^4 ≤ L^4*z^4 ∧ L^4*z^4 ≤ (0.6932)^4*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q9 : (0.6931)^4*(0.268)^3 ≤ L^4*z^3 ∧ L^4*z^3 ≤ (0.6932)^4*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q10 : (0.6931)^4*(0.268) ≤ L^4*z ∧ L^4*z ≤ (0.6932)^4*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2]

set_option maxHeartbeats 1600000 in
lemma coef9 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    -1 ≤ 160*L^6*z^4/3 - 320*L^6*z^3/3 + 160*L^6*z^2/3 - 16*L^6/9 + 32*L^5*z^5/5 - 16*L^5*z^4 + 32*L^5*z^3/3 - 16*L^5*z/15 ∧ 160*L^6*z^4/3 - 320*L^6*z^3/3 + 160*L^6*z^2/3 - 16*L^6/9 + 32*L^5*z^5/5 - 16*L^5*z^4 + 32*L^5*z^3/3 - 16*L^5*z/15 ≤ 1 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^4 ≤ L^6*z^4 ∧ L^6*z^4 ≤ (0.6932)^6*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268)^3 ≤ L^6*z^3 ∧ L^6*z^3 ≤ (0.6932)^6*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6*(0.268)^2 ≤ L^6*z^2 ∧ L^6*z^2 ≤ (0.6932)^6*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^6 ≤ L^6 ∧ L^6 ≤ (0.6932)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  have q4 : (0.6931)^5*(0.268)^5 ≤ L^5*z^5 ∧ L^5*z^5 ≤ (0.6932)^5*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q5 : (0.6931)^5*(0.268)^4 ≤ L^5*z^4 ∧ L^5*z^4 ≤ (0.6932)^5*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q6 : (0.6931)^5*(0.268)^3 ≤ L^5*z^3 ∧ L^5*z^3 ≤ (0.6932)^5*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q7 : (0.6931)^5*(0.268) ≤ L^5*z ∧ L^5*z ≤ (0.6932)^5*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2]

set_option maxHeartbeats 1600000 in
lemma coef10 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    -1 ≤ 32*L^6*z^5 - 80*L^6*z^4 + 160*L^6*z^3/3 - 16*L^6*z/3 + 16*L^5*z^6/15 - 16*L^5*z^5/5 + 8*L^5*z^4/3 - 8*L^5*z^2/15 ∧ 32*L^6*z^5 - 80*L^6*z^4 + 160*L^6*z^3/3 - 16*L^6*z/3 + 16*L^5*z^6/15 - 16*L^5*z^5/5 + 8*L^5*z^4/3 - 8*L^5*z^2/15 ≤ 1 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^5 ≤ L^6*z^5 ∧ L^6*z^5 ≤ (0.6932)^6*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268)^4 ≤ L^6*z^4 ∧ L^6*z^4 ≤ (0.6932)^6*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6*(0.268)^3 ≤ L^6*z^3 ∧ L^6*z^3 ≤ (0.6932)^6*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^6*(0.268) ≤ L^6*z ∧ L^6*z ≤ (0.6932)^6*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^5*(0.268)^6 ≤ L^5*z^6 ∧ L^5*z^6 ≤ (0.6932)^5*(0.273)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q5 : (0.6931)^5*(0.268)^5 ≤ L^5*z^5 ∧ L^5*z^5 ≤ (0.6932)^5*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q6 : (0.6931)^5*(0.268)^4 ≤ L^5*z^4 ∧ L^5*z^4 ≤ (0.6932)^5*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q7 : (0.6931)^5*(0.268)^2 ≤ L^5*z^2 ∧ L^5*z^2 ≤ (0.6932)^5*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2]

set_option maxHeartbeats 1600000 in
lemma coef11 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    -1 ≤ 32*L^6*z^6/3 - 32*L^6*z^5 + 80*L^6*z^4/3 - 16*L^6*z^2/3 + 16*L^6/63 ∧ 32*L^6*z^6/3 - 32*L^6*z^5 + 80*L^6*z^4/3 - 16*L^6*z^2/3 + 16*L^6/63 ≤ 1 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^6 ≤ L^6*z^6 ∧ L^6*z^6 ≤ (0.6932)^6*(0.273)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268)^5 ≤ L^6*z^5 ∧ L^6*z^5 ≤ (0.6932)^6*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6*(0.268)^4 ≤ L^6*z^4 ∧ L^6*z^4 ≤ (0.6932)^6*(0.273)^4 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^6*(0.268)^2 ≤ L^6*z^2 ∧ L^6*z^2 ≤ (0.6932)^6*(0.273)^2 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^6 ≤ L^6 ∧ L^6 ≤ (0.6932)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

set_option maxHeartbeats 1600000 in
lemma coef12 (L : ℝ) (z : ℝ)
    (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hz : 0.268 ≤ z ∧ z ≤ 0.273) :
    -1 ≤ 32*L^6*z^7/21 - 16*L^6*z^6/3 + 16*L^6*z^5/3 - 16*L^6*z^3/9 + 16*L^6*z/63 ∧ 32*L^6*z^7/21 - 16*L^6*z^6/3 + 16*L^6*z^5/3 - 16*L^6*z^3/9 + 16*L^6*z/63 ≤ 1 := by
  have L0 : 0 ≤ L := by linarith only [hL.1]
  have z0 : 0 ≤ z := by linarith only [hz.1]
  have q0 : (0.6931)^6*(0.268)^7 ≤ L^6*z^7 ∧ L^6*z^7 ≤ (0.6932)^6*(0.273)^7 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q1 : (0.6931)^6*(0.268)^6 ≤ L^6*z^6 ∧ L^6*z^6 ≤ (0.6932)^6*(0.273)^6 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q2 : (0.6931)^6*(0.268)^5 ≤ L^6*z^5 ∧ L^6*z^5 ≤ (0.6932)^6*(0.273)^5 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q3 : (0.6931)^6*(0.268)^3 ≤ L^6*z^3 ∧ L^6*z^3 ≤ (0.6932)^6*(0.273)^3 := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  have q4 : (0.6931)^6*(0.268) ≤ L^6*z ∧ L^6*z ≤ (0.6932)^6*(0.273) := by
    constructor <;> gcongr <;> first | exact hL.1 | exact hL.2 | exact hz.1 | exact hz.2
  constructor <;> linarith only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- Propagate coefficient bounds in Horner form, preserving the common factor h^6. -/
lemma extend_bound {h b c : ℝ} (hh : 0 ≤ h ∧ h ≤ 1/37)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -2 ≤ c ∧ c ≤ 2) :
    -2 ≤ b+h*c ∧ b+h*c ≤ 2 := by
  have t := mul_le_mul_of_nonneg_left hc.2 hh.1
  have t' := mul_le_mul_of_nonneg_left hc.1 hh.1
  constructor <;> linarith only [t, t', hh.2, hb.1, hb.2]

lemma final_bound {h b c : ℝ} (hh : 0 ≤ h ∧ h ≤ 1/37)
    (hb : 0 ≤ b ∧ b ≤ 0.1) (hc : -2 ≤ c ∧ c ≤ 2) :
    -0.06 ≤ b+h*c ∧ b+h*c ≤ 0.16 := by
  have t := mul_le_mul_of_nonneg_left hc.2 hh.1
  have t' := mul_le_mul_of_nonneg_left hc.1 hh.1
  constructor <;> linarith only [t, t', hh.2, hb.1, hb.2]

lemma residual_estimate {h L q a₀ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ S : ℝ}
    (hh : 0 ≤ h ∧ h ≤ 1/37)
    (b₀ : 0.03 ≤ a₀ ∧ a₀ ≤ 0.06)
    (b₆ : -0.28 ≤ a₆ ∧ a₆ ≤ -0.23)
    (b₇ : 0 ≤ a₇ ∧ a₇ ≤ 0.1)
    (b₈ : 0.2 ≤ a₈ ∧ a₈ ≤ 0.4)
    (b₉ : -1 ≤ a₉ ∧ a₉ ≤ 1)
    (b₁₀ : -1 ≤ a₁₀ ∧ a₁₀ ≤ 1)
    (b₁₁ : -1 ≤ a₁₁ ∧ a₁₁ ≤ 1)
    (b₁₂ : -1 ≤ a₁₂ ∧ a₁₂ ≤ 1)
    (he : S = h^6*(2*L*q + a₀) + h^6*a₆ + h^7*a₇ + h^8*a₈ +
      h^9*a₉ + h^10*a₁₀ + h^11*a₁₁ + h^12*a₁₂) :
    h^6*(2*L*q - 0.26) ≤ S ∧ S ≤ h^6*(2*L*q - 0.16) := by
  have h₁₂ : -2 ≤ a₁₂ ∧ a₁₂ ≤ 2 := by constructor <;> linarith only [b₁₂.1, b₁₂.2]
  have h₈ : -1 ≤ a₈ ∧ a₈ ≤ 1 := by constructor <;> linarith only [b₈.1, b₈.2]
  have ht := final_bound hh b₇ (extend_bound hh h₈ (extend_bound hh b₉
    (extend_bound hh b₁₀ (extend_bound hh b₁₁ h₁₂))))
  have ht1 := mul_le_mul_of_nonneg_left ht.1 hh.1
  have ht2 := mul_le_mul_of_nonneg_left ht.2 hh.1
  let tail := a₇+h*(a₈+h*(a₉+h*(a₁₀+h*(a₁₁+h*a₁₂))))
  have low : -0.26 ≤ a₀+a₆+h*tail := by
    unfold tail
    linarith only [b₀.1,b₆.1,ht1,hh.2]
  have high : a₀+a₆+h*tail ≤ -0.16 := by
    unfold tail
    linarith only [b₀.2,b₆.2,ht2,hh.2]
  have ht' : S = h^6 * (2*L*q + (a₀+a₆+h*tail)) := by rw [he]; unfold tail; ring
  rw [ht']
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [low]) (by positivity),
    mul_le_mul_of_nonneg_left (by linarith only [high]) (by positivity)⟩

/- The correction terms cancel the coefficients through h⁵. Bound the remaining expression above and below after division by h⁶. -/
set_option maxHeartbeats 560000 in
lemma coefficient_ranges (L h z w v u r q : ℝ) (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hh : 0 ≤ h ∧ h ≤ 1/37) (hq : -1/5 ≤ q ∧ q ≤ 1/5)
    (ez : z = -L/3 + h*w + 1/2)
    (ew : w = -L^2/18 + h*v + 1/8)
    (ev : v = -4*L^3/135 + h*u)
    (eu : u = -23*L^4/1080 + L^2/16 + h*r - 1/128)
    (er : r = -152*L^5/8505 + 13*L^3/135 + h*q) :
    (0.268 ≤ z ∧ z ≤ 0.273) ∧ (0.097 ≤ w ∧ w ≤ 0.099) ∧
    (-0.010 ≤ v ∧ v ≤ -0.009) ∧ (0.017 ≤ u ∧ u ≤ 0.019) ∧ (0.015 ≤ r ∧ r ≤ 0.043) := by
  have hl := hL.1
  have hu := hL.2
  have h0 := hh.1
  have h1 := hh.2
  have L0 : 0 ≤ L := by linarith
  have a2 : (0.6931:ℝ)^2 ≤ L^2 ∧ L^2 ≤ (0.6932:ℝ)^2 := by constructor <;> gcongr
  have a3 : (0.6931:ℝ)^3 ≤ L^3 ∧ L^3 ≤ (0.6932:ℝ)^3 := by constructor <;> gcongr
  have a4 : (0.6931:ℝ)^4 ≤ L^4 ∧ L^4 ≤ (0.6932:ℝ)^4 := by constructor <;> gcongr
  have a5 : (0.6931:ℝ)^5 ≤ L^5 ∧ L^5 ≤ (0.6932:ℝ)^5 := by constructor <;> gcongr
  have hr : 0.015 ≤ r ∧ r ≤ 0.043 := by
    constructor <;> linarith only [h1, er, a3.1, a3.2, a5.1, a5.2,
      mul_le_mul_of_nonneg_left hq.1 h0, mul_le_mul_of_nonneg_left hq.2 h0]
  have hu' : 0.017 ≤ u ∧ u ≤ 0.019 := by
    constructor <;> linarith only [h1, h0, eu, a2.1, a2.2, a4.1, a4.2,
      mul_le_mul_of_nonneg_left hr.1 h0, mul_le_mul_of_nonneg_left hr.2 h0]
  have hv : -0.010 ≤ v ∧ v ≤ -0.009 := by
    constructor <;> linarith only [h1, h0, ev, a3.1, a3.2,
      mul_le_mul_of_nonneg_left hu'.1 h0, mul_le_mul_of_nonneg_left hu'.2 h0]
  have hw : 0.097 ≤ w ∧ w ≤ 0.099 := by
    constructor <;> linarith only [h1, h0, ew, a2.1, a2.2,
      mul_le_mul_of_nonneg_left hv.1 h0, mul_le_mul_of_nonneg_left hv.2 h0]
  have hz : 0.268 ≤ z ∧ z ≤ 0.273 := by
    constructor <;> linarith only [h1, h0, ez, hl, hu,
      mul_le_mul_of_nonneg_left hw.1 h0, mul_le_mul_of_nonneg_left hw.2 h0]
  exact ⟨hz,hw,hv,hu',hr⟩


set_option maxHeartbeats 420000 in
lemma collect_low (L h w v u r q : ℝ) :
    (88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + 2*L*q + L*u*w + L*u/8) = 2*L*q + (88*L^5*w/45 + 16*L^4*h*w^2/3 + 191*L^4*v/135 + 8*L^3*h^2*w^3/3 + 23*L^3*u/18 + 10*L^3*w^2/3 - 2*L^3*w/3 + 2*L^2*h*w^3/3 + 4*L^2*r/3 + 2*L^2*v*w + L^2*v/12 + L*u*w + L*u/8) := by
  ring

set_option maxHeartbeats 1750000 in
lemma analytic_estimate {L h q : ℝ} (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hh : 0 < h ∧ h ≤ 1/37) (hq : -1/5 ≤ q ∧ q ≤ 1/5) :
    let Y := 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135 + (-23*L^4/1080 + L^2/16 - 1/128)*h^3 + (-152*L^5/8505 + 13*L^3/135)*h^4 + q*h^5
    let S := (2*L*h^2)^1 * ((Y)^2/2 - (Y)/2) +
      (2*L*h^2)^2 * ((Y)^3/6 - (Y)^2/4 + (Y)/12) +
      (2*L*h^2)^3 * ((Y)^4/12 - (Y)^3/6 + (Y)^2/12) +
      (2*L*h^2)^4 * ((Y)^5/20 - (Y)^4/8 + (Y)^3/12 - (Y)/120) +
      (2*L*h^2)^5 * ((Y)^6/30 - (Y)^5/10 + (Y)^4/12 - (Y)^2/60) +
      (2*L*h^2)^6 * ((Y)^7/42 - (Y)^6/12 + (Y)^5/12 - (Y)^3/36 + (Y)/252) - L
    1/h ≤ Y ∧ Y ≤ 1/h + 0.273 ∧
      h^6*(2*L*q - 0.26) ≤ S ∧ S ≤ h^6*(2*L*q - 0.16) := by
  let r := -152*L^5/8505 + 13*L^3/135 + h*q
  let u := -23*L^4/1080 + L^2/16 + h*r - 1/128
  let v := -4*L^3/135 + h*u
  let w := -L^2/18 + h*v + 1/8
  let z := -L/3 + h*w + 1/2
  have hz : 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135
      + (-23*L^4/1080 + L^2/16 - 1/128)*h^3 + (-152*L^5/8505 + 13*L^3/135)*h^4 + q*h^5 =
      1/h + z := by
    unfold z w v u r
    ring
  have hh' : 0 ≤ h ∧ h ≤ 1/37 := ⟨hh.1.le, hh.2⟩
  obtain ⟨bz,bw,bv,bu,br⟩ :=
    coefficient_ranges L h z w v u r q hL hh' hq rfl rfl rfl rfl rfl
  dsimp only
  rw [hz]
  refine ⟨by linarith only [bz.1], by linarith only [bz.2], ?_⟩
  apply residual_estimate (L:=L) (q:=q) hh' (coefLow L h w v u r hL hh' bw bv bu br)
    (coef6 L z hL bz) (coef7 L z hL bz) (coef8 L z hL bz) (coef9 L z hL bz)
    (coef10 L z hL bz) (coef11 L z hL bz) (coef12 L z hL bz)
  rw [scaled_sum L h z hh.1, extract_low L h z w v u r q rfl rfl rfl rfl rfl,
    collect_low L h w v u r q]

/- Compare integer headcounts to both endpoints using monotonicity of the power sums. -/
lemma lower_sign {h L S : ℝ} (hh : 0 < h) (hl : 0.6931 ≤ L)
    (hs : h^6*(2*L*(1/5)-0.26) ≤ S - L) : L < S := by
  have d := mul_pos (pow_pos hh 6) (show 0 < 2*L*(1/5)-0.26 by linarith)
  exact sub_pos.mp (d.trans_le hs)

lemma upper_sign {h L S : ℝ} (hh : 0 < h) (hl : 0.6931 ≤ L)
    (hs : S - L ≤ h^6*(2*L*(-1/5)-0.16)) : S + 0.42*h^6 < L := by
  have d := mul_neg_of_pos_of_neg (pow_pos hh 6) (show 2*L*(-1/5)-0.16+0.42 < 0 by linarith)
  linarith only [hs,d]

/- The two tests are for arbitrary headcounts in the transition region.
The lower and upper cutoffs differ by 2/5 times the fifth power of h. -/
set_option maxHeartbeats 1800000 in
lemma normalized_gate {n k : ℕ} {h L : ℝ} (hn : 0 < n)
    (hlog : L = Real.log 2) (hh : 0 < h ∧ h ≤ 1/37)
    (hD : 1/(n:ℝ) = 2*L*h^2) (hk : 2 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 1/h + 2) :
    let B := 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135
    let C := -23*L^4/1080 + L^2/16 - 1/128
    let D := -152*L^5/8505 + 13*L^3/135
    let Y := B + C*h^3 + D*h^4
    ((k:ℝ) ≤ Y - h^5/5 → 1 - pDistinct n k < (1:ℝ)/2) ∧
    (Y + h^5/5 ≤ (k:ℝ) → (1:ℝ)/2 ≤ 1 - pDistinct n k) := by
  intro B C D Y
  have hL : 0.6931 ≤ L ∧ L ≤ 0.6932 := by
    rw [hlog]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hl : 0 < L := by linarith [hL.1]
  have hp := hh.1
  have hδ : 0 ≤ 2 * L * h^2 := by positivity
  have ⟨sm,rem⟩ := scale_product hL hh hk'
  obtain ⟨pos,loglo,loghi⟩ := log_survival hn hD hδ sm
  have hiff := collision_log pos
  rw [← hlog] at hiff
  constructor
  · intro small
    have ht := analytic_estimate hL hh (q := -1/5) (by norm_num)
    have hneg := upper_sign hp hL.1 ht.2.2.2
    have he : Y - h^5/5 = Y + (-1/5)*h^5 := by ring
    rw [he] at small
    have hm := faulhaber_mono hδ hk small
    have hfin := loghi.trans (add_le_add hm rem)
    exact lt_of_not_ge (fun hge => (not_le.mpr (hfin.trans_lt hneg)) (hiff.mp hge))
  · intro big
    have ht := analytic_estimate hL hh (q := 1/5) (by norm_num)
    have hpos := lower_sign hp hL.1 ht.2.2.1
    have he : Y + h^5/5 = Y + (1/5)*h^5 := by ring
    rw [he] at big
    have htwo : 2 ≤ 1/h := by
      rw [le_div_iff₀ hp]
      linarith [hh.2]
    have hm := faulhaber_mono hδ (htwo.trans ht.1) big
    exact hiff.mpr (hpos.le.trans (hm.trans loglo))

/-- Evaluate the scale and the leading four terms at an actual calendar length. -/
lemma calendar_scale {n : ℕ} (hn : 1000 ≤ n) :
    let L := Real.log 2
    let s := Real.sqrt (2*(n:ℝ)*L)
    let h := 1/s
    let B := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*n)
    let k := (⌈B⌉).toNat
    (0 < h ∧ h ≤ 1/37) ∧ 1/(n:ℝ) = 2*L*h^2 ∧
    B = 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135 ∧
    2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 1/h + 2 ∧ B ≤ k := by
  intro L s h B k
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0.6931 ≤ L := by unfold L; linarith [Real.log_two_gt_d9]
  have hu : L ≤ 0.6932 := by unfold L; linarith [Real.log_two_lt_d9]
  have hl0 : 0 < L := by linarith
  have hs : 0 < s := Real.sqrt_pos_of_pos (by positivity)
  have hsq : s^2 = 2*(n:ℝ)*L := Real.sq_sqrt (by positivity)
  have hs37 : 37 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hl hn0.le]
  have hpos : 0 < h := by unfold h; positivity
  have hh : h ≤ 1/37 := by unfold h; gcongr
  have he : 1/(n:ℝ) = 2*L*h^2 := by
    unfold h
    field_simp
    nlinarith
  have hs' : 1/h = s := by unfold h; simp
  have eq : B = 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135 := by
    have ht : 2*L^2/(135*n) = 4*L^3*h^2/135 := by
      calc
        _ = 2*L^2/135 * (1/(n:ℝ)) := by ring
        _ = _ := by rw [he]; ring
    unfold B
    rw [hs',ht]
    unfold h
    ring
  have lsq : L^2 ≤ 1 := by nlinarith
  have tp : 0 ≤ (9-4*L^2)/(72*s) := div_nonneg (by linarith) (by positivity)
  have tu : (9-4*L^2)/(72*s) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 72*s)]
    linarith [sq_nonneg L]
  have tn : 0 ≤ 2*L^2/(135*n) := by positivity
  have tv : 2*L^2/(135*n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 135*n)]
    linarith
  have hb : 2 ≤ B := by unfold B; linarith
  have hb' : B ≤ s+1 := by unfold B; linarith
  have hk : (k:ℝ) = (⌈B⌉:ℤ) := by
    have hc : 0 ≤ ⌈B⌉ := by exact_mod_cast (show (0:ℝ) ≤ ⌈B⌉ by linarith [Int.le_ceil B])
    exact_mod_cast Int.toNat_of_nonneg hc
  refine ⟨⟨hpos,hh⟩,he,eq,?_,?_,?_⟩
  · rw [hk]; exact hb.trans (Int.le_ceil _)
  · rw [hk, hs']; linarith [Int.ceil_lt_add_one B]
  · rw [hk]; exact Int.le_ceil _

lemma threshold_iff (n k : ℕ) : a n ≤ k ↔ (1:ℝ)/2 ≤ 1 - pDistinct n k := by
  let P := {j : ℕ | (1:ℝ)/2 ≤ 1 - pDistinct n j}
  have hp : P.Nonempty := by
    refine ⟨n+1, ?_⟩
    change (1:ℝ)/2 ≤ 1 - pDistinct n (n+1)
    have ht : pDistinct n (n+1) = 0 := by
      unfold pDistinct
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n))
      simp
    rw [ht]
    norm_num
  exact ⟨fun h => OMA.R_oeis_a033810_R1.mem_of_le (Nat.sInf_mem hp) h,
    fun h => Nat.sInf_le (s := P) h⟩

lemma correction_pos {h L : ℝ} (hL : 0.6931 ≤ L ∧ L ≤ 0.6932)
    (hh : 0 < h ∧ h ≤ 1/37) :
    let C := -23*L^4/1080 + L^2/16 - 1/128
    let D := -152*L^5/8505 + 13*L^3/135
    0 < C*h^3 + D*h^4 - h^5/5 ∧ C*h^3 + D*h^4 + h^5/5 < 0.019*h^3 := by
  intro C D
  have hl := hL.1
  have hu := hL.2
  have hpos := hh.1
  have h0 : 0 ≤ L := by linarith
  have a2 : (0.6931:ℝ)^2 ≤ L^2 ∧ L^2 ≤ (0.6932:ℝ)^2 := by constructor <;> gcongr
  have a3 : (0.6931:ℝ)^3 ≤ L^3 ∧ L^3 ≤ (0.6932:ℝ)^3 := by constructor <;> gcongr
  have a4 : (0.6931:ℝ)^4 ≤ L^4 ∧ L^4 ≤ (0.6932:ℝ)^4 := by constructor <;> gcongr
  have a5 : (0.6931:ℝ)^5 ≤ L^5 ∧ L^5 ≤ (0.6932:ℝ)^5 := by constructor <;> gcongr
  have hc : 0.01729 ≤ C ∧ C ≤ 0.01731 := by
    unfold C
    constructor <;> linarith only [a2.1,a2.2,a4.1,a4.2]
  have hd : 0.029 ≤ D ∧ D ≤ 0.030 := by
    unfold D
    constructor <;> linarith only [a3.1,a3.2,a5.1,a5.2]
  have hsq : h^2 ≤ (1/37:ℝ)^2 := by gcongr; exact hh.2
  have ht : 0 < C + D*h - h^2/5 := by
    linarith only [hc.1, mul_le_mul_of_nonneg_right hd.1 hpos.le, hsq, hpos]
  have hu' : C + D*h + h^2/5 < 0.019 := by
    linarith only [hc.2,mul_le_mul_of_nonneg_right hd.2 hpos.le, hsq, hh.2]
  constructor
  · linarith only [mul_pos ht (pow_pos hpos 3)]
  · linarith only [mul_lt_mul_of_pos_right hu' (pow_pos hpos 3)]

/-- Unconditional bounds on the actual integer median for every n ≥ 1000.
The last interval confines the arithmetic ambiguity to width 2h^5/5. -/
theorem true_threshold {n : ℕ} (hn : 1000 ≤ n) :
    let L := Real.log 2
    let s := Real.sqrt (2*(n:ℝ)*L)
    let h := 1/s
    let B := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*n)
    let C := -23*L^4/1080 + L^2/16 - 1/128
    let D := -152*L^5/8505 + 13*L^3/135
    let Y := B + C*h^3 + D*h^4
    B < Y - h^5/5 ∧ Y + h^5/5 < B + 0.019*h^3 ∧
    Y - h^5/5 < (a n : ℝ) ∧ a n ≤ ⌈Y + h^5/5⌉₊ := by
  intro L s h B C D Y
  have hL : 0.6931 ≤ L ∧ L ≤ 0.6932 := by
    unfold L
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  obtain ⟨hh,hD,hB,_,_,_⟩ := calendar_scale hn
  change 0 < h ∧ h ≤ 1/37 at hh
  change 1/(n:ℝ) = 2*L*h^2 at hD
  change B = 1/h + (3-2*L)/6 + (9-4*L^2)*h/72 - 4*L^3*h^2/135 at hB
  have hlo : 37 ≤ 1/h := by
    rw [le_div_iff₀ hh.1]
    linarith [hh.2]
  have ht := correction_pos hL hh
  change 0 < C*h^3 + D*h^4 - h^5/5 ∧ C*h^3 + D*h^4 + h^5/5 < 0.019*h^3 at ht
  have pos : B < Y - h^5/5 := by unfold Y; linarith only [ht.1]
  have top : Y + h^5/5 < B + 0.019*h^3 := by unfold Y; linarith only [ht.2]
  have range : 1/h ≤ Y - h^5/5 ∧ Y + h^5/5 ≤ 1/h + 0.273 := by
    have h₁ := (analytic_estimate hL hh (q := -1/5) (by norm_num)).1
    have h₂ := (analytic_estimate hL hh (q := 1/5) (by norm_num)).2.1
    have tl : 1/h ≤ Y + (-1/5)*h^5 := by unfold Y; rw [hB]; exact h₁
    have tu : Y + (1/5)*h^5 ≤ 1/h + 0.273 := by unfold Y; rw [hB]; exact h₂
    constructor <;> linarith only [tl,tu]
  have hgate (k : ℕ) (hk : 2 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 1/h + 2) :
      ((k:ℝ) ≤ Y - h^5/5 → 1 - pDistinct n k < (1:ℝ)/2) ∧
      (Y + h^5/5 ≤ (k:ℝ) → (1:ℝ)/2 ≤ 1 - pDistinct n k) := by
    unfold Y
    rw [hB]
    exact normalized_gate (by omega) (show L = Real.log 2 from rfl) hh hD hk hk'
  have lo : 37 ≤ Y - h^5/5 := hlo.trans range.1
  have hi : 37 ≤ Y + h^5/5 := by
    have hpos : 0 < h := hh.1
    linarith only [lo, pow_pos hpos 5]
  refine ⟨pos,top,?_,?_⟩
  · have hp : 0 ≤ Y - h^5/5 := by linarith
    have hfl := Nat.floor_le hp
    have hgt := Nat.lt_floor_add_one (Y - h^5/5)
    have hc := (hgate ⌊Y - h^5/5⌋₊ (by linarith) (by
      have hpos : 0 < h := hh.1
      linarith only [range.2,hfl,pow_pos hpos 5])).1 hfl
    exact (Nat.floor_lt hp).mp (lt_of_not_ge fun hle => not_le.mpr hc ((threshold_iff _ _).mp hle))
  · have hp : 0 ≤ Y + h^5/5 := by linarith
    have hce := Nat.le_ceil (Y + h^5/5)
    have hlt := Nat.ceil_lt_add_one hp
    exact (threshold_iff _ _).mpr ((hgate ⌈Y + h^5/5⌉₊ (by linarith)
      (by linarith only [hlt,range.2])).2 hce)

-- Source: https://github.com/jiyongparkphysics/open-math-agents/blob/817e4c5c0f309d347ea10f13c5c746dcc6f3e848/reductions/oeis-a033810.R1.H1.R1.lean
-- The following two elementary factorial conversion lemmas are reused verbatim.
/-- Exact expression also when more people than days are present. -/
theorem distinct_eq_ratio (d k : ℕ) :
    pDistinct d k = (d.descFactorial k : ℝ) / (d : ℝ)^k := by
  induction k with
  | zero => simp [pDistinct]
  | succ k ih =>
    have hsucc : pDistinct d (k+1) = pDistinct d k * (((d:ℝ)-k)/d) := by
      simp only [pDistinct, Finset.prod_range_succ]
    rw [hsucc, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hk : k ≤ d
    · rw [Nat.cast_sub hk]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
      simp [hz]

theorem collision_iff_integer {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (1:ℝ)/2 ≤ 1 - pDistinct d k ↔ 2 * d.descFactorial k ≤ d^k := by
  rw [distinct_eq_ratio]
  have hpos : 0 < (d:ℝ)^k := pow_pos (by exact_mod_cast hd) k
  calc
    (1:ℝ)/2 ≤ 1 - (d.descFactorial k : ℝ) / (d:ℝ)^k ↔
        (d.descFactorial k : ℝ) / (d:ℝ)^k ≤ 1/2 := by constructor <;> intro h <;> linarith
    _ ↔ (d.descFactorial k : ℝ) ≤ 1/2 * (d:ℝ)^k := div_le_iff₀ hpos
    _ ↔ (2:ℝ) * d.descFactorial k ≤ (d:ℝ)^k := by constructor <;> intro h <;> linarith
    _ ↔ 2 * d.descFactorial k ≤ d^k := by norm_cast

/-- Exclude an integer between the conjectured center and the strict lower cutoff. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1000 ≤ n →
    let L := Real.log 2
    let s := Real.sqrt (2*(n:ℝ)*L)
    let h := 1/s
    let B := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*n)
    let C := -23*L^4/1080 + L^2/16 - 1/128
    let D := -152*L^5/8505 + 13*L^3/135
    let Y := B + C*h^3 + D*h^4
    B ≤ (k:ℝ) → Y - h^5/5 < (k:ℝ)

/-- Inside the narrow remaining interval use an exact integer comparison. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1000 ≤ n →
    let L := Real.log 2
    let s := Real.sqrt (2*(n:ℝ)*L)
    let h := 1/s
    let B := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*n)
    let C := -23*L^4/1080 + L^2/16 - 1/128
    let D := -152*L^5/8505 + 13*L^3/135
    let Y := B + C*h^3 + D*h^4
    Y - h^5/5 < (k:ℝ) → (k:ℝ) < Y + h^5/5 →
      2 * n.descFactorial k ≤ n^k

/-- Necessity of both tests. In particular a violation of the pure separation
test alone gives a counterexample to the birthday formula. -/
theorem arithmetic_necessary (H : OMA.R_oeis_a033810_R1.H1) : H1 ∧ H2 := by
  have hcut (n k : ℕ) (hn : 1000 ≤ n)
      (h : Real.sqrt (2*n*Real.log 2) + (3-2*Real.log 2)/6 +
        (9-4*Real.log 2^2)/(72*Real.sqrt (2*n*Real.log 2)) -
          2*Real.log 2^2/(135*n) ≤ (k:ℝ)) :
      (1:ℝ)/2 ≤ 1 - pDistinct n k := by
    apply OMA.R_oeis_a033810_R1.mem_of_le (H n hn)
    rw [Int.toNat_le,Int.ceil_le,Int.cast_natCast]
    exact h
  constructor
  · intro n k hn L s h B C D Y hb
    have hk := (threshold_iff n k).mpr (hcut n k hn hb)
    exact (true_threshold hn).2.2.1.trans_le (Nat.cast_le.mpr hk)
  · intro n k hn L s h B C D Y lo _
    have hb : B ≤ (k:ℝ) := ((true_threshold hn).1.trans lo).le
    exact (collision_iff_integer (by omega : 0 < n) k).mp (hcut n k hn hb)

theorem main : H1 → H2 → OMA.R_oeis_a033810_R1.H1 := by
  intro sep narrow n hn
  let L := Real.log 2
  let s := Real.sqrt (2*(n:ℝ)*L)
  let h := 1/s
  let B := s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*n)
  let C := -23*L^4/1080 + L^2/16 - 1/128
  let D := -152*L^5/8505 + 13*L^3/135
  let Y := B + C*h^3 + D*h^4
  let k := (⌈B⌉).toNat
  have hb : B ≤ (k:ℝ) := (calendar_scale hn).2.2.2.2.2
  have hlo := sep n k hn hb
  rcases lt_or_ge (k:ℝ) (Y + h^5/5) with hnear | hfar
  · exact (collision_iff_integer (by omega : 0 < n) k).mpr (narrow n k hn hlo hnear)
  · exact (threshold_iff n k).mp ((true_threshold hn).2.2.2.trans (Nat.ceil_le.mpr hfar))

end OMA.R_oeis_a033810_R1_H1_R2
