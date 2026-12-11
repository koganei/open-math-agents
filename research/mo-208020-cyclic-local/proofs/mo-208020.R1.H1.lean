import OMAReductions.R_mo_208020_R1
import Mathlib

/-!
# The local probability of consecutive zero cyclic correlations

For the exact weighted law in MO 208020, the probability of d consecutive
zeros is asymptotic to (2 / sqrt (pi n))^d / 2 whenever d is positive
and d^3/n tends to zero. The conditional probability of the next zero is
then asymptotic to 2 / sqrt (pi n), including the asker's case i = 2.

Source: https://mathoverflow.net/questions/208020
Credit: @koganei. Sudharsan Rajendiran formalized the original random
variables. Para1lel established the exact Fourier formula, following
survexman's trace approach. Renatocastro33 observed that separated
windows provide upper bounds. The trace identity checked at the end was
also checked independently by para1lel (project note 2307994).
-/


namespace CyclicLocal
open Finset Classical
noncomputable section

def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem avg_congr {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a = g a) :
    avg f = avg g := congrArg avg (funext h)

theorem avg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    avg (fun a => ∑ i, f i a) = ∑ i, avg (f i) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

theorem avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_smul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avg (fun a => c * f a) = c * avg f := by simp [avg,←mul_sum,mul_div_assoc]

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  simp only [avg, Fintype.card_congr e, Equiv.sum_comp e]

theorem avg_pair {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun p : α × β => f p.1 p.2) = avg (fun a => avg (f a)) := by
  simp [avg,Fintype.sum_prod_type,←sum_div,div_div,mul_comm]

theorem avg_iid {ι β : Type*} [DecidableEq ι] [Fintype ι] [Fintype β] (f : ι → β → ℝ) :
    avg (fun x : ι → β => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp [avg,Fintype.prod_sum,prod_div_distrib]

/-- Uniform bits restricted to any injective list of positions are uniform. -/
theorem avg_restrict {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (e : α ↪ β)
    (f : (α → Bool) → ℝ) :
    avg (fun v : β → Bool => f (v ∘ e)) = avg f := by
  classical
  let S := Set.range e
  let t : α ≃ S := Equiv.ofInjective e e.injective
  let u : α ⊕ (Sᶜ : Set β) ≃ β := (Equiv.sumCongr t (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  let E : (β → Bool) ≃ (α → Bool) × ((Sᶜ : Set β) → Bool) :=
    (Equiv.arrowCongr u.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h (v : β → Bool) : (E v).1 = v ∘ e := by ext i; rfl
  calc
    _ = avg (fun v : β → Bool => f (E v).1) := avg_congr (fun v => by rw [h])
    _ = avg (fun p : (α → Bool) × ((Sᶜ : Set β) → Bool) => f p.1) := avg_equiv E (fun p => f p.1)
    _ = avg f := by rw [avg_pair (fun a _ => f a)]; simp_rw [avg_const]

theorem avg_cons (d : ℕ) (f : (Fin (d+1) → Bool) → ℝ) :
    avg f = avg (fun x : Fin d → Bool => (f (Fin.cons true x) + f (Fin.cons false x)) / 2) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Bool)
  have h := avg_equiv e f
  rw [←h]
  simp [avg,Fintype.sum_prod_type,e, Fin.consEquiv, sum_add_distrib, ←sum_div, add_comm]
  ring

end
end CyclicLocal

namespace CyclicLocal
open Finset Real Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1
def form {d : ℕ} (u : Fin d → ℝ) (x : Fin d → Bool) := ∑ i, u i * sign (x i)
def variance {d : ℕ} (u : Fin d → ℝ) := ∑ i, (u i)^2

theorem variance_nonneg {d} (u : Fin d → ℝ) : 0 ≤ variance u := sum_nonneg fun i _ => sq_nonneg (u i)

theorem variance_succ {d} (u : Fin (d+1) → ℝ) :
    variance u = (u 0)^2 + variance (u ∘ Fin.succ) := Fin.sum_univ_succ _

theorem form_cons {d} (u : Fin (d+1) → ℝ) (b : Bool) (x : Fin d → Bool) :
    form u (Fin.cons b x) = u 0 * sign b + form (u ∘ Fin.succ) x := by
  simp [form,Fin.sum_univ_succ]

theorem form_two {d} (u : Fin d → ℝ) :
    avg (fun x => (form u x)^2) = variance u := by
  induction d with
  | zero => simp [form,variance,avg]
  | succ d ih =>
    rw [avg_cons, variance_succ]
    calc
      _ = avg (fun x => (u 0)^2 + (form (u ∘ Fin.succ) x)^2) := by
        apply avg_congr; intro x; simp only [form_cons,sign,if_true,Bool.false_eq_true,if_false]; ring
      _ = _ := by rw [avg_add,avg_const,ih]

theorem form_four {d} (u : Fin d → ℝ) :
    avg (fun x => (form u x)^4) ≤ 3 * (variance u)^2 := by
  induction d with
  | zero => simp [form,variance,avg]
  | succ d ih =>
    let v := u ∘ Fin.succ
    rw [avg_cons,variance_succ]
    calc
      _ = avg (fun x => (u 0)^4 + (6*(u 0)^2*(form v x)^2 + (form v x)^4)) := by
        apply avg_congr; intro x; simp only [form_cons,sign,if_true,Bool.false_eq_true,if_false]; dsimp only [v];ring
      _ ≤ _ := by
        rw [avg_add,avg_const,avg_add,avg_smul,form_two]
        dsimp only [v] at *
        nlinarith [ih (u ∘ Fin.succ),sq_nonneg ((u 0)^2)]

theorem form_cos {d} (u : Fin d → ℝ) :
    avg (fun x => cos (form u x)) = ∏ i, cos (u i) := by
  induction d with
  | zero => simp [form,avg_const]
  | succ d ih =>
    rw [avg_cons, Fin.prod_univ_succ]
    calc
      _ = avg (fun x => cos (u 0) * cos (form (u ∘ Fin.succ) x)) := by
        apply avg_congr; intro x
        simp [form_cons,sign,Real.cos_add]
      _ = _ := by rw [avg_smul,ih];rfl

theorem form_scale {d} (c : ℝ) (u : Fin d → ℝ) (x : Fin d → Bool) :
    form (fun i => c * u i) x = c * form u x := by simp [form,mul_assoc,mul_sum]

theorem abs_form_sq {d} (u : Fin d → ℝ) (x : Fin d → Bool) :
    (form u x)^2 ≤ d * variance u := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Fin d))) u (fun i => sign (x i))
  have hs (b : Bool) : (sign b)^2 = 1 := by cases b <;> norm_num [sign]
  simpa [form,variance,hs,mul_comm] using h

end
end CyclicLocal

namespace CyclicLocal
open Finset Real Classical
noncomputable section

def window {n d : ℕ} (hn : 0 < n) (v : Fin n → Bool) (j : Fin n) (i : Fin d) : Bool :=
  v ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩

def overlapMean {n d : ℕ} (hn : 0 < n) (g : (Fin d → Bool) → ℝ) : ℝ :=
  avg (fun v => ∏ j, g (window hn v j))

def segment {n r d : ℕ} (a : ℕ) (h : a + r*d ≤ n) : Fin r × Fin d ↪ Fin n where
  toFun p := ⟨a+(finProdFinEquiv p).val, by have := (finProdFinEquiv p).isLt; omega⟩
  inj' := by
    intro p q e
    apply finProdFinEquiv.injective
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val e)

theorem avg_rows {r d : ℕ} (g : (Fin d → Bool) → ℝ) :
    avg (fun x : Fin r × Fin d → Bool => ∏ j, g (fun i => x (j,i))) = (avg g)^r := by
  let E := Equiv.curry (Fin r) (Fin d) Bool
  calc
    _ = avg (fun x : Fin r → Fin d → Bool => ∏ j, g (x j)) :=
      avg_equiv E (fun x => ∏ j, g (x j))
    _ = _ := by rw [avg_iid (fun _ : Fin r => g)];simp

theorem power_am {d : ℕ} (hd : 0 < d) (b : Fin d → ℝ) (h : ∀ i, 0 ≤ b i) :
    ∏ i, b i ≤ (d : ℝ)⁻¹ * ∑ i, b i ^ d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have H := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin d => (d:ℝ)⁻¹)
    (fun i => b i ^ d) (fun _ _ => by positivity)
    (by simp [nsmul_eq_mul,hd']) (fun i _ => pow_nonneg (h i) _)
  simpa only [Real.pow_rpow_inv_natCast (h _) hd.ne',mul_sum] using H

/-- Averages all residue classes of disjoint blocks by AM–GM. The same
random signs may occur in several blocks in the original cyclic product. -/
theorem blocks_upper {n d r : ℕ} (hn : 0 < n) (hd : 0 < d) (hsize : d+r*d ≤ n)
    (g : (Fin d → Bool) → ℝ) (h₀ : ∀ x, 0 ≤ g x) (h₁ : ∀ x, g x ≤ 1) :
    overlapMean hn g ≤ (avg (fun x => g x ^ d)) ^ r := by
  let st := segment (r:=r) (d:=d) 0 (by omega : 0+r*d ≤ n)
  let B (v : Fin n → Bool) (c : Fin d) := ∏ j : Fin r, g (window hn v (st (j,c)))
  have base (v : Fin n → Bool) : ∏ j, g (window hn v j) ≤ ∏ c, B v c := by
    have H := prod_le_prod_of_subset_of_le_one (f := fun j => g (window hn v j))
      (s := univ.map st) (t := univ) (subset_univ _) (fun _ _ => h₀ _) (fun _ _ _ => h₁ _)
    rw [prod_map,Fintype.prod_prod_type,prod_comm] at H
    exact H
  have block (c : Fin d) : avg (fun v => B v c ^ d) = (avg (fun x => g x ^ d)) ^ r := by
    let e := segment (r:=r) (d:=d) c.val (by have := c.isLt;omega : c.val+r*d ≤ n)
    have W (v : Fin n → Bool) (j : Fin r) : window hn v (st (j,c)) =
        fun i => (v ∘ e) (j,i) := by
      funext i
      apply congrArg v
      apply Fin.ext
      have H := (e (j,i)).isLt
      change c.val+(i.val+d*j.val) < n at H
      change ((0+(c.val+d*j.val))+i.val)%n = c.val+(i.val+d*j.val)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    calc
      _ = avg (fun v : Fin n → Bool => ∏ j : Fin r, g (fun i => (v ∘ e) (j,i)) ^ d) := by
        apply avg_congr; intro v; simp only [B,Finset.prod_pow,W]
      _ = avg (fun x : Fin r × Fin d → Bool => ∏ j : Fin r, g (fun i => x (j,i)) ^ d) :=
        avg_restrict e (fun x => ∏ j : Fin r, g (fun i => x (j,i)) ^ d)
      _ = _ := avg_rows (fun x => g x ^ d)
  calc
    _ ≤ avg (fun v => (d:ℝ)⁻¹ * ∑ c, B v c ^ d) := avg_mono (fun v =>
      (base v).trans (power_am hd (B v) (fun c => prod_nonneg fun j _ => h₀ _)))
    _ = _ := by rw [avg_smul,avg_sum];simp [block,nsmul_eq_mul,hd.ne']

end
end CyclicLocal

namespace CyclicLocal
open Real Finset Classical
noncomputable section

theorem sin_two_lower (x : ℝ) : x^2 - x^4 ≤ sin x ^ 2 := by
  have h₁ : |x| - |sin x| ≤ |x - sin x| := abs_sub_abs_le_abs_sub x (sin x)
  have h₂ := Real.abs_sub_sin_le x
  have h₃ : |x| + |sin x| ≤ 2 * |x| := by linarith [Real.abs_sin_le_abs (x:=x)]
  have H := mul_le_mul (h₁.trans h₂) h₃ (by positivity : 0 ≤ |x| + |sin x|)
    (by positivity : 0 ≤ |x| ^ 3 / 6)
  have h₄ : |x|^4 = x^4 := by rw [show 4=2*2 by decide,pow_mul,sq_abs,←pow_mul]
  nlinarith [sq_abs x,sq_abs (sin x),h₄,pow_nonneg (abs_nonneg x) 4]

theorem pow_loss (d : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (1-y)^d ≤ 1 - d*y + (d:ℝ)^2*y^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    have H := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hy')
    nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (pow_nonneg hy 3),
      mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (sq_nonneg y),sq_nonneg y]

theorem single_upper (d : ℕ) (x : ℝ) :
    (cos x ^ 2)^d ≤ 1 - d*x^2 + ((d:ℝ)^2+d)*x^4 := by
  have H := pow_loss d (sq_nonneg (sin x)) (Real.sin_sq_le_one x)
  rw [show 1 - sin x ^ 2 = cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]] at H
  have A := mul_le_mul_of_nonneg_left (sin_two_lower x) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have B := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg (sin x)) (Real.sin_sq_le_sq (x:=x)) 2) (sq_nonneg (d:ℝ))
  nlinarith

theorem mean_upper {d} (u : Fin d → ℝ) (m : ℕ) :
    avg (fun x => (cos (form u x)^2)^m) ≤ 1-m*variance u+
      3*((m:ℝ)^2+m)*(variance u)^2 := by
  have le := avg_mono (fun x : Fin d → Bool => single_upper m (form u x))
  have e (x : Fin d → Bool) : 1 - m*(form u x)^2+((m:ℝ)^2+m)*(form u x)^4 =
      1 + ((-(m:ℝ))*(form u x)^2 + ((m:ℝ)^2+m)*(form u x)^4) := by ring
  simp only [e,avg_add,avg_const,avg_smul,form_two] at le
  nlinarith [mul_le_mul_of_nonneg_left (form_four u) (by positivity : 0 ≤ (m:ℝ)^2+m)]

theorem single_lower (x : ℝ) (h : x^2 ≤ 1/2) :
    exp (-x^2 - 2*x^4) ≤ cos x ^ 2 := by
  have y : 0 < 1-x^2 := by linarith
  apply le_trans _ (show 1-x^2 ≤ cos x^2 by linarith [Real.sin_sq_add_cos_sq x,Real.sin_sq_le_sq (x:=x)])
  rw [← exp_log y]
  apply exp_le_exp.mpr
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos y)
  rw [le_sub_iff_add_le,←le_sub_iff_add_le',inv_eq_one_div]
  apply (div_le_iff₀ y).mpr
  nlinarith [mul_nonneg (sq_nonneg (x^2)) (by linarith : 0 ≤ 1-2*x^2)]

theorem exp_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    exp (avg f) ≤ avg (fun x => exp (f x)) := by
  let a := avg f
  have H (x : α) : exp a * ((f x - a)+1) ≤ exp (f x) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - a)) (exp_pos a).le
    rwa [←exp_add,add_sub_cancel] at t
  have h := avg_mono H
  have e (x : α) : (f x - a)+1 = f x + (1-a) := by ring
  simp only [e,avg_smul,avg_add,avg_const] at h
  simpa [a] using h

end
end CyclicLocal

namespace CyclicLocal
open Real Finset Classical
noncomputable section

def peak {n d} (hn : 0<n) (u : Fin d → ℝ) :=
  overlapMean hn (fun x => cos (form u x)^2)

def valley {n d} (hn : 0<n) (u : Fin d → ℝ) :=
  overlapMean hn (fun x => sin (form u x)^2)

theorem window_avg {n d} (hn : 0<n) (hd : d ≤ n) (j : Fin n) (f : (Fin d → Bool) → ℝ) :
    avg (fun v => f (window hn v j)) = avg f := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let e : Fin d ↪ Fin n := (Fin.castLEEmb hd).trans (Equiv.addLeft j).toEmbedding
  exact avg_restrict e f

theorem peak_lower {n d} (hn : 0<n) (hd : d ≤ n) (u : Fin d → ℝ)
    (hV : d * variance u ≤ 1/2) :
    exp (-(n:ℝ)*variance u-6*n*(variance u)^2) ≤ peak hn u := by
  let L (x : Fin d → Bool) := -(form u x)^2-2*(form u x)^4
  let S (v : Fin n → Bool) := ∑ j, L (window hn v j)
  have hS : avg S = n * avg L := by
    unfold S
    rw [avg_sum]
    simp_rw [window_avg hn hd]
    simp [nsmul_eq_mul]
  have hL : -variance u-6*(variance u)^2 ≤ avg L := by
    have e (x : Fin d → Bool) : L x = (-1)*(form u x)^2 + (-2)*(form u x)^4 := by unfold L;ring
    simp only [show L = _ from funext e,avg_add,avg_smul,form_two]
    linarith [form_four u]
  calc
    _ ≤ exp (avg S) := exp_le_exp.mpr (by rw [hS];nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    _ ≤ _ := exp_avg_le S
    _ ≤ _ := by
      apply avg_mono
      intro v
      unfold S
      rw [Real.exp_sum]
      apply prod_le_prod (fun _ _ => (exp_pos _).le)
      intro j _
      apply single_lower
      exact (abs_form_sq u _).trans hV

def countBlocks (n d : ℕ) := n/d-1

theorem blocks_size {n d} (hd : 0<d) (h : 4*d ≤ n) :
    let r := countBlocks n d
    d+r*d ≤ n ∧ n ≤ r*d+2*d ∧ n ≤ 2*(r*d) := by
  have hq : 4 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr h
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd
  have he : (countBlocks n d+1)*d = (n/d)*d := by
    congr 1;unfold countBlocks;omega
  have h3 : 3*d ≤ countBlocks n d*d := Nat.mul_le_mul_right _ (by unfold countBlocks;omega)
  rw [Nat.add_mul,one_mul] at he
  rw [Nat.mul_comm d (n/d)] at h1
  dsimp only
  omega

theorem peak_upper {n d} (hn : 0<n) (hd : 0<d) (h : 4*d ≤ n) (u : Fin d → ℝ) :
    peak hn u ≤ exp (-(n:ℝ)*variance u+2*d*variance u+6*n*d*(variance u)^2) := by
  let r := countBlocks n d
  obtain ⟨h1,h2,h3⟩ := blocks_size hd h
  have A := blocks_upper (r:=r) hn hd h1 (fun x => cos (form u x)^2)
    (fun x => sq_nonneg _) (fun x => cos_sq_le_one _)
  let V := variance u
  let E : ℝ := -(d:ℝ)*V+6*(d:ℝ)^2*V^2
  have hV := variance_nonneg u
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have B : avg (fun x => (cos (form u x)^2)^d) ≤ exp E := by
    apply le_trans (mean_upper u d)
    apply le_trans _ (add_one_le_exp E)
    dsimp only [E,V]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)
      (sub_nonneg.mpr hD)) (sq_nonneg (variance u))]
  have hp : 0 ≤ avg (fun x => (cos (form u x)^2)^d) := by unfold avg;positivity
  have br : (r:ℝ)*d ≤ n := by exact_mod_cast (show r*d ≤ n by dsimp [r];omega)
  have br' : (n:ℝ) ≤ r*d+2*d := by exact_mod_cast h2
  apply A.trans ((pow_le_pow_left₀ hp B r).trans ?_)
  rw [← Real.exp_nat_mul]
  apply exp_le_exp.mpr
  dsimp only [E,V]
  nlinarith [mul_le_mul_of_nonneg_right br' hV,
    mul_le_mul_of_nonneg_right br (mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (sq_nonneg (variance u)))]

end
end CyclicLocal

namespace CyclicLocal
open Real Finset Classical
noncomputable section

def inBox {d : ℕ} (u : Fin d → ℝ) := ∀ i, |u i| ≤ π/4

theorem char_product {d} (u : Fin d → ℝ) (hu : inBox u) :
    0 ≤ (∏ i, cos (2*u i)) ∧ (∏ i, cos (2*u i)) ≤ exp (-variance u/2) := by
  have hc (i : Fin d) : 0 ≤ cos (2*u i) := by
    have b := abs_le.mp (hu i)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [b.1],by linarith [b.2]⟩
  refine ⟨prod_nonneg fun i _ => hc i,?_⟩
  have he (i : Fin d) : cos (2*u i) ≤ exp (-(u i)^2/2) := by
    have h := cos_le_one_sub_mul_cos_sq (x:=2*u i) (by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hu i,pi_pos])
    apply h.trans
    apply le_trans _ (add_one_le_exp _)
    have hπ : 1/2 ≤ 8/π^2 := (le_div_iff₀ (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_lt_four,pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg (u i)),show (8:ℝ)/π^2 = 4*(2/π^2) by ring]
  apply (prod_le_prod (fun i _ => hc i) (fun i _ => he i)).trans_eq
  rw [←Real.exp_sum]
  congr 1
  simp [variance,←sum_neg_distrib,←sum_div]

theorem cos_mean {d} (u : Fin d → ℝ) :
    avg (fun x => cos (form u x)^2) = (1 + ∏ i, cos (2*u i))/2 := by
  have e (x : Fin d → Bool) : cos (form u x)^2 =
      (1/2 : ℝ) + (1/2 : ℝ) * cos (form (fun i => 2*u i) x) := by
    rw [form_scale,Real.cos_sq];ring
  simp only [e,avg_add,avg_const,avg_smul,form_cos]
  ring

theorem sin_mean {d} (u : Fin d → ℝ) :
    avg (fun x => sin (form u x)^2) = (1 - ∏ i, cos (2*u i))/2 := by
  have e (x : Fin d → Bool) : sin (form u x)^2 = 1 + (-1)*cos (form u x)^2 := by
    linarith [Real.sin_sq_add_cos_sq (form u x)]
  simp only [e,avg_add,avg_const,avg_smul,cos_mean];ring

theorem sin_power_bound {d} (hd : 0<d) (u : Fin d → ℝ) (hu : inBox u) :
    avg (fun x => (sin (form u x)^2)^d) ≤ 399/400 := by
  have H := avg_mono (fun x : Fin d → Bool => pow_le_pow_of_le_one
    (sq_nonneg (sin (form u x))) (sin_sq_le_one _) (show 1 ≤ d by omega))
  simp only [pow_one,sin_mean] at H
  linarith [(char_product u hu).1]

theorem cos_power_bound {d} (hd : 0<d) (u : Fin d → ℝ) (hu : inBox u)
    (h : 1/24 ≤ d*variance u) :
    avg (fun x => (cos (form u x)^2)^d) ≤ 399/400 := by
  let V := variance u
  have hv : 0<V := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d : (0:ℝ) ≤ d) hn]
  by_cases hbig : 1/48 ≤ V
  · have H := avg_mono (fun x : Fin d → Bool => pow_le_pow_of_le_one
      (sq_nonneg (cos (form u x))) (cos_sq_le_one _) (show 1 ≤ d by omega))
    simp only [pow_one,cos_mean] at H
    have hco := (char_product u hu).2
    have he : exp (-variance u/2) ≤ exp (-(1:ℝ)/96) := exp_le_exp.mpr (by dsimp [V] at hbig;linarith)
    have he' : exp (-(1:ℝ)/96) ≤ 96/97 := by
      rw [neg_div,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp ((1:ℝ)/96)]
    linarith
  · let m := ⌊1/(48*V)⌋₊
    have hm0 : 1 ≤ m := (Nat.le_floor_iff' (by decide)).mpr (by
      rw [le_div_iff₀ (by positivity)]; push_cast;linarith)
    have hm := Nat.floor_le (show 0 ≤ 1/(48*V) by positivity)
    have hm' := Nat.lt_floor_add_one (1/(48*V))
    change (m:ℝ) ≤ _ at hm
    change _ < (m:ℝ)+1 at hm'
    rw [le_div_iff₀ (by positivity)] at hm
    rw [div_lt_iff₀ (by positivity)] at hm'
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
    have hmV : 1/96 ≤ m*V := by nlinarith [mul_le_mul_of_nonneg_right hm1 hv.le]
    have hmd : m ≤ d := by
      have : (m:ℝ) ≤ d := (le_of_mul_le_mul_right (a:=V) (by dsimp [V] at *;nlinarith) hv)
      exact_mod_cast this
    have H := avg_mono (fun x : Fin d → Bool => pow_le_pow_of_le_one
      (sq_nonneg (cos (form u x))) (cos_sq_le_one _) hmd)
    apply H.trans ((mean_upper u m).trans ?_)
    change 1-m*V+3*((m:ℝ)^2+m)*V^2 ≤ _
    have ha : 0 ≤ m*V := by positivity
    have hb := mul_le_mul_of_nonneg_left (show m*V ≤ 1/48 by linarith) ha
    have hc := mul_le_mul_of_nonneg_left (show V ≤ 1/48 by linarith) ha
    nlinarith

theorem decay {n d} (hd : 0<d) (h : 4*d ≤ n) :
    (399/400 : ℝ) ^ (countBlocks n d) ≤ exp (-(n:ℝ)/(800*d)) := by
  let r := countBlocks n d
  obtain ⟨_,_,hr⟩ := blocks_size hd h
  have hrs : (n:ℝ) ≤ 2*(r*d) := by exact_mod_cast hr
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 399/400)
    (show (399:ℝ)/400 ≤ exp (-(1:ℝ)/400) by linarith [add_one_le_exp (-(1:ℝ)/400)]) r).trans
  rw [←exp_nat_mul]
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem valley_far {n d} (hn : 0<n) (hd : 0<d) (h : 4*d ≤ n)
    (u : Fin d → ℝ) (hu : inBox u) : valley hn u ≤ exp (-(n:ℝ)/(800*d)) := by
  apply (blocks_upper hn hd (blocks_size hd h).1 _ (fun _ => sq_nonneg _) (fun _ => sin_sq_le_one _)).trans
  apply (pow_le_pow_left₀ (by unfold avg;positivity) (sin_power_bound hd u hu) _).trans (decay hd h)

theorem peak_far {n d} (hn : 0<n) (hd : 0<d) (h : 4*d ≤ n)
    (u : Fin d → ℝ) (hu : inBox u) (hV : 1/24 ≤ d*variance u) :
    peak hn u ≤ exp (-(n:ℝ)/(800*d)) := by
  apply (blocks_upper hn hd (blocks_size hd h).1 _ (fun _ => sq_nonneg _) (fun _ => cos_sq_le_one _)).trans
  apply (pow_le_pow_left₀ (by unfold avg;positivity) (cos_power_bound hd u hu hV) _).trans (decay hd h)

end
end CyclicLocal

namespace CyclicLocal
open Real Finset Classical MeasureTheory OMA.S_mo_208020
noncomputable section

def halfIndex (t : ℝ) : ℤ := if t ≤ 1/4 then 0 else if t ≤ 3/4 then 1 else 2
def offset (t : ℝ) := t - (halfIndex t : ℝ)/2
def mark (t : ℝ) : ℝ := if t ≤ 1/4 then 1 else if t ≤ 3/4 then -1 else 1
def centered {d} (t : Fin d → unitInterval) (i : Fin d) : ℝ := π * offset (t i)
def parity {d} (t : Fin d → unitInterval) : ℝ := ∏ i, mark (t i)
def joint (n d : ℕ) : ℝ :=
  ∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
    if ∀ i : Fin d, C v w i = 0 then (1/2:ℝ)^n * weightW w else 0

def density {n d} (hn : 0<n) (t : Fin d → unitInterval) : ℝ :=
  peak hn (fun i => π*(t i : ℝ))

theorem density_fourier {n d} (hn : 0<n) :
    joint n (d+1) = ∫ t : Fin (d+1) → unitInterval, density hn t := by
  have eqv (v : Fin n → Bool) (w : Fin n → Fin 3) :
      (∀ i : Fin (d+1), C v w i = 0) ↔ ∀ i ≤ d, C v w i = 0 :=
    ⟨fun hi i h => hi ⟨i,by omega⟩,fun hi i => hi i (by omega)⟩
  unfold joint
  simp_rw [eqv]
  rw [OMA.R_mo_208020_R1.cyclic_lazy_fourier n d hn]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  unfold density peak overlapMean avg
  simp only [Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,←sum_div]
  congr 1
  apply sum_congr rfl
  intro v _
  apply prod_congr rfl
  intro j _
  have e (i : Fin (d+1)) : (entV v ((i.val+j.val)%n) : ℝ) = sign (window hn v j i) := by
    simp only [entV,dif_pos (Nat.mod_lt _ hn),Nat.add_comm i.val j.val,window,vval,sign]
    split <;> simp_all
  simp only [form,e,mul_assoc,mul_sum]

theorem centered_inBox {d} (t : Fin d → unitInterval) : inBox (centered t) := by
  intro i
  have h₀ := (t i).property.1
  have h₁ := (t i).property.2
  change 0 ≤ (t i : ℝ) at h₀
  change (t i : ℝ) ≤ 1 at h₁
  rw [centered,abs_mul,abs_of_pos pi_pos]
  have : |offset (t i)| ≤ 1/4 := by
    unfold offset halfIndex
    split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left this pi_pos.le]

theorem mark_sq (t : ℝ) : mark t ^ 2 = 1 := by unfold mark;split_ifs <;> norm_num

theorem parity_cases {d} (t : Fin d → unitInterval) : parity t = 1 ∨ parity t = -1 := by
  have : parity t ^ 2 = 1 := by rw [parity,←Finset.prod_pow];simp only [mark_sq,prod_const_one]
  exact (sq_eq_one_iff).mp this

theorem signed_shift {d} (t : Fin d → unitInterval) (x : Fin d → Bool) :
    cos (2*form (fun i => π*(t i : ℝ)) x) = parity t * cos (2*form (centered t) x) := by
  let k (i : Fin d) : ℤ := halfIndex (t i) * (if x i then 1 else -1)
  have h (i : Fin d) : (-1:ℝ)^(k i) = mark (t i) := by
    dsimp [k,halfIndex,mark];split_ifs <;> norm_num
  have hs (s : Finset (Fin d)) : (-1:ℝ)^(∑ i ∈ s,k i) = ∏ i ∈ s, mark (t i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ (by norm_num),h,ih]
  have he : 2*form (fun i => π*(t i : ℝ)) x = 2*form (centered t) x + (↑(∑ i,k i) : ℝ)*π := by
    unfold form
    push_cast
    rw [mul_sum,mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [centered,offset,k,sign]
    split <;> push_cast <;> ring
  rw [he,Real.cos_add_int_mul_pi,hs];rfl

theorem density_fold {n d} (hn : 0<n) (t : Fin d → unitInterval) :
    density hn t = if parity t = 1 then peak hn (centered t) else valley hn (centered t) := by
  have A := signed_shift t
  rcases parity_cases t with h | h
  · rw [if_pos h];unfold density peak
    congr 1; funext x;rw [Real.cos_sq,Real.cos_sq,A,h,one_mul]
  · rw [if_neg (by linarith : parity t ≠ 1)]
    unfold density peak valley
    congr 1; funext x
    rw [Real.cos_sq,A,h]
    linarith [Real.cos_sq (form (centered t) x),Real.sin_sq_add_cos_sq (form (centered t) x)]

end
end CyclicLocal

namespace CyclicLocal
open Real MeasureTheory Set Finset Classical
noncomputable section

def foldFun (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 1/4 then f x else if x ≤ 3/4 then s * f (x-1/2) else f (x-1)

theorem fold_scalar (s : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t : unitInterval, foldFun s f (t:ℝ)) = (1+s)*(∫ t in -(1/4:ℝ)..1/4, f t) := by
  let g := foldFun s f
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
    have part (T : Set ℝ) [DecidablePred (· ∈ T)] (hT : MeasurableSet T)
        {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume a b) (hv : IntervalIntegrable v volume a b) :
        IntervalIntegrable (T.piecewise u v) volume a b :=
      ⟨Integrable.piecewise hT (Integrable.integrableOn hu.1) (Integrable.integrableOn hv.1),
       Integrable.piecewise hT (Integrable.integrableOn hu.2) (Integrable.integrableOn hv.2)⟩
    apply part (Iic (1/4:ℝ)) measurableSet_Iic (hf.intervalIntegrable a b)
    apply part (Iic (3/4:ℝ)) measurableSet_Iic
    · exact (by fun_prop : Continuous (fun x : ℝ => s*f (x-1/2))).intervalIntegrable a b
    · exact (by fun_prop : Continuous (fun x : ℝ => f (x-1))).intervalIntegrable a b
  have h₁ : (∫ x in (0:ℝ)..1/4, g x) = ∫ x in (0:ℝ)..1/4, f x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    simp only [g,foldFun,if_pos hx.2.le]
  have h₂ : (∫ x in (1/4:ℝ)..3/4, g x) = s*(∫ x in -(1/4:ℝ)..1/4, f x) := by
    calc
      _ = ∫ x in (1/4:ℝ)..3/4, s*f (x-1/2) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        simp only [g,foldFun,if_neg (not_le.mpr hx.1),if_pos hx.2.le]
      _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right];norm_num
  have h₃ : (∫ x in (3/4:ℝ)..1, g x) = ∫ x in -(1/4:ℝ)..0, f x := by
    calc
      _ = ∫ x in (3/4:ℝ)..1, f (x-1) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx; have h := hx.1
        simp only [g,foldFun,if_neg (show ¬x≤1/4 by linarith),if_neg (not_le.mpr h)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right];norm_num
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (a:=-(1/4:ℝ)) (b:=0)) (hf.intervalIntegrable 0 (1/4:ℝ))
  calc
    _ = ∫ t in Icc (0:ℝ) 1, g t :=
      unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe g
    _ = ∫ t in (0:ℝ)..1, g t := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    _ = _ := by
      rw [←intervalIntegral.integral_add_adjacent_intervals (hg 0 (3/4)) (hg (3/4) 1),
        ←intervalIntegral.integral_add_adjacent_intervals (hg 0 (1/4)) (hg (1/4) (3/4)),h₁,h₂,h₃]
      linarith

def scalar (a x : ℝ) := exp (-a*(π*x)^2)
def arcMass (a : ℝ) := 2*(∫ x in -(1/4:ℝ)..1/4, scalar a x)
def bump (a : ℝ) (t : unitInterval) := scalar a (offset t)

theorem bump_integral (a : ℝ) : (∫ t : unitInterval,bump a t) = arcMass a := by
  have h := fold_scalar 1 (scalar a) (by unfold scalar;fun_prop)
  have e (t : unitInterval) : foldFun 1 (scalar a) t = bump a t := by
    unfold foldFun bump offset halfIndex; split_ifs <;> norm_num
  simpa only [e,one_add_one_eq_two,arcMass] using h

theorem signed_integral (a : ℝ) : (∫ t : unitInterval,mark t * bump a t) = 0 := by
  have h := fold_scalar (-1) (scalar a) (by unfold scalar;fun_prop)
  have e (t : unitInterval) : foldFun (-1) (scalar a) t = mark t * bump a t := by
    unfold foldFun bump mark offset halfIndex; split_ifs <;> norm_num
  simpa [e] using h

end
end CyclicLocal

namespace CyclicLocal
open Real Set MeasureTheory Finset Classical
noncomputable section

def scale (a : ℝ) := 2 / √(π*a)

theorem scale_pos {a : ℝ} (ha : 0<a) : 0<scale a := by unfold scale; positivity

theorem full_gauss {a : ℝ} (ha : 0<a) : (∫ x : ℝ,scalar a x) = scale a/2 := by
  have e (x : ℝ) : scalar a x = exp (-(a*π^2)*x^2) := by unfold scalar;congr 1;ring
  simp_rw [e]
  rw [integral_gaussian]
  have hp : π / (a*π^2) = (π*a)⁻¹ := by field_simp
  rw [hp,Real.sqrt_inv,scale];ring

theorem int_scalar {a : ℝ} (ha : 0<a) : Integrable (scalar a) := by
  have H := integrable_exp_neg_mul_sq (b:=a*π^2) (by positivity)
  apply H.congr
  apply Filter.Eventually.of_forall
  intro x
  change exp (-(a*π^2)*x^2) = exp (-a*(π*x)^2)
  congr 1
  ring

theorem scale_quarter {a : ℝ} (ha : 0<a) : scale (a/4) = 2*scale a := by
  rw [scale,scale,show π*(a/4) = π*a/4 by ring,Real.sqrt_div (by positivity)]
  norm_num; ring

theorem scale_half_le {a : ℝ} (ha : 0<a) : scale (a/2) ≤ 2*scale a := by
  rw [←scale_quarter ha]
  unfold scale
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt (by nlinarith [mul_pos pi_pos ha]))

theorem arc_bounds {a : ℝ} (ha : 0<a) :
    0 ≤ arcMass a ∧ arcMass a ≤ scale a ∧
      scale a * (1 - 2*exp (-a/8)) ≤ arcMass a := by
  let S := Icc (-(1/4:ℝ)) (1/4)
  have em : arcMass a = 2 * ∫ x in S, scalar a x := by
    rw [arcMass,intervalIntegral.integral_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4),integral_Icc_eq_integral_Ioc]
  have nn (b : ℝ) (x : ℝ) : 0 ≤ scalar b x := (exp_pos _).le
  have small := setIntegral_le_integral (s:=S) (int_scalar ha) (Filter.Eventually.of_forall (nn a))
  rw [full_gauss ha] at small
  have hn : 0 ≤ ∫ x in S, scalar a x := integral_nonneg (nn _)
  rw [em]
  refine ⟨by linarith,by linarith,?_⟩
  have I := integral_add_compl (μ:=volume) (s:=S) measurableSet_Icc (int_scalar ha)
  rw [full_gauss ha] at I
  have hh : 0<a/2 := by positivity
  have le (x : ℝ) (hx : x∈Sᶜ) : scalar a x ≤ exp (-a/8)*scalar (a/2) x := by
    have b : 1/4 ≤ |x| := by
      by_contra! h
      apply hx
      exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    have hp : 1/2 ≤ |π*x| := by
      rw [abs_mul,abs_of_pos pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left b pi_pos.le,Real.pi_gt_three]
    have hsq : 1/4 ≤ (π*x)^2 := by nlinarith [sq_abs (π*x),sq_nonneg (|π*x|-1/2)]
    unfold scalar
    rw [←exp_add];apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
  have Q := setIntegral_mono_on (int_scalar ha).integrableOn
    (((int_scalar hh).const_mul (exp (-a/8))).integrableOn) (measurableSet_Icc.compl) le
  rw [integral_const_mul] at Q
  have Q' := setIntegral_le_integral (s:=Sᶜ) (int_scalar hh) (Filter.Eventually.of_forall (nn _))
  rw [full_gauss hh] at Q'
  nlinarith [mul_le_mul_of_nonneg_left Q' (exp_pos (-a/8)).le,
    mul_le_mul_of_nonneg_left (scale_half_le ha) (exp_pos (-a/8)).le]

end
end CyclicLocal

namespace CyclicLocal
open Real MeasureTheory Set Finset Classical
noncomputable section

def gaussian {d} (a : ℝ) (t : Fin d → unitInterval) := exp (-a*variance (centered t))
def evenGaussian {d} (a : ℝ) (t : Fin d → unitInterval) := if parity t = 1 then gaussian a t else 0

theorem meas_offset : Measurable offset := by
  have e (x : ℝ) : offset x = if x ≤ 1/4 then x else if x ≤ 3/4 then x-1/2 else x-1 := by
    unfold offset halfIndex;split_ifs <;> norm_num
  simp_rw [show offset = _ from funext e]
  exact Measurable.ite measurableSet_Iic measurable_id (Measurable.ite measurableSet_Iic
    (measurable_id.sub measurable_const) (measurable_id.sub measurable_const))

theorem meas_mark : Measurable mark := by
  exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic measurable_const measurable_const)

theorem meas_parity (d : ℕ) : Measurable (parity (d:=d)) := by
  have hm := meas_mark
  unfold parity;fun_prop

theorem meas_gauss (d : ℕ) (a : ℝ) : Measurable (gaussian (d:=d) a) := by
  have hm := meas_offset
  unfold gaussian variance centered;fun_prop

theorem gaussian_le_one {d} {a : ℝ} (ha : 0≤a) (t : Fin d → unitInterval) :
    gaussian a t ≤ 1 := exp_le_one_iff.mpr (by have := variance_nonneg (centered t);nlinarith)

theorem gauss_int {d} {a : ℝ} (ha : 0≤a) : Integrable (gaussian (d:=d) a) := by
  apply Integrable.of_bound (meas_gauss _ _).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun t => by rw [Real.norm_of_nonneg (show 0 ≤ gaussian a t from (exp_pos _).le)];exact gaussian_le_one ha t)

theorem even_int {d} {a : ℝ} (ha : 0≤a) : Integrable (evenGaussian (d:=d) a) :=
  (gauss_int ha).indicator (measurableSet_eq_fun (meas_parity d) measurable_const)

theorem density_int {n d} (hn : 0<n) : Integrable (density (n:=n) (d:=d) hn) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold density peak overlapMean avg form
  fun_prop

theorem density_nn {n d} (hn : 0<n) (t : Fin d → unitInterval) : 0 ≤ density hn t := by
  unfold density peak overlapMean avg
  positivity

theorem gauss_product {d} (a : ℝ) (t : Fin d → unitInterval) : gaussian a t = ∏ i,bump a (t i) := by
  unfold gaussian variance centered bump scalar
  rw [mul_sum,Real.exp_sum]

theorem gauss_mass (d : ℕ) (a : ℝ) : (∫ t : Fin d → unitInterval, gaussian a t) = arcMass a ^ d := by
  simp_rw [gauss_product]
  rw [integral_fintype_prod_volume_eq_prod]
  simp [bump_integral]

theorem even_mass {d : ℕ} (hd : 0<d) {a : ℝ} (ha : 0≤a) :
    (∫ t : Fin d → unitInterval, evenGaussian a t) = arcMass a ^ d / 2 := by
  let H (t : Fin d → unitInterval) := parity t * gaussian a t
  have hH : Integrable H := by
    apply Integrable.of_bound ((meas_parity d).mul (meas_gauss d a)).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall;intro t
    rcases parity_cases t with h | h <;>
      simpa [H,h,abs_of_nonneg (show 0 ≤ gaussian a t from (exp_pos _).le)] using gaussian_le_one ha t
  have prodH (t : Fin d → unitInterval) : H t = ∏ i,mark (t i) * bump a (t i) := by
    unfold H parity;rw [gauss_product,prod_mul_distrib]
  have zero : (∫ t : Fin d → unitInterval,H t) = 0 := by
    simp_rw [prodH]
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) (x : unitInterval) => mark x * bump a x)]
    simp [signed_integral,hd.ne']
  have e (t : Fin d → unitInterval) : evenGaussian a t = (gaussian a t + H t)/2 := by
    rcases parity_cases t with h | h <;> norm_num [evenGaussian,H,h]
  simp_rw [e]
  rw [integral_div,integral_add (gauss_int ha) hH,zero,add_zero,gauss_mass]

end
end CyclicLocal

namespace CyclicLocal
open Real MeasureTheory Finset Classical
noncomputable section

theorem point_squeeze {n d : ℕ} (hn : 0<n) (hd : 0<d) (h : 8*d ≤ n)
    {R E A : ℝ} (hR : 0 ≤ R) (_hA : 0 ≤ A) (hsmall : d*R ≤ 1/2)
    (herr : 2*(d:ℝ)*R+6*(n:ℝ)*d*R^2 ≤ E) (haR : A*d ≤ n*R) (t : Fin d → unitInterval) :
    let B := exp (-A*d/4) * gaussian ((n:ℝ)/4) t
    exp (-E) * evenGaussian n t ≤ density hn t + B ∧
    density hn t ≤ exp E * evenGaussian n t + B + exp (-(n:ℝ)/(800*d)) := by
  let V := variance (centered t)
  have vn : 0 ≤ V := variance_nonneg _
  have dn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have dn' : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hn' : (8:ℝ)*d ≤ n := by exact_mod_cast h
  have he : 0 ≤ E := (by positivity : 0 ≤ 2*(d:ℝ)*R+6*(n:ℝ)*d*R^2).trans herr
  have bnn : 0 ≤ exp (-A*d/4)*gaussian ((n:ℝ)/4) t := mul_nonneg (exp_pos _).le (exp_pos _).le
  have dnns := density_nn hn t
  dsimp only
  by_cases hp : parity t = 1
  · rw [density_fold,if_pos hp,evenGaussian,if_pos hp]
    by_cases near : V ≤ R
    · have V2 := pow_le_pow_left₀ vn near 2
      have C : 6*n*V^2 ≤ E := by
        have D := mul_le_mul_of_nonneg_right dn (sq_nonneg V)
        nlinarith [mul_le_mul_of_nonneg_left V2 (by positivity : 0 ≤ 6*(n:ℝ)*d),
          mul_le_mul_of_nonneg_left D nn,mul_nonneg dn' hR]
      have C' : 2*d*V+6*n*d*V^2 ≤ E := by
        nlinarith [mul_le_mul_of_nonneg_left near dn',
          mul_le_mul_of_nonneg_left V2 (by positivity : 0 ≤ 6*(n:ℝ)*d)]
      have L := peak_lower hn (show d≤n by omega) (centered t) ((mul_le_mul_of_nonneg_left near dn').trans hsmall)
      have U := peak_upper hn hd (by omega) (centered t)
      constructor
      · apply le_trans _ (L.trans (le_add_of_nonneg_right bnn))
        unfold gaussian;rw [←exp_add];apply exp_le_exp.mpr
        change _ ≤ -(n:ℝ)*V-6*n*V^2;linarith
      · apply U.trans
        apply le_trans _ ((le_add_of_nonneg_right bnn).trans (le_add_of_nonneg_right (exp_pos _).le))
        unfold gaussian;rw [←exp_add];apply exp_le_exp.mpr
        change -(n:ℝ)*V+2*d*V+6*n*d*V^2 ≤ E + -(n:ℝ)*V;linarith
    · have farV : A*d ≤ n*V := haR.trans (mul_le_mul_of_nonneg_left (le_of_not_ge near) nn)
      have bg : exp (-(n:ℝ)*V/2) ≤ exp (-A*d/4) * gaussian ((n:ℝ)/4) t := by
        unfold gaussian;rw [←exp_add];apply exp_le_exp.mpr
        change _ ≤ -A*d/4 + -((n:ℝ)/4)*V;linarith
      have smallG : exp (-E) * gaussian n t ≤ exp (-(n:ℝ)*V/2) := by
        unfold gaussian;rw [←exp_add];apply exp_le_exp.mpr
        change -E + -(n:ℝ)*V ≤ _;nlinarith [mul_nonneg nn vn]
      have p : 0 ≤ peak hn (centered t) := by rwa [density_fold,if_pos hp] at dnns
      refine ⟨smallG.trans (bg.trans (le_add_of_nonneg_left p)),?_⟩
      by_cases moderate : (d:ℝ)*V ≤ 1/24
      · have U := peak_upper hn hd (by omega) (centered t)
        have U' : peak hn (centered t) ≤ exp (-(n:ℝ)*V/2) := by
          apply U.trans (exp_le_exp.mpr ?_)
          change -(n:ℝ)*V + 2*d*V + 6*n*d*V^2 ≤ _
          nlinarith [mul_le_mul_of_nonneg_right hn' vn,
            mul_le_mul_of_nonneg_right moderate (mul_nonneg nn vn)]
        have Epos : 0 ≤ exp E * gaussian n t := mul_nonneg (exp_pos _).le (exp_pos _).le
        linarith [U'.trans bg,exp_pos (-(n:ℝ)/(800*d))]
      · have U := peak_far hn hd (by omega) (centered t) (centered_inBox _) (le_of_not_ge moderate)
        linarith [mul_nonneg (exp_pos E).le (show 0 ≤ gaussian n t from (exp_pos _).le)]
  · rw [density_fold,if_neg hp,evenGaussian,if_neg hp,mul_zero,mul_zero]
    have p : 0 ≤ valley hn (centered t) := by rwa [density_fold,if_neg hp] at dnns
    have Vb := valley_far hn hd (by omega) (centered t) (centered_inBox _)
    constructor <;> linarith

theorem mass_squeeze {n d : ℕ} (hn : 0<n) (hd : 0<d) (h : 8*d ≤ n)
    {R E A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hsmall : d*R ≤ 1/2)
    (herr : 2*(d:ℝ)*R+6*(n:ℝ)*d*R^2 ≤ E) (haR : A*d ≤ n*R) :
    let B := exp (-A*d/4) * arcMass ((n:ℝ)/4)^d
    exp (-E) * (arcMass n^d/2) ≤ joint n d + B ∧
    joint n d ≤ exp E * (arcMass n^d/2) + B + exp (-(n:ℝ)/(800*d)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let d := k+1
  have pt := point_squeeze hn hd h hR hA hsmall herr haR
  have ii := density_int (d:=d) hn
  have ig := gauss_int (d:=d) (by positivity : 0 ≤ (n:ℝ)/4)
  have ie := even_int (d:=d) (Nat.cast_nonneg n)
  have it := ig.const_mul (exp (-A*d/4))
  have l := integral_mono ((ie.const_mul (exp (-E)))) (ii.add it) (fun t => (pt t).1)
  have u := integral_mono (((ii))) (((ie.const_mul (exp E)).add it).add (integrable_const _)) (fun t => (pt t).2)
  have evenval := even_mass (d:=d) (by dsimp [d];omega) (Nat.cast_nonneg n)
  simp only [Pi.add_apply] at l u
  have topAdd := integral_add ((ie.const_mul (exp E)).add it)
    (integrable_const (exp (-(n:ℝ)/(800*d))))
  have midAdd := integral_add (ie.const_mul (exp E)) it
  have botAdd := integral_add ii it
  simp only [Pi.add_apply,d] at topAdd midAdd botAdd u l evenval
  rw [topAdd,midAdd] at u
  rw [botAdd] at l
  simp only [integral_const_mul,evenval,gauss_mass] at l u
  simp at u
  rw [density_fourier hn]
  exact ⟨l,by simpa using u⟩

end
end CyclicLocal

namespace CyclicLocal
open Real Classical
noncomputable section

def mainMass (n d : ℕ) := scale n ^ d / 2
def normalized (n d : ℕ) := joint n d / mainMass n d
def dimError (n d : ℕ) : ℝ := (d:ℝ)^3/n

theorem relative_bounds {n d : ℕ} (hn : 0<n) (hd : 0<d) (h : 8*d ≤ n)
    {A : ℝ} (hA : 0 ≤ A) (hsmall : A*dimError n d ≤ 1/2) :
    let E := (2*A+6*A^2)*dimError n d
    let B := 2*(2*exp (-A/4))^d
    let T := 2*exp (-(n:ℝ)/(800*d)) / scale n^d
    exp (-E)*(1-2*d*exp (-(n:ℝ)/8)) - B ≤ normalized n d ∧
    normalized n d ≤ exp E + B + T := by
  let R : ℝ := A*d/n
  let E := (2*A+6*A^2)*dimError n d
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have dp : (1:ℝ)≤d := by exact_mod_cast hd
  have sp := scale_pos np
  have mp : 0 < mainMass n d := by unfold mainMass;positivity
  have dr : (d:ℝ)*R ≤ A*dimError n d := by
    unfold R dimError
    rw [mul_div_assoc',mul_div_assoc',div_le_div_iff_of_pos_right np]
    nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg (d:ℝ))) (sub_nonneg.mpr dp)]
  have er : 2*(d:ℝ)*R+6*(n:ℝ)*d*R^2 ≤ E := by
    dsimp [E,R,dimError]
    field_simp [np.ne']
    nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg (d:ℝ))) (sub_nonneg.mpr dp)]
  have ar : A*d ≤ n*R := by dsimp [R];field_simp;exact le_rfl
  obtain ⟨lo,hi⟩ := mass_squeeze hn hd h (R:=R) (E:=E) (A:=A) (by dsimp [R];positivity)
    hA (dr.trans hsmall) er ar
  dsimp only at lo hi ⊢
  have an := arc_bounds np
  have ac := arc_bounds (by positivity : 0<(n:ℝ)/4)
  have L : 1-2*d*exp (-(n:ℝ)/8) ≤ arcMass n^d / scale n^d := by
    have a0 : 0 ≤ arcMass n / scale n := div_nonneg an.1 sp.le
    have aratio : 1-2*exp (-(n:ℝ)/8) ≤ arcMass n / scale n :=
      (le_div_iff₀ sp).mpr (by linarith [an.2.2])
    have bern := one_add_mul_sub_le_pow (a:=arcMass n / scale n) (by linarith : -1 ≤ arcMass n/scale n) d
    rw [div_pow] at bern
    nlinarith [mul_le_mul_of_nonneg_left aratio (Nat.cast_nonneg d : (0:ℝ)≤d)]
  have U := pow_le_pow_left₀ an.1 an.2.1 d
  have UC := pow_le_pow_left₀ ac.1 ac.2.1 d
  rw [scale_quarter np,mul_pow] at UC
  have EB : exp (-A*d/4) = exp (-A/4)^d := by rw [←exp_nat_mul];congr 1;ring
  have cut : exp (-A*d/4)*arcMass ((n:ℝ)/4)^d ≤
      (2*(2*exp (-A/4))^d)*mainMass n d := by
    rw [EB,mul_pow,mainMass]
    nlinarith [mul_le_mul_of_nonneg_left UC (pow_nonneg (exp_pos (-A/4)).le d)]
  have LC : (1-2*d*exp (-(n:ℝ)/8))*mainMass n d ≤ arcMass n^d/2 := by
    rw [le_div_iff₀ (pow_pos sp d)] at L
    unfold mainMass;linarith
  have UC' : arcMass n^d/2 ≤ mainMass n d := by unfold mainMass;linarith
  have rat : (2*exp (-(n:ℝ)/(800*d)) / scale n^d)*mainMass n d = exp (-(n:ℝ)/(800*d)) := by
    unfold mainMass;field_simp
  change _ ≤ joint n d / mainMass n d ∧ joint n d / mainMass n d ≤ _
  constructor
  · apply (le_div_iff₀ mp).mpr
    nlinarith [mul_le_mul_of_nonneg_left LC (exp_pos (-E)).le]
  · apply (div_le_iff₀ mp).mpr
    nlinarith [mul_le_mul_of_nonneg_left UC' (exp_pos E).le]

end
end CyclicLocal

namespace CyclicLocal
open Real Filter Classical
open scoped Topology
noncomputable section

def cubeScale (n : ℕ) := (n:ℝ)^((1:ℝ)/3)

theorem cubeScale_pow (n : ℕ) : (cubeScale n)^3 = n := by
  rw [cubeScale,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

theorem cubeScale_lim : Tendsto cubeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop

theorem small_log : ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ cubeScale n/1600 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).bound
    (show (0:ℝ)<1/1600 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n H hn
  have np : (1:ℝ)≤n := by exact_mod_cast hn
  change ‖log (n:ℝ)‖ ≤ 1/1600 * ‖(n:ℝ)^((1:ℝ)/3)‖ at H
  rw [Real.norm_of_nonneg (log_nonneg np),Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at H
  unfold cubeScale
  linarith

theorem far_relative {n d : ℕ} (hn : 1≤n) (hd : 0<d) (hdn : (d:ℝ)^3 ≤ n)
    (hl : log (n:ℝ) ≤ cubeScale n/1600) :
    2*exp (-(n:ℝ)/(800*d)) / scale n^d ≤ 2*exp (-cubeScale n/1600) := by
  let q := cubeScale n
  have q0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have q3 : q^3 = n := cubeScale_pow n
  have d0 : (0:ℝ)<d := by exact_mod_cast hd
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have dq : (d:ℝ) ≤ q := by
    by_contra! H
    nlinarith [pow_lt_pow_left₀ H q0 (by decide : 3≠0)]
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have q1 : 1 ≤ q := d1.trans dq
  have sp := scale_pos (by linarith : (0:ℝ)<n)
  have sc : (scale n)⁻¹ ≤ n := by
    unfold scale
    rw [inv_div,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg n : (0:ℝ)≤n),
        mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sub_nonneg.mpr n1)]
  have ex : (scale n)⁻¹ ^ d ≤ exp (d*log (n:ℝ)) := by
    rw [exp_nat_mul,exp_log (by linarith : (0:ℝ)<n)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr sp.le) sc d
  have hr : d^2 * log (n:ℝ) ≤ (n:ℝ)/1600 := by
    have le := pow_le_pow_left₀ d0.le dq 2
    change (d:ℝ)^2*log (n:ℝ) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right le q0]
  have qr : q*(d:ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left dq q0,
      mul_le_mul_of_nonneg_left q1 (sq_nonneg q)]
  have arg : -(n:ℝ)/(800*d) + d*log (n:ℝ) ≤ -q/1600 := by
    apply (le_of_mul_le_mul_right (a:=(800:ℝ)*d) _ (by positivity))
    field_simp [d0.ne'];nlinarith
  calc
    _ = 2*(exp (-(n:ℝ)/(800*d))*((scale n)⁻¹)^d) := by rw [inv_pow];ring
    _ ≤ 2*(exp (-(n:ℝ)/(800*d))*exp (d*log (n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ex (exp_pos _).le) (by norm_num)
    _ ≤ _ := by rw [←exp_add];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr arg) (by norm_num)

theorem distant_error_lim : Tendsto (fun n : ℕ => 2*exp (-cubeScale n/1600)) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp (cubeScale_lim.atTop_div_const (by norm_num : (0:ℝ)<1600))
  simpa [Function.comp_def,neg_div] using h.const_mul 2

theorem scalar_error_lim : Tendsto (fun n : ℕ => 2*n*exp (-(n:ℝ)/8)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/8) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [mul_zero] using (h.const_mul 2).congr (fun n => by
    change 2*((n:ℝ)^((1:ℝ))*exp (-(1/8:ℝ)*n)) = _
    rw [Real.rpow_one,show -(1/8:ℝ)*n = -(n:ℝ)/8 by ring];ring)

end
end CyclicLocal

namespace CyclicLocal
open Real Filter Classical
open scoped Topology
noncomputable section

/-- A Laplace cutoff which grows while its Taylor error tends to zero. -/
def cutoff (x : ℝ) := x^(-(1:ℝ)/4)

theorem cutoff_id {x : ℝ} (hx : 0<x) :
    cutoff x*x = x^((3:ℝ)/4) ∧ (cutoff x)^2*x = x^((1:ℝ)/2) := by
  unfold cutoff
  have one : x = x^((1:ℝ)) := (Real.rpow_one x).symm
  constructor
  · conv_lhs => rhs;rw [one]
    rw [←Real.rpow_add hx];norm_num
  · rw [←Real.rpow_mul_natCast hx.le]
    conv_lhs => rhs;rw [one]
    rw [←Real.rpow_add hx];norm_num

/-- Sharp relative asymptotic for the exact finite weighted prefix event,
uniform along any positive dimension sequence satisfying d³/n → 0. -/
theorem growing_local_limit (d : ℕ → ℕ) (hd : ∀ᶠ n in atTop, 0<d n)
    (h : Tendsto (fun n => dimError n (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => normalized n (d n)) atTop (𝓝 1) := by
  let x (n : ℕ) := dimError n (d n)
  let A (n : ℕ) := cutoff (x n)
  let E (n : ℕ) := (2*A n+6*(A n)^2)*x n
  have xp : ∀ᶠ n in atTop,0<x n := by
    filter_upwards [hd,eventually_ge_atTop 1] with n hn hn'
    dsimp [x,dimError];positivity
  have xl : Tendsto x atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨h,xp⟩
  have Al : Tendsto A atTop atTop := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1:ℝ)/4<0)).comp xl
  have h₁ := h.rpow_const_nhds_zero (by norm_num : (0:ℝ)<3/4)
  have h₂ := h.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/2)
  have ax : Tendsto (fun n => A n*x n) atTop (𝓝 0) := h₁.congr' (xp.mono fun n hn => (cutoff_id hn).1.symm)
  have El : Tendsto E atTop (𝓝 0) := by
    have H := (h₁.const_mul 2).add (h₂.const_mul 6)
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [mul_zero,add_zero] using H).congr'
    filter_upwards [xp] with n nh
    change 2*(x n)^((3:ℝ)/4)+6*(x n)^((1:ℝ)/2) = _
    rw [←(cutoff_id nh).1,←(cutoff_id nh).2]
    dsimp [E,A];ring
  have size : ∀ᶠ n in atTop, 8*d n ≤ n ∧ ((d n:ℝ)^3 ≤ n) := by
    filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1/8),hd,eventually_ge_atTop 1] with n hn dd nn
    change (d n:ℝ)^3/n<1/8 at hn
    have np : (0:ℝ)<n := by exact_mod_cast nn
    rw [div_lt_iff₀ np] at hn
    have D : (1:ℝ) ≤ d n := by exact_mod_cast dd
    have D' : (d n:ℝ) ≤ (d n:ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr D) (sq_nonneg (d n:ℝ)), mul_nonneg (sub_nonneg.mpr D) (Nat.cast_nonneg (d n) : (0:ℝ)≤d n)]
    constructor
    · exact_mod_cast (show 8*(d n:ℝ) ≤ n by linarith)
    · linarith
  have B : Tendsto (fun n => 2*exp (-A n/4)) atTop (𝓝 0) := by
    have H := tendsto_exp_neg_atTop_nhds_zero.comp (Al.atTop_div_const (by norm_num : (0:ℝ)<4))
    simpa only [Function.comp_def,neg_div,mul_zero] using H.const_mul 2
  let B' (n : ℕ) := 2*(2*exp (-A n/4))^(d n)
  have bLim : Tendsto B' atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun n => 2*(2*exp (-A n/4))) _ _ (by simpa only [mul_zero] using B.const_mul 2)
    · exact Filter.Eventually.of_forall (fun n => by dsimp [B'];positivity)
    · filter_upwards [B.eventually_lt_const zero_lt_one,hd] with n hn dd
      have hb := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*exp (-A n/4)) hn.le (show 1≤d n from dd)
      rw [pow_one] at hb
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have scalarLim : Tendsto (fun n => 2*(d n:ℝ)*exp (-(n:ℝ)/8)) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun n : ℕ => 2*n*exp (-(n:ℝ)/8)) _ _ scalar_error_lim
    · exact Filter.Eventually.of_forall (fun n => by positivity)
    · filter_upwards [size] with n hn
      have le : (d n:ℝ) ≤ n := by exact_mod_cast (show d n ≤ n by omega)
      gcongr
  let L (n : ℕ) := exp (-E n)*(1-2*(d n:ℝ)*exp (-(n:ℝ)/8))-B' n
  let U (n : ℕ) := exp (E n)+B' n + 2*exp (-cubeScale n/1600)
  have Ll : Tendsto L atTop (𝓝 1) := by
    simpa [L] using (El.neg.rexp.mul (tendsto_const_nhds.sub scalarLim)).sub bLim
  have Ul : Tendsto U atTop (𝓝 1) := by
    simpa [U] using (El.rexp.add bLim).add distant_error_lim
  have bounds : ∀ᶠ n in atTop, L n ≤ normalized n (d n) ∧ normalized n (d n) ≤ U n := by
    filter_upwards [size,hd,xp,ax.eventually_lt_const (by norm_num : (0:ℝ)<1/2),small_log,
      eventually_ge_atTop 1] with n sz dd xx aa logBound nn
    have hs := relative_bounds nn dd sz.1 (A:=A n) (Real.rpow_nonneg xx.le _) aa.le
    exact ⟨hs.1,hs.2.trans (add_le_add_right (far_relative nn dd sz.2 logBound) _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' Ll Ul (bounds.mono fun _ hn => hn.1) (bounds.mono fun _ hn => hn.2)

end
end CyclicLocal

namespace CyclicLocal
open Real Finset Filter Classical OMA.S_mo_208020
open scoped Topology
noncomputable section

noncomputable def conditional (n i : ℕ) := joint n (i+1) / joint n i

theorem joint_pos (n d : ℕ) : 0 < joint n d := by
  let v : Fin n → Bool := fun _ => false
  let w : Fin n → Fin 3 := fun _ => 0
  let term (v : Fin n → Bool) (w : Fin n → Fin 3) : ℝ :=
    if ∀ i : Fin d,C v w i=0 then (1/2:ℝ)^n*weightW w else 0
  have nn (v' : Fin n → Bool) (w' : Fin n → Fin 3) : 0 ≤ term v' w' := by
    unfold term weightW;split_ifs
    · apply mul_nonneg (by positivity)
      apply prod_nonneg;intro i _;split_ifs <;> norm_num
    · rfl
  have z (i : Fin d) : C v w i = 0 := by
    unfold C
    apply sum_eq_zero;intro j hj
    simp [entW,Finset.mem_range.mp hj,w,wval]
  have p : 0 < term v w := by simp [term,z,weightW,w]
  have a := single_le_sum (s:=univ) (f:=term v) (fun j _ => nn v j) (mem_univ w)
  have b := single_le_sum (s:=univ) (f:=fun v' => ∑ w',term v' w')
    (fun v' _ => sum_nonneg fun w' _ => nn v' w') (mem_univ v)
  exact p.trans_le (a.trans b)

theorem zero_length (n : ℕ) : joint n 0 = 1 := by
  have SW : ∑ w : Fin n → Fin 3, weightW w = 1 := by
    unfold weightW
    rw [←Fintype.prod_sum (fun (_ : Fin n) (b : Fin 3) => if b=0 then (1/2:ℝ) else 1/4)]
    have h : (∑ b : Fin 3, if b=0 then (1/2:ℝ) else 1/4) = 1 := by
      rw [Fin.sum_univ_three];norm_num [show (2 : Fin 3) ≠ 0 by decide]
    simp only [h,Finset.prod_const_one]
  unfold joint
  simp [←mul_sum,SW,nsmul_eq_mul]

theorem successor_error (i : ℕ → ℕ) (hi : ∀ᶠ n : ℕ in atTop, 0 < i n)
    (h : Tendsto (fun n => dimError n (i n)) atTop (𝓝 0)) :
    Tendsto (fun n => dimError n (i n+1)) atTop (𝓝 0) := by
  apply squeeze_zero' (g:=fun n => 8*dimError n (i n)) _ _ (by simpa using h.const_mul 8)
  · exact Filter.Eventually.of_forall fun n => by unfold dimError;positivity
  · filter_upwards [hi] with n hn
    have dp : (1:ℝ) ≤ i n := by exact_mod_cast hn
    unfold dimError
    rw [mul_div_assoc',Nat.cast_add,Nat.cast_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (i n:ℝ)+1)
      (by linarith : (i n:ℝ)+1 ≤ 2*i n) 3]

/-- The conditional probability asked for in question 1. -/
theorem conditional_limit (i : ℕ → ℕ) (hi : ∀ᶠ n : ℕ in atTop,0 < i n)
    (h : Tendsto (fun n => (i n:ℝ)^3/n) atTop (𝓝 0)) :
    Tendsto (fun n => conditional n (i n) * √(π*n)/2) atTop (𝓝 1) := by
  have h₀ := growing_local_limit i hi h
  have h₁ := growing_local_limit (fun n => i n+1) (Filter.Eventually.of_forall fun _ => Nat.succ_pos _)
    (successor_error i hi h)
  have hr := h₁.div h₀ (by norm_num : (1:ℝ)≠0)
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa only [div_self (one_ne_zero : (1:ℝ)≠0)] using hr).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have sp := scale_pos np
  have sq : 0 < √(π*(n:ℝ)) := by positivity
  unfold normalized mainMass conditional
  simp only [Pi.div_apply,pow_succ]
  field_simp [sp.ne',(joint_pos n (i n)).ne']
  unfold scale
  field_simp [sq.ne']

theorem fixed_error (i : ℕ) : Tendsto (fun n : ℕ => (i:ℝ)^3/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem z_two : Tendsto (fun n => conditional n 2 * √(π*n)/2) atTop (𝓝 1) :=
  conditional_limit (fun _ => 2) (Filter.Eventually.of_forall fun _ => by decide) (fixed_error 2)

theorem z_zero : Tendsto (fun n => conditional n 0 * √(π*n)) atTop (𝓝 1) := by
  have H := growing_local_limit (fun _ => 1) (Filter.Eventually.of_forall fun _ => by decide) (fixed_error 1)
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have sq : 0 < √(π*(n:ℝ)) := by positivity
  simp [conditional,zero_length,normalized,mainMass,scale,div_eq_mul_inv]
  exact Or.inl (by ring)

end
end CyclicLocal

namespace CyclicTrace
open Finset Matrix

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

omit [DecidableEq α] in
theorem heads (n : ℕ) (F : (Fin (n+1) → α) → R) :
    (∑ w, F w) = ∑ a, ∑ v : Fin n → α, F (Fin.cons a v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
  rw [← e.sum_comp F,Fintype.sum_prod_type]
  rfl

theorem path_power (M : Matrix α α R) (n : ℕ) (a b : α) :
    (M^(n+1)) a b = ∑ w : Fin n → α,
      ∏ j : Fin (n+1), M ((Fin.cons (α := fun _ => α) a w) j) ((Fin.snoc (α := fun _ => α) w b) j) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,heads]
    apply sum_congr rfl
    intro c _
    rw [ih,Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,←Fin.cons_snoc_eq_snoc_cons]

def next {n : ℕ} (j : Fin (n+1)) : Fin (n+1) := ⟨(j.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩

omit [Fintype α] [DecidableEq α] in
theorem cyclic_edge {n : ℕ} (a : α) (w : Fin n → α) (j : Fin (n+1)) :
    Fin.snoc (α := fun _ => α) w a j = Fin.cons (α := fun _ => α) a w (next j) := by
  induction j using Fin.lastCases with
  | last =>
    have e : next (Fin.last n) = 0 := by apply Fin.ext; simp [next]
    rw [e,Fin.snoc_last,Fin.cons_zero]
  | cast j =>
    have e : next j.castSucc = j.succ := by
      apply Fin.ext
      simp only [next,Fin.val_castSucc,Fin.val_succ,Nat.mod_eq_of_lt (by omega : j.val+1 < n+1)]
    rw [e,Fin.snoc_castSucc,Fin.cons_succ]

theorem trace_walks (M : Matrix α α R) (n : ℕ) :
    Matrix.trace (M^(n+1)) = ∑ w : Fin (n+1) → α,
      ∏ j : Fin (n+1), M (w j) (w (next j)) := by
  rw [heads,Matrix.trace]
  apply sum_congr rfl
  intro a _
  change (M^(n+1)) a a = _
  rw [path_power]
  apply sum_congr rfl
  intro w _
  apply prod_congr rfl
  intro j _
  rw [cyclic_edge]

end CyclicTrace

namespace CyclicTrace
open Finset Matrix

variable {β R : Type*} [Fintype β] [DecidableEq β] [CommSemiring R]

def shift {n : ℕ} (j : Fin (n+1)) (h : ℕ) : Fin (n+1) :=
  ⟨(j.val+h)%(n+1),Nat.mod_lt _ (by omega)⟩

@[simp] theorem shift_zero {n : ℕ} (j : Fin (n+1)) : shift j 0 = j := by
  apply Fin.ext
  simp [shift,Nat.mod_eq_of_lt j.isLt]

theorem shift_next {n : ℕ} (j : Fin (n+1)) (d : ℕ) : shift (next j) d = shift j (d+1) := by
  apply Fin.ext
  simp only [shift,next,Nat.mod_add_mod]
  congr 1
  omega

def window {n : ℕ} (k : ℕ) (v : Fin (n+1) → β) (j : Fin (n+1)) (i : Fin (k+1)) : β :=
  v (shift j i.val)

def overlap {k : ℕ} (x y : Fin (k+1) → β) : Prop := ∀ i : Fin k, x i.succ = y i.castSucc

instance {k : ℕ} (x y : Fin (k+1) → β) : Decidable (overlap x y) := by
  unfold overlap
  infer_instance

def admissible {n k : ℕ} (w : Fin (n+1) → (Fin (k+1) → β)) : Prop :=
  ∀ j, overlap (w j) (w (next j))

omit [Fintype β] [DecidableEq β] in
theorem window_valid {n k : ℕ} (v : Fin (n+1) → β) : admissible (window k v) := by
  intro j i
  simp [window,shift_next]

omit [Fintype β] [DecidableEq β] in
theorem reconstruct {n k : ℕ} (w : Fin (n+1) → Fin (k+1) → β) (h : admissible w) :
    window k (fun j => w j 0) = w := by
  funext j i
  obtain ⟨u,hu⟩ := i
  change w (shift j u) 0 = w j ⟨u,hu⟩
  induction u generalizing j with
  | zero => simp
  | succ u ih =>
    rw [← shift_next]
    have e := ih (next j) (by omega)
    have ov := h j (⟨u,by omega⟩ : Fin k)
    exact e.trans ov.symm

omit [Fintype β] [DecidableEq β] in
theorem windows_injective {n k : ℕ} :
    Function.Injective (window (β := β) (n := n) k) := by
  intro v v' eq
  funext j
  have h := congrFun (congrFun eq j) 0
  simpa [window] using h

def transfer {k : ℕ} (g : (Fin (k+1) → β) → R) :
    Matrix (Fin (k+1) → β) (Fin (k+1) → β) R :=
  Matrix.of fun x y => if overlap x y then g x else 0

/-- The trace of the weighted window transition is the partition function
of cyclic words. The window may wrap around the word more than once. -/
theorem trace_window (n k : ℕ) (g : (Fin (k+1) → β) → R) :
    Matrix.trace ((transfer g)^(n+1)) =
      ∑ v : Fin (n+1) → β, ∏ j, g (window k v j) := by
  classical
  rw [trace_walks]
  let f (w : Fin (n+1) → Fin (k+1) → β) := ∏ j, (transfer g) (w j) (w (next j))
  change ∑ w, f w = _
  have outside (w : Fin (n+1) → Fin (k+1) → β) (hw : ¬admissible w) : f w = 0 := by
    obtain ⟨j,hj⟩ := not_forall.mp hw
    apply prod_eq_zero (mem_univ j)
    simp [transfer,hj]
  have val (v : Fin (n+1) → β) : f (window k v) = ∏ j, g (window k v j) := by
    apply prod_congr rfl
    intro j _
    simp [transfer,window_valid v j]
  calc
    _ = ∑ w ∈ univ.image (window k), f w := by
      symm
      apply sum_subset (subset_univ _)
      intro w _ h
      apply outside w
      intro hw
      apply h
      exact mem_image.mpr ⟨_,mem_univ _,reconstruct w hw⟩
    _ = ∑ v : Fin (n+1) → β, f (window k v) := sum_image (fun _ _ _ _ e => windows_injective e)
    _ = _ := sum_congr rfl (fun v _ => val v)

end CyclicTrace

namespace CyclicTrace
open OMA.S_mo_208020 Finset

theorem transfer_identity : OMA.R_mo_208020_R1.H1 := by
  intro N k hn t
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  let g (x : Fin (k+1) → Bool) : ℝ :=
    Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ))^2 / 2
  change _ = ‖Matrix.trace (((transfer g).map Complex.ofReal)^(n+1))‖
  have e : (transfer g).map Complex.ofReal = transfer (fun x => (g x : ℂ)) := by
    ext x y
    simp only [Matrix.map_apply,transfer,Matrix.of_apply]
    split_ifs <;> simp
  rw [e,trace_window n k]
  have cast : (∑ v : Fin (n+1) → Bool, ∏ j, (↑(g (window k v j)) : ℂ)) =
      ((↑(∑ v : Fin (n+1) → Bool, ∏ j, g (window k v j)):ℝ) : ℂ) := by push_cast; rfl
  rw [cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · apply sum_congr rfl
    intro v _
    apply prod_congr rfl
    intro j _
    dsimp only [g]
    congr 4
    apply sum_congr rfl
    intro i _
    simp [entV,Nat.mod_lt _ (Nat.succ_pos n),window,shift,Nat.add_comm i.val j.val]
  · apply sum_nonneg
    intro v _
    apply prod_nonneg
    intro j _
    dsimp only [g]
    positivity

end CyclicTrace

theorem OMA.solution : OMA.R_mo_208020_R1.H1 := CyclicTrace.transfer_identity
