import OMAReductions.R_mo_208020_R1
import Mathlib

/-!
# The local probability of consecutive zero cyclic correlations

For the exact weighted law in MO 208020, the probability of d consecutive
zeros is asymptotic to (2 / sqrt (pi n))^d / 2 whenever d is positive
and d^3/n tends to zero. The conditional probability of the next zero is
then asymptotic to 2 / sqrt (pi n), including the asker's case i = 2.

An independent argument proves that c >= 2 is necessary in the original
exponential upper-bound question. It identifies correlations with collisions
of Hamming profiles and applies the coin-weighing entropy method and the
Massey variance bound with the unit-cell correction.

For long prefixes the base-two exponential rate tends to one if d/n tends
to one. At prime lengths the conditional chance of another zero tends
to one throughout the final sixteenth. The proof uses the cyclotomic
approach to circulant singularity of Mark W. Meckes and two finite-alphabet
subspace estimates, conditioning separately on sparse and dense lazy words.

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

namespace CyclicCollision
open CyclicLocal Finset Classical OMA.S_mo_208020
noncomputable section

def lazyBit (p : Bool×Bool) : Fin 3 := if p.1 = p.2 then 0 else if p.1 then 1 else 2

theorem word_law (n : ℕ) (f : (Fin n → Fin 3) → ℝ) :
    avg (fun p : Fin n → Bool×Bool => f (fun j => lazyBit (p j))) = ∑ w, weightW w * f w := by
  let I (b : Fin 3) (p : Bool×Bool) : ℝ := if lazyBit p=b then 1 else 0
  have mask (w : Fin n → Fin 3) (p : Fin n → Bool×Bool) :
      (∏ j,I (w j) (p j)) = if (fun j => lazyBit (p j))=w then 1 else 0 := by
    split_ifs with h
    · rw [←h];simp [I]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ j) (by simp [I,hj])
  have step (p : Fin n → Bool×Bool) :
      f (fun j => lazyBit (p j)) = ∑ w : Fin n → Fin 3,f w * ∏ j,I (w j) (p j) := by
    simp [mask]
  have atom (b : Fin 3) : avg (I b) = if b=0 then 1/2 else 1/4 := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    fin_cases b <;> norm_num [I,lazyBit,Fin.reduceFinMk,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
    decide
  simp_rw [step,avg_sum,avg_smul,avg_iid,atom]
  simp [weightW,mul_comm]

def score {n : ℕ} (a b : Fin n → Bool) : Fin (n+1) :=
  ⟨(univ.filter fun j => a j = b j).card, Nat.lt_succ_of_le (by
    simpa using card_le_card (filter_subset (fun j => a j = b j) (univ : Finset (Fin n))))⟩

def profile {d n : ℕ} (M : Fin d → Fin n → Bool) (a : Fin n → Bool) (i : Fin d) := score (M i) a

def rotations {n d : ℕ} (hn : 0<n) (v : Fin n → Bool) (i : Fin d) (j : Fin n) :=
  window hn v j i

theorem score_val {n : ℕ} (a b : Fin n → Bool) :
    ((score a b).val : ℤ) = ∑ j,if a j=b j then (1:ℤ) else 0 := by
  change ((univ.filter (fun j => a j=b j)).card:ℤ) = _
  rw [Finset.sum_boole]

theorem corr_score {n d : ℕ} (hn : 0<n) (v a b : Fin n → Bool) (i : Fin d) :
    C v (fun j => lazyBit (a j,b j)) i =
        (profile (rotations hn v) a i).val - ((profile (rotations hn v) b i).val : ℤ) := by
  unfold C profile
  rw [score_val,score_val,←sum_sub_distrib,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [entW,dif_pos j.isLt,entV,dif_pos (Nat.mod_lt _ hn),rotations,window,Nat.add_comm i.val j.val]
  have atom (c x y : Bool) : wval (lazyBit (x,y)) * vval c =
      (if c=x then (1:ℤ) else 0) - (if c=y then 1 else 0) := by
    cases c <;> cases x <;> cases y <;> norm_num [vval,wval,lazyBit,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  exact atom _ _ _

def collision {α β : Type*} [Fintype α] [DecidableEq β] (F : α → β) :=
  avg (fun a => avg (fun b => if F a = F b then (1:ℝ) else 0))

theorem fixed_law {n d : ℕ} (hn : 0<n) (v : Fin n → Bool) :
    (∑ w : Fin n → Fin 3, if ∀ i : Fin d,C v w i=0 then weightW w else 0) =
      collision (profile (rotations hn v : Fin d → Fin n → Bool)) := by
  let f (w : Fin n → Fin 3) : ℝ := if ∀ i : Fin d,C v w i=0 then 1 else 0
  have l := word_law n f
  have wt (w : Fin n → Fin 3) : weightW w * f w = if ∀ i : Fin d,C v w i=0 then weightW w else 0 := by
    unfold f;split_ifs <;> simp
  simp only [wt] at l
  rw [←l]
  let F := profile (rotations hn v : Fin d → Fin n → Bool)
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)
  let J (p : (Fin n → Bool)×(Fin n → Bool)) : ℝ := if F p.1=F p.2 then 1 else 0
  have H (p : Fin n → Bool×Bool) : f (fun j => lazyBit (p j)) = J (e p) := by
    dsimp [f,J,F,e,Equiv.arrowProdEquivProdArrow]
    congr 1
    apply propext
    rw [funext_iff]
    apply forall_congr';intro i
    have hh := corr_score (d:=d) hn v (fun j => (p j).1) (fun j => (p j).2) i
    simpa [sub_eq_zero,Fin.ext_iff] using (congrArg (· = (0:ℤ)) hh |> eq_iff_iff.mp)
  calc
    _ = avg (fun p => J (e p)) := avg_congr H
    _ = avg J := avg_equiv e J
    _ = _ := avg_pair (fun a b => if F a=F b then (1:ℝ) else 0)

theorem joint_law {n d : ℕ} (hn : 0<n) : joint n d =
    avg (fun v : Fin n → Bool => collision (profile (rotations hn v : Fin d → Fin n → Bool))) := by
  simp_rw [←fixed_law hn]
  unfold joint avg
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_div]
  apply sum_congr rfl;intro v _
  rw [sum_div]
  apply sum_congr rfl;intro w _
  split_ifs <;> simp [div_eq_mul_inv,inv_pow,mul_comm]

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Finset Real Classical
noncomputable section

def atom {α β : Type*} [Fintype α] [DecidableEq β] (F : α → β) (y : β) : ℝ :=
  avg (fun a => if F a=y then 1 else 0)

theorem atom_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (F : α → β) (y : β) :
    0 ≤ atom F y := by unfold atom avg;positivity

theorem atom_at_pos {α β : Type*} [Fintype α] [DecidableEq β] (F : α → β) (a : α) :
    0 < atom F (F a) := by
  let _ : Nonempty α := ⟨a⟩
  unfold atom avg
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨a,mem_univ _,by simp⟩

theorem push_avg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F : α → β) (f : β → ℝ) :
    avg (fun x => f (F x)) = ∑ y, f y * atom F y := by
  have e (x : α) : f (F x) = ∑ y : β, f y * (if F x=y then (1:ℝ) else 0) := by simp
  simp_rw [e,avg_sum,avg_smul]
  rfl

theorem collision_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F : α → β) :
    collision F = ∑ y,atom F y ^ 2 := by
  unfold collision
  have h (x : α) : avg (fun b => if F x=F b then (1:ℝ) else 0) = atom F (F x) := by
    apply avg_congr;intro b;by_cases h : F x=F b <;> simp_all [eq_comm]
  simp_rw [h,push_avg F (atom F),sq]

theorem probe {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F : α → β) (g : β → ℝ) :
    (avg (fun x => g (F x)))^2 ≤ (∑ y,g y^2)*collision F := by
  rw [push_avg,collision_sum]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def flip {n} (v : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun a j := if v j then a j else !(a j)
  invFun a j := if v j then a j else !(a j)
  left_inv a := by funext j;cases h : v j <;> simp [h]
  right_inv a := by funext j;cases h : v j <;> simp [h]

def countTrue {n : ℕ} (a : Fin n → Bool) := score (fun _ => true) a
def binMass (n : ℕ) := atom (countTrue (n:=n))
def negEntropy (n : ℕ) := avg (fun x : Fin n → Bool => log (binMass n (countTrue x)))

theorem flip_score {n : ℕ} (v x : Fin n → Bool) : countTrue (flip v x) = score v x := by
  apply Fin.ext
  change (univ.filter (fun j => true = flip v x j)).card = (univ.filter (fun j => v j=x j)).card
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  change (true = (if v j then x j else !(x j))) ↔ v j=x j
  cases v j <;> cases x j <;> decide

theorem score_law {n : ℕ} (v : Fin n → Bool) (g : Fin (n+1) → ℝ) :
    avg (fun x => g (score v x)) = avg (fun x => g (countTrue (n:=n) x)) := by
  exact (avg_congr (fun x => congrArg g (flip_score v x).symm)).trans
    (avg_equiv (flip v) (fun x => g (countTrue x)))

theorem probe_entropy {n d : ℕ} (M : Fin d → Fin n → Bool) :
    exp ((d:ℝ)*negEntropy n/2) ≤
      avg (fun x => ∏ i,sqrt (binMass n (profile M x i))) := by
  let L (x : Fin n → Bool) := ∑ i, log (binMass n (profile M x i))/2
  have e (x : Fin n → Bool) (i : Fin d) : 0 < binMass n (profile M x i) := by
    rw [profile,←flip_score];exact atom_at_pos _ _
  have ex (x : Fin n → Bool) : exp (L x) = ∏ i,sqrt (binMass n (profile M x i)) := by
    unfold L;rw [Real.exp_sum];apply prod_congr rfl
    intro i _
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (e x i)]
    congr 1;ring
  have EL : avg L = d * negEntropy n / 2 := by
    unfold L
    rw [avg_sum]
    have row (i : Fin d) : avg (fun x => log (binMass n (profile M x i))/2) = negEntropy n/2 := by
      unfold profile
      rw [score_law (M i) (fun k => log (binMass n k)/2)]
      simp [negEntropy,avg,←sum_div,div_div,mul_comm]
    simp [row,nsmul_eq_mul,mul_div_assoc]
  rw [←EL,←avg_congr ex]
  exact exp_avg_le L

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Real Finset Classical
noncomputable section

def chi {n : ℕ} (k : Fin (n+1)) := (-1:ℝ)^k.val
def bitMark (b : Bool) : ℝ := if b then -1 else 1
def rowMark {n} (a : Fin n → Bool) := ∏ j,CyclicLocal.sign (a j)
def wordMark {n} (a : Fin n → Bool) := ∏ j,bitMark (a j)

theorem marks {n} (a : Fin n → Bool) :
    (rowMark a=1 ∨ rowMark a= -1) ∧ (wordMark a=1 ∨ wordMark a= -1) := by
  have H (f : Bool → ℝ) (h : ∀ b,f b^2=1) : (∏ j,f (a j))^2 = 1 := by
    rw [←prod_pow];simp only [h,prod_const_one]
  exact ⟨sq_eq_one_iff.mp (H CyclicLocal.sign (fun b => by cases b <;> norm_num [CyclicLocal.sign])),
    sq_eq_one_iff.mp (H bitMark (fun b => by cases b <;> norm_num [bitMark]))⟩

theorem score_character {n} (a b : Fin n → Bool) : chi (score a b) = rowMark a * wordMark b := by
  unfold chi score rowMark wordMark
  change (-1:ℝ)^(univ.filter (fun j => a j=b j)).card = _
  rw [card_filter,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  apply prod_congr rfl;intro j _
  cases a j <;> cases b j <;> norm_num [CyclicLocal.sign,bitMark]

theorem true_character {n} (b : Fin n → Bool) : chi (countTrue b) = wordMark b := by
  unfold countTrue;rw [score_character];simp [rowMark,CyclicLocal.sign]

theorem mark_mean {n : ℕ} (hn : 0<n) : avg (wordMark (n:=n))=0 := by
  unfold wordMark
  rw [avg_iid (fun _ : Fin n => bitMark)]
  have e : avg bitMark=0 := by norm_num [avg,Fintype.sum_bool,bitMark]
  simp [e,hn.ne']

theorem half_mass {n : ℕ} (hn : 0<n) {s : ℝ} (hs : s=1 ∨ s= -1) :
    (∑ y, if chi y=s then binMass n y else 0) = 1/2 := by
  let f (y : Fin (n+1)) : ℝ := if chi y=s then 1 else 0
  have H := push_avg (countTrue (n:=n)) f
  have e (y : Fin (n+1)) : f y * atom countTrue y = if chi y=s then binMass n y else 0 := by
    dsimp [f,binMass];split_ifs <;> simp
  simp only [e] at H
  rw [←H]
  have eq (b : Fin n → Bool) : f (countTrue b) = 1/2 + (s/2)*wordMark b := by
    unfold f;rw [true_character]
    rcases hs with h | h <;> rcases (marks b).2 with m | m <;> rw [h,m] <;> norm_num
  simp only [eq,avg_add,avg_const,avg_smul,mark_mean hn,mul_zero,add_zero]

/-- Parity-corrected collision entropy bound for any family of binary landmarks.
Their coordinates may repeat, and their distance measurements may be dependent. -/
theorem hamming_entropy_bound {n d : ℕ} (hn : 0<n) (M : Fin d → Fin n → Bool) :
    exp (d*negEntropy n) ≤ (2*(1/2:ℝ)^d)*collision (profile M) := by
  let F := profile M
  let ok (s : ℝ) (y : Fin d → Fin (n+1)) := ∀ i,chi (y i)=rowMark (M i)*s
  let g (y : Fin d → Fin (n+1)) := ∏ i,sqrt (binMass n (y i))
  let clipped (y : Fin d → Fin (n+1)) := if ok 1 y ∨ ok (-1) y then g y else 0
  have hg (x : Fin n → Bool) : clipped (F x) = g (F x) := by
    have h : ok (wordMark x) (F x) := fun i => score_character (M i) x
    rcases (marks x).2 with e | e
    · exact if_pos (Or.inl (e ▸ h))
    · exact if_pos (Or.inr (e ▸ h))
  let W (s : ℝ) (y : Fin d → Fin (n+1)) :=
    ∏ i,if chi (y i)=rowMark (M i)*s then binMass n (y i) else 0
  have Wnn (s y) : 0 ≤ W s y := by
    apply prod_nonneg;intro i _;split_ifs <;> first | exact atom_nonneg _ _ | rfl
  have gsq (y : Fin d → Fin (n+1)) : g y ^ 2 = ∏ i,binMass n (y i) := by
    unfold g;rw [←prod_pow];apply prod_congr rfl;intro i _;exact Real.sq_sqrt (atom_nonneg _ _)
  have we (s y) (h : ok s y) : W s y = g y^2 := by simp only [W,if_pos (h _),gsq]
  have bound (y : Fin d → Fin (n+1)) : clipped y^2 ≤ W 1 y + W (-1) y := by
    unfold clipped
    split_ifs with h
    · rcases h with h | h
      · rw [←we _ _ h];linarith [Wnn (-1) y]
      · rw [←we _ _ h];linarith [Wnn 1 y]
    · nlinarith [Wnn 1 y,Wnn (-1) y]
  have WM (s : ℝ) (hs : s=1 ∨ s= -1) : (∑ y,W s y) = (1/2:ℝ)^d := by
    unfold W
    rw [←Fintype.prod_sum (fun (i : Fin d) (y : Fin (n+1)) =>
      if chi y=rowMark (M i)*s then binMass n y else 0)]
    have e (i : Fin d) : rowMark (M i)*s=1 ∨ rowMark (M i)*s= -1 := by
      rcases hs with h | h <;> rcases (marks (M i)).1 with u | u <;> rw [h,u] <;> norm_num
    simp only [half_mass hn (e _),prod_const,card_univ,Fintype.card_fin]
  have Z := sum_le_sum (s:=univ) (fun y _ => bound y)
  rw [sum_add_distrib,WM _ (Or.inl rfl),WM _ (Or.inr rfl)] at Z
  have cp : 0 ≤ collision F := by rw [collision_sum];exact sum_nonneg fun y _ => sq_nonneg _
  have P := probe F clipped
  simp_rw [hg] at P
  have low := pow_le_pow_left₀ (exp_pos _).le (probe_entropy M) 2
  change exp ((d:ℝ)*negEntropy n/2)^2 ≤ (avg (fun x => g (F x)))^2 at low
  rw [←exp_nat_mul] at low
  norm_num only [Nat.cast_ofNat] at low
  rw [show 2*((d:ℝ)*negEntropy n/2) = d*negEntropy n by ring] at low
  nlinarith [low.trans P,mul_le_mul_of_nonneg_right Z cp]

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Real Finset Classical
noncomputable section

def amplitude {n} (k : Fin (n+1)) : ℝ := |2*(k.val:ℝ)-n|

theorem form_count {n : ℕ} (a : Fin n → Bool) : form (fun _ : Fin n => (1:ℝ)) a =
    2*((countTrue a).val:ℝ)-n := by
  have e (j : Fin n) : 1*CyclicLocal.sign (a j) = 2*(if true=a j then (1:ℝ) else 0)-1 := by
    cases a j <;> norm_num [CyclicLocal.sign]
  simp only [form,e,sum_sub_distrib,←mul_sum,Finset.sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

theorem avg_abs_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (avg (fun a => |f a|))^2 ≤ avg (fun a => f a ^ 2) := by
  have H := sum_mul_sq_le_sq_mul_sq (s:=univ) (fun a : α => |f a|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,sum_const,card_univ,nsmul_eq_mul] at H
  unfold avg
  have hp : 0 < (Fintype.card α:ℝ) := by positivity
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  nlinarith [mul_le_mul_of_nonneg_right H hp.le]

theorem amplitude_mean (n : ℕ) : avg (fun a => amplitude (countTrue (n:=n) a)) ≤ √(n:ℝ) := by
  have H := avg_abs_le (form (fun _ : Fin n => (1:ℝ)))
  rw [form_two] at H
  simp only [form_count,variance,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  apply (Real.le_sqrt (by unfold avg;positivity) (Nat.cast_nonneg n)).mpr H

def absIndex {n : ℕ} (k : Fin (n+1)) : Fin (n+1) :=
  ⟨if 2*k.val ≤ n then n-2*k.val else 2*k.val-n, by have := k.isLt;split_ifs <;> omega⟩

def taggedIndex (n : ℕ) : Fin (n+1) ↪ Bool × Fin (n+1) where
  toFun k := (decide (2*k.val≤n),absIndex k)
  inj' := by
    intro k l eq
    have hs := congrArg Prod.fst eq
    have hi := congrArg (fun p : Bool × Fin (n+1) => p.2.val) eq
    dsimp only [absIndex] at hs hi
    apply Fin.ext
    split_ifs at hi with h₁ h₂ h₃ <;> simp_all <;> omega

theorem amplitude_eq {n} (k : Fin (n+1)) : amplitude k = ((absIndex k).val:ℝ) := by
  unfold amplitude absIndex
  split_ifs with h
  · have H : 2*(k.val:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr H)]
    push_cast;ring
  · have h' : n ≤ 2*k.val := by omega
    have H : (n:ℝ) ≤ 2*k.val := by exact_mod_cast h'
    rw [Nat.cast_sub h',abs_of_nonneg (sub_nonneg.mpr H)]
    push_cast;ring

theorem linear_partition {n : ℕ} {s : ℝ} (hs : 0<s) :
    (∑ k : Fin (n+1), exp (-amplitude k/s)) ≤ 2*(1+s) := by
  let f (j : Fin (n+1)) := exp (-(j.val:ℝ)/s)
  let e := taggedIndex n
  have Z : (∑ j : Fin (n+1), f j) ≤ 1+s := by
    let q := exp (-(1:ℝ)/s)
    have q0 : 0 < q := exp_pos _
    have q1 : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs)
    have gf (j : Fin (n+1)) : f j = q^j.val := by
      unfold f q;rw [←exp_nat_mul];congr 1;ring
    simp_rw [gf]
    rw [Fin.sum_univ_eq_sum_range]
    have hi := geom_sum_mul_neg q (n+1)
    have hq : (1+s)*q ≤ s := by
      unfold q;rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (1/s)) hs.le
      field_simp [hs.ne'] at hh
      nlinarith
    apply le_of_mul_le_mul_right (a:=1-q) _ (sub_pos.mpr q1)
    nlinarith [pow_nonneg q0.le (n+1)]
  have le := sum_le_sum_of_subset_of_nonneg (s:=univ.map e) (t:=univ)
    (f:=fun p : Bool × Fin (n+1) => f p.2) (subset_univ _) (fun _ _ _ => (exp_pos _).le)
  rw [sum_map,Fintype.sum_prod_type,Fintype.sum_bool] at le
  have e' (k : Fin (n+1)) : exp (-amplitude k/s) = f (e k).2 := by rw [amplitude_eq];rfl
  simp_rw [e']
  linarith

/-- Comparison of a binomial atom with a discrete Laplace distribution.
The second moment fixes the square-root scale without a Stirling estimate. -/
theorem entropy_lower {n : ℕ} (hn : 0<n) :
    -(1 + log (2*(1+√(n:ℝ)))) ≤ negEntropy n := by
  let s := √(n:ℝ)
  have sp : 0<s := by dsimp [s];positivity
  let L (k : Fin (n+1)) := -amplitude k/s-log (binMass n k)
  have comp := exp_avg_le (fun x : Fin n → Bool => L (countTrue x))
  rw [push_avg countTrue (fun k => exp (L k))] at comp
  have term (k : Fin (n+1)) : exp (L k)*atom countTrue k ≤ exp (-amplitude k/s) := by
    by_cases pos : 0 < binMass n k
    · dsimp [L];rw [exp_sub,exp_log pos];change _ * binMass n k ≤ _
      rw [div_mul_cancel₀ _ pos.ne']
    · have ez : atom countTrue k=0 := le_antisymm (le_of_not_gt pos) (atom_nonneg _ _)
      rw [ez,mul_zero];exact (exp_pos _).le
  have H := comp.trans ((sum_le_sum fun k _ => term k).trans (linear_partition sp))
  have logH := (Real.le_log_iff_exp_le (by positivity : 0<2*(1+s))).mpr H
  have e (x : Fin n → Bool) : L (countTrue x) = (-s⁻¹)*amplitude (countTrue x)
      + (-1)*log (binMass n (countTrue x)) := by unfold L;ring
  simp only [e,avg_add,avg_smul] at logH
  change -s⁻¹*avg (fun a : Fin n → Bool => amplitude (countTrue a))+(-1)*negEntropy n ≤ _ at logH
  have A := mul_le_mul_of_nonneg_left (amplitude_mean n) (inv_nonneg.mpr sp.le)
  change _ ≤ s⁻¹*s at A
  rw [inv_mul_cancel₀ sp.ne'] at A
  dsimp only [s] at *;linarith

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Real Filter Finset Classical OMA.S_mo_208020
open scoped Topology
noncomputable section

/-- An explicit lower bound at all positive lengths and all window sizes. -/
theorem finite_lower {n d : ℕ} (hn : 0<n) :
    exp (-log 2 - d*(1+log (1+√(n:ℝ)))) ≤ joint n d := by
  let A := 1+√(n:ℝ)
  have ap : 0<A := by dsimp [A];positivity
  have he := entropy_lower hn
  have E : exp (-(d:ℝ)*(1+log (2*A))) ≤ exp (d*negEntropy n) := by
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d : (0:ℝ)≤d)]
  have hpow : (1/2:ℝ)^d = exp (-(d:ℝ)*log 2) := by
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    simp
  have e : exp (-(d:ℝ)*(1+log (2*A))) =
      (2*(1/2:ℝ)^d)*exp (-log 2-d*(1+log A)) := by
    rw [hpow,log_mul (by norm_num : (2:ℝ)≠0) ap.ne']
    calc
      _ = exp (log 2) * exp (-(d:ℝ)*log 2) * exp (-log 2-d*(1+log A)) := by
        rw [←exp_add,←exp_add];congr 1;ring
      _ = _ := by rw [exp_log (by norm_num : (0:ℝ)<2)]
  have const (M : Fin d → Fin n → Bool) :
      exp (-log 2-d*(1+log A)) ≤ collision (profile M) := by
    have B := E.trans (hamming_entropy_bound hn M)
    rw [e] at B
    exact le_of_mul_le_mul_left B (by positivity)
  rw [joint_law hn]
  rw [← avg_const (α:=Fin n → Bool) (exp (-log 2-d*(1+log (1+√(n:ℝ)))))]
  exact avg_mono fun v => const (rotations hn v)

def rootD (n : ℕ) := ⌊(n:ℝ)/logb 2 n⌋₊+1

theorem root_joint {n : ℕ} (hn : 2≤n) : prob n = joint n (rootD n) := by
  have np : 1<(n:ℝ) := by exact_mod_cast hn
  have wp : 0 ≤ (n:ℝ)/logb 2 n := by
    rw [Real.logb];exact div_nonneg (Nat.cast_nonneg n) (div_nonneg (log_pos np).le (log_pos (by norm_num : (1:ℝ)<2)).le)
  have H (v : Fin n → Bool) (w : Fin n → Fin 3) :
      (∀ i : ℕ,(i:ℝ) ≤ n/logb 2 n → C v w i=0) ↔ ∀ i : Fin (rootD n), C v w i=0 := by
    constructor
    · intro all i
      exact all i ((Nat.le_floor_iff wp).mp (Nat.le_of_lt_succ i.isLt))
    · intro all i hi
      exact all ⟨i,Nat.lt_succ_of_le ((Nat.le_floor_iff wp).mpr hi)⟩
  simp only [prob,joint,H]

def slack (n : ℕ) := (1+log 2)*log 2 / log n +
    (1+2*log 2)/(n:ℝ) + log n/(2*n)

theorem slack_lim : Tendsto slack atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a := (tendsto_const_nhds (x:=(1+log 2)*log 2)).div_atTop (tendsto_log_atTop.comp hN)
  have b := (tendsto_const_nhds (x:=1+2*log 2)).div_atTop hN
  have c := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN).div_const 2
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using (a.add b).add c).congr
  intro n;unfold slack;ring

theorem original_lower {n : ℕ} (hn : 2≤n) :
    exp (-(n:ℝ)*(log 2/2+slack n)) ≤ prob n := by
  rw [root_joint hn]
  apply le_trans _ (finite_lower (by omega))
  apply exp_le_exp.mpr
  have np : 1<(n:ℝ) := by exact_mod_cast hn
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have ln := log_pos np
  have sp := Real.sqrt_pos.mpr (by linarith : (0:ℝ)<n)
  have sq1 : 1 ≤ √(n:ℝ) := (Real.one_le_sqrt).mpr np.le
  have ls := Real.log_le_log (by positivity : 0<1+√(n:ℝ)) (show 1+√(n:ℝ) ≤ 2*√(n:ℝ) by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) sp.ne',Real.log_sqrt (Nat.cast_nonneg n)] at ls
  have wt : (n:ℝ)/logb 2 n = n*log 2/log n := by rw [Real.logb,div_div_eq_mul_div]
  have bd : (rootD n:ℝ) ≤ n*log 2/log n + 1 := by
    unfold rootD;rw [wt,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have pos : 0 ≤ 1+log 2+log n/2 := by linarith
  have c₁ := mul_le_mul_of_nonneg_left ls (Nat.cast_nonneg (rootD n) : (0:ℝ)≤rootD n)
  have c₂ := mul_le_mul_of_nonneg_right bd pos
  have exactCost : (n:ℝ)*(log 2/2+slack n) = log 2 + (n*log 2/log n+1)*(1+log 2+log n/2) := by
    unfold slack;field_simp [ln.ne',(by linarith : (n:ℝ)≠0)];ring
  nlinarith

/-- Any exponential upper bound of the exact form in the registered root
must have c ≥ 2. Existence for larger c remains open. -/
theorem exponent_obstruction {c : ℝ} (hc : 0<c)
    (h : ∀ᶠ n : ℕ in atTop, prob n ≤ (2:ℝ)^(-(n:ℝ)/c)) : 2≤c := by
  by_contra! small
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have gap : 0 < log 2/c-log 2/2 := by
    rw [sub_pos,div_lt_div_iff_of_pos_left l2 (by norm_num) hc];exact small
  obtain ⟨n,hn,hu,hs⟩ := (eventually_ge_atTop 2 |>.and (h.and (slack_lim.eventually_lt_const gap))).exists
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have le := (original_lower hn).trans hu
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at le
  have bad := exp_le_exp.mp le
  have ne : -(n:ℝ)/c*log 2 = -(n*(log 2/c)) := by ring
  nlinarith [mul_lt_mul_of_pos_left hs np]

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Real MeasureTheory Finset Classical
noncomputable section

def normal (b m x : ℝ) := exp (-b*(x-m)^2) / sqrt (π/b)

theorem normal_cont (b m : ℝ) : Continuous (normal b m) := by unfold normal;fun_prop

theorem normal_mass {b : ℝ} (hb : 0<b) (m : ℝ) :
    Integrable (normal b m) ∧ (∫ x : ℝ,normal b m x) = 1 := by
  have Z : 0 < √(π/b) := by positivity
  constructor
  · exact ((integrable_exp_neg_mul_sq hb).comp_sub_right m).div_const _
  · unfold normal
    rw [integral_div,integral_sub_right_eq_self (fun x : ℝ => exp (-b*x^2)) m,integral_gaussian,div_self Z.ne']

theorem cell_square (k m : ℝ) :
    (∫ x in k-1/2..k+1/2,(x-m)^2) = (k-m)^2+1/12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2),integral_pow]
  ring

theorem cell_ineq {b p : ℝ} (hb : 0<b) (hp : 0≤p) (k m : ℝ) :
    p*(1-log (sqrt (π/b))-log p-b*((k-m)^2+1/12)) ≤ ∫ x in k-1/2..k+1/2,normal b m x := by
  have hI : k-1/2 ≤ k+1/2 := by linarith
  by_cases pp : p=0
  · rw [pp,zero_mul];apply intervalIntegral.integral_nonneg hI
    intro x _;unfold normal;positivity
  have zp : 0 < √(π/b) := by positivity
  have pos := lt_of_le_of_ne hp (Ne.symm pp)
  let L (x : ℝ) := p*((1-log (sqrt (π/b))-log p)+(-b)*(x-m)^2)
  have e (x : ℝ) : L x ≤ normal b m x := by
    have np : 0<normal b m x := by unfold normal;positivity
    have H := Real.log_le_sub_one_of_pos (div_pos np pos)
    rw [Real.log_div np.ne' pp,normal,Real.log_div (exp_ne_zero _) zp.ne',Real.log_exp] at H
    have Hp := mul_le_mul_of_nonneg_right H hp
    simp only [sub_mul,div_mul_cancel₀ _ pp,one_mul] at Hp
    dsimp [L,normal];nlinarith only [Hp]
  have J := intervalIntegral.integral_mono_on (μ:=volume) hI
    ((by dsimp [L];fun_prop : Continuous L).intervalIntegrable _ _)
    ((normal_cont b m).intervalIntegrable _ _) (fun x _ => e x)
  unfold L at J
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (intervalIntegrable_const) ((by fun_prop : Continuous (fun x : ℝ => -b*(x-m)^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,cell_square] at J
  simp only [smul_eq_mul] at J
  linarith only [J]

/-- The Gaussian variance bound of Massey (1988) for finite integer laws.
The 1/12 term is the variance of a unit cell. -/
theorem integer_entropy {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (F : α → Fin (n+1)) (m : ℝ) {b : ℝ} (hb : 0<b) :
    -log (sqrt (π/b))-b*(avg (fun x => ((F x).val-m)^2)+1/12) ≤
      avg (fun x => log (atom F (F x))) := by
  let B := log (sqrt (π/b))
  let h (k : Fin (n+1)) := 1-B-log (atom F k)-b*((k.val-m)^2+1/12)
  have bound (k : Fin (n+1)) := cell_ineq hb (atom_nonneg F k) k.val m
  let a (j : ℕ) := (j:ℝ)-1/2
  have e (j : ℕ) : a (j+1) = (j:ℝ)+1/2 := by dsimp [a];push_cast;ring
  have Z : (∑ k : Fin (n+1), ∫ x in (k.val:ℝ)-1/2..(k.val:ℝ)+1/2,normal b m x) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ x in (k:ℝ)-1/2..(k:ℝ)+1/2,normal b m x)]
    simp_rw [←e]
    change (∑ k ∈ range (n+1),∫ x in a k..a (k+1),normal b m x) ≤ 1
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => (normal_cont b m).intervalIntegrable _ _),
      intervalIntegral.integral_of_le (by dsimp [a];push_cast;linarith : a 0 ≤ a (n+1))]
    exact (setIntegral_le_integral (normal_mass hb m).1 (Filter.Eventually.of_forall
      (fun x => by unfold normal;positivity))).trans_eq (normal_mass hb m).2
  have H : avg (fun x => h (F x)) ≤ 1 := by
    rw [push_avg];apply le_trans _ Z
    exact sum_le_sum (fun k _ => by simpa only [h,B,mul_comm (atom F k)] using bound k)
  have eq (x : α) : h (F x) = (1-B-b/12) + ((-1)*log (atom F (F x))+(-b)*((F x).val-m)^2) := by
    dsimp [h];ring
  simp only [eq,avg_add,avg_const,avg_smul] at H
  dsimp only [B] at H;linarith

theorem bin_variance (n : ℕ) : avg (fun x : Fin n → Bool => ((countTrue x).val-(n:ℝ)/2)^2) = n/4 := by
  have H := form_two (fun _ : Fin n => (1:ℝ))
  simp only [form_count,variance,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  have E (x : Fin n → Bool) : (2*((countTrue x).val:ℝ)-n)^2 =
      4*(((countTrue x).val:ℝ)-(n:ℝ)/2)^2 := by ring
  simp only [E,avg_smul] at H;linarith

theorem sharp_entropy (n : ℕ) :
    -log (sqrt (2*π*((n:ℝ)/4+1/12))) - 1/2 ≤ negEntropy n := by
  let V : ℝ := (n:ℝ)/4+1/12
  have vp : 0<V := by dsimp [V];positivity
  have H := integer_entropy (countTrue (n:=n)) ((n:ℝ)/2) (b:=1/(2*V)) (by positivity)
  rw [bin_variance] at H
  change -log (sqrt (π/(1/(2*V))))-1/(2*V)*V ≤ negEntropy n at H
  rw [show π/(1/(2*V)) = 2*π*V by field_simp,
      show 1/(2*V)*V = 1/2 by field_simp] at H
  exact H

end
end CyclicCollision

namespace CyclicCollision
open CyclicLocal Real Finset Classical
noncomputable section

def subsetBits (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun f := univ.filter (fun j => f j=true)
  invFun s j := decide (j∈s)
  left_inv f := by funext j;cases h : f j <;> simp [h]
  right_inv s := by ext j;simp

theorem binomial_mass (n : ℕ) (k : Fin (n+1)) :
    binMass n k = n.choose k.val / (2:ℝ)^n := by
  let g (s : Finset (Fin n)) : ℝ := if s.card=k.val then 1 else 0
  have H (x : Fin n → Bool) :
      (if countTrue x=k then (1:ℝ) else 0) = g (subsetBits n x) := by
    have e : (countTrue x).val = (subsetBits n x).card := by
      change (univ.filter (fun j => true=x j)).card = (univ.filter (fun j => x j=true)).card
      apply congrArg Finset.card
      apply filter_congr;intro j _;exact eq_comm
    simp only [Fin.ext_iff,e,g]
  unfold binMass atom
  rw [avg_congr H,avg_equiv (subsetBits n) g,avg]
  simp only [g,Finset.sum_boole]
  have sets : univ.filter (fun s : Finset (Fin n) => s.card=k.val) = powersetCard k.val univ := by
    ext t;simp
  rw [sets,card_powersetCard];simp

theorem uniform_sharp {n d : ℕ} (hn : 0<n) (M : Fin d → Fin n → Bool) :
    (1/2:ℝ)*(2/(sqrt (2*π*((n:ℝ)/4+1/12))*exp (1/2:ℝ)))^d ≤ collision (profile M) := by
  let Z := sqrt (2*π*((n:ℝ)/4+1/12))
  have zp : 0<Z := by dsimp [Z];positivity
  have lo := sharp_entropy n
  have hi := hamming_entropy_bound hn M
  have h := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left lo
    (Nat.cast_nonneg d : (0:ℝ)≤d))).trans hi
  change exp (d*(-log Z-1/2)) ≤ _ at h
  rw [exp_nat_mul,exp_sub,exp_neg,exp_log zp] at h
  apply le_of_mul_le_mul_left (a:=2*(1/2:ℝ)^d) _ (by positivity)
  apply le_trans _ h
  change 2*(1/2:ℝ)^d*(1/2*(2/(Z*exp (1/2:ℝ)))^d) ≤ _
  simp only [div_pow,mul_pow,one_pow,inv_pow]
  field_simp [zp.ne',(exp_pos (1/2:ℝ)).ne']
  exact le_rfl

theorem joint_sharp {n d : ℕ} (hn : 0<n) :
    (1/2:ℝ)*(2/(sqrt (2*π*((n:ℝ)/4+1/12))*exp (1/2:ℝ)))^d ≤ joint n d := by
  rw [joint_law hn]
  apply le_trans (le_of_eq (avg_const (α:=Fin n → Bool) _).symm)
  exact avg_mono (fun v => uniform_sharp hn (rotations hn v))

end
end CyclicCollision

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

namespace CyclicLong
open Finset Classical
open CyclicLocal CyclicCollision
noncomputable section

def digit (b : Bool) : ℚ := if b then 1 else 0
def spin (b : Bool) : ℚ := if b then 1 else -1

theorem fiber_card {ι β : Type*} [Fintype β] [Fintype ι] [DecidableEq ι] {P : (ι → β) → Prop} [DecidablePred P]
    (s : Finset ι) (h : ∀ a b, P a → P b → (∀ j ∉ s,a j=b j) → a=b) :
    (univ.filter P).card ≤ (Fintype.card β)^(Fintype.card ι - s.card) := by
  classical
  let X := {x : ι → β // x ∈ univ.filter P}
  let f (x : X) : ((sᶜ : Finset ι) → β) := fun j => x.val j
  have hf : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    exact h _ _ (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
      (fun j hj => congrFun e ⟨j,mem_compl.mpr hj⟩)
  simpa only [X,Fintype.card_coe,Fintype.card_fun,card_compl] using Fintype.card_le_of_injective f hf

theorem fiber_avg {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → Prop) [DecidablePred P]
    (s : Finset ι) (h : ∀ a b, P a → P b → (∀ j ∉ s,a j=b j) → a=b) :
    avg (fun a => if P a then (1:ℝ) else 0) ≤ (1/2:ℝ)^s.card := by
  classical
  have H := fiber_card s h
  have N : s.card ≤ Fintype.card ι := card_le_univ s
  unfold avg
  rw [sum_boole]
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).2
  rw [show Fintype.card ι = (Fintype.card ι - s.card) + s.card by omega,pow_add]
  have e : (1/2:ℝ)^s.card * (2^(Fintype.card ι - s.card) * 2^s.card) = 2^(Fintype.card ι - s.card) := by
    rw [mul_left_comm,←mul_pow];norm_num
  rw [e]
  exact_mod_cast H

theorem profile_linear {n d : ℕ} (M : Fin d → Fin n → Bool) {a b : Fin n → Bool}
    (h : profile M a = profile M b) :
    ∑ j, (digit (a j)-digit (b j)) • (fun i => spin (M i j)) = (0 : Fin d → ℚ) := by
  ext i
  have e := congrArg (fun f : Fin d → Fin (n+1) => ((f i).val : ℤ)) h
  change ((score _ _).val:ℤ)=((score _ _).val:ℤ) at e
  rw [score_val,score_val] at e
  have eq : ∑ j,(if M i j=a j then (1:ℚ) else 0) = ∑ j,(if M i j=b j then (1:ℚ) else 0) := by
    exact_mod_cast e
  change (∑ j,(digit (a j)-digit (b j)) • (fun i => spin (M i j) : Fin d → ℚ)) i=0
  rw [Finset.sum_apply]
  convert! sub_eq_zero.mpr eq using 1
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  cases h₀ : M i j <;> cases h₁ : a j <;> cases h₂ : b j <;> norm_num [digit,spin,h₀,h₁,h₂]

theorem pivot_separates {n d : ℕ} {β : Type*} (A : Matrix (Fin d) (Fin n) ℚ)
    (enc : β → ℚ) (inj : Function.Injective enc) :
    ∃ s : Finset (Fin n), A.rank=s.card ∧ ∀ x y : Fin n → β,
      (∑ j, (enc (x j)-enc (y j)) • A.col j) = 0 →
      (∀ j ∉ s,x j=y j) → x=y := by
  classical
  obtain ⟨t,_,_,hspan,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (R:=ℚ) (v:=A.col)) (Set.empty_subset Set.univ)
  let s := t.toFinset
  have er : Set.range (fun j : s => A.col j.val) = A.col '' t := by ext x;simp [s]
  have ei : LinearIndependent ℚ (fun j : s => A.col j.val) := by
    let e (j : s) : t := ⟨j,Set.mem_toFinset.mp j.property⟩
    exact hi.comp e (fun _ _ h => Subtype.ext (congrArg (fun j : t => j.val) h))
  have sp : Submodule.span ℚ (A.col '' t) = Submodule.span ℚ (Set.range A.col) := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · exact Submodule.span_le.mpr (by simpa using hspan)
  have rk : A.rank = s.card := by
    rw [Matrix.rank_eq_finrank_span_cols,←sp,←er]
    simpa only [Set.finrank,Fintype.card_coe] using (linearIndependent_iff_card_eq_finrank_span.mp ei).symm
  refine ⟨s,rk,?_⟩
  intro x y H outside
  have e : (∑ j : s, (enc (x j)-enc (y j)) • A.col j) = 0 := by
    rw [Finset.sum_coe_sort s (fun j => (enc (x j)-enc (y j)) • A.col j)]
    rw [←H]
    apply sum_subset (subset_univ s)
    intro j _ hj;simp [outside j hj]
  have zero := Fintype.linearIndependent_iff.mp ei (fun j => enc (x j)-enc (y j)) e
  funext j
  by_cases h : j ∈ s
  · have z := zero ⟨j,h⟩
    change enc (x j)-enc (y j)=0 at z
    exact inj (sub_eq_zero.mp z)
  · exact outside j h

theorem slice_card {n d : ℕ} {β : Type*} [Fintype β] (A : Matrix (Fin d) (Fin n) ℚ)
    (enc : β → ℚ) (inj : Function.Injective enc) (P : (Fin n → β) → Prop) [DecidablePred P]
    (h : ∀ x y,P x → P y → (∑ j,(enc (x j)-enc (y j)) • A.col j)=0) :
    (univ.filter P).card ≤ (Fintype.card β)^(n-A.rank) := by
  obtain ⟨s,rk,H⟩ := pivot_separates A enc inj
  rw [rk]
  simpa only [Fintype.card_fin] using fiber_card s (fun x y hx hy => H x y (h x y hx hy))

set_option maxHeartbeats 900000 in
theorem profile_fiber {n d : ℕ} (M : Fin d → Fin n → Bool) (b : Fin n → Bool) :
    avg (fun a => if profile M a=profile M b then (1:ℝ) else 0) ≤
      (1/2:ℝ)^(Matrix.of (fun i j => spin (M i j))).rank := by
  classical
  let A := Matrix.of (fun i j => spin (M i j))
  have inj : Function.Injective digit := by
    intro a b h;cases a <;> cases b <;> norm_num [digit] at *
  obtain ⟨s,rk,H⟩ := pivot_separates A digit inj
  change _ ≤ (1/2:ℝ)^A.rank
  rw [rk]
  refine @fiber_avg _ _ (instDecidableEqFin n) (fun a => profile M a=profile M b) _ s ?_
  intro x y hx hy
  exact H x y (profile_linear M (hx.trans hy.symm))

end
end CyclicLong

namespace CyclicLong
open Finset Classical Polynomial CyclicLocal
noncomputable section

def signPoly {n : ℕ} (v : Fin n → Bool) : ℚ[X] := ofFn n (fun i => spin (v i))
def inactive {n : ℕ} (v : Fin n → Bool) := n.divisors.filter (fun k => cyclotomic k ℚ ∣ signPoly v)
def degSum (s : Finset ℕ) := ∑ k ∈ s,Nat.totient k
def factor (s : Finset ℕ) : ℚ[X] := ∏ k ∈ s,cyclotomic k ℚ

theorem factor_dvd {s : Finset ℕ} {p : ℚ[X]} (h : ∀ k ∈ s,cyclotomic k ℚ ∣ p) :
    factor s ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hne => cyclotomic.isCoprime_rat hne) h

theorem factor_degree (s : Finset ℕ) : (factor s).natDegree = degSum s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factor,degSum]
  | @insert k s hk ih =>
    have nz : factor s ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => cyclotomic_ne_zero i ℚ)
    simp only [factor,prod_insert hk,degSum,sum_insert hk] at ih ⊢
    dsimp [factor] at nz
    rw [natDegree_mul (cyclotomic_ne_zero k ℚ) nz,natDegree_cyclotomic,ih]

theorem sum_le_n {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.divisors) : degSum s ≤ n := by
  rw [←Nat.sum_totient n]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem degree_partition {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.divisors) :
    degSum (n.divisors \ s) + degSum s = n := by
  exact (sum_sdiff (f:=Nat.totient) h).trans (Nat.sum_totient n)

theorem inactive_avg {n : ℕ} (s : Finset ℕ) (hs : s ⊆ n.divisors) :
    avg (fun v : Fin n → Bool => if inactive v=s then (1:ℝ) else 0) ≤ (1/2:ℝ)^(degSum s) := by
  let d := degSum s
  let e : Fin d ↪ Fin n := Fin.castLEEmb (sum_le_n hs)
  let t := univ.map e
  have ct : t.card=d := by simp [t]
  rw [←show t.card=degSum s from ct]
  apply fiber_avg _ t
  intro x y hx hy outside
  let p := signPoly x-signPoly y
  have dvdP : factor s ∣ p := by
    apply factor_dvd
    intro k hk
    exact dvd_sub ((mem_filter.mp (hx ▸ hk : k ∈ inactive x)).2)
      ((mem_filter.mp (hy ▸ hk : k ∈ inactive y)).2)
  have zero : p=0 := by
    by_contra hz
    have le : d ≤ p.natDegree := by simpa [d,factor_degree] using natDegree_le_of_dvd dvdP hz
    have nz := leadingCoeff_ne_zero.mpr hz
    rw [←coeff_natDegree] at nz
    apply nz
    generalize hi : p.natDegree = m at le ⊢
    dsimp only [p,signPoly]
    rw [coeff_sub]
    by_cases h : m < n
    · simp only [ofFn_coeff_eq_val_of_lt _ h]
      apply sub_eq_zero.mpr
      apply congrArg spin
      apply outside
      intro hmem
      rcases mem_map.mp hmem with ⟨i,_,hi⟩
      have hi' : i.val = m := congrArg Fin.val hi
      omega
    · simp [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]
  have eq := injective_ofFn n (sub_eq_zero.mp zero : signPoly x=signPoly y)
  funext j;have z := congrFun eq j
  cases a : x j <;> cases b : y j <;> norm_num [a,b,spin] at *

theorem aeval_word {n : ℕ} (a : Fin n → ℚ) (z : ℂ) :
    aeval z (ofFn n a) = ∑ j, (a j : ℂ)*z^j.val := by
  rw [ofFn_eq_sum_monomial,map_sum]
  simp [aeval_monomial]

theorem cyclo_at {k : ℕ} (hk : 0<k) {z : ℂ} (hz : IsPrimitiveRoot z k) (p : ℚ[X]) :
    cyclotomic k ℚ ∣ p ↔ aeval z p=0 := by
  rw [cyclotomic_eq_minpoly_rat hz hk,minpoly.dvd_iff]

end
end CyclicLong

namespace CyclicLong
open Finset Classical Polynomial CyclicLocal CyclicCollision
noncomputable section

theorem pow_reduce {n : ℕ} {t : ℂ} (h : t^n=1) (a : ℕ) : t^(a%n)=t^a := by
  conv_rhs => rw [←Nat.mod_add_div a n,pow_add,pow_mul,h,one_pow,mul_one]

theorem shift_fourier {n : ℕ} [NeZero n] (v : Fin n → ℚ) (z : ℂ) (hz : z≠0)
    (hn : z^n=1) (i : ℕ) :
    (∑ j : Fin n, (v (j+(Fin.ofNat n i)) : ℂ)*(z⁻¹)^j.val) =
      z^i * aeval z⁻¹ (ofFn n v) := by
  rw [aeval_word]
  let f (j : Fin n) := (v j : ℂ)*(z⁻¹)^j.val
  have sp : (∑ j : Fin n,f (j+(Fin.ofNat n i))) = ∑ j,f j := Equiv.sum_comp (Equiv.addRight (Fin.ofNat n i)) f
  change _ = z^i * ∑ j,f j
  rw [←sp,mul_sum]
  apply sum_congr rfl
  intro j _
  have ep : (z⁻¹)^(j+(Fin.ofNat n i)).val=(z⁻¹)^j.val * (z⁻¹)^i := by
    change (z⁻¹)^((j.val+i%n)%n)=_
    rw [Nat.add_mod_mod,pow_reduce (by rw [inv_pow,hn,inv_one]),pow_add]
  unfold f
  rw [ep,inv_pow,inv_pow]
  field_simp

def orbit {n} (hn : 0<n) (v : Fin n → ℚ) (d : ℕ) : Matrix (Fin d) (Fin n) ℚ :=
  Matrix.of (fun i j => v ⟨(j.val+i.val)%n,Nat.mod_lt _ hn⟩)

theorem orbit_independent {n d : ℕ} (hn : 0<n) (v : Fin n → ℚ) (s : Finset ℕ)
    (hs : s ⊆ n.divisors) (hactive : ∀ k ∈ s,¬cyclotomic k ℚ ∣ ofFn n v) (hd : d ≤ degSum s) :
    LinearIndependent ℚ (orbit hn v d).row := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  rw [Fintype.linearIndependent_iff]
  intro a h i
  have vanish (j : Fin n) : ∑ l : Fin d,a l*v (j+(Fin.ofNat n l.val))=0 := by
    have e := congrFun h j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at e
    convert! e using 2 with l
    congr 2
    apply Fin.ext
    simp [Fin.val_add,Fin.ofNat]
  have dv : factor s ∣ ofFn d a := by
    apply factor_dvd
    intro k hk
    have hk₁ := hs hk
    have kp := Nat.pos_of_mem_divisors hk₁
    let z := Complex.exp (2*Real.pi*Complex.I/k)
    have prim : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k kp.ne'
    have nz : z ≠ 0 := Complex.exp_ne_zero _
    have zn : z^n=1 := (prim.pow_eq_one_iff_dvd n).mpr (Nat.dvd_of_mem_divisors hk₁)
    have active : aeval z⁻¹ (ofFn n v) ≠ 0 := by
      intro e;exact hactive k hk ((cyclo_at kp prim.inv _).mpr e)
    apply (cyclo_at kp prim _).mpr
    rw [aeval_word]
    apply (mul_left_inj' active).mp
    rw [zero_mul]
    rw [sum_mul]
    calc
      _ = ∑ l : Fin d, (a l : ℂ) * (∑ j : Fin n,(v (j+(Fin.ofNat n l.val)) : ℂ)*(z⁻¹)^j.val) := by
        apply sum_congr rfl;intro l _;rw [shift_fourier v z nz zn];ring
      _ = ∑ j : Fin n,(∑ l : Fin d,(a l:ℂ)*(v (j+(Fin.ofNat n l.val)) : ℂ))*(z⁻¹)^j.val := by
        simp only [mul_sum,sum_mul,mul_assoc];rw [sum_comm]
      _ = 0 := by
        apply sum_eq_zero;intro j _
        have e := congrArg (fun q : ℚ => (q:ℂ)) (vanish j)
        push_cast at e
        rw [e,zero_mul]
  have zero : ofFn d a=0 := by
    by_contra hz
    have dl := natDegree_le_of_dvd dv hz
    rw [factor_degree] at dl
    have := ofFn_natDegree_lt (Nat.pos_of_ne_zero (ne_zero_of_ofFn_ne_zero hz)) a
    omega
  have eq := injective_ofFn d (zero.trans (ofFn_zero d).symm)
  exact congrFun eq i

theorem active_independent {n d : ℕ} (hn : 0<n) (v : Fin n → Bool)
    (hd : d ≤ degSum (n.divisors \ inactive v)) :
    LinearIndependent ℚ (Matrix.of (fun i : Fin d => fun j => spin (rotations hn v i j))).row := by
  apply orbit_independent hn (fun j => spin (v j)) _ sdiff_subset _ hd
  intro k hk dvd
  exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,dvd⟩)

end
end CyclicLong

namespace CyclicLong
open Finset Classical CyclicLocal CyclicCollision
noncomputable section

def fixed {n} (hn : 0<n) (v : Fin n → Bool) (m : ℕ) :=
  collision (profile (rotations hn v : Fin m → Fin n → Bool))

theorem fixed_prefix {n} (hn : 0<n) (v : Fin n → Bool) {d m : ℕ}
    (hd : d ≤ m) : fixed hn v m ≤ fixed hn v d := by
  unfold fixed collision
  apply avg_mono;intro x;apply avg_mono;intro y
  split_ifs with h h' h' <;> try norm_num
  exfalso
  apply h'
  funext i
  exact congrFun h (Fin.castLE hd i)

theorem fixed_bound {n} (hn : 0<n) (v : Fin n → Bool) {d m : ℕ}
    (hd : d ≤ m) (hr : d ≤ degSum (n.divisors \ inactive v)) :
    fixed hn v m ≤ (1/2:ℝ)^d := by
  apply (fixed_prefix hn v hd).trans
  have L := (active_independent hn v hr).rank_matrix
  simp only [Fintype.card_fin] at L
  unfold fixed collision
  rw [←avg_const (α:=Fin n → Bool) ((1/2:ℝ)^d)]
  apply avg_mono;intro x
  have e := profile_fiber (rotations hn v : Fin d → Fin n → Bool) x
  rw [L] at e
  simpa only [eq_comm (a:=profile (rotations hn v) x)] using e

def term {n : ℕ} (v : Fin n → Bool) (s : Finset ℕ) : ℝ :=
  (1/2:ℝ)^(degSum (n.divisors \ s)) * if inactive v = s then 1 else 0

theorem self_term {n} (v : Fin n → Bool) :
    (∑ s ∈ n.divisors.powerset,term v s) = (1/2:ℝ)^(degSum (n.divisors \ inactive v)) := by
  have h : inactive v ∈ n.divisors.powerset := mem_powerset.mpr (filter_subset _ _)
  simp [term,mul_ite,h]

theorem mean_terms {n : ℕ} :
    avg (fun v : Fin n → Bool => ∑ s ∈ n.divisors.powerset,term v s) ≤
      (2:ℝ)^n.divisors.card*(1/2:ℝ)^n := by
  let p := n.divisors.powerset
  have each (s : p) : avg (fun v : Fin n → Bool => term v s) ≤ (1/2:ℝ)^n := by
    have hs := mem_powerset.mp s.property
    unfold term
    rw [avg_smul]
    apply (mul_le_mul_of_nonneg_left (inactive_avg s hs) (show 0 ≤ (1/2:ℝ)^(degSum (n.divisors \ s.val)) by positivity)).trans_eq
    rw [←pow_add,degree_partition hs]
  change avg (fun v : Fin n → Bool => ∑ s ∈ p,term v s) ≤ _
  have e (v : Fin n → Bool) : (∑ s ∈ p,term v s) = ∑ s : p,term v s.val :=
    (sum_coe_sort p (fun s => term v s)).symm
  simp_rw [e,avg_sum]
  exact (sum_le_sum (fun s _ => each s)).trans_eq (by simp [p,card_powerset])

theorem joint_upper {n : ℕ} (hn : 0<n) (m : ℕ) :
    joint n m ≤ (1/2:ℝ)^m + (2:ℝ)^n.divisors.card*(1/2:ℝ)^n := by
  rw [joint_law hn]
  have H (v : Fin n → Bool) : fixed hn v m ≤ (1/2:ℝ)^m + ∑ s ∈ n.divisors.powerset,term v s := by
    rw [self_term]
    by_cases e : m ≤ degSum (n.divisors \ inactive v)
    · exact (fixed_bound hn v le_rfl e).trans (le_add_of_nonneg_right (by positivity))
    · exact (fixed_bound hn v (le_of_not_ge e) le_rfl).trans (le_add_of_nonneg_left (by positivity))
  exact (avg_mono H).trans (by rw [avg_add,avg_const];gcongr;exact mean_terms)

theorem full_upper {n : ℕ} (hn : 0<n) :
    joint n n ≤ (2:ℝ)^n.divisors.card*(1/2:ℝ)^n := by
  rw [joint_law hn]
  apply le_trans _ mean_terms
  apply avg_mono;intro v
  rw [self_term]
  exact fixed_bound hn v (sum_le_n sdiff_subset) le_rfl

theorem fixed_diagonal_lower {n : ℕ} (hn : 0<n) (v : Fin n → Bool) (m : ℕ) :
    (1/2:ℝ)^n ≤ fixed hn v m := by
  unfold fixed
  unfold collision
  apply (le_of_eq (avg_const (α:=Fin n → Bool) _).symm).trans
  apply avg_mono;intro a
  have e : avg (fun b : Fin n → Bool => if a=b then (1:ℝ) else 0) = (1/2:ℝ)^n := by
    simp [avg]
  rw [←e]
  apply avg_mono;intro b
  by_cases h : a=b
  · simp [h]
  · simp [h];split_ifs <;> norm_num


theorem diagonal_lower {n : ℕ} (hn : 0<n) (m : ℕ) :
    (1/2:ℝ)^n ≤ joint n m := by
  rw [joint_law hn]
  apply (le_of_eq (avg_const (α:=Fin n → Bool) _).symm).trans
  exact avg_mono (fun v => fixed_diagonal_lower hn v m)

end
end CyclicLong

namespace CyclicLong
open Real Filter Finset Classical CyclicLocal
open scoped Topology
noncomputable section

theorem divisor_count (n : ℕ) : n.divisors.card ≤ 2*(n.sqrt+1) := by
  let s := range (n.sqrt+1)
  have sub : n.divisors ⊆ s ∪ s.image (n / ·) := by
    intro d hd
    have dvd := Nat.dvd_of_mem_divisors hd
    have nn := Nat.ne_zero_of_mem_divisors hd
    by_cases small : d ≤ n.sqrt
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · apply mem_union_right;apply mem_image.mpr
      refine ⟨n/d,mem_range.mpr ?_,Nat.div_div_self dvd nn⟩
      by_contra! big
      have e := Nat.mul_le_mul big (show n.sqrt+1 ≤ d by omega)
      rw [Nat.div_mul_cancel dvd] at e
      exact (Nat.lt_succ_sqrt n).not_ge e
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le s.card).trans_eq (by simp [s,two_mul])))

theorem divisor_density : Tendsto (fun n : ℕ => (n.divisors.card:ℝ)/n) atTop (𝓝 0) := by
  have N := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp N)
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop N
  have H : Tendsto (fun n : ℕ => 2*(1/√(n:ℝ)+1/n)) atTop (𝓝 0) := by
    simpa using (t.add u).const_mul 2
  apply squeeze_zero (fun n => by positivity) _ H
  intro n
  have h : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have e : (n.divisors.card:ℝ) ≤ 2*((n.sqrt:ℝ)+1) := by exact_mod_cast divisor_count n
  rw [←Real.sqrt_div_self']
  calc
    _ ≤ (2*(√(n:ℝ)+1))/(n:ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem rate_bounds {n m : ℕ} (hn : 0<n) (hm : m≤n) :
    (m:ℝ)/n - (1/n + (n.divisors.card:ℝ)/n) ≤ -Real.log (joint n m)/((n:ℝ)*Real.log 2) ∧
    -Real.log (joint n m)/((n:ℝ)*Real.log 2) ≤ 1 := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have jp := joint_pos n m
  have A := Real.log_le_log (by positivity) (diagonal_lower hn m)
  have weak : joint n m ≤ 2*((2:ℝ)^n.divisors.card*(1/2:ℝ)^m) := by
    have h : (1/2:ℝ)^n ≤ (1/2:ℝ)^m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have t : 1 ≤ (2:ℝ)^n.divisors.card := one_le_pow₀ (by norm_num)
    apply (joint_upper hn m).trans
    nlinarith [mul_le_mul_of_nonneg_right t (show 0≤(1/2:ℝ)^m by positivity),
      mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^n.divisors.card by positivity)]
  have B := Real.log_le_log jp weak
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at B
  rw [Real.log_pow] at A
  have loghalf : Real.log (1/2:ℝ) = -Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)];simp
  rw [loghalf] at A B
  constructor
  · apply (le_div_iff₀ (mul_pos np lp)).mpr
    calc
      _ = (((m:ℝ)-1-n.divisors.card)*Real.log 2) := by field_simp;ring
      _ ≤ _ := by linarith
  · apply (div_le_iff₀ (mul_pos np lp)).mpr;linarith

/-- The base-two negative logarithmic probability per site tends to one when
the fraction of observed cyclic correlations tends to one. -/
theorem near_full_rate (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop,m n≤n)
    (hd : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => -Real.log (joint n (m n))/((n:ℝ)*Real.log 2)) atTop (𝓝 1) := by
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lo := hd.sub (u.add divisor_density)
  have both := (eventually_ge_atTop 1).and hm |>.mono (fun n h => rate_bounds h.1 h.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lo) tendsto_const_nhds
    (both.mono (fun _ h => h.1)) (both.mono (fun _ h => h.2))

end
end CyclicLong

namespace CyclicLong
open Finset Classical Polynomial CyclicLocal CyclicCollision
noncomputable section

def flat {n : ℕ} (v : Fin n → Bool) : Prop := ∃ b, v=fun _ => b

theorem odd_active_one {n : ℕ} (hn : Odd n) (v : Fin n → Bool) :
    ¬cyclotomic 1 ℚ ∣ signPoly v := by
  intro dv
  have h := (cyclo_at (k:=1) (by decide) (IsPrimitiveRoot.one (M:=ℂ)) (signPoly v)).mp dv
  rw [signPoly,aeval_word] at h
  simp only [one_pow,mul_one] at h
  let s := univ.filter (fun j : Fin n => v j = true)
  have atom (j : Fin n) : (spin (v j):ℂ) = 2*(if v j=true then 1 else 0)-1 := by
    cases hh : v j <;> norm_num [spin]
  simp_rw [atom] at h
  rw [sum_sub_distrib,←mul_sum,sum_boole] at h
  have e : (n:ℂ)=2*(s.card:ℂ) := by simpa [s] using (sub_eq_zero.mp h).symm
  have en : n=2*s.card := by exact_mod_cast e
  obtain ⟨k,hk⟩ := hn
  omega

theorem prime_factor_constant {p : ℕ} (hp : p.Prime) (v : Fin p → ℚ)
    (h : cyclotomic p ℚ ∣ ofFn p v) : ∃ c, ∀ j,v j=c := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases sn : ofFn p v=0
  · refine ⟨0,?_⟩
    exact congrFun (injective_ofFn p (sn.trans (ofFn_zero p).symm))
  obtain ⟨q,hq⟩ := h
  have qn : q≠0 := by intro e;apply sn;simp [hq,e]
  have hdeg := ofFn_natDegree_lt hp.pos v
  change (ofFn p v).natDegree < p at hdeg
  rw [hq,natDegree_mul (cyclotomic_ne_zero p ℚ) qn,natDegree_cyclotomic,Nat.totient_prime hp] at hdeg
  have dq := eq_C_of_natDegree_eq_zero (show q.natDegree=0 by have := hp.pos;omega)
  have coef (j : Fin p) : v j=q.coeff 0 := by
    have e := congrArg (fun f : ℚ[X] => f.coeff j.val) hq
    conv_rhs at e => rw [dq,cyclotomic_prime,mul_comm,coeff_C_mul,finsetSum_coeff]
    simpa [coeff_X_pow,j.isLt] using e
  exact ⟨q.coeff 0,coef⟩

theorem prime_factor_flat {p : ℕ} (hp : p.Prime) (v : Fin p → Bool)
    (h : cyclotomic p ℚ ∣ signPoly v) : flat v := by
  let i₀ : Fin p := ⟨0,hp.pos⟩
  obtain ⟨c,coef⟩ := prime_factor_constant hp (fun j => spin (v j)) h
  refine ⟨v i₀,?_⟩
  funext j
  have e := (coef j).trans (coef i₀).symm
  cases h₁ : v j <;> cases h₂ : v i₀ <;> norm_num [spin,h₁,h₂] at *

theorem nonflat_full {p : ℕ} (hp : p.Prime) (ho : Odd p) {v : Fin p → Bool} (h : ¬flat v) :
    fixed hp.pos v p = (1/2:ℝ)^p := by
  have hi : inactive v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨d,dv⟩ := mem_filter.mp hk
    rw [hp.divisors] at d
    rcases mem_insert.mp d with rfl | hit
    · exact odd_active_one ho v dv
    · have := mem_singleton.mp hit
      subst k
      exact h (prime_factor_flat hp v dv)
  apply le_antisymm _ (fixed_diagonal_lower hp.pos v p)
  apply fixed_bound hp.pos v le_rfl
  simp [hi,degSum,Nat.sum_totient]

def rowMass (n : ℕ) : ℝ := (2*n).choose n / (4:ℝ)^n

theorem score_collision {n : ℕ} (v : Fin n → Bool) : collision (score v) = rowMass n := by
  rw [collision_sum]
  have e (y : Fin (n+1)) : atom (score v) y = n.choose y.val/(2:ℝ)^n := by
    rw [←binomial_mass]
    exact score_law v (fun k => if k=y then 1 else 0)
  simp only [e,div_pow,←sum_div]
  have id : (∑ i : Fin (n+1),(n.choose i.val:ℝ)^2) = ((2*n).choose n:ℝ) := by
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i => n.choose i ^ 2) (n+1)).trans (Nat.sum_range_choose_sq n)
  rw [id]
  unfold rowMass
  rw [←pow_mul,pow_mul']
  norm_num

theorem flat_fixed {n m : ℕ} (hm : 0 < m) (hn : 0<n) {v : Fin n → Bool} (h : flat v) :
    fixed hn v m = rowMass n := by
  obtain ⟨b,rfl⟩ := h
  rw [←score_collision (fun _ : Fin n => b)]
  unfold fixed collision
  apply avg_congr;intro x;apply avg_congr;intro y
  congr 1
  apply propext
  constructor
  · intro e;exact congrFun e ⟨0,hm⟩
  · intro e;funext j;exact e

theorem flat_full {n : ℕ} (hn : 0<n) {v : Fin n → Bool} (h : flat v) :
    fixed hn v n = rowMass n := flat_fixed hn hn h

theorem flat_probability {n : ℕ} (hn : 0<n) :
    avg (fun v : Fin n → Bool => if flat v then (1:ℝ) else 0)=2*(1/2:ℝ)^n := by
  let t : Finset (Fin n → Bool) := {fun _ => true, fun _ => false}
  have dist : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro h;exact Bool.noConfusion (congrFun h ⟨0,hn⟩)
  have eq : (univ.filter (fun v : Fin n → Bool => flat v))=t := by
    ext v
    simp only [t,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨b,rfl⟩;cases b <;> simp
    · rintro (rfl|rfl) <;> exact ⟨_,rfl⟩
  unfold avg
  rw [sum_boole,eq]
  simp [t,dist,div_eq_mul_inv]

/-- At odd prime length the only singular sign words are the two constants. -/
theorem odd_prime_full {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    joint p p = (1-2*(1/2:ℝ)^p)*(1/2:ℝ)^p + 2*(1/2:ℝ)^p*rowMass p := by
  rw [joint_law hp.pos]
  have e (v : Fin p → Bool) : fixed hp.pos v p = (1/2:ℝ)^p +
      (rowMass p-(1/2:ℝ)^p)*(if flat v then 1 else 0) := by
    by_cases h : flat v
    · rw [flat_full hp.pos h,if_pos h];ring
    · rw [nonflat_full hp ho h,if_neg h];ring
  change avg (fun v => fixed hp.pos v p)=_
  simp_rw [e,avg_add,avg_const,avg_smul,flat_probability hp.pos]
  ring

end
end CyclicLong

namespace CyclicLong
open Finset Classical Polynomial CyclicLocal CyclicCollision OMA.S_mo_208020
noncomputable section

def amp (b : Fin 3) : ℚ := (wval b : ℚ)
def good {n : ℕ} (m : ℕ) (v : Fin n → Bool) (w : Fin n → Fin 3) := ∀ i : Fin m, OMA.S_mo_208020.C v w i=0
def sizeW {n : ℕ} (w : Fin n → Fin 3) := (univ.filter (fun j => w j ≠ 0)).card

theorem amp_inj : Function.Injective amp := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [amp,wval,Fin.reduceFinMk] at *

theorem spin_inj : Function.Injective spin := by
  intro a b h;cases a <;> cases b <;> norm_num [spin] at *

theorem fin_corr {n : ℕ} [NeZero n] (v : Fin n → Bool) (w : Fin n → Fin 3) (i : ℕ) :
    (OMA.S_mo_208020.C v w i : ℚ) = ∑ j : Fin n, amp (w j)*spin (v (j+Fin.ofNat n i)) := by
  rw [OMA.S_mo_208020.C,←Fin.sum_univ_eq_sum_range]
  push_cast
  apply sum_congr rfl;intro j _
  simp only [entW,dif_pos j.isLt,entV,dif_pos (Nat.mod_lt _ (NeZero.pos n))]
  unfold amp
  congr 1
  have eq : (⟨(i+j.val)%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)=j+Fin.ofNat n i :=
    Fin.ext (by simp [Fin.val_add,Fin.ofNat,Nat.add_comm])
  rw [eq]
  cases v (j+Fin.ofNat n i) <;> norm_num [vval,spin]

theorem orbit_apply {n d : ℕ} [NeZero n] (v : Fin n → ℚ) (i : Fin d) (j : Fin n) :
    orbit (NeZero.pos n) v d i j = v (j+Fin.ofNat n i.val) := by
  change v ⟨(j.val+i.val)%n,_⟩=v _
  apply congrArg v
  apply Fin.ext
  simp [Fin.ofNat,Fin.val_add]

theorem prime_rows {p m : ℕ} (hp : p.Prime) (hm : m<p) (v : Fin p → ℚ)
    (nv : ¬∃ c,∀ j,v j=c) : LinearIndependent ℚ (orbit hp.pos v m).row := by
  apply orbit_independent hp.pos v {p}
  · simpa using Nat.mem_divisors_self p hp.ne_zero
  · intro k hk;obtain rfl := mem_singleton.mp hk
    exact fun h => nv (prime_factor_constant hp v h)
  · simp [degSum,Nat.totient_prime hp];omega

theorem sign_rows {p m : ℕ} (hp : p.Prime) (hm : m<p) (v : Fin p → Bool)
    (nv : ¬flat v) : LinearIndependent ℚ (orbit hp.pos (fun j => spin (v j)) m).row := by
  apply prime_rows hp hm
  rintro ⟨c,hc⟩
  apply nv
  let j₀ : Fin p := ⟨0,hp.pos⟩
  exact ⟨v j₀, funext (fun j => spin_inj ((hc j).trans (hc j₀).symm))⟩

theorem slice_bound {n m : ℕ} {β : Type*} [Fintype β]
    (A : Matrix (Fin m) (Fin n) ℚ) (hi : LinearIndependent ℚ A.row)
    (enc : β → ℚ) (inj : Function.Injective enc) (P : (Fin n → β) → Prop) [DecidablePred P]
    (h : ∀ x,P x → ∀ i,∑ j,enc (x j)*A i j=0) :
    (univ.filter P).card ≤ (Fintype.card β)^(n-m) := by
  have r := slice_card A enc inj P (by
    intro x y hx hy;ext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply]
    simp_rw [sub_mul]
    rw [sum_sub_distrib,h x hx i,h y hy i,sub_self])
  simpa [hi.rank_matrix] using r

theorem lazy_count {p m : ℕ} (hp : p.Prime) (hm : m<p) (v : Fin p → Bool) (nv : ¬flat v) :
    (univ.filter (fun w => good m v w)).card ≤ 3^(p-m) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have H := slice_bound _ (sign_rows hp hm v nv) amp amp_inj (good m v) (by
    intro w hw i
    have h := congrArg (fun x : ℤ => (x:ℚ)) (hw i)
    simpa only [fin_corr,orbit_apply,Int.cast_zero] using h)
  simpa only [Fintype.card_fin] using H

theorem sign_count {p m : ℕ} (hp : p.Prime) (hm : m<p) (w : Fin p → Fin 3)
    (nw : ¬∃ b,∀ j,w j=b) :
    (univ.filter (fun v => good m v w)).card ≤ 2^(p-m) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let u (j : Fin p) := amp (w (-j))
  let A := orbit hp.pos u m
  have hi : LinearIndependent ℚ A.row := by
    apply prime_rows hp hm
    rintro ⟨c,h⟩;apply nw
    refine ⟨w 0,fun j => amp_inj ?_⟩
    simpa [u] using (h (-j)).trans (h 0).symm
  let B := Matrix.of (fun (i : Fin m) (j : Fin p) => A i (-j))
  have bi : LinearIndependent ℚ B.row := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro a h
    apply hi a
    ext j
    have e := congrFun h (-j)
    simpa only [B,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Matrix.row,Matrix.of_apply,neg_neg] using e
  have bound := slice_bound B bi spin spin_inj (fun v => good m v w) (by
    intro v hv i
    have h := congrArg (fun x : ℤ => (x:ℚ)) (hv i)
    rw [fin_corr,Int.cast_zero] at h
    let f (j : Fin p) := spin (v j)*B i j
    change (∑ j,f j)=0
    rw [←Equiv.sum_comp (Equiv.addRight (Fin.ofNat p i.val)) f,←h]
    apply sum_congr rfl;intro j _
    change spin (v (j+Fin.ofNat p i.val))*orbit hp.pos u m i (-(j+Fin.ofNat p i.val)) = _
    rw [orbit_apply]
    simp [u,mul_comm])
  simpa only [Fintype.card_bool] using bound

end
end CyclicLong

namespace CyclicLong
open Finset Classical CyclicLocal CyclicCollision OMA.S_mo_208020
noncomputable section

theorem weight_nonneg {n} (w : Fin n → Fin 3) : 0≤weightW w := by
  unfold weightW;apply prod_nonneg;intro j _;split_ifs <;> norm_num

theorem size_prod {n} (w : Fin n → Fin 3) (a : ℝ) :
    a^(sizeW w) = ∏ j,if w j=0 then 1 else a := by
  unfold sizeW
  rw [card_filter,←prod_pow_eq_pow_sum]
  apply prod_congr rfl;intro j _;by_cases h : w j=0 <;> simp [h]

theorem weight_size {n} (w : Fin n → Fin 3) :
    weightW w = (1/2:ℝ)^n*(1/2:ℝ)^(sizeW w) := by
  unfold weightW
  rw [size_prod,←show (∏ _ : Fin n,(1/2:ℝ))=(1/2:ℝ)^n by simp,←prod_mul_distrib]
  apply prod_congr rfl;intro j _;split_ifs <;> norm_num

theorem tilted_weight (n : ℕ) :
    (∑ w : Fin n → Fin 3,weightW w*(1/2:ℝ)^sizeW w) = (3/4:ℝ)^n := by
  simp_rw [weightW,size_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (_ : Fin n) (b : Fin 3) =>
    (if b=0 then (1/2:ℝ) else 1/4)*(if b=0 then 1 else 1/2))]
  have E : (∑ b : Fin 3, (if b=0 then (1/2:ℝ) else 1/4)*(if b=0 then 1 else 1/2)) = 3/4 := by
    rw [Fin.sum_univ_three];norm_num [show (2 : Fin 3)≠0 by decide]
  simp only [E,prod_const,card_univ,Fintype.card_fin]

def sparse {p} (t : ℕ) (w : Fin p → Fin 3) := w≠(fun _ => 0) ∧ sizeW w < 4*t

theorem sparse_nonconstant {p t : ℕ} (ht : 4*t≤p) {w : Fin p → Fin 3} (h : sparse t w) :
    ¬∃ b,∀ j,w j=b := by
  rintro ⟨b,hb⟩
  by_cases z : b=0
  · exact h.1 (funext (fun j => (hb j).trans z))
  · have all : sizeW w=p := by simp [sizeW,hb,z]
    have := h.2
    omega

theorem sparse_weight (p t : ℕ) :
    (∑ w : Fin p → Fin 3, if sparse t w then weightW w else 0) ≤
    (2:ℝ)^(4*t) * (3/4:ℝ)^p := by
  rw [←tilted_weight,mul_sum]
  apply sum_le_sum;intro w _
  split_ifs with h
  · have e : (1:ℝ)≤2^(4*t)*(1/2:ℝ)^sizeW w := by
      calc
        1 = 2^(4*t)*(1/2:ℝ)^(4*t) := by rw [←mul_pow];norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.2.le) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left e (weight_nonneg w)]
  · exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg w) (by positivity))

def sparsePart {p} (m t : ℕ) (v : Fin p → Bool) (w : Fin p → Fin 3) : ℝ :=
  if sparse t w ∧ good m v w then weightW w else 0

theorem sparse_total {p m t : ℕ} (hp : p.Prime) (hm : m<p) (ht : 4*t≤p) :
    (∑ v : Fin p → Bool,∑ w : Fin p → Fin 3,sparsePart m t v w) ≤
      (2:ℝ)^(p-m)*((2:ℝ)^(4*t)*(3/4:ℝ)^p) := by
  rw [sum_comm]
  have multi (w : Fin p → Fin 3) : (∑ v,sparsePart m t v w) ≤
      2^(p-m)*(if sparse t w then weightW w else 0) := by
    by_cases h : sparse t w
    · simp only [sparsePart,h,true_and,if_true,←sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg w)
      exact_mod_cast sign_count hp hm w (sparse_nonconstant ht h)
    · simp [sparsePart,h]
  apply (sum_le_sum (fun w _ => multi w)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sparse_weight p t) (by positivity)

end
end CyclicLong

namespace CyclicLong
open Finset Classical CyclicLocal CyclicCollision OMA.S_mo_208020
noncomputable section

theorem fixed_sum {n : ℕ} (hn : 0<n) (v : Fin n → Bool) (m : ℕ) :
    fixed hn v m = ∑ w,if good m v w then weightW w else 0 := by
  unfold fixed;rw [←fixed_law hn v];apply sum_congr rfl;intro w _
  split <;> split
  · rfl
  · rename_i h h';exact False.elim (h' h)
  · rename_i h h';exact False.elim (h h')
  · rfl

theorem nonflat_split {p m : ℕ} (hp : p.Prime) (hm : m<p) (t : ℕ) (v : Fin p → Bool) (nv : ¬flat v) :
    fixed hp.pos v m ≤ (1/2:ℝ)^p + ∑ w,sparsePart m t v w +
      (3:ℝ)^(p-m)*((1/2:ℝ)^p*(1/2:ℝ)^(4*t)) := by
  let D := (1/2:ℝ)^p*(1/2:ℝ)^(4*t)
  have dp : 0≤D := by dsimp [D];positivity
  have pt (w : Fin p → Fin 3) :
      (if good m v w then weightW w else 0) ≤
      (if w=(fun _ => 0) then (1/2:ℝ)^p else 0) + sparsePart m t v w + if good m v w then D else 0 := by
    by_cases hg : good m v w
    · by_cases z : w=(fun _ => 0)
      · subst w;simp [sparsePart,sparse,hg,weightW,dp]
      · by_cases h : sizeW w < 4*t
        · have hs : sparse t w := ⟨z,h⟩
          simp [hs,hg,z,sparsePart,dp]
        · have hs : ¬sparse t w := fun h' => h h'.2
          simp only [hg,if_true,z,if_false,sparsePart,hs,false_and,zero_add]
          rw [weight_size]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt h)) (by positivity)
    · simp [hg,sparsePart];split_ifs <;> positivity
  rw [fixed_sum]
  apply (sum_le_sum (fun w _ => pt w)).trans
  simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,←sum_filter,sum_const,nsmul_eq_mul]
  gcongr
  exact_mod_cast lazy_count hp hm v nv

theorem sum_flat {p : ℕ} (hp : 0<p) (c : ℝ) :
    (∑ v : Fin p → Bool, if flat v then c else 0) = 2*c := by
  have h := flat_probability hp
  unfold avg at h
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  have e := (div_eq_iff (by positivity : (2:ℝ)^p≠0)).mp h
  rw [mul_assoc,←mul_pow] at e
  norm_num at e
  calc
    _ = ∑ v : Fin p → Bool,(if flat v then (1:ℝ) else 0)*c := by simp [ite_mul]
    _ = 2*c := by rw [←sum_mul,sum_boole,e]

theorem normalized_sum {p : ℕ} (hp : 0<p) (m : ℕ) :
    joint p m/(1/2:ℝ)^p = ∑ v,fixed hp v m := by
  rw [joint_law hp]
  simp [avg,fixed]

theorem normalized_prefix {p m : ℕ} (hp : 0<p) {d : ℕ} (hd : d ≤ m) :
    joint p m/(1/2:ℝ)^p ≤ joint p d/(1/2:ℝ)^p := by
  rw [normalized_sum hp,normalized_sum hp]
  exact sum_le_sum (fun v _ => fixed_prefix hp v hd)

theorem prime_tail_bound {p m : ℕ} (hp : p.Prime) (hp₀ : 16 ≤ p) (hm : p-p/16 ≤ m) :
    joint p m/(1/2:ℝ)^p ≤ 1+2*rowMass p+2*(1/2:ℝ)^(p/16) := by
  let t := p/16
  let d := p-t
  have tp : 0<t := by dsimp [t];omega
  have dt : p-d=t := by dsimp [d,t];omega
  have dm : d<p := by dsimp [d,t];omega
  have dp : 0<d := by dsimp [d,t];omega
  have t4 : 4*t≤p := by dsimp [t];omega
  apply (normalized_prefix hp.pos hm).trans
  rw [normalized_sum hp.pos]
  let D := (3:ℝ)^t*((1/2:ℝ)^p*(1/2:ℝ)^(4*t))
  have pt (v : Fin p → Bool) :
      fixed hp.pos v d ≤ (if flat v then rowMass p else 0)+(1/2:ℝ)^p+∑ w,sparsePart d t v w+D := by
    by_cases h : flat v
    · rw [flat_fixed dp hp.pos h,if_pos h]
      have ns : 0 ≤ ∑ w,sparsePart d t v w := sum_nonneg (fun w _ => by
        unfold sparsePart;split_ifs <;> first | exact weight_nonneg _ | rfl)
      dsimp [D];linarith [show (0:ℝ)≤(1/2:ℝ)^p by positivity,
        show 0 ≤ (3:ℝ)^t*((1/2:ℝ)^p*(1/2:ℝ)^(4*t)) by positivity]
    · simpa [h,dt,D] using nonflat_split hp dm t v h
  apply (sum_le_sum (fun v _ => pt v)).trans
  simp only [sum_add_distrib,sum_flat hp.pos,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have one : (2:ℝ)^p*(1/2:ℝ)^p=1 := by rw [←mul_pow];norm_num
  have dense : (2:ℝ)^p*D ≤ (1/2:ℝ)^t := by
    dsimp [D]
    calc
      _ = (3*(1/2:ℝ)^4)^t := by rw [mul_pow,←pow_mul];linear_combination (3:ℝ)^t*(1/2:ℝ)^(4*t)*one
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have sparse₀ := sparse_total hp dm t4
  rw [dt] at sparse₀
  have sparse₁ : (2:ℝ)^t*(2^(4*t)*(3/4:ℝ)^p) ≤ (1/2:ℝ)^t := by
    have h : (3/4:ℝ)^p ≤ (3/4:ℝ)^(16*t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [t];omega)
    calc
      _ ≤ 2^t*(2^(4*t)*(3/4:ℝ)^(16*t)) := by gcongr
      _ = (2*(2^4*(3/4:ℝ)^16))^t := by simp only [mul_pow,←pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  change _ ≤ 1+2*rowMass p+2*(1/2:ℝ)^t
  rw [one]
  linarith

end
end CyclicLong

namespace CyclicLong
open Filter Real Finset Classical CyclicLocal CyclicCollision
open scoped Topology
noncomputable section

theorem first_row {n : ℕ} (hn : 0<n) : joint n 1=rowMass n := by
  rw [joint_law hn,←avg_const (α:=Fin n → Bool) (rowMass n)]
  apply avg_congr;intro v
  rw [←score_collision (rotations hn v (0 : Fin 1))]
  unfold collision
  apply avg_congr;intro a;apply avg_congr;intro b
  congr 1;apply propext
  constructor
  · intro h;exact congrFun h 0
  · intro h;funext i;fin_cases i;exact h

theorem row_vanish : Tendsto rowMass atTop (𝓝 0) := by
  have N := tendsto_natCast_atTop_atTop (R:=ℝ)
  have T : Tendsto (fun n : ℕ => √(π*(n:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (N.const_mul_atTop pi_pos)
  have h := z_zero.div_atTop T
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (conditional n 0 * √(π*(n:ℝ))) / √(π*(n:ℝ)) = rowMass n
  have s : (0:ℝ)<n := by exact_mod_cast hn
  rw [mul_div_cancel_right₀ _ (by positivity),conditional,zero_length,div_one]
  exact first_row hn

/-- Throughout the final sixteenth of the rotations at prime length, almost
every zero prefix comes from the single lazy word that is identically zero. -/
theorem prime_tail_mass (p m : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (prime : ∀ᶠ n in atTop,(p n).Prime) (length : ∀ᶠ n in atTop,p n-p n/16 ≤ m n) :
    Tendsto (fun n => joint (p n) (m n)/(1/2:ℝ)^(p n)) atTop (𝓝 1) := by
  have H : Tendsto (fun n : ℕ => p n/16) atTop atTop := by
    apply tendsto_atTop.mpr;intro b
    filter_upwards [hp.eventually_ge_atTop (16*b)] with n hn
    omega
  have pow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp H
  have high := ((row_vanish.comp hp).const_mul 2).const_add 1 |>.add (pow0.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using high)
  · filter_upwards [prime] with n hn
    exact (one_le_div (by positivity)).mpr (diagonal_lower hn.pos _)
  · filter_upwards [prime,length,hp.eventually_ge_atTop 16] with n hn hm big
    simpa using prime_tail_bound hn big hm

/-- The conditional probability of the next zero tends to one uniformly in
the final sixteenth along prime lengths. -/
theorem prime_tail_conditional (p i : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (prime : ∀ᶠ n in atTop,(p n).Prime) (length : ∀ᶠ n in atTop,p n-p n/16 ≤ i n) :
    Tendsto (fun n => conditional (p n) (i n)) atTop (𝓝 1) := by
  have H := (prime_tail_mass p (fun n => i n+1) hp prime (length.mono (fun _ h => by omega))).div
    (prime_tail_mass p i hp prime length) (by norm_num : (1:ℝ)≠0)
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa only [div_one] using H).congr
  intro n
  change (joint (p n) (i n+1)/(1/2:ℝ)^(p n))/(joint (p n) (i n)/(1/2:ℝ)^(p n)) = _
  unfold conditional
  field_simp

end
end CyclicLong

theorem OMA.solution : OMA.R_mo_208020_R1.H1 := CyclicTrace.transfer_identity
