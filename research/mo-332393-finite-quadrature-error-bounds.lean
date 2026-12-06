import Mathlib

/-!
# Finite frequency cutoff and error estimates for the complex Gaussian ratio

The determinant formula below integrates over the angle and a frequency t.
Truncating t to [0,T] incurs at most exp(-aT)/a, uniformly in the matrix,
dimension and entry. For non-Hermitian Q choose 0 < α < 1. The remaining
regularization error is bounded by a^α times the finite Gaussian moment
E[|zᵢ z̄ⱼ| |1+z*Qz|^(-1-α)]. The cutoff T = 2 log(1/a)/a gives frequency
error at most a for 0 < a ≤ 1. These estimates concern exact integration
over a finite domain. Discretization contributes a separate error.
-/

/-!
# A two-variable determinant formula for the complex Gaussian matrix ratio

The outer integral uses uniform probability on the unit circle. For u on
that circle, put Hᵤ = (uQ + (uQ)*)/2 and Rᵤ(t) = I − itHᵤ. Then

  E[zz*/(1+z*Qz)] = lim_{a↓0} ∫ (−iu) ∫₀^∞
    exp(−at + it Re u) Rᵤ(t)⁻¹ / det Rᵤ(t) dt dσ(u).

This holds entrywise wherever that entry has an ordinary expectation.
The complete matrix existence domain is characterized below. For a>0
the formula involves no integrals in dimension n. Every Rᵤ(t) is
invertible because Hᵤ is Hermitian. The spectral proof evaluates the
outer-product-weighted characteristic function by diagonalization,
including repeated and zero eigenvalues. For background on the scalar
complex Gaussian quadratic-form characteristic function see G. L. Turin,
Biometrika 47 (1960), 199–201, https://doi.org/10.1093/biomet/47.1-2.199 .

For a fixed complex number w, average −iu/(a−i Re(uw)) over u. After
multiplication by w, reflection across the real axis cancels the odd
imaginary component. The remaining integrand has modulus at most one and
converges to one for almost every angle when w ≠ 0. This yields the
dominated-convergence argument without a sign constraint on Re Q.

The final counterexample shows that the inverse moment of order two can
diverge even for a diagonal, non-Hermitian 2-by-2 matrix. Together with
the upper bounds elsewhere in this file, this gives the sharp endpoint.
-/

/-!
# Existence for arbitrary complex Gaussian quadratic denominators

For standard complex Gaussian z and every finite complex matrix Q, the
ordinary matrix expectation of zz* / (1 + z*Qz) exists exactly when Q is
non-Hermitian or Hermitian positive semidefinite. For any non-Hermitian
matrix, the probability that |1 + z*Qz| ≤ ε is O_Q(ε²) for 0 ≤ ε ≤ 1/2.
In particular every inverse moment of order p with 0 < p < 2 is finite.

* Diagonalize the imaginary Hermitian part of Q. Conditioning on all but
  one squared Gaussian radius bounds the probability of a strip of width
  ε by O_Q(ε), since that radius has a bounded exponential density.
* Average over dilations z ↦ √t z, 1 ≤ t ≤ 2. The dilated Gaussian density
  bounds the original density from below by a positive constant. For each
  z a near-pole event forces both a narrow imaginary strip and an interval
  of t of length at most 8ε. Fubini yields the quadratic bound.
* Layer cake gives the inverse moments. Young's inequality controls the
  numerator. For a negative Hermitian eigenvalue, conditioning the other
  coordinates in a neighborhood of zero exposes a nonintegrable radial
  pole. Gaussian invariance then transfers the result out of the eigenbasis.

For related background on distributions of complex quadratic forms of
uniform unit vectors, see Gallay and Serre, The numerical measure of a
complex matrix, https://arxiv.org/abs/1009.1522 .
-/

/-!
# An expectation of a complex Gaussian outer product

Source: https://mathoverflow.net/questions/332393 (fengbiqian).
Credit: @nickpon

The question permits every fixed complex matrix Q. In that generality the
ordinary expectation need not exist. The second part gives its entries when
Q is diagonal with nonnegative eigenvalues, i.e. in the natural eigenbasis
in the positive-semidefinite case. The Gaussian convention is E|Z_i|² = 1.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_332393

/-- The circular complex Gaussian CN(0,1). -/
noncomputable def standardCN : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi))

/-- Independent components of the standard circular complex Gaussian vector. -/
noncomputable def vectorCN (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ => standardCN

/-- The `(i,j)` entry of `zzᴴ / (1 + zᴴQz)`. -/
noncomputable def entry {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n)
    (z : Fin n → ℂ) : ℂ :=
  z i * star (z j) / (1 + ∑ k, star (z k) * ∑ l, Q k l * z l)

end OMA.S_mo_332393


/-!
# Expected normalized outer product of a standard complex normal vector

For a nonnegative diagonal matrix the independent squared moduli are
unit-rate exponential random variables. A Laplace representation of the
reciprocal separates the coordinates. Flipping one coordinate proves the
off-diagonal entries vanish. For Q = [-1] cancellation at squared radius
one produces a nonintegrable simple pole.

This proof uses the definitions and exact theorem type in the statement
proposed by @nickpon in lefttosolve2/open-math-agents#161598.
-/

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
noncomputable def radial (z : ℂ) : ℝ := ‖z‖^2
lemma radial_meas : Measurable radial := by unfold radial; fun_prop
noncomputable def ray : Measure ℝ := volume.restrict (Ioi 0)
lemma radial_volume : (volume : Measure ℂ).map radial = (ENNReal.ofReal Real.pi) • ray := by
  let μ := (volume : Measure ℂ).map radial
  let ν := (ENNReal.ofReal Real.pi) • ray
  have left (b : ℝ) : μ (Iic b) = ENNReal.ofReal b * ENNReal.ofReal Real.pi := by
    change (volume.map radial) (Iic b)=_
    rw [Measure.map_apply radial_meas measurableSet_Iic]
    by_cases hb : 0≤b
    · have h : radial ⁻¹' Iic b=Metric.closedBall 0 (Real.sqrt b) := by
        ext z
        change ‖z‖^2≤b ↔ dist z 0≤_
        rw [dist_zero_right,Real.le_sqrt (norm_nonneg z) hb]
      rw [h,Complex.volume_closedBall,←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hb]
      rw [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
    · have : radial ⁻¹' Iic b=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr;intro z hz;exact hb ((sq_nonneg ‖z‖).trans hz)
      simp [this,ENNReal.ofReal_of_nonpos (le_of_not_ge hb)]
  have right (b : ℝ) : ν (Iic b)=ENNReal.ofReal b*ENNReal.ofReal Real.pi := by
    change ((ENNReal.ofReal Real.pi) • ray) (Iic b)=_
    rw [Measure.smul_apply,ray,Measure.restrict_apply measurableSet_Iic]
    simp [Set.Iic_inter_Ioi,smul_eq_mul,mul_comm]
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b hab => ?_)
  · exact (lt_of_le_of_lt (measure_mono (show Ioc a b⊆Iic b from fun _ h => h.2)) (show μ (Iic b)<⊤ by rw [left]; finiteness)).ne
  · change μ (Ioc a b)=ν (Ioc a b)
    rw [←Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,left,left,right,right]
    · rw [right];finiteness
    · rw [left];finiteness
noncomputable def law : Measure ℝ := ray.withDensity (fun u => ENNReal.ofReal (Real.exp (-u)))

lemma radial_gaussian : standardCN.map radial=law := by
  let w := fun u : ℝ => ENNReal.ofReal (Real.exp (-u)/Real.pi)
  have hw : Measurable w := by dsimp [w];fun_prop
  have push : standardCN.map radial=(volume.map radial).withDensity w := by
    ext s hs
    rw [Measure.map_apply radial_meas hs,withDensity_apply _ hs,setLIntegral_map hs hw radial_meas,
      standardCN,withDensity_apply _ (radial_meas hs)]
    rfl
  rw [push,radial_volume,withDensity_smul_measure,←withDensity_smul _ hw]
  apply withDensity_congr_ae
  filter_upwards with u
  change ENNReal.ofReal Real.pi*ENNReal.ofReal (Real.exp (-u)/Real.pi)=_
  rw [←ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1;field_simp

lemma integrate_radial (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f (radial z) ∂standardCN)=∫ u in Ioi 0, Real.exp (-u)*f u := by
  rw [←integral_map radial_meas.aemeasurable hf.aestronglyMeasurable,radial_gaussian,law,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,ray]

lemma transform {b : ℝ} (hb : 0≤b) :
    (∫ z, Real.exp (-(b*radial z)) ∂standardCN)=(1+b)⁻¹ := by
  rw [integrate_radial (fun u => Real.exp (-(b*u))) (by fun_prop)]
  simp_rw [←Real.exp_add,show ∀u:ℝ, -u + -(b*u) = -((1+b)*u) by intro u;ring]
  simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=1+b) (by norm_num) (by linarith)
lemma transform_first {b : ℝ} (hb : 0≤b) :
    (∫ z, radial z*Real.exp (-(b*radial z)) ∂standardCN)=((1+b)⁻¹)^2 := by
  rw [integrate_radial (fun u => u*Real.exp (-(b*u))) (by fun_prop)]
  simp_rw [mul_left_comm (Real.exp _) _ _,←Real.exp_add,show ∀u:ℝ, -u + -(b*u) = -((1+b)*u) by intro u;ring]
  convert Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=1+b) (by norm_num) (by linarith) using 1 <;> norm_num [Real.Gamma_add_one,Real.Gamma_one,one_div]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
instance : IsProbabilityMeasure standardCN := by
  have h := transform (b:=0) (le_refl _)
  have h' : standardCN.real univ=1 := by simpa using h
  exact isProbabilityMeasure_iff_real.mpr h'
instance (n : ℕ) : IsProbabilityMeasure (vectorCN n) := by unfold vectorCN;infer_instance

noncomputable def diag {n} (lam : Fin n → ℝ) := Matrix.diagonal (fun k => (lam k:ℂ))
noncomputable def energy {n} (lam : Fin n → ℝ) (z : Fin n → ℂ) := ∑ k,lam k*radial (z k)

lemma energy_nonneg {n} {lam : Fin n → ℝ} (hl : ∀ k,0≤lam k) (z) : 0≤energy lam z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hl k) (sq_nonneg _)
lemma entry_diag {n} (lam : Fin n → ℝ) (i j) (z : Fin n → ℂ) :
    entry (diag lam) i j z=z i*star (z j)/(↑(1+energy lam z):ℂ) := by
  classical
  rw [entry,diag,energy,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.diagonal_apply,Complex.ofReal_mul,radial,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring
lemma entry_self {n} (lam : Fin n → ℝ) (i) (z : Fin n → ℂ) :
    entry (diag lam) i i z=((radial (z i)/(1+energy lam z):ℝ):ℂ) := by
  rw [entry_diag,Complex.ofReal_div]
  congr 1
  simp [radial,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
lemma radial_integrable : Integrable radial standardCN := by
  have h : (∫ z,radial z ∂standardCN)=1 := by simpa using transform_first (b:=0) (le_refl _)
  apply Integrable.of_integral_ne_zero
  rw [h];norm_num
lemma radial_eval {n} (i : Fin n) : Integrable (fun z : Fin n → ℂ => radial (z i)) (vectorCN n) :=
  (measurePreserving_eval (fun _ : Fin n => standardCN) i).integrable_comp_of_integrable radial_integrable
lemma entry_integrable {n} {lam : Fin n → ℝ} (hl : ∀ k,0≤lam k) (i j) :
    Integrable (entry (diag lam) i j) (vectorCN n) := by
  apply ((radial_eval i).add (radial_eval j)).mono'
  · apply Measurable.aestronglyMeasurable;unfold entry;fun_prop
  · filter_upwards with z
    rw [entry_diag,norm_div,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [energy_nonneg hl z])]
    change _≤radial (z i)+radial (z j)
    rw [div_le_iff₀ (by linarith [energy_nonneg hl z])]
    have hn : 0≤radial (z i)+radial (z j) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h := mul_nonneg hn (energy_nonneg hl z)
    unfold radial at *
    nlinarith [sq_nonneg (‖z i‖-‖z j‖),sq_nonneg ‖z i‖,sq_nonneg ‖z j‖]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma neg_gaussian : MeasurePreserving (fun z : ℂ => -z) standardCN standardCN := by
  refine ⟨measurable_neg,?_⟩
  ext s hs
  let w := fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi)
  have hw : Measurable w := by dsimp [w];fun_prop
  rw [Measure.map_apply measurable_neg hs,standardCN,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  change (∫⁻ z in (fun v : ℂ => -v) ⁻¹' s,w z)=∫⁻ z in s,w z
  calc
    _ = ∫⁻ z in (fun v : ℂ => -v) ⁻¹' s,w (-z) := by simp [w]
    _ = ∫⁻ z in s,w z ∂(volume.map (fun v : ℂ => -v)) := (setLIntegral_map hs hw measurable_neg).symm
    _ = _ := by rw [(Measure.measurePreserving_neg (volume : Measure ℂ)).map_eq]

def flip {n} (i : Fin n) (z : Fin n → ℂ) (k : Fin n) : ℂ := if k=i then -(z k) else z k
lemma flip_law {n} (i : Fin n) : MeasurePreserving (flip i) (vectorCN n) (vectorCN n) := by
  apply measurePreserving_pi (fun _ => standardCN) (fun _ => standardCN) (f:= fun k (z:ℂ) => if k=i then -z else z)
  intro k
  by_cases h : k=i <;> simp only [h,if_true,if_false]
  · exact neg_gaussian
  · exact MeasurePreserving.id _
lemma flip_energy {n} (lam : Fin n → ℝ) (i) (z) : energy lam (flip i z)=energy lam z := by
  unfold energy
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k=i <;> simp [flip,h,radial]
lemma off_diagonal {n} (lam : Fin n → ℝ) {i j} (h : i≠j) :
    (∫ z, entry (diag lam) i j z ∂vectorCN n)=0 := by
  have hm : Measurable (entry (diag lam) i j) := by unfold entry;fun_prop
  have hp := flip_law i
  have he : (∫ z,entry (diag lam) i j (flip i z) ∂vectorCN n)=∫ z,entry (diag lam) i j z ∂vectorCN n := by
    rw [←integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
  have odd (z : Fin n → ℂ) : entry (diag lam) i j (flip i z) = -entry (diag lam) i j z := by
    rw [entry_diag,entry_diag,flip_energy]
    simp [flip,h.symm,neg_div]
  simp_rw [odd,integral_neg] at he
  linear_combination -(1/2:ℂ)*he
end ComplexRatio
end

section
open MeasureTheory Set Finset
namespace ComplexRatio
open OMA.S_mo_332393
lemma reciprocal {e : ℝ} (he : 0≤e) :
    (∫ t in Ioi (0:ℝ),Real.exp (-t)*Real.exp (-(t*e)))=(1+e)⁻¹ := by
  simp_rw [←Real.exp_add,show ∀ t : ℝ, -t + -(t*e) = -(1+e)*t by intro t;ring]
  rw [integral_exp_mul_Ioi (by linarith)];simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
lemma exponential_product {n} (lam : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    Real.exp (-(t*energy lam z))=∏ k,Real.exp (-(t*lam k*radial (z k))) := by
  unfold energy
  rw [←Real.exp_sum]
  congr 1
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma integral_kernel {n} {lam : Fin n → ℝ} (hl : ∀ k,0≤lam k) (i) {t : ℝ} (ht : 0≤t) :
    (∫ z,radial (z i)*Real.exp (-(t*energy lam z)) ∂vectorCN n)=
      (1+t*lam i)⁻¹ * ∏ k,(1+t*lam k)⁻¹ := by
  classical
  let f := fun (k : Fin n) (v : ℂ) => (if k=i then radial v else 1)*Real.exp (-(t*lam k*radial v))
  have prodform (z : Fin n → ℂ) : radial (z i)*Real.exp (-(t*energy lam z))=∏k,f k (z k) := by
    simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq',exponential_product]
  have factor (k : Fin n) : (∫ v,f k v ∂standardCN)=(if k=i then (1+t*lam k)⁻¹ else 1)*(1+t*lam k)⁻¹ := by
    by_cases h : k=i
    · simp [f,h,transform_first (mul_nonneg ht (hl i)),pow_two]
    · simp [f,h,transform (mul_nonneg ht (hl k))]
  simp_rw [prodform]
  rw [vectorCN,integral_fin_nat_prod_eq_prod]
  simp only [factor,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
lemma diagonal {n} {lam : Fin n → ℝ} (hl : ∀ k,0≤lam k) (i) :
    (∫ z,entry (diag lam) i i z ∂vectorCN n)=
    ((∫ t in Ioi (0:ℝ),Real.exp (-t)*((1+t*lam i)⁻¹ * ∏ k,(1+t*lam k)⁻¹):ℝ):ℂ) := by
  simp_rw [entry_self]
  rw [integral_complex_ofReal (f:=fun z => radial (z i)/(1+energy lam z))]
  apply congrArg Complex.ofReal
  let K := fun (z : Fin n → ℂ) (t : ℝ) => radial (z i)*(Real.exp (-t)*Real.exp (-(t*energy lam z)))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have ht : Integrable (fun t : ℝ => Real.exp (-t)) μ := by
    simpa [μ,IntegrableOn] using integrableOn_exp_mul_Ioi (a:= -1) (by norm_num) 0
  have hK : Integrable (Function.uncurry K) ((vectorCN n).prod μ) := by
    apply ((radial_eval i).mul_prod ht).mono'
    · apply Measurable.aestronglyMeasurable;dsimp [K,Function.uncurry,energy,radial];fun_prop
    · have hpos : ∀ᵐ x ∂((vectorCN n).prod μ), 0<x.2 := by
        apply Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ:=vectorCN n) (ν:=μ))
        exact ae_restrict_mem measurableSet_Ioi
      filter_upwards [hpos] with x hx
      have hle : Real.exp (-(x.2*energy lam x.1))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le (energy_nonneg hl _)))
      change ‖radial (x.1 i)*(Real.exp (-x.2)*Real.exp (-(x.2*energy lam x.1)))‖≤radial (x.1 i)*Real.exp (-x.2)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity)),←mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (by positivity)) hle
  calc
    _ = ∫ z, ∫ t,K z t ∂μ ∂vectorCN n := by
      apply integral_congr_ae
      filter_upwards with z
      simp [K,μ,integral_const_mul,reciprocal (energy_nonneg hl z),div_eq_mul_inv]
    _ = ∫ t, ∫ z,K z t ∂vectorCN n ∂μ := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with t ht
      change (∫ z,radial (z i)*(Real.exp (-t)*Real.exp (-(t*energy lam z))) ∂vectorCN n)=_
      simp_rw [mul_left_comm (radial _) (Real.exp (-t)) _,integral_const_mul,integral_kernel hl i ht.le]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Interval
namespace ComplexRatio
open OMA.S_mo_332393
lemma radial_pole : ¬Integrable (fun z => radial z/(1-radial z)) standardCN := by
  intro h
  let f := fun x : ℝ => x/(1-x)
  have hf : Measurable f := by dsimp [f];fun_prop
  have H : Integrable f (standardCN.map radial) := (integrable_map_measure hf.aestronglyMeasurable radial_meas.aemeasurable).mpr h
  rw [radial_gaussian,law,integrable_withDensity_iff (by fun_prop) (by simp)] at H
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at H
  have J : IntervalIntegrable (fun x => f x*Real.exp (-x)) volume (1/2) (3/2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    apply H.mono_measure (Measure.restrict_mono_set _ ?_)
    intro x hx
    exact lt_trans (by norm_num) hx.1
  have g : ContinuousOn (fun x : ℝ => -Real.exp x/x) [[(1/2:ℝ),3/2]] := by
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have A := J.mul_continuousOn g
  have B : IntervalIntegrable (fun x : ℝ => (x-1)⁻¹) volume (1/2) (3/2) := by
    apply A.congr
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hpos : x≠0 := ne_of_gt (lt_trans (by norm_num) hx.1)
    dsimp [f]
    by_cases hx1 : x=1
    · simp [hx1]
    · rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero,sub_ne_zero.mpr hx1,sub_ne_zero.mpr (Ne.symm hx1)]
      ring
  rw [intervalIntegrable_sub_inv_iff,uIcc_of_le (by norm_num)] at B
  norm_num [Set.mem_Icc] at B
lemma failure : ¬ ∀ (n : ℕ) (_ : 0<n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
    Integrable (entry Q i j) (vectorCN n) := by
  intro H
  let l : Fin 1 → ℝ := fun _ => -1
  have hi := H 1 (by decide) (diag l) 0 0
  have hr : Integrable (fun z : Fin 1 → ℂ => (entry (diag l) 0 0 z).re) (vectorCN 1) :=
    Complex.reCLM.integrable_comp hi
  have ident (z : Fin 1 → ℂ) : (entry (diag l) 0 0 z).re=radial (z 0)/(1-radial (z 0)) := by
    rw [entry_self,Complex.ofReal_re];simp [energy,l,sub_eq_add_neg]
  simp_rw [ident] at hr
  have mp := measurePreserving_eval (fun _ : Fin 1 => standardCN) (0:Fin 1)
  apply radial_pole
  apply (mp.integrable_comp (g := fun v => radial v / (1-radial v)) (by apply Measurable.aestronglyMeasurable;unfold radial;fun_prop)).mp
  exact hr
end ComplexRatio
end

open OMA.S_mo_332393 MeasureTheory Set in
theorem OMA.solution : ((¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      Integrable (entry Q i j) (vectorCN n)) ∧
    (∀ (n : ℕ) (lam : Fin n → ℝ), (∀ k, 0 ≤ lam k) → ∀ i j : Fin n,
      let Q := Matrix.diagonal (fun k => (lam k : ℂ))
      Integrable (entry Q i j) (vectorCN n) ∧
      (∫ z, entry Q i j z ∂vectorCN n) = if i = j then
        ((∫ t in Ioi 0, Real.exp (-t) * ((1+t*lam i)⁻¹ * ∏ k, (1+t*lam k)⁻¹) : ℝ) : ℂ)
      else 0)) := by
  refine ⟨ComplexRatio.failure,?_⟩
  intro n lam hl i j
  exact ⟨ComplexRatio.entry_integrable hl i j,by
    by_cases h : i=j
    · subst j; simpa [ComplexRatio.diag] using ComplexRatio.diagonal hl i
    · simpa [h,ComplexRatio.diag] using ComplexRatio.off_diagonal lam h⟩



section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
abbrev V (n : ℕ) := Fin n → ℂ
noncomputable def size {n} (z : V n) := ∑ k,radial (z k)
lemma size_nonneg {n} (z : V n) : 0 ≤ size z := Finset.sum_nonneg fun k _ => sq_nonneg _
noncomputable def weight (z : ℂ) := Real.exp (-radial z)/Real.pi
lemma weight_nonneg (z : ℂ) : 0≤weight z := div_nonneg (Real.exp_pos _).le Real.pi_pos.le
lemma weight_integrable : Integrable weight := by
  have h := transform (b:=0) (le_refl _)
  have hs : ∫ z : ℂ,weight z=1 := by
    unfold weight radial
    rw [integral_div]
    have hc := Complex.integral_exp_neg_rpow (p:=2) (by norm_num)
    norm_num [Real.Gamma_add_one] at hc
    rw [hc,div_self Real.pi_ne_zero]
  exact Integrable.of_integral_ne_zero (hs.trans_ne one_ne_zero)
noncomputable def density {n} (z : V n) := Real.exp (-size z)/Real.pi^n
lemma density_prod {n} (z : V n) : density z=∏ k,weight (z k) := by
  simp [density,weight,size,Finset.prod_div_distrib,←Real.exp_sum]
lemma vector_density {n} : vectorCN n=(volume : Measure (V n)).withDensity (fun z => ENNReal.ofReal (density z)) := by
  classical
  apply Measure.pi_eq
  intro sets hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  simp_rw [density_prod]
  have hI (k : Fin n) : Integrable weight (volume.restrict (sets k)) := weight_integrable.restrict
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f:=fun _ => weight) hI)
    (ae_of_all _ fun z => Finset.prod_nonneg fun k _ => weight_nonneg (z k)),integral_fin_nat_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => integral_nonneg weight_nonneg)]
  apply Finset.prod_congr rfl
  intro k _
  rw [standardCN,withDensity_apply _ (hs k)]
  exact ofReal_integral_eq_lintegral_ofReal (hI k) (ae_of_all _ weight_nonneg)

lemma size_scale {n} (r : ℝ) (z : V n) : size (r • z)=r^2*size z := by
  simp [size,radial,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,Finset.mul_sum]

/-- Push a density through an invertible measurable map. -/
lemma map_weight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (e : X ≃ᵐ Y)
    (w : X → ℝ≥0∞) (hw : Measurable w) :
    (m.withDensity w).map e=(m.map e).withDensity (fun y => w (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),withDensity_apply _ hs,
    setLIntegral_map (f:=fun y => w (e.symm y)) hs (hw.comp e.symm.measurable) e.measurable]
  simp
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma density_meas (n : ℕ) : Measurable (density (n:=n)) := by unfold density size radial;fun_prop
lemma density_pos {n} (z : V n) : 0<density z := div_pos (Real.exp_pos _) (pow_pos Real.pi_pos _)
lemma gaussian_linear {n} (T : V n ≃ₗ[ℝ] V n) (hT : ∀ z,size (T z)=size z) :
    MeasurePreserving T (vectorCN n) (vectorCN n) := by
  let e := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hco : (e : V n → V n)=T := rfl
  have hlin : (T.toLinearMap : V n → V n)=e := rfl
  obtain ⟨c,_,hc⟩ := T.toLinearMap.exists_map_addHaar_eq_smul_addHaar (volume : Measure (V n)) (volume : Measure (V n)) T.surjective
  rw [hlin] at hc
  have hid (z : V n) : density (e.symm z)=density z := by
    unfold density
    have h := hT (e.symm z)
    change size (e (e.symm z))=_ at h
    simpa using congrArg (fun t : ℝ => Real.exp (-t)/Real.pi^n) h.symm
  have hm : (vectorCN n).map e=c • vectorCN n := by
    rw [vector_density,map_weight _ e (fun z => ENNReal.ofReal (density z)) (ENNReal.measurable_ofReal.comp (density_meas _)),hc,withDensity_smul_measure]
    simp only [hid]
  have hp := congrArg (fun m : Measure (V n) => m univ) hm
  simp [Measure.map_apply e.measurable] at hp
  refine ⟨e.measurable,?_⟩
  rw [←hco,hm,←hp,one_smul]

lemma gaussian_scale {n} (r : ℝ) (h1 : 1≤r) (h2 : r≤2) :
    vectorCN n ≤ (ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ (V n))) •
      (vectorCN n).map (fun z => r • z) := by
  have hr : 0<r := by linarith
  let e : V n ≃ᵐ V n := MeasurableEquiv.smul₀ r hr.ne'
  let D := Module.finrank ℝ (V n)
  change _≤_ • (vectorCN n).map e
  rw [vector_density,map_weight _ e (fun z => ENNReal.ofReal (density z)) (ENNReal.measurable_ofReal.comp (density_meas _))]
  have hmap : volume.map e=ENNReal.ofReal ((r^D)⁻¹) • (volume : Measure (V n)) := by
    simpa [e,D,abs_of_pos (inv_pos.mpr (pow_pos hr _))] using Measure.map_addHaar_smul (volume : Measure (V n)) hr.ne'
  rw [hmap,withDensity_smul_measure,smul_smul,←withDensity_smul _ (by apply ENNReal.measurable_ofReal.comp;exact (density_meas _).comp e.symm.measurable)]
  apply withDensity_mono
  filter_upwards with z
  change ENNReal.ofReal (density z)≤ENNReal.ofReal ((2:ℝ)^D)*ENNReal.ofReal ((r^D)⁻¹)*ENNReal.ofReal (density (e.symm z))
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : size (e.symm z)=r⁻¹^2*size z := by
    change size ((MeasurableEquiv.smul₀ r hr.ne' : V n ≃ᵐ V n).symm z)=_
    rw [MeasurableEquiv.symm_smul₀];exact size_scale _ _
  have hsmall : r⁻¹≤1 := inv_le_one_of_one_le₀ h1
  have hd : density z≤density (e.symm z) := by
    unfold density;apply div_le_div_of_nonneg_right _ (pow_nonneg Real.pi_pos.le _)
    apply Real.exp_le_exp.mpr;rw [heq]
    have h2i : r⁻¹^2≤1 := by nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr hsmall)]
    nlinarith [mul_nonneg (size_nonneg z) (sub_nonneg.mpr h2i)]
  apply hd.trans
  apply le_mul_of_one_le_left (density_pos _).le
  rw [←div_eq_mul_inv,one_le_div (pow_pos hr D)]
  exact pow_le_pow_left₀ hr.le h2 _
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma radial_law_le : standardCN.map radial≤(volume : Measure ℝ) := by
  rw [radial_gaussian,law]
  calc
    _ ≤ ray.withDensity (fun _ => 1) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with x hx
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))
    _ = ray := withDensity_one
    _ ≤ volume := Measure.restrict_le_self
lemma scalar_window {l c e : ℝ} (hl : l≠0) (he : 0≤e) :
    standardCN {z | |l*radial z+c|≤e}≤ENNReal.ofReal (2*e/|l|) := by
  let s := Icc ((-c/l)-e/|l|) ((-c/l)+e/|l|)
  have sub : {z | |l*radial z+c|≤e}⊆radial ⁻¹' s := by
    intro z hz
    change |l*radial z+c|≤e at hz
    have hrew : l*radial z+c=l*(radial z-(-c/l)) := by field_simp;ring
    rw [hrew,abs_mul] at hz
    have H : |radial z-(-c/l)|≤e/|l| := (le_div_iff₀ (abs_pos.mpr hl)).mpr (by simpa [mul_comm] using hz)
    obtain ⟨lo,hi⟩ := abs_le.mp H
    exact ⟨by linarith,by linarith⟩
  calc
    _ ≤ standardCN (radial ⁻¹' s) := measure_mono sub
    _ = (standardCN.map radial) s := (Measure.map_apply radial_meas measurableSet_Icc).symm
    _ ≤ volume s := radial_law_le s
    _ = _ := by rw [Real.volume_Icc];congr 1;ring

lemma energy_window {n} (l : Fin n → ℝ) (i : Fin n) (hi : l i≠0) {e : ℝ} (he : 0≤e) :
    vectorCN n {z | |energy l z|≤e}≤ENNReal.ofReal (2*e/|l i|) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) i
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => standardCN) i).symm
    let s := {z : Fin (n+1) → ℂ | |energy l z|≤e}
    have hs : MeasurableSet s := by dsimp [s,energy,radial];apply measurableSet_le _ measurable_const;fun_prop
    change vectorCN (n+1) s≤_
    have hm : (standardCN.prod (vectorCN n)).map E.symm=vectorCN (n+1) := hp.map_eq
    rw [←hm,Measure.map_apply E.symm.measurable hs,Measure.prod_apply_symm (E.symm.measurable hs)]
    calc
      _ ≤ ∫⁻ _ : Fin n → ℂ, ENNReal.ofReal (2*e/|l i|) ∂vectorCN n := by
        apply lintegral_mono
        intro rest
        let c := ∑ k,l (i.succAbove k)*radial (rest k)
        apply le_trans (measure_mono (t:={v : ℂ | |l i*radial v+c|≤e}) ?_) (scalar_window hi he)
        intro z hz
        change |energy l (i.insertNth z rest)|≤e at hz
        unfold energy at hz
        rw [Fin.sum_univ_succAbove _ i] at hz
        simpa [c] using hz
      _ = _ := by simp
end ComplexRatio
end

section
open MeasureTheory Set Matrix
open scoped ENNReal Matrix
namespace ComplexRatio
open OMA.S_mo_332393
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
noncomputable def quad {n} (Q : M n) (z : V n) := star z ⬝ᵥ (Q *ᵥ z)
lemma quad_meas {n} (Q : M n) : Measurable (quad Q) := by unfold quad dotProduct Matrix.mulVec;dsimp;fun_prop
lemma size_self {n} (z : V n) : (size z:ℂ)=star z ⬝ᵥ z := by
  simp [size,radial,dotProduct,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
lemma quad_change {n} (Q T : M n) (z : V n) :
    quad Q (T *ᵥ z)=quad (Tᴴ*Q*T) z := by
  simp only [quad,star_mulVec,←mulVec_mulVec,←dotProduct_mulVec]
lemma quad_star {n} (Q : M n) (z : V n) : quad Qᴴ z=star (quad Q z) := by
  unfold quad
  rw [star_dotProduct,star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]
lemma quad_diag {n} (l : Fin n → ℝ) (z : V n) : quad (diag l) z=(energy l z:ℂ) := by
  simp [quad,diag,energy,radial,dotProduct,Matrix.mulVec_diagonal,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  apply Finset.sum_congr rfl;intro i _;ring
lemma quad_scale {n} (Q : M n) (r : ℝ) (z : V n) : quad Q (r • z)=(r^2:ℝ) * quad Q z := by
  simp [quad,Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,Complex.real_smul,pow_two,mul_assoc]

noncomputable def imaginary {n} (Q : M n) : M n := (-Complex.I/2) • (Q-Qᴴ)
lemma imaginary_hermitian {n} (Q : M n) : (imaginary Q).IsHermitian := by
  change (imaginary Q)ᴴ=_
  ext i j
  simp [imaginary,Matrix.conjTranspose_apply,star_smul,star_sub]
  ring
lemma quad_imaginary {n} (Q : M n) (z : V n) : quad (imaginary Q) z=((quad Q z).im:ℂ) := by
  unfold imaginary
  simp only [quad,smul_mulVec,sub_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  change (-Complex.I/2)*(quad Q z-quad Qᴴ z)=_
  rw [quad_star]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.star_def,quad] <;> ring
lemma imaginary_ne {n} {Q : M n} (hq : ¬Q.IsHermitian) : imaginary Q≠0 := by
  intro h
  rw [imaginary,smul_eq_zero] at h
  rcases h with h|h
  · norm_num at h
  · exact hq (sub_eq_zero.mp h).symm

lemma uniform_unitary {n} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun z : V n => (U:M n) *ᵥ z) (vectorCN n) (vectorCN n) := by
  let T : V n ≃ₗ[ℂ] V n := LinearEquiv.ofLinearMap (Matrix.toLin' (U:M n)) (Matrix.toLin' (star (U:M n)))
      (by rw [←Matrix.toLin'_mul,show (U:M n)*star (U:M n)=1 from U.2.2];simp)
      (by rw [←Matrix.toLin'_mul,show star (U:M n)*(U:M n)=1 from U.2.1];simp)
  apply gaussian_linear (T.restrictScalars ℝ)
  intro z
  apply Complex.ofReal_injective
  rw [size_self,size_self]
  change star ((U:M n)*ᵥz) ⬝ᵥ ((U:M n)*ᵥz)=_
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec]
  change _ ⬝ᵥ ((star (U:M n)*(U:M n))*ᵥz)=_
  rw [show star (U:M n)*(U:M n)=1 from U.2.1,one_mulVec]

lemma quad_eigen {n} {H : M n} (hh : H.IsHermitian) (z : V n) :
    quad H ((hh.eigenvectorUnitary:M n) *ᵥ z)=(energy hh.eigenvalues z:ℂ) := by
  rw [quad_change]
  have h := hh.conjStarAlgAut_star_eigenvectorUnitary
  simp only [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at h
  change (hh.eigenvectorUnitary:M n)ᴴ*H*(hh.eigenvectorUnitary:M n)=diag hh.eigenvalues at h
  rw [h,quad_diag]
lemma imaginary_window {n} {Q : M n} (hq : ¬Q.IsHermitian) :
    ∃ B : ℝ, 0<B ∧ ∀ e : ℝ, 0≤e →
      vectorCN n {z | |(quad Q z).im|≤e}≤ENNReal.ofReal (B*e) := by
  let H := imaginary Q
  let hh := imaginary_hermitian Q
  have hi : ∃ i,hh.eigenvalues i ≠ 0 := by
    by_contra! h
    apply imaginary_ne hq
    rw [hh.spectral_theorem]
    simp [Function.comp_def,h]
  obtain ⟨i,hi⟩ := hi
  refine ⟨2/|hh.eigenvalues i|,div_pos (by norm_num) (abs_pos.mpr hi),?_⟩
  intro e he
  have hs : MeasurableSet {z | |(quad Q z).im|≤e} := by apply measurableSet_le _ measurable_const;exact ((Complex.measurable_im.comp (quad_meas _)).abs)
  have mp := uniform_unitary hh.eigenvectorUnitary
  rw [←mp.measure_preimage hs.nullMeasurableSet]
  have eq (z : V n) : (quad Q ((hh.eigenvectorUnitary:M n)*ᵥz)).im=energy hh.eigenvalues z := by
    apply Complex.ofReal_injective
    rw [←quad_imaginary,quad_eigen hh]
  simp only [Set.preimage_setOf_eq,eq]
  convert energy_window hh.eigenvalues i hi he using 2 <;> ring
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma time_slice {a : ℂ} {e t : ℝ} (h1 : 1≤t) (h2 : t≤2) (he : e≤1/2) (h : ‖1+(t:ℂ)*a‖≤e) :
    |a.im|≤e ∧ t ∈ Icc (-1/a.re-4*e) (-1/a.re+4*e) := by
  have R := (Complex.abs_re_le_norm (1+(t:ℂ)*a)).trans h
  have I := (Complex.abs_im_le_norm (1+(t:ℂ)*a)).trans h
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at R
  simp only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,abs_mul,abs_of_nonneg (by linarith : 0≤t)] at I
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg a.im)],?_⟩
  have hqu : 1/4≤|a.re| := by
    have rr := (abs_le.mp R).2
    have l : 1/2≤t*|a.re| := by nlinarith [mul_nonneg (by linarith : 0≤t) (show 0≤|a.re|+a.re by linarith [neg_le_abs a.re])]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg a.re)]
  have hn : a.re ≠ 0 := fun hz => by rw [hz,abs_zero] at hqu;norm_num at hqu
  have eq : 1+t*a.re=a.re*(t-(-1/a.re)) := by field_simp;ring
  rw [eq,abs_mul] at R
  have bound : |t-(-1/a.re)|≤4*e := by nlinarith [mul_nonneg (sub_nonneg.mpr hqu) (abs_nonneg (t-(-1/a.re)))]
  exact ⟨by linarith [(abs_le.mp bound).1],by linarith [(abs_le.mp bound).2]⟩

lemma quadratic_smallball {n} (q : V n → ℂ) (hm : Measurable q)
    (hscale : ∀ (r : ℝ) z, q (r • z)=(r^2:ℝ)*q z)
    {B : ℝ} (hB : 0<B) (hb : ∀ e : ℝ,0≤e → vectorCN n {z | |(q z).im|≤e}≤ENNReal.ofReal (B*e)) :
    ∃ C : ℝ, 0<C ∧ ∀ e : ℝ, 0≤e → e≤1/2 →
      vectorCN n {z | ‖1+q z‖≤e} ≤ ENNReal.ofReal (C*e^2) := by
  let D := Module.finrank ℝ (V n)
  let A := (2:ℝ)^D
  have hA : 0<A := by positivity
  refine ⟨A*8*B,by positivity,?_⟩
  intro e he hsmall
  let s := {z : V n | ‖1+q z‖≤e}
  let E := {p : ℝ × V n | ‖1+(p.1:ℂ)*q p.2‖≤e}
  let times : Measure ℝ := volume.restrict (Icc 1 2)
  let imag := {z : V n | |(q z).im|≤e}
  have hs : MeasurableSet s := measurableSet_le ((measurable_const.add hm).norm) measurable_const
  have hE : MeasurableSet E := by dsimp [E];apply measurableSet_le _ measurable_const;fun_prop
  have him : MeasurableSet imag := measurableSet_le ((Complex.measurable_im.comp hm).abs) measurable_const
  have htime : times univ=1 := by simp [times];norm_num
  have low : vectorCN n s≤ENNReal.ofReal A*((times.prod (vectorCN n)) E) := by
    rw [Measure.prod_apply hE,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ = ∫⁻ _ : ℝ,vectorCN n s ∂times := by simp [htime]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(1:ℝ)) (b:=2))] with t ht
        have hp : 0≤t := (by norm_num : (0:ℝ)≤1).trans ht.1
        have hr1 : 1≤Real.sqrt t := (Real.le_sqrt (by norm_num) hp).mpr (by linarith [ht.1])
        have hr2 : Real.sqrt t≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [ht.2]⟩
        have h := gaussian_scale (n:=n) (Real.sqrt t) hr1 hr2 s
        rw [Measure.smul_apply,Measure.map_apply (measurable_const_smul _) hs] at h
        convert h using 1
        congr 2
        ext z
        change ‖1+(t:ℂ)*q z‖≤e ↔ ‖1+q (Real.sqrt t • z)‖≤e
        rw [hscale,Real.sq_sqrt hp]
  have high : (times.prod (vectorCN n)) E≤ENNReal.ofReal (8*e)*vectorCN n imag := by
    rw [Measure.prod_apply_symm hE,←lintegral_indicator_const him]
    apply lintegral_mono
    intro z
    dsimp only [times]
    rw [Measure.restrict_apply (measurable_prodMk_right hE)]
    by_cases hz : z∈imag
    · rw [Set.indicator_of_mem hz]
      apply le_trans (measure_mono (t:=Icc (-1/(q z).re-4*e) (-1/(q z).re+4*e)) ?_)
      · rw [Real.volume_Icc];apply ENNReal.ofReal_le_ofReal;linarith
      · intro t ht;exact (time_slice ht.2.1 ht.2.2 hsmall ht.1).2
    · rw [Set.indicator_of_notMem hz]
      apply le_of_eq
      apply measure_mono_null (t:=∅) _ (measure_empty)
      intro t ht
      exact (hz ((time_slice ht.2.1 ht.2.2 hsmall ht.1).1)).elim
  calc
    _ ≤ _ := low
    _ ≤ ENNReal.ofReal A*(ENNReal.ofReal (8*e)*ENNReal.ofReal (B*e)) :=
      mul_le_mul_right (high.trans (mul_le_mul_right (hb e he) _)) _
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hA.le];congr 1;ring
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ComplexRatio
lemma inverse_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hn : ∀ x,0≤f x) {C : ℝ} (hC : 0<C)
    (h : ∀ e : ℝ,0≤e → e≤1/2 → μ {x | f x≤e}≤ENNReal.ofReal (C*e^2))
    {p : ℝ} (hp : 0<p) (hp2 : p<2) : Integrable (fun x => f x^(-p)) μ := by
  have hf : Measurable (fun x => f x^(-p)) := by fun_prop
  have hfn : ∀ x,0≤f x^(-p) := fun x => Real.rpow_nonneg (hn x) _
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hfn)).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hfn) hf.aemeasurable]
  have hlim := tendsto_rpow_neg_atTop (inv_pos.mpr hp)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  let S := max 1 T
  have hS : 0<S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let tail := fun t : ℝ => μ {x | t ≤ f x ^ (-p)}
  change (∫⁻ t in Ioi 0,tail t)<∞
  rw [←Ioc_union_Ioi_eq_Ioi hS.le]
  apply lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)
  · calc
      _ ≤ ∫⁻ _ in Ioc (0:ℝ) S,1 := lintegral_mono fun t => (prob_le_one : μ _≤1)
      _ < ∞ := by simp [Real.volume_Ioc]
  · have hex : -(2/p)< -1 := by rw [neg_lt_neg_iff,lt_div_iff₀ hp];linarith
    have good := (integrableOn_Ioi_rpow_of_lt hex hS).const_mul C
    have fin := (hasFiniteIntegral_iff_ofReal (f:=fun t : ℝ => C*t^(-(2/p))) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=S))] with t ht
      exact mul_nonneg hC.le (Real.rpow_nonneg (hS.trans ht).le _))).mp good.hasFiniteIntegral
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) fin
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=S))] with t ht
    have ht0 := hS.trans ht
    let e := t^(-p⁻¹)
    have he : 0<e := Real.rpow_pos_of_pos ht0 _
    have he1 : e≤1/2 := hT t ((le_max_right _ _).trans ht.le)
    have sub : {x | t≤f x^(-p)}⊆{x | f x≤e} := by
      intro x hx
      have H := Real.rpow_le_rpow_of_nonpos ht0 hx (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
      rw [←Real.rpow_mul (hn x),show -p*(-p⁻¹)=1 by field_simp,Real.rpow_one] at H
      exact H
    apply (measure_mono sub).trans
    have ep : e^2=t^(-(2/p)) := by
      change (t^(-p⁻¹))^2=_
      rw [←Real.rpow_natCast,←Real.rpow_mul ht0.le];congr 1;push_cast;ring
    simpa only [ep] using h e he.le he1
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma radial_cube : Integrable (fun z => (radial z)^3) standardCN := by
  apply Integrable.of_integral_ne_zero
  rw [integrate_radial (fun u : ℝ => u^3) (by fun_prop)]
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=1) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial] at H
  simpa [mul_comm] using H.trans_ne (by norm_num)
lemma radial_cube_eval {n} (i : Fin n) : Integrable (fun z : V n => (radial (z i))^3) (vectorCN n) :=
  (measurePreserving_eval (fun _ : Fin n => standardCN) i).integrable_comp_of_integrable radial_cube
lemma nonhermitian_entries {n} {Q : M n} (hq : ¬Q.IsHermitian) (i j : Fin n) :
    Integrable (entry Q i j) (vectorCN n) := by
  obtain ⟨B,hB,hb⟩ := imaginary_window hq
  obtain ⟨C,hC,hh⟩ := quadratic_smallball (quad Q) (quad_meas Q) (quad_scale Q) hB hb
  let f := fun z : V n => ‖1+quad Q z‖
  have hm : Measurable f := (measurable_const.add (quad_meas _)).norm
  have hp : Integrable (fun z => f z^(-(3/2:ℝ))) (vectorCN n) :=
    inverse_moment hm (fun _ => norm_nonneg _) hC hh (by norm_num) (by norm_num)
  have part (k : Fin n) : Integrable (fun z : V n => radial (z k)*(f z)⁻¹) (vectorCN n) := by
    apply (((radial_cube_eval k).div_const 3).add (hp.div_const (3/2))).mono'
    · apply Measurable.aestronglyMeasurable;dsimp [radial];fun_prop
    · filter_upwards with z
      have hpos : 0≤f z := norm_nonneg _
      have h := Real.young_inequality_of_nonneg (sq_nonneg ‖z k‖) (inv_nonneg.mpr hpos)
        (show (3:ℝ).HolderConjugate (3/2) by rw [Real.holderConjugate_iff];norm_num)
      change ‖radial (z k)*(f z)⁻¹‖≤(radial (z k))^3/3+(f z)^(-(3/2:ℝ))/(3/2)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤radial (z k) from sq_nonneg _) (inv_nonneg.mpr hpos)),Real.rpow_neg hpos]
      simpa [radial,Real.inv_rpow hpos] using h
  apply ((part i).add (part j)).mono'
  · apply Measurable.aestronglyMeasurable;unfold entry;fun_prop
  · filter_upwards with z
    change ‖z i*star (z j)/(1+quad Q z)‖≤radial (z i)*(f z)⁻¹+radial (z j)*(f z)⁻¹
    rw [norm_div,norm_mul,norm_star,div_eq_mul_inv,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
    unfold radial
    nlinarith [sq_nonneg (‖z i‖-‖z j‖),sq_nonneg ‖z i‖,sq_nonneg ‖z j‖]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Interval Matrix
namespace ComplexRatio
open OMA.S_mo_332393
lemma shifted_pole {c l : ℝ} (hc : 0<c) (hl : l<0) :
    ¬Integrable (fun z => radial z/(c+l*radial z)) standardCN := by
  intro h
  let r := -c/l
  have hr : 0<r := div_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hl
  have hcr : l*r= -c := by dsimp [r];field_simp [hl.ne]
  let f := fun x : ℝ => x/(c+l*x)
  have hf : Measurable f := by dsimp [f];fun_prop
  have H : Integrable f (standardCN.map radial) := (integrable_map_measure hf.aestronglyMeasurable radial_meas.aemeasurable).mpr h
  rw [radial_gaussian,law,integrable_withDensity_iff (by fun_prop) (by simp)] at H
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at H
  have hab : r/2≤2*r := by linarith
  have J : IntervalIntegrable (fun x => f x*Real.exp (-x)) volume (r/2) (2*r) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply H.mono_measure (Measure.restrict_mono_set _ ?_)
    intro x hx;exact lt_trans (by linarith) hx.1
  have g : ContinuousOn (fun x : ℝ => l*Real.exp x/x) [[r/2,2*r]] := by
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    intro x hx;rw [uIcc_of_le hab] at hx;exact ne_of_gt (lt_of_lt_of_le (by linarith) hx.1)
  have A := J.mul_continuousOn g
  have B : IntervalIntegrable (fun x : ℝ => (x-r)⁻¹) volume (r/2) (2*r) := by
    apply A.congr
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hpos : x≠0 := ne_of_gt (lt_trans (by linarith) hx.1)
    dsimp [f]
    rw [show c+l*x=l*(x-r) by nlinarith [hcr],Real.exp_neg]
    by_cases hxr : x=r
    · simp [hxr]
    · field_simp [sub_ne_zero.mpr hxr,Real.exp_ne_zero,hl.ne]
  rw [intervalIntegrable_sub_inv_iff,uIcc_of_le hab] at B
  rcases B with h|h
  · linarith
  · exact h ⟨by linarith,by linarith⟩

lemma size_coord {n} (z : V n) (i : Fin n) : radial (z i) ≤ size z :=
  Finset.single_le_sum (f:=fun k => radial (z k)) (fun k _ => sq_nonneg _) (Finset.mem_univ i)

lemma size_majorant {n} (Q : M n) : (∀ i j,Integrable (entry Q i j) (vectorCN n)) ↔
    Integrable (fun z => size z/‖1+quad Q z‖) (vectorCN n) := by
  constructor
  · intro h
    have H := integrable_finsetSum' Finset.univ (fun (i : Fin n) _ => (h i i).norm)
    apply H.congr
    filter_upwards with z
    simp only [Finset.sum_apply]
    change (∑ i,‖z i*star (z i)/(1+quad Q z)‖)=size z/‖1+quad Q z‖
    simp [size,radial,Finset.sum_div,norm_div,norm_mul,pow_two]
  · intro h i j
    apply h.mono'
    · apply Measurable.aestronglyMeasurable;unfold entry;fun_prop
    · filter_upwards with z
      change ‖z i*star (z j)/(1+quad Q z)‖≤ size z/‖1+quad Q z‖
      rw [norm_div,norm_mul,norm_star]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      have L (k : Fin n) : radial (z k)≤ size z :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖z k‖) (Finset.mem_univ k)
      nlinarith [L i,L j,sq_nonneg (‖z i‖-‖z j‖),show radial (z i)=‖z i‖^2 from rfl,show radial (z j)=‖z j‖^2 from rfl]

lemma neg_coordinate {n} (lam : Fin n → ℝ) (i : Fin n) (hi : lam i<0) :
    ¬Integrable (fun z : V n => size z/|1+energy lam z|) (vectorCN n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro h
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) i
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => standardCN) i).symm
    let c := fun rest : V n => 1+∑ k,lam (i.succAbove k)*radial (rest k)
    have H : Integrable (fun x : ℂ × V n => size (E.symm x)/|1+energy lam (E.symm x)|) (standardCN.prod (vectorCN n)) :=
      hp.integrable_comp_of_integrable h
    have ho : IsOpen {rest | 0<c rest} := by apply isOpen_lt continuous_const;dsimp [c,radial];fun_prop
    have hnon : ({rest | 0<c rest} : Set (V n)).Nonempty := ⟨0,by simp [c,radial]⟩
    have ac : (volume : Measure (V n)) ≪ vectorCN n := by
      rw [vector_density]
      exact withDensity_absolutelyContinuous' ((ENNReal.measurable_ofReal.comp (density_meas _)).aemeasurable) (ae_of_all _ (fun z => (ENNReal.ofReal_pos.mpr (density_pos z)).ne'))
    obtain ⟨rest,hrest,hint⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae (fun hz => (ho.measure_ne_zero volume hnon) (ac hz)) (ae_restrict_of_ae H.prod_left_ae)
    apply (shifted_pole (c:=c rest) hrest hi)
    apply hint.mono'
    · apply Measurable.aestronglyMeasurable;unfold radial;fun_prop
    · filter_upwards with z
      change ‖radial z/(c rest+lam i*radial z)‖≤ size (i.insertNth z rest)/|1+energy lam (i.insertNth z rest)|
      rw [norm_div,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
      have en : 1+energy lam (i.insertNth z rest)=c rest+lam i*radial z := by
        unfold energy;rw [Fin.sum_univ_succAbove _ i];simp [c];ring
      rw [en];apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      have ls := size_coord (n:=n+1) (i.insertNth z rest) i
      simpa using ls
end ComplexRatio
end

section
open MeasureTheory Set Matrix
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393
lemma unitary_size {n} (U : Matrix.unitaryGroup (Fin n) ℂ) (z : V n) : size ((U:M n)*ᵥz)=size z := by
  apply Complex.ofReal_injective
  rw [size_self,size_self,star_mulVec,←dotProduct_mulVec,mulVec_mulVec]
  change _ ⬝ᵥ ((star (U:M n)*(U:M n))*ᵥz)=_
  rw [show star (U:M n)*(U:M n)=1 from U.2.1,one_mulVec]
lemma hermitian_integrability {n} {Q : M n} (hh : Q.IsHermitian) :
    (∀ i j, Integrable (entry Q i j) (vectorCN n)) ↔ Q.PosSemidef := by
  rw [size_majorant,hh.posSemidef_iff_eigenvalues_nonneg]
  let U := hh.eigenvectorUnitary
  let F := fun z : V n => size z / ‖1+quad Q z‖
  have hm : Measurable F := by have hq := quad_meas Q; dsimp [F,size,radial];fun_prop
  have hcomp := (uniform_unitary U).integrable_comp hm.aestronglyMeasurable
  have hF (z : V n) : F ((U:M n)*ᵥz)=size z/|1+energy hh.eigenvalues z| := by
    dsimp only [F];rw [unitary_size,quad_eigen hh,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  change Integrable F _ ↔ _
  rw [←hcomp];simp_rw [Function.comp_def,hF]
  constructor
  · intro H i
    by_contra! hi
    exact neg_coordinate hh.eigenvalues i hi H
  · intro hl
    have H := (size_majorant (diag hh.eigenvalues)).mp (entry_integrable (lam:=hh.eigenvalues) hl)
    simpa only [quad_diag,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] using H

/-- The ordinary Gaussian matrix expectation exists precisely for the
non-Hermitian matrices and the Hermitian positive semidefinite matrices. -/
theorem existence_iff {n} (Q : M n) :
    (∀ i j, Integrable (entry Q i j) (vectorCN n)) ↔ ¬ Q.IsHermitian ∨ Q.PosSemidef := by
  by_cases h : Q.IsHermitian
  · simpa [h] using hermitian_integrability h
  · simp [h,nonhermitian_entries h]
/-- A nonzero imaginary part of the matrix makes a small denominator an event
of probability O(e²), even for nonnormal matrices with an indefinite real part. -/
theorem complex_small_ball {n} {Q : M n} (h : ¬Q.IsHermitian) : ∃ C : ℝ,0<C ∧
    ∀ e : ℝ,0≤e → e≤1/2 → vectorCN n {z | ‖1+quad Q z‖≤e}≤ENNReal.ofReal (C*e^2) := by
  obtain ⟨B,hB,hb⟩ := imaginary_window h
  exact quadratic_smallball _ (quad_meas _) (quad_scale _) hB hb
theorem inverse_moments {n} {Q : M n} (h : ¬Q.IsHermitian) {p : ℝ} (hp : 0<p) (hp2 : p<2) :
    Integrable (fun z => ‖1+quad Q z‖^(-p)) (vectorCN n) := by
  obtain ⟨C,hC,hb⟩ := complex_small_ball h
  exact inverse_moment ((measurable_const.add (quad_meas _)).norm) (fun _ => norm_nonneg _) hC hb hp hp2
end ComplexRatio
end



section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ComplexRatio
open OMA.S_mo_332393
lemma integrate_radial_complex (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ z, f (radial z) ∂standardCN)=∫ u in Ioi 0, (Real.exp (-u):ℂ)*f u := by
  rw [←integral_map radial_meas.aemeasurable hf.aestronglyMeasurable,radial_gaussian,law,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,ray]

set_option maxHeartbeats 700000 in
lemma first_exponential {a : ℂ} (ha : a.re<0) :
    (∫ x : ℝ in Ioi 0,(x:ℂ)*Complex.exp (a*x))=a⁻¹^2 := by
  have ha0 : a≠0 := fun h => by simpa [h] using ha
  have ev : Tendsto (fun x : ℝ => Complex.exp (a*x)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop ha tendsto_id
  have evx : Tendsto (fun x : ℝ => (x:ℂ)*Complex.exp (a*x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-a.re) (by linarith)
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [norm_mul,Complex.norm_exp,Complex.mul_re,hx.le,Real.norm_eq_abs,abs_of_pos (show 0<x from hx)]
  let F := fun x : ℝ => (x:ℂ)*Complex.exp (a*x)*a⁻¹ - Complex.exp (a*x)*a⁻¹^2
  have lim : Tendsto F atTop (𝓝 0) := by
    have hh := (evx.mul_const a⁻¹).sub (ev.mul_const (a⁻¹^2))
    simp only [zero_mul,sub_zero] at hh
    exact hh
  have deriv (x : ℝ) : HasDerivAt F ((x:ℂ)*Complex.exp (a*x)) x := by
    have dx : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
    have de := (dx.const_mul a).cexp
    convert ((dx.mul de).mul_const a⁻¹).sub (de.mul_const (a⁻¹^2)) using 1
    all_goals first | rfl | (funext y; dsimp [F];ring) | (field_simp [ha0];ring)
  have int : IntegrableOn (fun x : ℝ => (x:ℂ)*Complex.exp (a*x)) (Ioi 0) := by
    have hi : IntegrableOn (fun x : ℝ => x*Real.exp (a.re*x)) (Ioi 0) := by
      apply Integrable.of_integral_ne_zero
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:= -a.re) (by norm_num) (by linarith)
      norm_num [Real.Gamma_nat_eq_factorial] at h
      rw [h];simp [ha.ne,ha.ne']
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    simp [Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_pos (show 0<x from hx)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => deriv x) int lim]
  simp [F]

lemma damped_zero {b : ℂ} (hb : 0≤b.re) :
    (∫ z,Complex.exp (-b*(radial z:ℂ)) ∂standardCN)=(1+b)⁻¹ := by
  rw [integrate_radial_complex (fun u => Complex.exp (-b*(u:ℂ))) (by fun_prop)]
  simp_rw [Complex.ofReal_exp,Complex.ofReal_neg,←Complex.exp_add,show ∀u : ℂ, -u + -b*u = -(1+b)*u by intro u;ring]
  rw [integral_exp_mul_complex_Ioi (by simp;linarith) 0]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]
lemma damped_first {b : ℂ} (hb : 0≤b.re) :
    (∫ z,(radial z:ℂ)*Complex.exp (-b*(radial z:ℂ)) ∂standardCN)=((1+b)⁻¹)^2 := by
  rw [integrate_radial_complex (fun u => (u:ℂ)*Complex.exp (-b*(u:ℂ))) (by fun_prop)]
  simp_rw [Complex.ofReal_exp,Complex.ofReal_neg,mul_left_comm (Complex.exp _) (↑_ : ℂ) _,←Complex.exp_add,
    show ∀u : ℂ, -u + -b*u = -(1+b)*u by intro u;ring]
  rw [first_exponential (by simp;linarith),inv_neg,neg_sq]
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ComplexRatio
noncomputable instance : MeasurableSpace Circle := borel Circle
instance : BorelSpace Circle := ⟨rfl⟩
noncomputable def angles : Measure Circle := Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts Circle)
instance : IsProbabilityMeasure angles := ⟨Measure.haarMeasure_self⟩
instance : angles.IsHaarMeasure := by unfold angles;infer_instance
instance : NullSingletonClass angles := by
  have ht : Tendsto Circle.exp (𝓝[>] (0:ℝ)) (𝓝[≠] (1:Circle)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (Circle.exp.continuous.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht h1
    change Circle.exp t≠1
    rw [←Circle.exp_zero]
    intro h
    have hi := Circle.exp_injOn_Icc (a:=0) (b:=1) (by linarith [Real.pi_gt_three])
    exact (ne_of_gt ht) (hi ⟨ht.le,h1.le⟩ ⟨le_rfl,by norm_num⟩ h)
  haveI := ht.neBot
  infer_instance
noncomputable def reg (a : ℝ) (w : ℂ) : ℂ := ∫ u : Circle,
  -Complex.I*(u:ℂ)/((a:ℂ)-Complex.I*((((u:ℂ)*w).re:ℝ):ℂ)) ∂angles
noncomputable def scalarPart (a : ℝ) (t : ℝ) : ℂ := (-Complex.I*t)/((a:ℂ)-Complex.I*t)
lemma denom_ne {a : ℝ} (h : 0<a) (t : ℝ) : (a:ℂ)-Complex.I*t≠0 := by
  intro hz; have := congrArg Complex.re hz;simp [Complex.mul_re] at this;linarith
lemma scalar_bound (a t : ℝ) : ‖scalarPart a t‖≤1 := by
  unfold scalarPart;rw [norm_div];apply div_le_of_le_mul₀ (norm_nonneg _) (by norm_num)
  simp only [one_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,one_mul,Real.norm_eq_abs]
  have := Complex.abs_im_le_norm ((a:ℂ)-Complex.I*t)
  simpa [Complex.mul_im] using this
lemma scalar_limit (t : ℝ) (ht : t≠0) : Tendsto (fun a : ℝ => scalarPart a t) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun a : ℝ => (-Complex.I*(t:ℂ))/((a:ℂ)-Complex.I*t)) (𝓝[>] 0)
      (𝓝 ((-Complex.I*(t:ℂ))/((0:ℂ)-Complex.I*t))) := by
    apply Tendsto.div tendsto_const_nhds
    · exact (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    · simp [ht]
  simpa [scalarPart,ht] using hlim
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ComplexRatio
noncomputable def kernel (a : ℝ) (w : ℂ) (u : Circle) := -Complex.I*(u:ℂ)/((a:ℂ)-Complex.I*((((u:ℂ)*w).re:ℝ):ℂ))
lemma circle_coe_meas : Measurable (fun u : Circle => (u:ℂ)) := (show Continuous (fun u : Circle => (u:ℂ)) from continuous_subtype_val).measurable
lemma kernel_bound {a : ℝ} (ha : 0<a) (w : ℂ) (u : Circle) : ‖kernel a w u‖≤a⁻¹ := by
  let t := ((u:ℂ)*w).re
  have hr := Complex.abs_re_le_norm ((a:ℂ)-Complex.I*t)
  have hd : a≤‖(a:ℂ)-Complex.I*t‖ := by simpa [Complex.mul_re,abs_of_pos ha] using hr
  change ‖-Complex.I*(u:ℂ)/((a:ℂ)-Complex.I*t)‖≤_
  rw [norm_div,norm_mul,Circle.norm_coe,norm_neg,Complex.norm_I,one_mul,one_div]
  exact inv_anti₀ ha hd
lemma kernel_int {a : ℝ} (ha : 0<a) (w : ℂ) : Integrable (kernel a w) angles := by
  apply (integrable_const a⁻¹).mono' _ (ae_of_all _ (kernel_bound ha w))
  apply Measurable.aestronglyMeasurable;have hu := circle_coe_meas;unfold kernel;fun_prop

lemma reflection (w : ℂ) (hw : w≠0) : ∃ v : Circle, ∀ u : Circle,
    ((v*u⁻¹:Circle):ℂ)*w=conj ((u:ℂ)*w) := by
  let v : Circle := ⟨conj w/w,by apply mem_sphere_zero_iff_norm.mpr; simp [hw]⟩
  refine ⟨v,fun u => ?_⟩
  rw [Circle.coe_mul,Circle.coe_inv_eq_conj,map_mul]
  change conj w/w*conj (u:ℂ)*w=_
  field_simp <;> ring
lemma rotate_reflect (v : Circle) (f : Circle → ℂ) :
    (∫ u, f (v*u⁻¹) ∂angles)=∫ u,f u ∂angles := by
  have h := integral_inv_eq_self (fun u : Circle => f (v*u)) angles
  simpa only [integral_mul_left_eq_self] using h
lemma kernel_times (a : ℝ) (w : ℂ) (u : Circle) :
    w*kernel a w u = -Complex.I*((u:ℂ)*w)/((a:ℂ)-Complex.I*(((u:ℂ)*w).re:ℂ)) := by
  unfold kernel;ring
lemma reflection_sum (a : ℝ) (x : ℂ) :
    -Complex.I*x/((a:ℂ)-Complex.I*x.re) + -Complex.I*conj x/((a:ℂ)-Complex.I*(conj x).re) =2*scalarPart a x.re := by
  rw [Complex.conj_re,←add_div,←mul_add,Complex.add_conj]
  unfold scalarPart;push_cast;ring
lemma double_average (v : Circle) (g f : Circle → ℂ) (hg : Integrable g angles)
    (h : ∀ u : Circle,g u+g (v*u⁻¹)=2*f u) :
    (∫ u,g u ∂angles)=∫ u,f u ∂angles := by
  have hr : MeasurePreserving (fun u : Circle => v*u⁻¹) angles angles :=
    (measurePreserving_mul_left angles v).comp (Measure.measurePreserving_inv angles)
  have hrg : Integrable (fun u : Circle => g (v*u⁻¹)) angles := hr.integrable_comp_of_integrable hg
  have eq : (∫ u,g u ∂angles)+(∫ u,g u ∂angles)=2*(∫ u,f u ∂angles) := calc
    _ = (∫ u,g u ∂angles)+(∫ u,g (v*u⁻¹) ∂angles) := congrArg (fun y : ℂ => (∫ u,g u ∂angles)+y) (rotate_reflect v g).symm
    _ = ∫ u,g u+g (v*u⁻¹) ∂angles := (integral_add hg hrg).symm
    _ = ∫ u,2*f u ∂angles := integral_congr_ae (ae_of_all _ h)
    _ = _ := integral_const_mul _ _
  exact (show ∀ x y : ℂ,x+x=2*y → x=y by intro x y h;linear_combination (1/2:ℂ)*h) _ _ eq
lemma reg_identity {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) :
    w*reg a w=∫ u : Circle,scalarPart a ((u:ℂ)*w).re ∂angles := by
  obtain ⟨v,hv⟩ := reflection w hw
  calc
    _ = ∫ u : Circle,w*kernel a w u ∂angles := (integral_const_mul w (kernel a w)).symm
    _ = _ := by
      apply double_average v _ _ ((kernel_int ha w).const_mul w)
      intro u
      simp only [kernel_times,hv]
      exact reflection_sum a ((u:ℂ)*w)
lemma exceptional {w : ℂ} (hw : w≠0) : ∀ᵐ u : Circle ∂angles, ((u:ℂ)*w).re≠0 := by
  let s : Set ℂ := {Complex.I*‖w‖,-Complex.I*‖w‖}
  have fin : s.Finite := Set.toFinite _
  have inj : Function.Injective (fun u : Circle => (u:ℂ)*w) := fun u v h => Subtype.ext (mul_right_cancel₀ hw h)
  apply ae_iff.mpr
  apply measure_mono_null (t:=(fun u : Circle => (u:ℂ)*w) ⁻¹' s) _ ((fin.preimage inj.injOn).measure_zero angles)
  intro u hu
  have hz : ((u:ℂ)*w).re=0 := by simpa using hu
  let x := (u:ℂ)*w
  have hnorm : ‖x‖=‖w‖ := by simp [x,Circle.norm_coe]
  have hsq := Complex.sq_norm x
  rw [hnorm,Complex.normSq_apply] at hsq
  have zr : x.re=0 := hz
  rw [zr,zero_mul,zero_add] at hsq
  have hh : x.im=‖w‖ ∨ x.im= -‖w‖ := by
    have : (x.im-‖w‖)*(x.im+‖w‖)=0 := by nlinarith
    rcases mul_eq_zero.mp this with h|h
    · left;linarith
    · right;linarith
  change x∈s
  rcases hh with h|h
  · left;apply Complex.ext <;> simp [zr,h,Complex.mul_re,Complex.mul_im]
  · right;apply Complex.ext <;> simp [zr,h,Complex.mul_re,Complex.mul_im]
lemma reg_bound {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) : ‖reg a w‖≤‖w‖⁻¹ := by
  have H := norm_integral_le_of_norm_le_const (μ:=angles) (f:=fun u : Circle => scalarPart a ((u:ℂ)*w).re)
    (ae_of_all _ fun u => scalar_bound _ _)
  rw [←reg_identity ha hw,norm_mul] at H
  rw [←one_div,le_div_iff₀ (norm_pos_iff.mpr hw)]
  simpa [mul_comm] using H
lemma reg_limit {w : ℂ} (hw : w≠0) : Tendsto (fun a : ℝ => reg a w) (𝓝[>] 0) (𝓝 w⁻¹) := by
  have Hd : Tendsto (fun a : ℝ => ∫ u : Circle,scalarPart a ((u:ℂ)*w).re ∂angles) (𝓝[>] 0) (𝓝 (∫ _ : Circle,(1:ℂ) ∂angles)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · filter_upwards with a
      apply Measurable.aestronglyMeasurable;have hu := circle_coe_meas;unfold scalarPart;fun_prop
    · filter_upwards with a
      exact ae_of_all _ fun u => scalar_bound _ _
    · exact integrable_const _
    · filter_upwards [exceptional hw] with u hu;exact scalar_limit _ hu
  have H := Hd.const_mul w⁻¹
  simp only [integral_const,probReal_univ,one_smul,mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [←reg_identity ha hw,←mul_assoc,inv_mul_cancel₀ hw,one_mul]
end ComplexRatio
end

section
open MeasureTheory Set Matrix
open scoped ENNReal Matrix ComplexConjugate
namespace ComplexRatio
open OMA.S_mo_332393
noncomputable def wave (s : ℝ) := Complex.exp (Complex.I*(s:ℂ))
lemma wave_norm (s : ℝ) : ‖wave s‖=1 := by simp [wave,Complex.norm_exp,Complex.mul_re]
lemma wave_sum {n} (l : Fin n → ℝ) (t : ℝ) (z : V n) :
    wave (t*energy l z)=∏k,wave (t*l k*radial (z k)) := by
  simp only [wave];rw [←Complex.exp_sum]
  congr 1
  simp [energy,Finset.mul_sum,Complex.ofReal_sum,mul_assoc]
noncomputable def mult (t l : ℝ) : ℂ := (1-Complex.I*(t*l:ℝ))⁻¹
lemma wave_zero (b : ℝ) : (∫ z,wave (b*radial z) ∂standardCN)=mult 1 b := by
  have H := damped_zero (b:= -Complex.I*(b:ℂ)) (by simp [Complex.mul_re])
  simpa [wave,mult,mul_assoc,sub_eq_add_neg] using H
lemma wave_first (b : ℝ) : (∫ z,(radial z:ℂ)*wave (b*radial z) ∂standardCN)=(mult 1 b)^2 := by
  have H := damped_first (b:= -Complex.I*(b:ℂ)) (by simp [Complex.mul_re])
  simpa [wave,mult,mul_assoc,sub_eq_add_neg] using H
lemma wave_integrable {n} (w : V n → ℝ) (hw : Measurable w) (i j : Fin n) :
    Integrable (fun z : V n => z i*star (z j)*wave (w z)) (vectorCN n) := by
  apply ((radial_eval i).add (radial_eval j)).mono'
  · apply Measurable.aestronglyMeasurable;unfold wave;fun_prop
  · filter_upwards with z
    simp only [norm_mul,wave_norm,mul_one,norm_star,Pi.add_apply]
    change _≤‖z i‖^2+‖z j‖^2
    nlinarith [sq_nonneg (‖z i‖-‖z j‖),sq_nonneg ‖z i‖,sq_nonneg ‖z j‖]

lemma wave_diagonal {n} (l : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    (∫ z : V n,z i*star (z j)*wave (t*energy l z) ∂vectorCN n)=
      if i=j then mult t (l i)*∏ k,mult t (l k) else 0 := by
  classical
  by_cases hij : i=j
  · subst j;rw [if_pos rfl]
    let f := fun (k : Fin n) (v : ℂ) => (if k=i then (radial v:ℂ) else 1)*wave (t*l k*radial v)
    have pf (z : V n) : z i*star (z i)*wave (t*energy l z)=∏ k,f k (z k) := by
      rw [wave_sum];simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
      simp [radial,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
    have fac (k : Fin n) : (∫ z,f k z ∂standardCN)=(if k=i then mult t (l k) else 1)*mult t (l k) := by
      by_cases h : k=i
      · simp [f,h,wave_first,pow_two,mult]
      · simp [f,h,wave_zero,mult]
    simp_rw [pf];rw [vectorCN,integral_fin_nat_prod_eq_prod]
    simp only [fac,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
  · rw [if_neg hij]
    let f := fun z : V n => z i*star (z j)*wave (t*energy l z)
    have hf : Measurable f := by dsimp [f,wave,energy,radial];fun_prop
    have mp := flip_law i
    have H : (∫ z,f (flip i z) ∂vectorCN n)=∫ z,f z ∂vectorCN n := by
      rw [←integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable,mp.map_eq]
    have odd (z : V n) : f (flip i z)= -f z := by simp [f,flip_energy,flip,(Ne.symm hij),neg_mul]
    simp_rw [odd,integral_neg] at H
    change (∫ z,f z ∂vectorCN n)=0
    linear_combination -(1/2:ℂ)*H

noncomputable def spectralEntry {n} {H : M n} (hH : H.IsHermitian) (t : ℝ) (i j : Fin n) : ℂ :=
  (∑ k,(hH.eigenvectorUnitary:M n) i k*star ((hH.eigenvectorUnitary:M n) j k)*mult t (hH.eigenvalues k))*
     ∏ k,mult t (hH.eigenvalues k)

lemma spectral_characteristic {n} {H : M n} (hH : H.IsHermitian) (t : ℝ) (i j : Fin n) :
    (∫ z : V n,z i*star (z j)*wave (t*(quad H z).re) ∂vectorCN n)=spectralEntry hH t i j := by
  classical
  let U := hH.eigenvectorUnitary
  let w := fun z => t*energy hH.eigenvalues z
  have hw : Measurable w := by dsimp [w,energy,radial];fun_prop
  let F := fun (k m : Fin n) (z : V n) => ((U:M n) i k*star ((U:M n) j m))*(z k*star (z m)*wave (w z))
  have hF (k m : Fin n) : Integrable (F k m) (vectorCN n) :=
    (wave_integrable w hw k m).const_mul _
  let g := fun z : V n => z i*star (z j)*wave (t*(quad H z).re)
  have hg : Measurable g := by have hh := quad_meas H;dsimp [g,wave];fun_prop
  have hp := uniform_unitary U
  change (∫ z,g z ∂vectorCN n)=_
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
  have expn (z : V n) : g ((U:M n)*ᵥz)=∑ k,∑ m,F k m z := by
    dsimp only [g,F,w];rw [quad_eigen hH,Complex.ofReal_re]
    simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro m _;ring
  simp_rw [expn]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun m _ => hF k m))]
  simp_rw [integral_finsetSum _ (fun m _ => hF _ m)]
  simp only [F,w,integral_const_mul,wave_diagonal]
  simp [spectralEntry,Finset.sum_mul,mul_assoc,U]
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal Matrix ComplexConjugate
namespace ComplexRatio
open OMA.S_mo_332393
noncomputable def realMatrix {n} (A : M n) : M n := (1/2:ℂ) • (A+Aᴴ)
lemma realMatrix_hermitian {n} (A : M n) : (realMatrix A).IsHermitian := by
  change (realMatrix A)ᴴ=_
  ext i j
  simp [realMatrix,Matrix.conjTranspose_apply,add_comm];ring
lemma realMatrix_quad {n} (A : M n) (z : V n) : quad (realMatrix A) z=((quad A z).re:ℂ) := by
  simp only [realMatrix,quad,smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,smul_eq_mul]
  change (1/2:ℂ)*(quad A z+quad Aᴴ z)=_
  rw [quad_star,Complex.star_def,Complex.add_conj]
  push_cast;unfold quad;ring
lemma quad_complex_scale {n} (u : ℂ) (Q : M n) (z : V n) : quad (u • Q) z=u*quad Q z := by
  simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]
lemma phase_split {n} (u : ℂ) (Q : M n) (t : ℝ) (z : V n) :
    wave (t*(u*(1+quad Q z)).re)=wave (t*u.re)*wave (t*(quad (realMatrix (u • Q)) z).re) := by
  rw [realMatrix_quad,Complex.ofReal_re,quad_complex_scale,mul_add,mul_one,Complex.add_re,mul_add]
  simp [wave,mul_add,Complex.exp_add]
lemma kernel_laplace {a : ℝ} (ha : 0<a) (b : ℝ) :
    (∫ t in Ioi (0:ℝ),(Real.exp (-a*t):ℂ)*wave (t*b))=((a:ℂ)-Complex.I*b)⁻¹ := by
  simp only [wave,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,←Complex.exp_add]
  let c : ℂ := -a+Complex.I*b
  have hc : c.re<0 := by simp [c,Complex.mul_re];linarith
  have eq (t : ℝ) : -(a:ℂ)*t+Complex.I*(↑t*↑b)=c*t := by dsimp [c];ring
  simp_rw [eq]
  rw [integral_exp_mul_complex_Ioi hc 0]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  change -1/(-↑a+Complex.I*↑b)=_
  rw [show -(a:ℂ)+Complex.I*b= -((a:ℂ)-Complex.I*b) by ring,neg_div_neg_eq,one_div]

noncomputable def radialAnswer {n} (a : ℝ) (u : ℂ) (Q : M n) (i j : Fin n) : ℂ :=
  ∫ t in Ioi (0:ℝ), (Real.exp (-a*t):ℂ)*wave (t*u.re)*spectralEntry (realMatrix_hermitian (u • Q)) t i j

lemma numerator_integrable {n} (i j : Fin n) : Integrable (fun z : V n => z i*star (z j)) (vectorCN n) := by
  simpa [wave] using wave_integrable (fun _ : V n => 0) measurable_const i j

lemma radial_answer {n} {a : ℝ} (ha : 0<a) (u : ℂ) (Q : M n) (i j : Fin n) :
    (∫ z : V n,z i*star (z j)*(((a:ℂ)-Complex.I*((u*(1+quad Q z)).re:ℂ))⁻¹) ∂vectorCN n)=radialAnswer a u Q i j := by
  let K := fun (z : V n) (t : ℝ) => (z i*star (z j))*((Real.exp (-a*t):ℂ)*wave (t*(u*(1+quad Q z)).re))
  have htime := integrableOn_exp_mul_Ioi (a:= -a) (by linarith) 0
  have hK : Integrable (Function.uncurry K) ((vectorCN n).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply ((numerator_integrable i j).norm.mul_prod htime).mono'
    · apply Measurable.aestronglyMeasurable;have hm := quad_meas Q;dsimp [K,Function.uncurry,wave];fun_prop
    · filter_upwards with x
      change ‖(x.1 i*star (x.1 j))*((Real.exp (-a*x.2):ℂ)*wave _)‖≤‖x.1 i*star (x.1 j)‖*Real.exp (-a*x.2)
      simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),le_refl]
  calc
    _ = ∫ z, ∫ t in Ioi (0:ℝ),K z t ∂volume ∂vectorCN n := by
      simp only [K,integral_const_mul,kernel_laplace ha]
    _ = ∫ t in Ioi (0:ℝ),∫ z,K z t ∂vectorCN n := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      have eq (z : V n) : K z t=((Real.exp (-a*t):ℂ)*wave (t*u.re))*
          (z i*star (z j)*wave (t*(quad (realMatrix (u • Q)) z).re)) := by
        dsimp [K];rw [phase_split];ring
      simp_rw [eq,integral_const_mul,spectral_characteristic (realMatrix_hermitian _)]
end ComplexRatio
end

section
open MeasureTheory Set Matrix
open scoped Matrix ENNReal
namespace ComplexRatio
noncomputable def shifted {n} (H : M n) (t : ℝ) : M n := 1-(Complex.I*(t:ℂ)) • H
lemma spectral_resolvent {n} {H : M n} (hH : H.IsHermitian) (t : ℝ) (i j : Fin n) :
    spectralEntry hH t i j=(shifted H t)⁻¹ i j / (shifted H t).det := by
  classical
  let U := hH.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (M n) U
  let d := fun k => 1-Complex.I*((t*hH.eigenvalues k:ℝ):ℂ)
  have hd (k : Fin n) : d k≠0 := by
    intro h
    have D := congrArg Complex.re h
    simp [d,Complex.mul_re] at D
  have diagid : Matrix.diagonal d=1-(Complex.I*(t:ℂ)) • diag hH.eigenvalues := by
    ext k m
    by_cases h : k=m
    · subst m;simp [diag,d,Matrix.diagonal_apply,mul_assoc]
    · simp [diag,Matrix.diagonal_apply,Matrix.one_apply,h]
  have changeBasis : shifted H t=E (Matrix.diagonal d) := by
    rw [diagid,map_sub,map_one,map_smul]
    unfold shifted
    exact congrArg (fun A : M n => 1-(Complex.I*(t:ℂ)) • A) hH.spectral_theorem
  have hi : (shifted H t)⁻¹=E (Matrix.diagonal (fun k => (d k)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [changeBasis,←map_mul,Matrix.diagonal_mul_diagonal]
    simp [hd]
  have detE (T : M n) : (E T).det=T.det := by
    have hu := congrArg Matrix.det (show (U:M n)*star (U:M n)=1 from U.2.2)
    rw [Matrix.det_mul,Matrix.det_one] at hu
    change ((U:M n)*T*star (U:M n)).det=_
    rw [Matrix.det_mul,Matrix.det_mul];linear_combination T.det*hu
  have determinant : (shifted H t).det=∏ k,d k := by rw [changeBasis,detE,Matrix.det_diagonal]
  rw [hi,determinant,div_eq_mul_inv,←Finset.prod_inv_distrib]
  unfold spectralEntry
  change (∑ k,(U:M n) i k*star ((U:M n) j k)*mult t (hH.eigenvalues k)) * _ =
    ((U:M n)*Matrix.diagonal (fun k => (d k)⁻¹)*star (U:M n)) i j * _
  congr 1
  rw [Matrix.mul_apply];apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_diagonal,mult,d,Matrix.star_apply,Matrix.conjTranspose_apply,mul_comm,mul_left_comm,mul_assoc]
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix ComplexConjugate
namespace ComplexRatio
open OMA.S_mo_332393
lemma reg_zero (a : ℝ) : reg a 0=0 := by
  let f := fun u : Circle => kernel a 0 u
  have h := integral_mul_left_eq_self (μ:=angles) f (-1 : Circle)
  have odd (u : Circle) : f (-1*u)= -f u := by simp [f,kernel,Circle.coe_mul,neg_div,neg_mul]
  simp_rw [odd,integral_neg] at h
  change (∫ u,f u ∂angles)=0
  linear_combination -(1/2:ℂ)*h
lemma reg_meas (a : ℝ) : Measurable (reg a) := by
  have hm : Measurable (fun p : ℂ × Circle => kernel a p.1 p.2) := by
    have h : Measurable (fun p : ℂ × Circle => (p.2:ℂ)) := circle_coe_meas.comp measurable_snd
    unfold kernel;fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma reg_limit_all (w : ℂ) : Tendsto (fun a : ℝ => reg a w) (𝓝[>] 0) (𝓝 w⁻¹) := by
  by_cases hw : w=0
  · simp [hw,reg_zero,tendsto_const_nhds]
  · exact reg_limit hw
lemma bound_all {a : ℝ} (ha : 0<a) (w : ℂ) : ‖reg a w‖≤‖w‖⁻¹ := by
  by_cases hw : w=0
  · simp [hw,reg_zero]
  · exact reg_bound ha hw
noncomputable def approximate {n} (a : ℝ) (Q : M n) (i j : Fin n) : ℂ :=
  ∫ u : Circle, -Complex.I*(u:ℂ)*radialAnswer a (u:ℂ) Q i j ∂angles

lemma angular_answer {n} {a : ℝ} (ha : 0<a) (Q : M n) (i j : Fin n) :
    (∫ z : V n,z i*star (z j)*reg a (1+quad Q z) ∂vectorCN n)=approximate a Q i j := by
  let K := fun (z : V n) (u : Circle) => z i*star (z j)*kernel a (1+quad Q z) u
  have hK : Integrable (Function.uncurry K) ((vectorCN n).prod angles) := by
    apply ((numerator_integrable i j).norm.mul_prod (integrable_const (μ:=angles) a⁻¹)).mono'
    · apply Measurable.aestronglyMeasurable
      have hq : Measurable (fun p : V n × Circle => quad Q p.1) := (quad_meas Q).comp measurable_fst
      have hu : Measurable (fun p : V n × Circle => (p.2:ℂ)) := circle_coe_meas.comp measurable_snd
      dsimp [Function.uncurry,K,kernel];fun_prop
    · filter_upwards with x
      change ‖(x.1 i*star (x.1 j))*kernel a (1+quad Q x.1) x.2‖≤‖x.1 i*star (x.1 j)‖*a⁻¹
      rw [norm_mul];exact mul_le_mul_of_nonneg_left (kernel_bound ha _ _) (norm_nonneg _)
  calc
    _ = ∫ z,∫ u,K z u ∂angles ∂vectorCN n := by simp only [K,reg,kernel,integral_const_mul]
    _ = ∫ u,∫ z,K z u ∂vectorCN n ∂angles := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      have hf (z : V n) : K z u= (-Complex.I*(u:ℂ))*(z i*star (z j)*(((a:ℂ)-Complex.I*((((u:ℂ)*(1+quad Q z)).re):ℂ))⁻¹)) := by dsimp [K,kernel];ring
      simp_rw [hf,integral_const_mul,radial_answer ha]

/-- Everywhere the ordinary entry exists, its value is the limit of a
two-real-variable integral of explicit spectral data, regardless of the
dimension or whether Q is normal. -/
theorem value_by_quadrature {n} (Q : M n) (i j : Fin n) (h : Integrable (entry Q i j) (vectorCN n)) :
    Tendsto (fun a : ℝ => approximate a Q i j) (𝓝[>] 0) (𝓝 (∫ z,entry Q i j z ∂vectorCN n)) := by
  let G := fun (a : ℝ) (z : V n) => z i*star (z j)*reg a (1+quad Q z)
  have H : Tendsto (fun a : ℝ => ∫ z,G a z ∂vectorCN n) (𝓝[>] 0) (𝓝 (∫ z,entry Q i j z ∂vectorCN n)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖entry Q i j z‖)
    · filter_upwards with a
      apply Measurable.aestronglyMeasurable
      have hr : Measurable (fun z => reg a (1+quad Q z)) := (reg_meas a).comp (measurable_const.add (quad_meas Q))
      dsimp [G];fun_prop
    · filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards with z
      change ‖(z i*star (z j))*reg a (1+quad Q z)‖≤‖(z i*star (z j))/(1+quad Q z)‖
      rw [norm_mul,norm_div,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (bound_all ha _) (norm_nonneg _)
    · exact h.norm
    · filter_upwards with z
      change Tendsto (fun a : ℝ => (z i*star (z j))*reg a (1+quad Q z)) _ (𝓝 ((z i*star (z j))/(1+quad Q z)))
      rw [div_eq_mul_inv];exact (reg_limit_all _).const_mul _
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact angular_answer ha _ _ _
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix ComplexConjugate ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393
/-- The two integration variables are the angle u on the complex unit circle
with probability Haar measure, and the frequency t on the positive real ray.
The Hermitian matrix in the integrand is (u Q + (u Q)*)/2. -/
noncomputable def determinantQuadrature {n} (a : ℝ) (Q : M n) (i j : Fin n) : ℂ :=
  ∫ u : Circle, (-Complex.I*(u:ℂ))*
    ∫ t in Ioi (0:ℝ), (Real.exp (-a*t):ℂ)*wave (t*(u:ℂ).re)*
       ((shifted (realMatrix ((u:ℂ) • Q)) t)⁻¹ i j / (shifted (realMatrix ((u:ℂ) • Q)) t).det) ∂volume ∂angles

theorem determinant_value {n} (Q : M n) (i j : Fin n) (h : Integrable (entry Q i j) (vectorCN n)) :
    Tendsto (fun a : ℝ => determinantQuadrature a Q i j) (𝓝[>] 0) (𝓝 (∫ z,entry Q i j z ∂vectorCN n)) := by
  simpa only [approximate,radialAnswer,spectral_resolvent,determinantQuadrature] using value_by_quadrature Q i j h

theorem value_on_existence_domain {n} (Q : M n) (h : ¬Q.IsHermitian ∨ Q.PosSemidef) (i j : Fin n) :
    Tendsto (fun a : ℝ => determinantQuadrature a Q i j) (𝓝[>] 0) (𝓝 (∫ z,entry Q i j z ∂vectorCN n)) :=
  determinant_value Q i j ((existence_iff Q).mpr h i j)
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix ComplexConjugate
namespace ComplexRatio
open OMA.S_mo_332393
noncomputable def witness : M 2 := Matrix.diagonal ![-1+Complex.I,-1-Complex.I]
lemma witness_quad (z : V 2) : quad witness z=(-1+Complex.I)*(radial (z 0):ℂ)+(-1-Complex.I)*(radial (z 1):ℂ) := by
  simp [quad,witness,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_two,radial,Complex.sq_norm,Complex.normSq_eq_conj_mul_self];ring
lemma witness_nonhermitian : ¬witness.IsHermitian := by
  intro h
  have hh := congrArg (fun A : M 2 => (A 0 0).im) h.eq
  norm_num [witness,Matrix.conjTranspose_apply] at hh
lemma unit_interval_prob {e : ℝ} (he : 0≤e) (h1 : e≤1) :
    ENNReal.ofReal (Real.exp (-1)*(e/4)) ≤ standardCN {z | radial z ∈ Ioc (1/2) (1/2+e/4)} := by
  let s := Ioc (1/2:ℝ) (1/2+e/4)
  change _ ≤ standardCN (radial ⁻¹' s)
  rw [←Measure.map_apply radial_meas measurableSet_Ioc,radial_gaussian,law,withDensity_apply _ measurableSet_Ioc]
  have sub : s⊆Ioi (0:ℝ) := fun x hx => lt_trans (by norm_num) hx.1
  rw [ray,Measure.restrict_restrict_of_subset sub]
  calc
    _ = ∫⁻ _ in s,ENNReal.ofReal (Real.exp (-1)) := by
      simp [s,Real.volume_Ioc,←ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=s) measurableSet_Ioc] with x hx
      apply ENNReal.ofReal_le_ofReal;apply Real.exp_le_exp.mpr;linarith [hx.2]

lemma pole_strip {e : ℝ} (he : 0<e) (h1 : e≤1) :
    ENNReal.ofReal ((Real.exp (-1)/4)^2*e^2) ≤
    vectorCN 2 {z | 0<‖1+quad witness z‖ ∧ ‖1+quad witness z‖≤e} := by
  let s := fun _ : Fin 2 => {z : ℂ | radial z∈Ioc (1/2:ℝ) (1/2+e/4)}
  calc
    _ ≤ vectorCN 2 (Set.univ.pi s) := by
      rw [vectorCN,Measure.pi_pi,Fin.prod_univ_two]
      have H := unit_interval_prob he.le h1
      apply le_trans _ (mul_le_mul' H H)
      rw [←ENNReal.ofReal_mul (by positivity)];apply ENNReal.ofReal_le_ofReal;ring_nf;exact le_rfl
    _ ≤ _ := by
      apply measure_mono
      intro z hz
      have h0 := (Set.mem_univ_pi.mp hz) (0:Fin 2)
      have h1 := (Set.mem_univ_pi.mp hz) (1:Fin 2)
      change radial (z 0)∈Ioc (1/2:ℝ) (1/2+e/4) at h0
      change radial (z 1)∈Ioc (1/2:ℝ) (1/2+e/4) at h1
      let w := 1+quad witness z
      have hr : w.re=1-radial (z 0)-radial (z 1) := by simp [w,witness_quad,Complex.mul_re];ring
      have hi : w.im=radial (z 0)-radial (z 1) := by simp [w,witness_quad,Complex.mul_im];ring
      change 0<‖w‖ ∧ ‖w‖≤e
      have hneg : w.re<0 := by rw [hr];linarith [h0.1,h1.1]
      refine ⟨norm_pos_iff.mpr (fun h => by rw [h,Complex.zero_re] at hneg;linarith),?_⟩
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [abs_of_neg hneg,hr,hi,←le_sub_iff_add_le',abs_le]
      constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix
namespace ComplexRatio
open OMA.S_mo_332393
/-- The upper endpoint p=2 cannot be included for all non-Hermitian matrices.
The two-dimensional diagonal example already has a logarithmically
divergent second inverse moment. -/
theorem critical_diverges : ¬Integrable (fun z : V 2 => ‖1+quad witness z‖^(-(2:ℝ))) (vectorCN 2) := by
  let f := fun z : V 2 => (‖1+quad witness z‖^2)⁻¹
  have hf : Measurable f := by have h := quad_meas witness;dsimp [f];fun_prop
  have hn : ∀ z,0≤f z := fun z => inv_nonneg.mpr (sq_nonneg _)
  intro H
  have hI : Integrable f (vectorCN 2) := by simpa [f,Real.rpow_neg] using H
  have fin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hI.hasFiniteIntegral
  rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ hn) hf.aemeasurable] at fin
  let c := (Real.exp (-1)/4)^2
  have hc : 0<c := by positivity
  have lower (t : ℝ) (ht : 1<t) : ENNReal.ofReal (c*t⁻¹)≤vectorCN 2 {z | t≤f z} := by
    have ht0 : 0<t := by linarith
    let e := (Real.sqrt t)⁻¹
    have he : 0<e := inv_pos.mpr (Real.sqrt_pos.mpr ht0)
    have e1 : e≤1 := inv_le_one_of_one_le₀ ((Real.le_sqrt (by norm_num) ht0.le).mpr (by linarith))
    have e2 : e^2=t⁻¹ := by dsimp [e];rw [inv_pow,Real.sq_sqrt ht0.le]
    apply (show ENNReal.ofReal (c*t⁻¹)≤_ from by simpa only [←e2] using pole_strip he e1).trans
    apply measure_mono
    intro z hz
    change t≤(‖1+quad witness z‖^2)⁻¹
    have h := (sq_le_sq₀ (norm_nonneg _) he.le).mpr hz.2
    rw [e2] at h
    have inv := inv_anti₀ (sq_pos_of_pos hz.1) h
    simpa using inv
  have hIc : Integrable (fun t : ℝ => c*t⁻¹) (volume.restrict (Ioi 1)) := by
    refine ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with x hx
      exact mul_nonneg hc.le (inv_nonneg.mpr (le_trans (by norm_num) hx.le)))).mpr ?_⟩
    apply lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => lower x hx)) _
    exact lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))) fin
  have bad : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioi 1) := by
    simpa [IntegrableOn,Real.rpow_neg_one,←mul_assoc,hc.ne'] using hIc.const_mul c⁻¹
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at bad
  linarith
end ComplexRatio
end



section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ComplexRatio
lemma circle_power_zero {k : ℕ} (hk : k≠0) : (∫ u : Circle,(u:ℂ)^k ∂angles)=0 := by
  let v := Circle.exp (Real.pi/(k:ℝ))
  have hv : (v:ℂ)^k= -1 := by
    rw [show (v:ℂ)=Complex.exp (((Real.pi/(k:ℝ):ℝ):ℂ)*Complex.I) from rfl,←Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast;field_simp
  apply integral_eq_zero_of_mul_left_eq_neg (g:=v)
  intro u
  change ((v*u:Circle):ℂ)^k= -(u:ℂ)^k
  rw [Circle.coe_mul,mul_pow,hv,neg_one_mul]

lemma geometric_int (r : ℂ) (hr : ‖r‖<1) : (∫ u : Circle,(1-r*(u:ℂ))⁻¹ ∂angles)=1 := by
  let F := fun (k : ℕ) (u : Circle) => (r*(u:ℂ))^k
  have hnorm (k : ℕ) (u : Circle) : ‖F k u‖=‖r‖^k := by simp [F,Circle.norm_coe]
  have hF (k : ℕ) : Integrable (F k) angles := by
    apply (integrable_const (‖r‖^k)).mono'
    · apply Measurable.aestronglyMeasurable;have h := circle_coe_meas;dsimp [F];fun_prop
    · exact ae_of_all _ fun u => (hnorm k u).le
  have sum := integral_tsum_of_summable_integral_norm hF (by
    simp only [hnorm,integral_const,probReal_univ,one_smul]
    exact summable_geometric_of_lt_one (norm_nonneg _) hr)
  have point (u : Circle) : ∑' k,F k u=(1-r*(u:ℂ))⁻¹ :=
    tsum_geometric_of_norm_lt_one (by simpa [Circle.norm_coe] using hr)
  simp_rw [point] at sum
  rw [←sum,tsum_eq_single 0]
  · simp [F]
  · intro k hk
    simp only [F,mul_pow,integral_const_mul,circle_power_zero hk,mul_zero]
lemma geometric_integrable (r : ℂ) (hr : ‖r‖<1) : Integrable (fun u : Circle => (1-r*(u:ℂ))⁻¹) angles := by
  have hu : Continuous (fun u : Circle => (u:ℂ)) := continuous_subtype_val
  have cont : Continuous (fun u : Circle => (1-r*(u:ℂ))⁻¹) := by
    apply Continuous.inv₀ (continuous_const.sub (continuous_const.mul hu))
    intro u h
    have eq := congrArg norm (sub_eq_zero.mp h)
    simp [Circle.norm_coe] at eq
    linarith
  exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace ComplexRatio
lemma mean_rational {r A d : ℂ} (hr : ‖r‖<1) (hA : A≠0) (hd : d=A*(1-r^2)) (hd0 : d≠0) :
    (∫ u : Circle,(A*(1-r*(u:ℂ))*(1-r*((u⁻¹:Circle):ℂ)))⁻¹ ∂angles)=d⁻¹ := by
  let g := fun u : Circle => (1-r*(u:ℂ))⁻¹
  have hg : Integrable g angles := geometric_integrable r hr
  have nz (u : Circle) : 1-r*(u:ℂ) ≠ 0 := by
    intro h
    have H := congrArg norm (sub_eq_zero.mp h)
    simp [Circle.norm_coe] at H;linarith
  have point (u : Circle) : (A*(1-r*(u:ℂ))*(1-r*((u⁻¹:Circle):ℂ)))⁻¹=d⁻¹*(g u+g u⁻¹-1) := by
    dsimp only [g]
    let x : ℂ := (u:ℂ)
    let y : ℂ := ((u⁻¹:Circle):ℂ)
    have xy : x*y=1 := by simpa only [x,y,←Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
    have h1 : 1-r*x≠0 := nz u
    have h2 : 1-r*y≠0 := nz u⁻¹
    change (A*(1-r*x)*(1-r*y))⁻¹=d⁻¹*((1-r*x)⁻¹+(1-r*y)⁻¹-1)
    field_simp [hA,h1,h2,hd0]
    rw [hd]
    linear_combination A*r^2*(xy)
  simp_rw [point,integral_const_mul]
  have hgi : Integrable (fun u : Circle => g u⁻¹) angles := hg.comp_inv
  have hsum : Integrable (fun u : Circle => g u+g u⁻¹) angles := hg.add hgi
  rw [integral_sub hsum (integrable_const (1:ℂ)),integral_add hg hgi,integral_inv_eq_self]
  have hgval : (∫ u,g u ∂angles)=1 := geometric_int r hr
  simp [hgval]
lemma mean_resolvent_real {a ρ : ℝ} (ha : 0<a) (hρ : 0≤ρ) :
    (∫ u : Circle,((a:ℂ)-Complex.I*((ρ*(u:ℂ).re:ℝ):ℂ))⁻¹ ∂angles) =
      ((Real.sqrt (a^2+ρ^2):ℝ):ℂ)⁻¹ := by
  let d := Real.sqrt (a^2+ρ^2)
  let B := a+d
  let A := B/2
  let r : ℂ := Complex.I*ρ/B
  have dp : 0<d := Real.sqrt_pos.mpr (by positivity)
  have d2 : d^2=a^2+ρ^2 := Real.sq_sqrt (by positivity)
  have bp : 0<B := add_pos ha dp
  have ap : 0<A := div_pos bp (by norm_num)
  have hB : (B:ℂ)≠0 := by exact_mod_cast bp.ne'
  have d2c : (d:ℂ)^2=(a:ℂ)^2+(ρ:ℂ)^2 := by exact_mod_cast d2
  have Bc : (B:ℂ)=a+d := by simp [B]
  have h1 : (A:ℂ)*(1+r^2)=a := by
    dsimp only [r,A];push_cast;field_simp [hB];rw [Bc];linear_combination d2c + (ρ:ℂ)^2*Complex.I_sq
  have h2 : (A:ℂ)*(1-r^2)=d := by
    dsimp only [r,A];push_cast;field_simp [hB];rw [Bc];linear_combination -d2c - (ρ:ℂ)^2*Complex.I_sq
  have h3 : (A:ℂ)*r=Complex.I*ρ/2 := by dsimp only [r,A];push_cast;field_simp [hB]
  have hr : ‖r‖<1 := by
    simp [r,norm_div,Real.norm_eq_abs,abs_of_pos bp,abs_of_nonneg hρ,div_lt_one bp]
    dsimp [B];nlinarith
  have den (u : Circle) : (a:ℂ)-Complex.I*((ρ*(u:ℂ).re:ℝ):ℂ) =
      (A:ℂ)*(1-r*(u:ℂ))*(1-r*((u⁻¹:Circle):ℂ)) := by
    let x : ℂ := (u:ℂ)
    let y : ℂ := ((u⁻¹:Circle):ℂ)
    have xy : x*y=1 := by simpa only [x,y,←Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
    have add : x+y=2*(x.re:ℂ) := by dsimp only [x,y];rw [Circle.coe_inv_eq_conj];simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.add_conj (u:ℂ)
    change (a:ℂ)-Complex.I*((ρ*x.re:ℝ):ℂ)=(A:ℂ)*(1-r*x)*(1-r*y)
    push_cast
    linear_combination -h1 + (x+y)*h3 + (Complex.I*ρ/2)*add - (A:ℂ)*r^2*xy
  simp_rw [den]
  exact mean_rational hr (by exact_mod_cast ap.ne') h2.symm (by exact_mod_cast dp.ne')
end ComplexRatio
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ComplexRatio
lemma mean_resolvent {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) :
    (∫ u : Circle,((a:ℂ)-Complex.I*(((u:ℂ)*w).re:ℂ))⁻¹ ∂angles) =
      ((Real.sqrt (a^2+‖w‖^2):ℝ):ℂ)⁻¹ := by
  let ρ := ‖w‖
  have hp : 0<ρ := norm_pos_iff.mpr hw
  let v : Circle := ⟨w/(ρ:ℂ),by apply mem_sphere_zero_iff_norm.mpr;simp [ρ,hw]⟩
  let f := fun u : Circle => ((a:ℂ)-Complex.I*((ρ*(u:ℂ).re:ℝ):ℂ))⁻¹
  have rot (u : Circle) : ρ*((u*v:Circle):ℂ).re=((u:ℂ)*w).re := by
    have eq : (ρ:ℂ)*((u*v:Circle):ℂ)=(u:ℂ)*w := by
      change (ρ:ℂ)*((u:ℂ)*(w/ρ))=_;field_simp [show (ρ:ℂ)≠0 by exact_mod_cast hp.ne']
    simpa [Complex.mul_re] using congrArg Complex.re eq
  calc
    _ = ∫ u,f (u*v) ∂angles := by simp only [f,rot]
    _ = ∫ u,f u ∂angles := integral_mul_right_eq_self _ _
    _ = _ := mean_resolvent_real ha hp.le
lemma reg_factor {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) :
    w*reg a w=1-(a:ℂ)/((Real.sqrt (a^2+‖w‖^2):ℝ):ℂ) := by
  let g := fun u : Circle => ((a:ℂ)-Complex.I*(((u:ℂ)*w).re:ℂ))⁻¹
  have hg : Integrable g angles := by
    have eq (u : Circle) : g u=(Complex.I*((u:ℂ)⁻¹))*kernel a w u := by
      dsimp [g,kernel];have hu : (u:ℂ)≠0 := by intro h;have := Circle.norm_coe u;rw [h,norm_zero] at this;norm_num at this
      field_simp [hu];ring_nf;simp
    apply (integrable_const (μ:=angles) a⁻¹).mono'
    · apply Measurable.aestronglyMeasurable;have hh := circle_coe_meas;dsimp [g];fun_prop
    · filter_upwards with u
      rw [eq,norm_mul,norm_mul,Complex.norm_I,norm_inv,Circle.norm_coe,inv_one,one_mul,one_mul]
      exact kernel_bound ha w u
  have eq (u : Circle) : scalarPart a ((u:ℂ)*w).re=1-(a:ℂ)*g u := by
    let t := ((u:ℂ)*w).re
    change (-Complex.I*(t:ℂ))/((a:ℂ)-Complex.I*t)=1-(a:ℂ)*((a:ℂ)-Complex.I*t)⁻¹
    nth_rw 1 [show -Complex.I*(t:ℂ)=((a:ℂ)-Complex.I*t)-(a:ℂ) by ring]
    rw [sub_div,div_self (denom_ne ha t),div_eq_mul_inv]
  rw [reg_identity ha hw]
  simp_rw [eq]
  rw [integral_sub (integrable_const _) (hg.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  have hval := mean_resolvent (w:=w) ha hw
  change 1-(a:ℂ)*(∫ u : Circle,((a:ℂ)-Complex.I*(((u:ℂ)*w).re:ℂ))⁻¹ ∂angles)=_
  rw [hval,div_eq_mul_inv]

theorem exact_error {a : ℝ} (ha : 0<a) {w : ℂ} (hw : w≠0) :
    ‖reg a w-w⁻¹‖=‖w‖⁻¹*(a/Real.sqrt (a^2+‖w‖^2)) := by
  have H := reg_factor ha hw
  let d := Real.sqrt (a^2+‖w‖^2)
  have dp : 0<d := Real.sqrt_pos.mpr (by positivity)
  have he : reg a w-w⁻¹= -w⁻¹*((a:ℂ)/(d:ℂ)) := by
    apply (mul_right_inj' hw).mp
    calc
      w*(reg a w-w⁻¹)=1-(a:ℂ)/(d:ℂ)-1 := by rw [mul_sub,H,mul_inv_cancel₀ hw]
      _ = w*(-w⁻¹*((a:ℂ)/(d:ℂ))) := by field_simp [hw];ring
  rw [he,norm_mul,norm_neg,norm_inv,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos dp]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix
namespace ComplexRatio
open OMA.S_mo_332393
lemma radial_moment {p : ℝ} (hp : 0<p) : Integrable (fun z => radial z^p) standardCN := by
  apply Integrable.of_integral_ne_zero
  rw [integrate_radial (fun u : ℝ => u^p) (by fun_prop)]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=p+1) (r:=1) (by linarith) (by norm_num)
  have he : Real.Gamma (p+1)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simpa [mul_comm] using h.trans_ne (by simpa using he)
lemma weighted_inverse {n} {Q : M n} (hQ : ¬Q.IsHermitian) {p : ℝ} (hp : 0<p) (hp2 : p<2) (i j : Fin n) :
    Integrable (fun z : V n => ‖z i*star (z j)‖*‖1+quad Q z‖^(-p)) (vectorCN n) := by
  let q := (1+2/p)/2
  have q1 : 1<q := by dsimp [q];have := (lt_div_iff₀ hp).mpr (show 1*p<2 by linarith);linarith
  have qpos : 0<q := by linarith
  have pq : p*q=(p+2)/2 := by dsimp [q];field_simp
  have qi : p*q<2 := by rw [pq];linarith
  let b := q/(q-1)
  have hb : 0<b := div_pos qpos (by linarith)
  have conj := ((Real.holderConjugate_iff_eq_conjExponent q1).mpr (rfl : b=q/(q-1))).symm
  let f := fun z : V n => ‖1+quad Q z‖
  have H := inverse_moments hQ (mul_pos hp qpos) qi
  have part (k : Fin n) : Integrable (fun z : V n => radial (z k)*(f z)^(-p)) (vectorCN n) := by
    have hR : Integrable (fun z : V n => radial (z k)^b) (vectorCN n) :=
      (measurePreserving_eval (fun _ : Fin n => standardCN) k).integrable_comp_of_integrable (radial_moment hb)
    apply ((hR.div_const b).add (H.div_const q)).mono'
    · apply Measurable.aestronglyMeasurable;have h := quad_meas Q;dsimp [f,radial];fun_prop
    · filter_upwards with z
      have hN : 0≤(f z)^(-p) := Real.rpow_nonneg (norm_nonneg _) _
      have hy := Real.young_inequality_of_nonneg (show 0≤radial (z k) from sq_nonneg _) hN conj
      change ‖radial (z k)*f z^(-p)‖≤(radial (z k))^b/b+f z^(-(p*q))/q
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤radial (z k) from sq_nonneg _) hN)]
      rwa [←Real.rpow_mul (show 0≤f z from norm_nonneg _),neg_mul] at hy
  apply ((part i).add (part j)).mono'
  · apply Measurable.aestronglyMeasurable;have h := quad_meas Q;fun_prop
  · filter_upwards with z
    have hf : 0≤(f z)^(-p) := Real.rpow_nonneg (norm_nonneg _) _
    change ‖‖z i*star (z j)‖*f z^(-p)‖≤radial (z i)*f z^(-p)+radial (z j)*f z^(-p)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) hf),←add_mul]
    apply mul_le_mul_of_nonneg_right _ hf
    rw [norm_mul,norm_star];unfold radial
    nlinarith [sq_nonneg (‖z i‖-‖z j‖),sq_nonneg ‖z i‖,sq_nonneg ‖z j‖]
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393
lemma fractional_error {a α : ℝ} (ha : 0<a) (hα : 0<α) (hα1 : α≤1) (w : ℂ) :
    ‖reg a w-w⁻¹‖≤a^α*‖w‖^(-(1+α)) := by
  by_cases hw : w=0
  · simp [hw,reg_zero];positivity
  let r := ‖w‖
  let d := Real.sqrt (a^2+r^2)
  have hr : 0<r := norm_pos_iff.mpr hw
  have hd : 0<d := Real.sqrt_pos.mpr (by positivity)
  have da : a≤d := (Real.le_sqrt ha.le (by positivity)).mpr (by nlinarith [sq_nonneg r])
  have dr : r≤d := (Real.le_sqrt hr.le (by positivity)).mpr (by nlinarith [sq_nonneg a])
  have hh : a/d≤(a/r)^α := by
    by_cases h : a≤r
    · have h0 : 0<a/r := div_pos ha hr
      have h1 : a/r≤1 := (div_le_one hr).mpr h
      calc
        _ ≤ a/r := div_le_div_of_nonneg_left ha.le hr dr
        _ = (a/r)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1
    · apply le_trans ((div_le_one hd).mpr da)
      exact Real.one_le_rpow ((one_le_div hr).mpr (le_of_not_ge h)) hα.le
  rw [exact_error ha hw]
  change r⁻¹*(a/d)≤a^α*r^(-(1+α))
  calc
    _ ≤ r⁻¹*(a/r)^α := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)
    _ = _ := by rw [Real.div_rpow ha.le hr.le,Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_one];ring

lemma integrable_regular_entry {n} {a : ℝ} (ha : 0<a) (Q : M n) (i j : Fin n) (h : Integrable (entry Q i j) (vectorCN n)) :
    Integrable (fun z : V n => (z i*star (z j))*reg a (1+quad Q z)) (vectorCN n) := by
  apply h.norm.mono'
  · apply Measurable.aestronglyMeasurable
    have hr : Measurable (fun z => reg a (1+quad Q z)) := (reg_meas a).comp (measurable_const.add (quad_meas Q));fun_prop
  · filter_upwards with z
    change ‖(z i*star (z j))*reg a (1+quad Q z)‖≤‖(z i*star (z j))/(1+quad Q z)‖
    rw [norm_mul,norm_div,div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (bound_all ha _) (norm_nonneg _)
lemma quadrature_eq {n} (a : ℝ) (Q : M n) (i j : Fin n) : determinantQuadrature a Q i j=approximate a Q i j := by
  simp only [approximate,radialAnswer,spectral_resolvent,determinantQuadrature]

/-- Explicit regularization error. The expectation on the right is finite
for every non-Hermitian matrix and every 0 < α < 1. -/
theorem quadrature_rate {n} {Q : M n} (hQ : ¬Q.IsHermitian) (i j : Fin n) {α : ℝ} (hα : 0<α) (hα1 : α<1)
    {a : ℝ} (ha : 0<a) :
    ‖determinantQuadrature a Q i j - ∫ z,entry Q i j z ∂vectorCN n‖ ≤
    a^α * ∫ z : V n, ‖z i*star (z j)‖*‖1+quad Q z‖^(-(1+α)) ∂vectorCN n := by
  have h := nonhermitian_entries hQ i j
  have hw := weighted_inverse hQ (p:=1+α) (by linarith) (by linarith) i j
  rw [quadrature_eq,←angular_answer ha,←integral_sub (integrable_regular_entry ha Q i j h) h,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.const_mul _)
  filter_upwards with z
  change ‖(z i*star (z j))*reg a (1+quad Q z)-(z i*star (z j))/(1+quad Q z)‖≤_
  rw [div_eq_mul_inv,←mul_sub,norm_mul]
  have H := mul_le_mul_of_nonneg_left (fractional_error ha hα hα1.le (1+quad Q z)) (norm_nonneg (z i*star (z j)))
  simpa only [mul_left_comm] using H
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393
lemma mean_radial {n} (i : Fin n) : (∫ z : V n,radial (z i) ∂vectorCN n)=1 := by
  have mp := measurePreserving_eval (fun _ : Fin n => standardCN) i
  have eq : (∫ z,radial (z i) ∂vectorCN n)=∫ z,radial z ∂standardCN := by
    have hmap : (vectorCN n).map (fun z : V n => z i)=standardCN := mp.map_eq
    rw [←integral_map (measurable_pi_apply i).aemeasurable radial_meas.aestronglyMeasurable,hmap]
  rw [eq];simpa using transform_first (b:=0) le_rfl
lemma spectral_bound {n} {H : M n} (hH : H.IsHermitian) (t : ℝ) (i j : Fin n) : ‖spectralEntry hH t i j‖≤1 := by
  rw [←spectral_characteristic hH t i j]
  have hm := ((radial_eval i).add (radial_eval j)).div_const 2
  calc
    _ ≤ ∫ z : V n,(radial (z i)+radial (z j))/2 ∂vectorCN n := by
      apply norm_integral_le_of_norm_le hm
      filter_upwards with z
      simp only [norm_mul,wave_norm,mul_one,norm_star,radial,Pi.add_apply]
      nlinarith [sq_nonneg (‖z i‖-‖z j‖)]
    _ = 1 := by rw [integral_div,integral_add (radial_eval i) (radial_eval j),mean_radial,mean_radial];norm_num
noncomputable def frequency {n} (a : ℝ) (u : ℂ) (Q : M n) (i j : Fin n) (t : ℝ) :=
    (Real.exp (-a*t):ℂ)*wave (t*u.re)*spectralEntry (realMatrix_hermitian (u • Q)) t i j
lemma frequency_bound {n} (a : ℝ) (u : ℂ) (Q : M n) (i j : Fin n) (t : ℝ) :
    ‖frequency a u Q i j t‖≤Real.exp (-a*t) := by
  unfold frequency
  simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (spectral_bound _ _ _ _)
lemma frequency_meas {n} (a : ℝ) (Q : M n) (i j : Fin n) : Measurable (fun p : Circle × ℝ => frequency a (p.1:ℂ) Q i j p.2) := by
  have hu : Measurable (fun p : Circle × ℝ => (p.1:ℂ)) := circle_coe_meas.comp measurable_fst
  let f := fun (p : Circle × ℝ) (z : V n) => z i*star (z j)*wave (p.2*((p.1:ℂ)*quad Q z).re)
  have hF : Measurable (Function.uncurry f) := by
    have hq : Measurable (fun p : (Circle × ℝ) × V n => quad Q p.2) := (quad_meas Q).comp measurable_snd
    have hv : Measurable (fun p : (Circle × ℝ) × V n => (p.1.1:ℂ)) := hu.comp measurable_fst
    dsimp [f,Function.uncurry,wave];fun_prop
  have hs : Measurable (fun p : Circle × ℝ => ∫ z,f p z ∂vectorCN n) :=
    hF.stronglyMeasurable.integral_prod_right.measurable
  have cross (p : Circle × ℝ) : spectralEntry (realMatrix_hermitian ((p.1:ℂ) • Q)) p.2 i j=∫ z,f p z ∂vectorCN n := by
    simp only [←spectral_characteristic,realMatrix_quad,Complex.ofReal_re,quad_complex_scale,f]
  simp only [frequency,cross]
  apply Measurable.mul _ hs
  unfold wave;fun_prop
noncomputable def truncated {n} (a T : ℝ) (Q : M n) (i j : Fin n) : ℂ :=
  ∫ u : Circle, -Complex.I*(u:ℂ) * ∫ t in Ioc 0 T,frequency a (u:ℂ) Q i j t ∂volume ∂angles
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393
lemma exponential_tail {a : ℝ} (ha : 0<a) (T : ℝ) :
    (∫ t in Ioi T,Real.exp (-a*t))=Real.exp (-a*T)/a := by
  rw [integral_exp_mul_Ioi (by linarith) T,neg_div_neg_eq]
lemma frequency_integrable {n} {a : ℝ} (ha : 0<a) (u : Circle) (Q : M n) (i j : Fin n) (T : ℝ) :
    IntegrableOn (frequency a (u:ℂ) Q i j) (Ioi T) := by
  apply (integrableOn_exp_mul_Ioi (a:= -a) (by linarith) T).mono'
  · exact ((frequency_meas a Q i j).comp measurable_prodMk_left).aestronglyMeasurable
  · exact ae_of_all _ fun t => frequency_bound _ _ _ _ _ _
lemma angular_integrable {n} {a : ℝ} (ha : 0<a) (Q : M n) (i j : Fin n) {s : Set ℝ}
    (hs : s⊆Ioi 0) :
    Integrable (fun u : Circle => -Complex.I*(u:ℂ)*∫ t in s,frequency a (u:ℂ) Q i j t) angles := by
  apply (integrable_const a⁻¹).mono'
  · apply Measurable.aestronglyMeasurable
    have h := (frequency_meas a Q i j).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict s)
    have hcoe := circle_coe_meas
    exact (measurable_const.mul hcoe).mul h.measurable
  · filter_upwards with u
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,Circle.norm_coe,one_mul,one_mul]
    have htime := integrableOn_exp_mul_Ioi (a:= -a) (by linarith) 0
    calc
      _ ≤ ∫ t in s,Real.exp (-a*t) := norm_integral_le_of_norm_le (htime.mono_set hs) (ae_of_all _ fun t => frequency_bound _ _ _ _ _ t)
      _ ≤ ∫ t in Ioi 0,Real.exp (-a*t) := setIntegral_mono_set htime (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ hs)
      _ = _ := by rw [exponential_tail ha];simp

theorem finite_frequency_error {n} {a T : ℝ} (ha : 0<a) (hT : 0≤T) (Q : M n) (i j : Fin n) :
    ‖determinantQuadrature a Q i j-truncated a T Q i j‖ ≤ Real.exp (-a*T)/a := by
  let f := fun (u : Circle) (t : ℝ) => frequency a (u:ℂ) Q i j t
  have split (u : Circle) : (∫ t in Ioi 0,f u t)-(∫ t in Ioc 0 T,f u t)=∫ t in Ioi T,f u t := by
    have h := frequency_integrable ha u Q i j 0
    rw [←Ioc_union_Ioi_eq_Ioi hT,setIntegral_union (by exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy) measurableSet_Ioi (h.mono_set (fun _ hx => hx.1)) (frequency_integrable ha u Q i j T),add_sub_cancel_left]
  rw [quadrature_eq]
  change ‖(∫ u : Circle,-Complex.I*(u:ℂ)*(∫ t in Ioi 0,f u t) ∂angles) -
          (∫ u : Circle,-Complex.I*(u:ℂ)*(∫ t in Ioc 0 T,f u t) ∂angles)‖≤_
  rw [←integral_sub (angular_integrable ha Q i j (Subset.rfl)) (angular_integrable ha Q i j (fun _ hx => hx.1))]
  have H := norm_integral_le_of_norm_le_const (μ:=angles) (f:=fun u : Circle =>
      -Complex.I*(u:ℂ)*(∫ t in Ioi 0,f u t) - (-Complex.I*(u:ℂ))*(∫ t in Ioc 0 T,f u t)) (C:=Real.exp (-a*T)/a) (by
    filter_upwards with u
    rw [←mul_sub,split,norm_mul,norm_mul,norm_neg,Complex.norm_I,Circle.norm_coe,one_mul,one_mul,←exponential_tail ha T]
    exact norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi (a:= -a) (by linarith) T) (ae_of_all _ fun t => frequency_bound _ _ _ _ _ t))
  simpa using H
end ComplexRatio
end

section
open MeasureTheory Set
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393

/-- A finite angular and frequency integral approximates each entry. Its
moment constant is finite by `weighted_inverse` for the stated exponents. -/
theorem finite_rule {n} {Q : M n} (hQ : ¬Q.IsHermitian) (i j : Fin n)
    {α a T : ℝ} (hα : 0<α) (hα1 : α<1) (ha : 0<a) (hT : 0≤T) :
    ‖truncated a T Q i j - ∫ z,entry Q i j z ∂vectorCN n‖ ≤
    Real.exp (-a*T)/a + a^α * ∫ z : V n, ‖z i*star (z j)‖*‖1+quad Q z‖^(-(1+α)) ∂vectorCN n := by
  calc
    _ ≤ ‖truncated a T Q i j-determinantQuadrature a Q i j‖ +
        ‖determinantQuadrature a Q i j-∫ z,entry Q i j z ∂vectorCN n‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (by rw [norm_sub_rev];exact finite_frequency_error ha hT Q i j)
      (quadrature_rate hQ i j hα hα1 ha)

lemma balanced_cutoff {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    0≤2*Real.log a⁻¹/a ∧ Real.exp (-a*(2*Real.log a⁻¹/a))/a=a := by
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_inv₀ ha).mpr ha1))) ha.le
  · have h : -a*(2*Real.log a⁻¹/a)=Real.log a+Real.log a := by rw [Real.log_inv];field_simp;ring
    rw [h,Real.exp_add,Real.exp_log ha];field_simp
end ComplexRatio
end

#print axioms ComplexRatio.exact_error

#print axioms ComplexRatio.weighted_inverse

#print axioms ComplexRatio.quadrature_rate

#print axioms ComplexRatio.finite_frequency_error

#print axioms ComplexRatio.finite_rule

#print axioms ComplexRatio.balanced_cutoff
