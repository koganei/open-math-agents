import Mathlib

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

#print axioms OMA.solution
