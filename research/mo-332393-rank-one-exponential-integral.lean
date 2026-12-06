import «mo-332393-finite-quadrature-error-bounds»
/-!
# Closed exponential-integral formula for a positive rank-one Gaussian denominator

For a unit vector u and Q=b uu* with b>0, define B=exp(1/b) E₁(1/b)/b.
Then E[zz*/(1+z*Qz)] = B I + ((1-B)/b-B) uu*. The proof also gives
unitary equivariance for integrable non-Hermitian input. The sole import
is the finite-quadrature certificate in this same research directory.
-/

open MeasureTheory Set
open scoped Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393

/-- The exponential integral E₁(x), written after translating its defining ray by x. -/
noncomputable def exponentialIntegralOne (x : ℝ) : ℝ :=
  Real.exp (-x) * ∫ t in Ioi (0:ℝ), Real.exp (-t)/(x+t)

noncomputable def rankFactor (b : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ),Real.exp (-t)*(1+b*t)⁻¹

theorem rankFactor_E1 {b : ℝ} (hb : 0<b) :
    rankFactor b=Real.exp b⁻¹ * exponentialIntegralOne b⁻¹ / b := by
  unfold rankFactor exponentialIntegralOne
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0<t := ht
  field_simp [ne_of_gt hb,ne_of_gt (show 0<b⁻¹+t by positivity),ne_of_gt (show 0<1+b*t by positivity)]

noncomputable def rankSpectrum {n} (k : Fin n) (b : ℝ) (i : Fin n) := if i=k then b else 0

lemma rank_product {n} (k : Fin n) (b t : ℝ) :
    (∏ j,(1+t*rankSpectrum k b j)⁻¹)=(1+t*b)⁻¹ := by
  classical
  have h (j : Fin n) : (1+t*rankSpectrum k b j)⁻¹=(if j=k then (1+t*b)⁻¹ else 1) := by
    by_cases hh : j=k <;> simp [rankSpectrum,hh]
  simp_rw [h];simp

lemma rank_factor_mean {n} (k : Fin n) {b : ℝ} :
    (∫ z : V n,(1+b*radial (z k))⁻¹ ∂vectorCN n)=rankFactor b := by
  let f := fun x : ℂ => (1+b*radial x)⁻¹
  have hf : Measurable f := by dsimp [f];have h := radial_meas;fun_prop
  have hm := measurePreserving_eval (fun _ : Fin n => standardCN) k
  have hmap : (vectorCN n).map (fun z : V n => z k)=standardCN := hm.map_eq
  change (∫ z,f (z k) ∂vectorCN n)=_
  rw [←integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable,hmap]
  exact integrate_radial (fun x => (1+b*x)⁻¹) (by fun_prop)

theorem rank_one_value {n} (k : Fin n) {b : ℝ} (hb : 0<b) (i j : Fin n) :
    (∫ z,entry (diag (rankSpectrum k b)) i j z ∂vectorCN n)=
    if i≠j then 0 else if i=k then (((1-rankFactor b)/b:ℝ):ℂ) else (rankFactor b:ℂ) := by
  classical
  split_ifs with hij hik
  · exact off_diagonal _ hij
  · subst i;have he : k=j := not_ne_iff.mp hij;subst j
    have energy_eq (z : V n) : energy (rankSpectrum k b) z=b*radial (z k) := by
      simp [energy,rankSpectrum,ite_mul]
    have den (z : V n) : 0<1+b*radial (z k) := by unfold radial;positivity
    have kernel (z : V n) : radial (z k)/(1+energy (rankSpectrum k b) z)=
        (1-(1+b*radial (z k))⁻¹)/b := by
      rw [energy_eq,eq_div_iff hb.ne',div_eq_mul_inv];linear_combination mul_inv_cancel₀ (den z).ne'
    have hi : Integrable (fun z : V n => (1+b*radial (z k))⁻¹) (vectorCN n) := by
      apply (integrable_const (1:ℝ)).mono'
      · apply Measurable.aestronglyMeasurable;have hm : Measurable (fun z : V n => radial (z k)) := radial_meas.comp (measurable_pi_apply k);fun_prop
      · filter_upwards with z
        rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (den z))]
        exact (inv_le_one₀ (den z)).mpr (by have hn : 0≤b*radial (z k) := mul_nonneg hb.le (sq_nonneg _);linarith)
    simp_rw [entry_self,kernel]
    rw [integral_complex_ofReal,integral_div,integral_sub (integrable_const _) hi,rank_factor_mean,integral_const,probReal_univ,one_smul]
  · have he : i=j := not_ne_iff.mp hij;subst j
    rw [diagonal (by intro x;by_cases h : x=k <;> simp [rankSpectrum,h,hb.le])]
    simp_rw [rank_product]
    simp [rankSpectrum,hik,rankFactor,mul_comm]

/-- Unitary equivariance as a covariance matrix, also for integrable non-Hermitian Q. -/
theorem change_basis {n} (Q : M n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    {R : M n} (hR : (U:M n)ᴴ*Q*(U:M n)=R)
    (h : ∀ k m, Integrable (entry R k m) (vectorCN n)) (i j : Fin n) :
    (∫ z,entry Q i j z ∂vectorCN n)=
      ∑ k,∑ m,((U:M n) i k*star ((U:M n) j m))*(∫ z,entry R k m z ∂vectorCN n) := by
  classical
  let F := fun (k m : Fin n) (z : V n) => ((U:M n) i k*star ((U:M n) j m)) * entry R k m z
  have hF (k m : Fin n) : Integrable (F k m) (vectorCN n) := (h k m).const_mul _
  have hg : Measurable (entry Q i j) := by unfold entry;fun_prop
  have hp := uniform_unitary U
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable]
  rw [hp.map_eq]
  have expand (z : V n) : entry Q i j ((U:M n)*ᵥz)=∑ k,∑ m,F k m z := by
    change ((U:M n)*ᵥz) i * star (((U:M n)*ᵥz) j)/(1+quad Q ((U:M n)*ᵥz))=_
    rw [quad_change,hR,div_eq_mul_inv]
    simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro m _
    change _ = _*(z k*star (z m)/(1+quad R z));ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun m _ => hF k m))]
  simp_rw [integral_finsetSum _ (fun m _ => hF _ m)]
  simp only [F,integral_const_mul]

/-- The rank-one formula in an arbitrary orthonormal basis. -/
theorem rotated_rank_one {n} (Q : M n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (k : Fin n) {b : ℝ} (hb : 0<b)
    (hR : (U:M n)ᴴ*Q*(U:M n)=diag (rankSpectrum k b)) (i j : Fin n) :
    (∫ z,entry Q i j z ∂vectorCN n)=
      ∑ m,((U:M n) i m*star ((U:M n) j m)) *
        (if m=k then (((1-rankFactor b)/b:ℝ):ℂ) else (rankFactor b:ℂ)) := by
  have hnon (x : Fin n) : 0≤rankSpectrum k b x := by by_cases h : x=k <;> simp [rankSpectrum,h,hb.le]
  rw [change_basis Q U hR (entry_integrable hnon)]
  simp_rw [rank_one_value k hb]
  apply Finset.sum_congr rfl;intro m _
  rw [Finset.sum_eq_single m]
  · simp
  · intro l _ hl;simp [Ne.symm hl]
  · simp


/-- In coordinates, B I + ((1-B)/b - B) u u*, where u is column k of U
and B = exp(1/b) E₁(1/b)/b. -/
theorem rank_one_projector {n} (Q : M n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (k : Fin n) {b : ℝ} (hb : 0<b)
    (hR : (U:M n)ᴴ*Q*(U:M n)=diag (rankSpectrum k b)) (i j : Fin n) :
    (∫ z,entry Q i j z ∂vectorCN n)=
      (1 : M n) i j*(rankFactor b:ℂ)+
        ((U:M n) i k*star ((U:M n) j k))*((((1-rankFactor b)/b:ℝ):ℂ)-(rankFactor b:ℂ)) := by
  classical
  let c := fun m => (U:M n) i m*star ((U:M n) j m)
  let A : ℂ := ((1-rankFactor b)/b:ℝ)
  let B : ℂ := rankFactor b
  have hu : (∑ m,c m)=(1 : M n) i j :=
    congrArg (fun M : ComplexRatio.M n => M i j) U.2.2
  rw [rotated_rank_one Q U k hb hR i j]
  change (∑ m,c m*(if m=k then A else B))=_ 
  have rew (m : Fin n) : c m*(if m=k then A else B)=c m*B+(if m=k then c m*(A-B) else 0) := by
    by_cases h : m=k <;> simp [h] <;> ring
  simp_rw [rew];rw [Finset.sum_add_distrib,←Finset.sum_mul,hu]
  simp [c,A,B]


end ComplexRatio
#print axioms ComplexRatio.rank_one_value
#print axioms ComplexRatio.rankFactor_E1

#print axioms ComplexRatio.rotated_rank_one

#print axioms ComplexRatio.rank_one_projector
