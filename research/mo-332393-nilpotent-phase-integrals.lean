import «mo-332393-finite-quadrature-error-bounds»
/-!
# Conditional Fourier coefficients for a nilpotent Gaussian quadratic form

For Q = c e₁ e₂*, hold the radii fixed and write conj(z₁)z₂ = r u with
u uniform on the unit circle. The three means below give the matrix
entries on either side of the threshold |c| r = 1. Combining them with
the independent exponential radial laws gives the Bessel formula in
mo-332393-nilpotent-bessel-formula.py in the same directory.
-/
open MeasureTheory
open scoped ComplexConjugate
namespace ComplexRatio

lemma plus_mean (b : ℂ) (hb : ‖b‖<1) :
    (∫ u : Circle,(1+b*(u:ℂ))⁻¹ ∂angles)=1 := by
  simpa [neg_mul] using geometric_int (-b) (by simpa using hb)
lemma plus_integrable (b : ℂ) (hb : ‖b‖<1) :
    Integrable (fun u : Circle => (1+b*(u:ℂ))⁻¹) angles := by
  simpa [neg_mul] using geometric_integrable (-b) (by simpa using hb)

lemma exterior_kernel (b : ℂ) (hb : 1<‖b‖) (u : Circle) :
    (1+b*(u:ℂ))⁻¹=1-(1+b⁻¹*((u⁻¹:Circle):ℂ))⁻¹ := by
  have hb0 : b≠0 := norm_pos_iff.mp (by linarith)
  have hu : (u:ℂ)≠0 := by have h := Circle.norm_coe u;intro H;rw [H,norm_zero] at h;norm_num at h
  have hne : 1+b*(u:ℂ)≠0 := by
    intro h;have he : b*(u:ℂ)= -1 := by linear_combination h
    have hh := congrArg norm he;simp [Circle.norm_coe] at hh;linarith
  rw [Circle.coe_inv];field_simp [hb0,hu,hne]
  linear_combination (b*(u:ℂ))*(mul_inv_cancel₀ hne)

theorem exterior_mean (b : ℂ) (hb : 1<‖b‖) :
    (∫ u : Circle,(1+b*(u:ℂ))⁻¹ ∂angles)=0 := by
  let f := fun u : Circle => (1+b⁻¹*(u:ℂ))⁻¹
  have hs : ‖b⁻¹‖<1 := by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr hb
  have hg : Integrable f angles := plus_integrable b⁻¹ hs
  simp_rw [exterior_kernel b hb]
  change (∫ u : Circle,1-f u⁻¹ ∂angles)=0
  rw [integral_sub (integrable_const _) hg.comp_inv,integral_inv_eq_self,integral_const,probReal_univ,one_smul]
  have hf : (∫ u,f u ∂angles)=1 := plus_mean b⁻¹ hs
  simp [hf]
theorem phase_means (b : ℂ) (hb : b≠0) (hc : ‖b‖≠1) :
    let f := fun u : Circle => (1+b*(u:ℂ))⁻¹
    let m : ℂ := if ‖b‖<1 then 1 else 0
    (∫ u,f u ∂angles)=m ∧
    (∫ u : Circle,(u:ℂ)*f u ∂angles)=(1-m)/b ∧
    (∫ u : Circle,((u⁻¹:Circle):ℂ)*f u ∂angles)= -b*m := by
  let f := fun u : Circle => (1+b*(u:ℂ))⁻¹
  let m : ℂ := if ‖b‖<1 then 1 else 0
  have result : (∫ u,f u ∂angles)=m := by
    by_cases h : ‖b‖<1
    · simpa [m,h,f] using plus_mean b h
    · simpa [m,h,f] using exterior_mean b (lt_of_le_of_ne (le_of_not_gt h) hc.symm)
  have hi : Integrable f angles := by
    by_cases h : ‖b‖<1
    · exact plus_integrable b h
    · have hh := lt_of_le_of_ne (le_of_not_gt h) hc.symm
      have hbi : ‖b⁻¹‖<1 := by rw [norm_inv];exact (inv_lt_one₀ (by linarith)).mpr hh
      have hh' := (plus_integrable b⁻¹ hbi).comp_inv
      simp [f,exterior_kernel b hh]
      exact (integrable_const _).sub hh'
  have hn (u : Circle) : 1+b*(u:ℂ)≠0 := by
    intro H;have he : b*(u:ℂ)= -1 := by linear_combination H
    have hh := congrArg norm he;simp [Circle.norm_coe] at hh;exact hc hh
  have unit (u : Circle) : (u:ℂ)≠0 := by
    intro h;have he := Circle.norm_coe u;rw [h,norm_zero] at he;norm_num at he
  have pos (u : Circle) : (u:ℂ)*f u=(1-f u)/b := by
    rw [eq_div_iff hb];dsimp [f];linear_combination mul_inv_cancel₀ (hn u)
  have neg (u : Circle) : ((u⁻¹:Circle):ℂ)*f u=((u⁻¹:Circle):ℂ)-b*f u := by
    dsimp [f]
    apply (mul_right_inj' (unit u)).mp
    rw [←mul_assoc,mul_inv_cancel₀ (unit u),one_mul,mul_sub,mul_inv_cancel₀ (unit u)]
    linear_combination mul_inv_cancel₀ (hn u)
  have hid : Integrable (fun u : Circle => (u:ℂ)) angles :=
    (show Continuous (fun u : Circle => (u:ℂ)) from continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : (∫ u : Circle,(u:ℂ) ∂angles)=0 := by simpa using circle_power_zero (k:=1) (by decide)
  refine ⟨result,?_,?_⟩
  · change (∫ u : Circle,(u:ℂ)*f u ∂angles)=_
    simp_rw [pos];rw [integral_div,integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,result]
  · change (∫ u : Circle,((u⁻¹:Circle):ℂ)*f u ∂angles)=_
    simp_rw [neg];rw [integral_sub hid.comp_inv (hi.const_mul b),integral_inv_eq_self (fun u : Circle => (u:ℂ)) angles,hu,integral_const_mul,result,zero_sub,neg_mul]


/-- For fixed radius r of s=conj(z₁)z₂, integrate the scalar,
upper and lower numerators over the remaining uniform angle. -/
theorem nilpotent_conditional (c : ℂ) (hc : c≠0) (r : ℝ) (hr : 0<r)
    (hne : ‖c‖*r≠1) :
    let s := fun u : Circle => (r:ℂ)*(u:ℂ)
    let f := fun u : Circle => (1+c*s u)⁻¹
    let inside := ‖c‖*r<1
    (∫ u,f u ∂angles)=(if inside then 1 else 0) ∧
    (∫ u,star (s u)*f u ∂angles)=(if inside then -c*(r:ℂ)^2 else 0) ∧
    (∫ u,s u*f u ∂angles)=(if inside then 0 else c⁻¹) := by
  let b := c*(r:ℂ)
  have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hn : ‖b‖=‖c‖*r := by simp [b,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have h := phase_means b (mul_ne_zero hc hr0) (by rwa [hn])
  dsimp only at h ⊢
  have arg (u : Circle) : c*((r:ℂ)*(u:ℂ))=b*(u:ℂ) := by dsimp [b];ring
  simp_rw [arg]
  rw [hn] at h
  refine ⟨h.1,?_,?_⟩
  · have eq (u : Circle) : star ((r:ℂ)*(u:ℂ))*(1+b*(u:ℂ))⁻¹ =
        (r:ℂ)*(((u⁻¹:Circle):ℂ)*(1+b*(u:ℂ))⁻¹) := by
      rw [Circle.coe_inv_eq_conj];simp [star_mul,mul_comm,mul_left_comm,mul_assoc]
    simp_rw [eq,integral_const_mul,h.2.2]
    by_cases hh : ‖c‖*r<1 <;> simp [hh,b] <;> ring
  · simp_rw [mul_assoc,integral_const_mul,h.2.1]
    by_cases hh : ‖c‖*r<1 <;> simp [hh,b] <;> field_simp


end ComplexRatio
#print axioms ComplexRatio.exterior_mean

#print axioms ComplexRatio.phase_means

#print axioms ComplexRatio.nilpotent_conditional
