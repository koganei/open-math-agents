import «mo-332393-finite-quadrature-error-bounds»

/-!
# Sharp positive-semidefinite regularization error for MO 332393

For every positive semidefinite Q, the maximum possible entrywise bias is
a / sqrt(1+a²). The zero matrix attains equality at each diagonal entry.
The finite frequency cutoff adds at most exp(-aT)/a. Consequently the
single choice a = ε/2, T = 2 log(1/a)/a yields accuracy ε uniformly in
Q and the dimension (before any mesh discretization).
The imported certificate is in the same directory; compile it first.
-/
open MeasureTheory Set
open scoped ENNReal Matrix ComplexOrder
namespace ComplexRatio
open OMA.S_mo_332393

lemma denominator_ge_one {n} {Q : M n} (hQ : Q.PosSemidef) (z : V n) : 1≤‖1+quad Q z‖ := by
  have hg : 0≤(quad Q z).re := hQ.re_dotProduct_nonneg z
  calc
    1 ≤ (1+quad Q z).re := by simp;exact hg
    _ ≤ |(1+quad Q z).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _

lemma bias_away {a : ℝ} (ha : 0<a) {w : ℂ} (hw : 1≤‖w‖) :
    ‖reg a w-w⁻¹‖ ≤ a/Real.sqrt (a^2+1) := by
  have hp : 0<‖w‖ := lt_of_lt_of_le zero_lt_one hw
  have hd : 0<Real.sqrt (a^2+1) := Real.sqrt_pos.mpr (by positivity)
  rw [exact_error ha (norm_pos_iff.mp hp)]
  calc
    _ ≤ 1*(a/Real.sqrt (a^2+‖w‖^2)) := by
      apply mul_le_mul_of_nonneg_right ((inv_le_one₀ hp).mpr hw);positivity
    _ ≤ _ := by
      rw [one_mul]
      exact div_le_div_of_nonneg_left ha.le hd (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖w‖-1)]))

/-- Exact worst-case entrywise regularization bias on the entire PSD cone. -/
theorem positive_bias {n} {Q : M n} (hQ : Q.PosSemidef) (i j : Fin n) {a : ℝ} (ha : 0<a) :
    ‖determinantQuadrature a Q i j - ∫ z,entry Q i j z ∂vectorCN n‖ ≤ a/Real.sqrt (a^2+1) := by
  let b := a/Real.sqrt (a^2+1)
  have hb0 : 0≤b := by dsimp [b];positivity
  have h := (existence_iff Q).2 (Or.inr hQ) i j
  let g := fun z : V n => (radial (z i)+radial (z j))/2
  have hg : Integrable g (vectorCN n) := ((radial_eval i).add (radial_eval j)).div_const 2
  have mean : (∫ z,g z ∂vectorCN n)=1 := by
    dsimp [g];rw [integral_div,integral_add (radial_eval i) (radial_eval j),mean_radial,mean_radial];norm_num
  rw [quadrature_eq,←angular_answer ha,←integral_sub (integrable_regular_entry ha Q i j h) h]
  calc
    _ ≤ ∫ z,b*g z ∂vectorCN n := by
      apply norm_integral_le_of_norm_le (hg.const_mul b)
      filter_upwards with z
      change ‖(z i*star (z j))*reg a (1+quad Q z)-(z i*star (z j))/(1+quad Q z)‖≤_
      rw [div_eq_mul_inv,←mul_sub,norm_mul]
      have hb' := bias_away ha (denominator_ge_one hQ z)
      calc
        _ ≤ ‖z i*star (z j)‖*b := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
        _ ≤ g z*b := by
          apply mul_le_mul_of_nonneg_right _ hb0
          simp only [g,radial,norm_mul,norm_star];nlinarith [sq_nonneg (‖z i‖-‖z j‖)]
        _ = _ := mul_comm _ _
    _ = _ := by rw [integral_const_mul,mean,mul_one]

theorem positive_finite_rule {n} {Q : M n} (hQ : Q.PosSemidef) (i j : Fin n)
    {a T : ℝ} (ha : 0<a) (hT : 0≤T) :
    ‖truncated a T Q i j - ∫ z,entry Q i j z ∂vectorCN n‖ ≤ Real.exp (-a*T)/a+a/Real.sqrt (a^2+1) := by
  calc
    _ ≤ ‖truncated a T Q i j-determinantQuadrature a Q i j‖ +
        ‖determinantQuadrature a Q i j-∫ z,entry Q i j z ∂vectorCN n‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (by rw [norm_sub_rev];exact finite_frequency_error ha hT Q i j) (positive_bias hQ i j ha)

/-- Every diagonal entry at Q=0 attains the PSD bound. -/
theorem zero_attains_positive_bias {n} (i : Fin n) {a : ℝ} (ha : 0<a) :
    ‖determinantQuadrature a (0 : M n) i i - ∫ z,entry (0 : M n) i i z ∂vectorCN n‖ =
      a/Real.sqrt (a^2+1) := by
  have term (z : V n) : z i*star (z i)=(radial (z i):ℂ) := by
    simp [radial,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  have mean : (∫ z : V n,z i*star (z i) ∂vectorCN n)=1 := by
    simp_rw [term];rw [integral_complex_ofReal,mean_radial];norm_num
  have eq (z : V n) : entry (0 : M n) i i z=z i*star (z i) := by simp [entry]
  rw [quadrature_eq,←angular_answer ha]
  simp only [quad,Matrix.zero_mulVec,dotProduct_zero,add_zero,eq,integral_mul_const,mean,one_mul]
  simpa using exact_error ha (w:=1) one_ne_zero


theorem positive_tolerance {n} {Q : M n} (hQ : Q.PosSemidef) (i j : Fin n)
    {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    let a := ε/2
    ‖truncated a (2*Real.log a⁻¹/a) Q i j - ∫ z,entry Q i j z ∂vectorCN n‖ ≤ ε := by
  let a := ε/2
  have ha : 0<a := by dsimp [a];linarith
  have hc := balanced_cutoff ha (by dsimp [a];linarith)
  have bound := positive_finite_rule hQ i j ha hc.1
  rw [hc.2] at bound
  have h1 : 1≤Real.sqrt (a^2+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg a])
  have hh : a/Real.sqrt (a^2+1)≤a := div_le_self ha.le h1
  exact bound.trans (by dsimp [a] at *;linarith)

end ComplexRatio

#print axioms ComplexRatio.positive_bias
#print axioms ComplexRatio.zero_attains_positive_bias
#print axioms ComplexRatio.positive_tolerance
