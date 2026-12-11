import OMAStatements.S_mo_208020

open MeasureTheory Filter Set OMA.S_mo_208020
open scoped Matrix.Norms.Operator NNReal ENNReal

namespace OMA.R_mo_208020_R1

private theorem dimension_bounds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let m := ⌊(n : ℝ) / Real.logb 2 n⌋₊ + 1
      0 < (n : ℝ) ∧ (m : ℝ) * Real.log 2 ≤ ε * n ∧
        (Real.log 2 / 2) * n ≤ (m : ℝ) * Real.log m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * Real.log 2 ^ 2 / ε)
  have hsqrt := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def hlog2
  have hsqrt' := tendsto_natCast_atTop_atTop.eventually hsqrt
  filter_upwards [eventually_ge_atTop 2, hlarge, hsqrt',
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.log 2 / ε)] with n hn hL hS hN
  dsimp
  let x := (n : ℝ) / Real.logb 2 n
  let m := ⌊x⌋₊ + 1
  change 0 < (n : ℝ) ∧ (m : ℝ) * Real.log 2 ≤ ε * n ∧
    (Real.log 2 / 2) * n ≤ (m : ℝ) * Real.log m
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hL₀ : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hb₀ : 0 < Real.logb 2 n := div_pos hL₀ hlog2
  have hx₀ : 0 ≤ x := (div_pos hn₀ hb₀).le
  have hmx : (m : ℝ) ≤ x + 1 := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using add_le_add (Nat.floor_le hx₀) (le_refl (1 : ℝ))
  have hxm : x ≤ (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have heq : x * Real.log (n : ℝ) = n * Real.log 2 := by
    dsimp [x]
    rw [Real.logb]
    field_simp
  have hεL : 2 * Real.log 2 ^ 2 ≤ ε * Real.log (n : ℝ) := by
    simpa only [mul_comm, Function.comp_apply] using (div_le_iff₀ hε).mp hL
  have hx : x * Real.log 2 ≤ ε * n / 2 := by
    apply (le_of_mul_le_mul_right _ hL₀)
    rw [mul_right_comm, heq]
    nlinarith [mul_le_mul_of_nonneg_right hεL hn₀.le]
  have hεN : 2 * Real.log 2 ≤ ε * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hN
  have hmsq : Real.sqrt n ≤ (m : ℝ) := by
    have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt n := (Real.sqrt_eq_rpow _).symm
    rw [Real.norm_of_nonneg hL₀.le, Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _), hhalf] at hS
    apply le_trans _ hxm
    apply (le_of_mul_le_mul_right _ hL₀)
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg n), Real.sq_sqrt hn₀.le]
  have hs₀ : 0 < Real.sqrt n := Real.sqrt_pos.2 hn₀
  have hlm : Real.log (n : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log hs₀ hmsq
    rwa [Real.log_sqrt hn₀.le] at h
  refine ⟨hn₀, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hmx hlog2.le
    nlinarith
  · calc
      Real.log 2 / 2 * (n : ℝ) = x * (Real.log (n : ℝ) / 2) := by linarith [heq]
      _ ≤ (m : ℝ) * Real.log m := mul_le_mul hxm hlm (by positivity) (by positivity)

private theorem combine_exponents (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌊(n : ℝ) / Real.logb 2 n⌋₊ + 1
      (2 : ℝ) ^ m * (Real.exp (-δ * m * Real.log m) + (1 - η) ^ n) ≤
        (2 : ℝ) ^ (-(n : ℝ) / c) := by
  let β := min (δ * (Real.log 2 / 2)) (-Real.log (1 - η))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : 0 < 1 - η := by linarith
  have hβ : 0 < β := lt_min (by positivity) (neg_pos.mpr (Real.log_neg hbase (by linarith)))
  let c := max 1 (4 * Real.log 2 / β)
  refine ⟨c, le_max_left _ _, ?_⟩
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hc' : Real.log 2 / c ≤ β / 4 := by
    have h := (div_le_iff₀ hβ).mp (le_max_right (1 : ℝ) (4 * Real.log 2 / β))
    exact (div_le_iff₀ hc).mpr (by linarith)
  filter_upwards [dimension_bounds (β / 2) (by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * Real.log 2 / β)] with n hn hN
  dsimp only at hn ⊢
  obtain ⟨hn₀, hm, hmlog⟩ := hn
  let m := ⌊(n : ℝ) / Real.logb 2 n⌋₊ + 1
  change (2 : ℝ) ^ m * (Real.exp (-δ * m * Real.log m) + (1 - η) ^ n) ≤ _
  have h1 : Real.exp (-δ * m * Real.log m) ≤ Real.exp (-β * n) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hmlog hδ.le
    have hb := mul_le_mul_of_nonneg_right (min_le_left (δ * (Real.log 2 / 2)) (-Real.log (1 - η))) hn₀.le
    calc
      -δ * (m : ℝ) * Real.log m = -(δ * ((m : ℝ) * Real.log m)) := by ring
      _ ≤ -β * n := by linarith only [h, hb]
  have h2' : (1 - η) ^ n ≤ Real.exp (-β * n) := by
    rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_right (min_le_right (δ * (Real.log 2 / 2)) (-Real.log (1 - η))) hn₀.le
    nlinarith only [hb]
  have hN' : 4 * Real.log 2 ≤ β * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hβ).mp hN
  calc
    (2 : ℝ) ^ m * (Real.exp (-δ * m * Real.log m) + (1 - η) ^ n)
        ≤ 2 ^ m * (2 * Real.exp (-β * n)) := by gcongr; linarith [h1, h2']
    _ = Real.exp ((m : ℝ) * Real.log 2 + Real.log 2 - β * n) := by
      have hpow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      calc
        _ = Real.exp ((m : ℝ) * Real.log 2) * Real.exp (Real.log 2) * Real.exp (-β * n) := by
          rw [hpow, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_assoc]
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 2 ^ (-(n : ℝ) / c) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_right hc' hn₀.le
      rw [neg_div, mul_neg]
      have h' : Real.log 2 * ((n : ℝ) / c) = Real.log 2 / c * n := by ring
      rw [h']
      linarith only [hm, hN', hb]

private theorem substochastic_trace_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1) :
    let M := A.map Complex.ofReal
    let ρ := spectralRadius ℂ M
    ρ ≤ 1 ∧ ∀ n : ℕ, ‖Matrix.trace (M ^ n)‖ ≤ (Fintype.card ι : ℝ) * ρ.toReal ^ n := by
  classical
  let M := A.map Complex.ofReal
  let ρ := spectralRadius ℂ M
  change ρ ≤ 1 ∧ ∀ n : ℕ, ‖Matrix.trace (M ^ n)‖ ≤ (Fintype.card ι : ℝ) * ρ.toReal ^ n
  have hnorm : ‖M‖₊ ≤ 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ?_
    change ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (1 : ℝ)
    simpa only [NNReal.coe_sum, coe_nnnorm, M, Matrix.map_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hA i _)] using hrow i
  have hρ : ρ ≤ 1 := by
    by_cases h : Nonempty ι
    · exact (spectrum.spectralRadius_le_nnnorm M).trans (by exact_mod_cast hnorm)
    · have : IsEmpty ι := not_nonempty_iff.mp h
      simp [ρ]
  refine ⟨hρ, fun n => ?_⟩
  rcases n with _ | n
  · simp
  let roots := (Matrix.charpoly (M ^ (n + 1))).roots
  have hcard : roots.card = Fintype.card ι := by
    dsimp [roots]
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hradius (z : ℂ) (hz : z ∈ roots) : ‖z‖ ≤ ρ.toReal ^ (n + 1) := by
    have hz' : z ∈ spectrum ℂ (M ^ (n + 1)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
    rw [spectrum.map_pow_of_pos M (Nat.succ_pos n)] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw' : (‖w‖₊ : ENNReal) ≤ ρ := le_iSup₂_of_le w hw le_rfl
    have hw'' : ‖w‖ ≤ ρ.toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hρ) hw'
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) hw'' _
  calc
    ‖Matrix.trace (M ^ (n + 1))‖ = ‖roots.sum‖ := by rw [Matrix.trace_eq_sum_roots_charpoly]
    _ ≤ (roots.map norm).sum := norm_multiset_sum_le _
    _ ≤ (Fintype.card ι : ℝ) * ρ.toReal ^ (n + 1) := by
      simpa only [Multiset.card_map, hcard, nsmul_eq_mul] using
        (roots.map norm).sum_le_card_nsmul (ρ.toReal ^ (n + 1)) (by
          intro r hr
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
          exact hradius z hz)

private noncomputable def character (x : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ))

private theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  simp only [character, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

private theorem integral_character (z : ℤ) :
    (∫ t : unitInterval, character ((t : ℝ) * z)) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [hz, character]
  have hc : (2 : ℂ) * Real.pi * Complex.I * z ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hz)
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I z
  simp only [if_neg hz, character, Complex.ofReal_mul, Complex.ofReal_intCast]
  calc
    _ = ∫ t : unitInterval, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * z) * (t : ℝ)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      congr 1
      ring
    _ = ∫ t in Icc (0 : ℝ) 1, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * z) * t) :=
      unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
        (fun u : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * z) * u))
    _ = 0 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_exp_mul_complex hc]
      simp [hexp]

private theorem integral_character_box {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    (∫ t : ι → unitInterval, character (∑ i, (t i : ℝ) * z i)) =
      if ∀ i, z i = 0 then 1 else 0 := by
  classical
  have h := integral_fintype_prod_volume_eq_prod (fun i (t : unitInterval) => character ((t : ℝ) * z i))
  simp_rw [integral_character] at h
  refine (integral_congr_ae (g := fun t : ι → unitInterval => ∏ i, character ((t i : ℝ) * z i))
    (Filter.Eventually.of_forall fun t => character_sum _ _)).trans ?_
  rw [h]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem lazy_character (x : ℝ) :
    (∑ z : Fin 3, (if z = 0 then (1 / 2 : ℂ) else 1 / 4) * character (x * wval z)) =
      (Real.cos (Real.pi * x) ^ 2 : ℝ) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Fin.sum_univ_three]
  norm_num [wval, character, h20, h21]
  let y := Real.pi * x
  have hp : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * y : ℝ) : ℂ) * Complex.I := by
    dsimp [y]
    push_cast
    ring
  rw [hp, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have harg : (Real.pi : ℂ) * (x : ℂ) = (y : ℂ) := by simp [y]
  rw [harg]
  simp only [← Complex.ofReal_cos, Real.cos_two_mul]
  push_cast
  ring

private theorem dot_sum (n k : ℕ) (v : Fin n → Bool) (w : Fin n → Fin 3)
    (t : Fin (k + 1) → unitInterval) :
    (∑ i : Fin (k + 1), (t i : ℝ) * (C v w i : ℝ)) =
      ∑ j : Fin n, (∑ i : Fin (k + 1), (t i : ℝ) *
        (entV v ((i.val + j.val) % n) : ℝ)) * (wval (w j) : ℝ) := by
  simp only [C, Int.cast_sum, Int.cast_mul, ← Fin.sum_univ_eq_sum_range,
    entW, Fin.isLt, dif_pos, Fin.eta, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem lazy_dot_fourier (n k : ℕ) (v : Fin n → Bool) :
    (∑ w : Fin n → Fin 3, if ∀ i : Fin (k + 1), C v w i = 0 then weightW w else 0) =
      ∫ t : Fin (k + 1) → unitInterval, ∏ j : Fin n, Real.cos (Real.pi *
        ∑ i : Fin (k + 1), (t i : ℝ) * (entV v ((i.val + j.val) % n) : ℝ)) ^ 2 := by
  classical
  let G (w : Fin n → Fin 3) (t : Fin (k + 1) → unitInterval) :=
    (weightW w : ℂ) * character (∑ i : Fin (k + 1), (t i : ℝ) * (C v w i : ℝ))
  have hG (w) : Integrable (G w) := Continuous.integrable_of_hasCompactSupport (by
    unfold G character
    fun_prop) (HasCompactSupport.of_compactSpace _)
  have hprod (t : Fin (k + 1) → unitInterval) :
      (↑(∏ j : Fin n, Real.cos (Real.pi *
        ∑ i : Fin (k + 1), (t i : ℝ) * (entV v ((i.val + j.val) % n) : ℝ)) ^ 2) : ℂ) =
        ∑ w : Fin n → Fin 3, G w t := by
    rw [Complex.ofReal_prod]
    simp_rw [← lazy_character, Fintype.prod_sum, G, dot_sum, character_sum, weightW, Complex.ofReal_prod]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    split <;> norm_num [Complex.ofReal_div]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hprod, integral_finsetSum _ fun w _ => hG w, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [G, integral_const_mul, integral_character_box]
  split <;> simp_all

theorem cyclic_lazy_fourier :
    ∀ n k : ℕ, 0 < n →
      (∑ v : Fin n → Bool, ∑ w : Fin n → Fin 3,
          if ∀ i ≤ k, C v w i = 0 then (1 / 2 : ℝ) ^ n * weightW w else 0) =
        ∫ t : Fin (k + 1) → unitInterval, ∑ v : Fin n → Bool,
          ∏ j : Fin n, Real.cos (Real.pi * ∑ i : Fin (k + 1),
            (t i : ℝ) * (entV v ((i.val + j.val) % n) : ℝ)) ^ 2 / 2 := by
  intro n k _
  classical
  rw [integral_finsetSum _ fun v _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)]
  apply Finset.sum_congr rfl
  intro v _
  have hp (w : Fin n → Fin 3) : (∀ i ≤ k, C v w i = 0) ↔ ∀ i : Fin (k + 1), C v w i = 0 := by
    exact ⟨fun h i => h i (by omega), fun h i hi => h ⟨i, by omega⟩⟩
  simp_rw [hp, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [div_eq_mul_inv, ← inv_pow, mul_comm _ ((2 : ℝ)⁻¹ ^ n), ← one_div (2 : ℝ), integral_const_mul]
  rw [← lazy_dot_fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp_all

/-- The cyclic sign words give exactly the weighted closed walks in the window graph. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → ∀ t : Fin (k + 1) → unitInterval,
    let A : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℝ :=
      Matrix.of fun x y =>
        if ∀ i : Fin k, x i.succ = y i.castSucc then
          Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ)) ^ 2 / 2
        else 0
    (∑ v : Fin n → Bool, ∏ j : Fin n, Real.cos (Real.pi * ∑ i : Fin (k + 1),
      (t i : ℝ) * (entV v ((i.val + j.val) % n) : ℝ)) ^ 2 / 2) =
      ‖Matrix.trace ((A.map Complex.ofReal) ^ n)‖

/-- The exceptional frequencies for the normalized transfer matrix have small volume. -/
def H2 : Prop :=
  ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ η < 1 ∧ ∀ k : ℕ,
    let A (t : Fin (k + 1) → unitInterval) : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℝ :=
      Matrix.of fun x y =>
        if ∀ i : Fin k, x i.succ = y i.castSucc then
          Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ)) ^ 2 / 2
        else 0
    ∃ B : Set (Fin (k + 1) → unitInterval), MeasurableSet B ∧
      volume.real B ≤ Real.exp (-δ * (k + 1 : ℕ) * Real.log (k + 1 : ℕ)) ∧
      ∀ t ∉ B, (spectralRadius ℂ ((A t).map Complex.ofReal)).toReal ≤ 1 - η

/-- The transfer-matrix argument follows @survexman’s notes on the problem desk. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_208020.main := by
  intro hWalk hConcentration
  obtain ⟨δ, η, hδ, hη, hη₁, hbad⟩ := hConcentration
  obtain ⟨c, hc₁, hevent⟩ := combine_exponents δ η hδ hη hη₁
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevent.and (eventually_ge_atTop 2))
  refine ⟨c, hc₁, N, ?_⟩
  intro n hn
  obtain ⟨hbound, hn₂⟩ := hN n hn
  classical
  let k := ⌊(n : ℝ) / Real.logb 2 n⌋₊
  let X := Fin (k + 1) → unitInterval
  let V := Fin (k + 1) → Bool
  let A (t : X) : Matrix V V ℝ := Matrix.of fun x y =>
    if ∀ i : Fin k, x i.succ = y i.castSucc then
      Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ)) ^ 2 / 2
    else 0
  let M (t : X) := (A t).map Complex.ofReal
  let F (t : X) : ℝ := ‖Matrix.trace (M t ^ n)‖
  obtain ⟨B, hBm, hBvol, hBout⟩ := hbad k
  have hrows (t : X) (x : V) : ∑ y, A t x y ≤ 1 := by
    let S := Finset.univ.filter (fun y : V => ∀ i : Fin k, x i.succ = y i.castSucc)
    have hi : Set.InjOn (fun y : V => y (Fin.last k)) S := by
      intro y hy z hz he
      have hy' := (Finset.mem_filter.mp hy).2
      have hz' := (Finset.mem_filter.mp hz).2
      apply funext
      intro j
      exact Fin.lastCases he (fun i => (hy' i).symm.trans (hz' i)) j
    have hcard : S.card ≤ 2 := by
      have h := Finset.card_le_card_of_injOn (fun y : V => y (Fin.last k)) (fun _ _ => Finset.mem_univ _) hi
      simpa using h
    have hcos : Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ)) ^ 2 ≤ 1 :=
      Real.cos_sq_le_one _
    calc
      ∑ y, A t x y = ∑ _y ∈ S, Real.cos (Real.pi * ∑ i, (t i : ℝ) * (vval (x i) : ℝ)) ^ 2 / 2 := by
        rw [Finset.sum_filter]
        rfl
      _ ≤ ∑ _y ∈ S, (1 / 2 : ℝ) := by exact Finset.sum_le_sum fun _ _ => by linarith
      _ ≤ 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hh : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith
  have hmcard : (Fintype.card V : ℝ) = (2 : ℝ) ^ (k + 1) := by
    simp [V]
  let D : ℝ := 2 ^ (k + 1)
  have hD : 0 ≤ D := by positivity
  have htrace (t : X) : F t ≤ D * (spectralRadius ℂ (M t)).toReal ^ n := by
    have h := (substochastic_trace_bound (A t) (fun i j => by dsimp [A]; split <;> positivity) (hrows t)).2 n
    simpa only [hmcard] using h
  have hrad (t : X) : (spectralRadius ℂ (M t)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
      (substochastic_trace_bound (A t) (fun i j => by dsimp [A]; split <;> positivity) (hrows t)).1
  have hmeasure (t : X) : F t ≤ D * Set.indicator B (fun _ => (1 : ℝ)) t + D * (1 - η) ^ n := by
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht, mul_one]
      exact (htrace t).trans (by
        have hr := pow_le_pow_left₀ ENNReal.toReal_nonneg (hrad t) n
        rw [one_pow] at hr
        have hηp : 0 ≤ D * (1 - η) ^ n := by positivity
        linarith [mul_le_mul_of_nonneg_left hr hD])
    · rw [Set.indicator_of_notMem ht, mul_zero, zero_add]
      have hM : (spectralRadius ℂ (M t)).toReal ≤ 1 - η := hBout t ht
      exact (htrace t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hM n) hD)
  have hBc : Integrable (Set.indicator B (fun _ : X => (1 : ℝ))) :=
    integrable_const _ |>.indicator hBm
  have hFc : Continuous F := by
    have hM : Continuous M := continuous_matrix fun i j => by
      simp only [M, A, Matrix.map_apply, Matrix.of_apply]
      split_ifs with h
      · fun_prop
      · exact continuous_const
    exact (hM.pow n).matrix_trace.norm
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hInt : (∫ t, F t) ≤ D * volume.real B + D * (1 - η) ^ n := by
    calc
      (∫ t, F t) ≤ ∫ t : X, D * B.indicator (fun _ => (1 : ℝ)) t + D * (1 - η) ^ n := by
        exact integral_mono hFi ((hBc.const_mul D).add (integrable_const _)) hmeasure
      _ = D * volume.real B + D * (1 - η) ^ n := by
        rw [integral_add (hBc.const_mul D) (integrable_const _), integral_const_mul,
          integral_indicator hBm, setIntegral_const, integral_const]
        simp
  have hmono : prob n ≤ ∫ t, F t := by
    have hn₀ : 0 < n := by omega
    have heq : (∫ t : X, ∑ v : Fin n → Bool,
        ∏ j : Fin n, Real.cos (Real.pi * ∑ i : Fin (k + 1),
          (t i : ℝ) * (entV v ((i.val + j.val) % n) : ℝ)) ^ 2 / 2) = ∫ t, F t :=
      integral_congr_ae (Eventually.of_forall fun t => hWalk n k hn₀ t)
    rw [← heq, ← cyclic_lazy_fourier n k hn₀]
    unfold prob
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    split_ifs with hf hg
    · exact le_rfl
    · exfalso
      apply hg
      intro i hi
      have hlog : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
      have hx : 0 ≤ (n : ℝ) / Real.logb 2 n := div_nonneg (Nat.cast_nonneg n) hlog.le
      exact hf i ((Nat.cast_le.mpr hi).trans (Nat.floor_le hx))
    · unfold weightW
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by split <;> norm_num)
    · exact le_rfl
  exact hmono.trans (hInt.trans (by
    calc
      D * volume.real B + D * (1 - η) ^ n ≤
          D * (Real.exp (-δ * (k + 1 : ℕ) * Real.log (k + 1 : ℕ)) + (1 - η) ^ n) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hBvol hD) le_rfl
      _ ≤ _ := hbound))

end OMA.R_mo_208020_R1
