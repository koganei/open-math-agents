import OMAStatements.S_mo_419941

open Matrix MvPolynomial MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace SharedUnitaryProof
open OMA.S_mo_419941

def value {n} (p : P n) (Z : Mat n) : ℂ := eval (fun ij => Z ij.1 ij.2) p

theorem circle_infinite : (Set.range ((↑) : Circle → ℂ)).Infinite := by
  have hi := (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).image
    (Circle.exp_injOn_Icc (a:=0) (b:=1) (by linarith [Real.pi_gt_three]))
  exact (hi.image Circle.coe_injective.injOn).mono (Set.image_subset_range ..)

def diagFamily {n} (V : G n) (t : Fin n → ℂ) : Mat n :=
  (V : Mat n) * diagonal t * star (V : Mat n)

def diagSub {n} (V : G n) (ij : Fin n × Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ a, C ((V : Mat n) ij.1 a * (star (V : Mat n)) a ij.2) * X a

theorem diagSub_eval {n} (V : G n) (t : Fin n → ℂ) (ij) :
    aeval t (diagSub V ij) = diagFamily V t ij.1 ij.2 := by
  unfold diagFamily
  rw [Matrix.mul_apply]
  simp [diagSub, Matrix.mul_diagonal, mul_assoc, mul_comm]

theorem diag_mem {n} (t : Fin n → Circle) :
    diagonal (fun i => (t i : ℂ)) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  simpa [Function.comp_def] using congrArg (Matrix.diagonal (n:=Fin n))
    (show (fun i => (t i : ℂ) * star (t i : ℂ)) = fun _ => 1 by
      funext i
      change (t i : ℂ) * (starRingEnd ℂ) (t i : ℂ) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num)

theorem zero_hermitian {n} (p : P n) (h : ∀ U : G n, value p U = 0)
    (Z : Mat n) (hz : Z.IsHermitian) : value p Z = 0 := by
  classical
  let V := hz.eigenvectorUnitary
  let q := bind₁ (diagSub V) p
  have ev (t : Fin n → ℂ) : eval t q = value p (diagFamily V t) := by
    change aeval t ((bind₁ (diagSub V)) p) = _
    rw [aeval_bind₁]
    simp_rw [diagSub_eval]
    rfl
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : Circle → ℂ)) (fun _ => circle_infinite)
    intro t ht
    rw [ev, map_zero]
    choose s hs using fun i => ht i (Set.mem_univ i)
    have hm := (unitary (Mat n)).mul_mem ((unitary (Mat n)).mul_mem V.2 (diag_mem s))
      (Unitary.star_mem V.2)
    have ht' : (fun i => (s i : ℂ)) = t := funext hs
    rw [ht'] at hm
    exact h ⟨_,hm⟩
  have zz : Z = diagFamily V (RCLike.ofReal ∘ hz.eigenvalues) := by
    simpa [diagFamily, V, Unitary.conjStarAlgAut_apply] using hz.spectral_theorem
  rw [zz, ← ev, hq, map_zero]

def hermLine {n} (Z : Mat n) (t : ℂ) : Mat n :=
  (2:ℂ)⁻¹ • ((Z + star Z) + (Complex.I * t) • (Z - star Z))

theorem hermLine_real {n} (Z : Mat n) (t : ℝ) : (hermLine Z t).IsHermitian := by
  change star (hermLine Z t) = _
  simp only [hermLine, star_smul, star_add, star_sub, star_star, star_inv₀, star_ofNat, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [add_comm (star Z) Z, ← neg_sub Z (star Z), smul_neg, mul_neg, neg_smul, neg_neg, mul_comm]

theorem hermLine_end {n} (Z : Mat n) : hermLine Z (-Complex.I) = Z := by
  ext i j
  simp [hermLine, Matrix.smul_apply, smul_eq_mul]
  ring

theorem unitary_determines {n} (p : P n) (h : ∀ U : G n, value p U = 0) : p = 0 := by
  classical
  apply MvPolynomial.funext
  intro x
  let Z : Mat n := fun i j => x (i,j)
  let g (ij : Fin n × Fin n) : MvPolynomial Unit ℂ :=
    C (2:ℂ)⁻¹ * (C ((Z + star Z) ij.1 ij.2) +
      (C Complex.I * X ()) * C ((Z - star Z) ij.1 ij.2))
  let q := bind₁ g p
  have ev (t : Unit → ℂ) : eval t q = value p (hermLine Z (t ())) := by
    change aeval t ((bind₁ g) p) = _
    rw [aeval_bind₁]
    simp [value, g, hermLine, Matrix.smul_apply, smul_eq_mul, MvPolynomial.aeval_eq_eval]
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro t ht
    obtain ⟨r,hr⟩ := ht () (Set.mem_univ ())
    rw [ev, ← hr, map_zero]
    exact zero_hermitian p h _ (hermLine_real Z r)
  have hh := ev (fun _ => -Complex.I)
  rw [hq, map_zero, hermLine_end] at hh
  simpa [value, Z] using hh.symm

abbrev Index (n : ℕ) := Fin n × Fin n

abbrev Expn (n : ℕ) := Index n →₀ ℕ

def mono {n} (a : Expn n) : P n := monomial a 1

def vars {n} (Z : Mat n) (ij : Index n) : ℂ := Z ij.1 ij.2

theorem mono_eval {n} (a : Expn n) (Z : Mat n) :
    value (mono a) Z = ∏ i ∈ a.support, vars Z i ^ a i := by
  simp [value, mono, MvPolynomial.eval_monomial, Finsupp.prod, vars]

theorem eval_pad {n} (q : P n) (s : Finset (Expn n)) (hs : q.support ⊆ s) (Z : Mat n) :
    value q Z = ∑ a ∈ s, coeff a q * value (mono a) Z := by
  rw [value, MvPolynomial.eval_eq, ← Finset.sum_subset hs]
  · simp only [mono_eval, vars]
  · intro i hi hn
    simp [MvPolynomial.notMem_support_iff.mp hn]

def detPhase {n} (m : ℕ) (U : G n) : ℂ := star (U : Mat n).det ^ m

theorem detPhase_cancel {n} (m : ℕ) (U : G n) :
    detPhase m U * (U : Mat n).det ^ m = 1 := by
  rw [detPhase, ← mul_pow, (Matrix.det_of_mem_unitary U.2).1, one_pow]

theorem detPhase_mul {n} (m : ℕ) (U V : G n) :
    detPhase m (U*V) = detPhase m U * detPhase m V := by
  change star ((U : Mat n) * V).det ^ m = _
  simp [detPhase, Matrix.det_mul, mul_pow]

theorem value_cont {n} (p : P n) : Continuous fun U : G n => value p U := by
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun ij =>
    (continuous_subtype_val : Continuous fun U : G n => (U : Mat n)).matrix_elem ij.1 ij.2)

theorem phase_cont {n} (m : ℕ) : Continuous (@detPhase n m) :=
  ((continuous_subtype_val : Continuous fun U : G n => (U : Mat n)).matrix_det.star).pow m

def average {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] (m : ℕ) : P n →ₗ[ℂ] ℂ where
  toFun p := ∫ U, detPhase m U * value p U ∂μ
  map_add' p q := by
    simp only [value, map_add, mul_add]
    apply integral_add
    · exact ((phase_cont m).mul (value_cont p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((phase_cont m).mul (value_cont q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  map_smul' c p := by
    change (∫ U, detPhase m U * value (c • p) U ∂μ) = c * _
    simp only [value, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, mul_left_comm (detPhase m _),
      integral_const_mul]

theorem left_shift {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (m : ℕ) (p : P n) (V : G n) :
    (∫ U : G n, detPhase m U * value p ((V : Mat n) * U) ∂μ) =
      (V : Mat n).det ^ m * average μ m p := by
  rw [show average μ m p = ∫ U, detPhase m U * value p U ∂μ from rfl,
    ← integral_mul_left_eq_self (fun U : G n => detPhase m U * value p U) V, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [detPhase_mul]
  change _ = _ * (_ * _ * value p ((V : Mat n)*U))
  rw [show (V : Mat n).det^m * (detPhase m V * detPhase m U * value p ((V : Mat n)*U)) =
      (detPhase m V * (V : Mat n).det^m) * (detPhase m U * value p ((V : Mat n)*U)) by ring,
    detPhase_cancel, one_mul]

theorem map_generic {n} (Z : Mat n) : (eval (vars Z)).mapMatrix (generic n) = Z := by
  ext i j
  simp [generic, RingHom.mapMatrix_apply, vars]

theorem map_constM {n} (Z A : Mat n) : (eval (vars Z)).mapMatrix (constM A) = A := by
  ext i j
  simp [constM, RingHom.mapMatrix_apply]

theorem value_detP (n m) (Z : Mat n) : value (detP n m) Z = Z.det ^ m := by
  change eval (vars Z) ((generic n).det ^ m) = _
  rw [map_pow, RingHom.map_det]
  exact congrArg (fun T : Mat n => T.det^m) (map_generic Z)

theorem trPoly_eval {n} (A B Z : Mat n) : value (trPoly A B) Z = (A * Z * B * Z.adjugate).trace := by
  let e := eval (vars Z)
  change e ((constM A * generic n * constM B * (generic n).adjugate).trace) = _
  rw [AddMonoidHom.map_trace]
  change (e.mapMatrix (constM A * generic n * constM B * (generic n).adjugate)).trace = _
  simp only [map_mul, RingHom.map_adjugate, e, map_constM, map_generic]

theorem adj_unitary {n} (U : G n) : (U : Mat n).adjugate = (U : Mat n).det • star (U : Mat n) := by
  calc
    _ = (U : Mat n).adjugate * ((U : Mat n) * star (U : Mat n)) := by rw [U.2.2, mul_one]
    _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]

theorem value_num {n} (A B C D : Mat n) (m : ℕ) (U : G n) :
    value (numerator A B C D m) U = (U : Mat n).det^m * sharedTrace A B C D U ^ m := by
  change eval _ ((_ + _) ^ m) = _
  rw [map_pow, map_add]
  change (value (trPoly A B) U + value (trPoly C D) U)^m = _
  rw [trPoly_eval, trPoly_eval, adj_unitary, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  simp [sharedTrace, smul_eq_mul, ← mul_add, mul_pow]

theorem average_num {n} (μ : Measure (G n)) [IsProbabilityMeasure μ]
    (A B C D : Mat n) (m : ℕ) :
    average μ m (numerator A B C D m) = ∫ U, sharedTrace A B C D U ^ m ∂μ := by
  change (∫ U, detPhase m U * value (numerator A B C D m) U ∂μ) = _
  simp_rw [value_num, ← mul_assoc, detPhase_cancel, one_mul]

theorem mono_norm {n} (a : Expn n) (U : G n) : ‖value (mono a) U‖ ≤ 1 := by
  rw [mono_eval, norm_prod]
  apply Finset.prod_le_one
  · intro i hi; positivity
  · intro ij hij
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary U.2 ij.1 ij.2)

theorem shared_bound {n} (A B C D : Mat n) (U : G n) :
    ‖sharedTrace A B C D U‖ ≤ sizeBound A B C D := by
  let p := numerator A B C D 1
  have hv := value_num A B C D 1 U
  have hd : ‖(U : Mat n).det‖ = 1 := by
    have h := congrArg norm (Matrix.det_of_mem_unitary U.2).1
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (U : Mat n).det]
  have he : ‖value p U‖ = ‖sharedTrace A B C D U‖ := by
    simp only [p, hv, pow_one, norm_mul, hd, one_mul]
  rw [← he, eval_pad p p.support (fun _ h => h), sizeBound]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mono_norm a U)

theorem shared_cont {n} (A B C D : Mat n) : Continuous (sharedTrace A B C D) := by
  unfold sharedTrace
  fun_prop

def pack {n} (s : Finset (Expn n)) (f : Expn n → ℂ) : P n :=
  ∑ a ∈ s, f a • mono a

theorem value_pack {n} (s : Finset (Expn n)) (f : Expn n → ℂ) (Y : Mat n) :
    value (pack s f) Y = ∑ a ∈ s, f a * value (mono a) Y := by
  simp [value, pack, MvPolynomial.smul_eq_C_mul]

theorem coeff_pack {n} (s : Finset (Expn n)) (f : Expn n → ℂ) (b) (hb : b ∈ s) :
    coeff b (pack s f) = f b := by
  classical
  simp [pack, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mono,
    MvPolynomial.coeff_monomial, hb, mul_ite]

theorem avg_pack {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] (m) (s : Finset (Expn n))
    (f : Expn n → ℂ) : average μ m (pack s f) = ∑ a ∈ s, f a * average μ m (mono a) := by
  simp [pack]

theorem value_eq_on_group {n} {p q : P n} (h : ∀ U : G n, value p U = value q U) : p = q := by
  apply sub_eq_zero.mp
  apply unitary_determines
  intro U
  change eval _ (p-q) = 0
  rw [map_sub, sub_eq_zero]
  exact h U

instance Haar_probability (n) : IsProbabilityMeasure (normalizedHaar n) where
  measure_univ := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (G n)))

instance Haar_left (n) : (normalizedHaar n).IsMulLeftInvariant := by
  unfold normalizedHaar
  infer_instance

theorem exp_integral {n} (μ : Measure (G n)) [IsProbabilityMeasure μ]
    (f : G n → ℂ) (hcont : Continuous f) (K : ℝ) (hbound : ∀ U, ‖f U‖ ≤ K) :
    let c (m : ℕ) := ∫ U, f U ^ m ∂μ
    HasSum (fun m => c m / (m.factorial : ℂ)) (∫ U, Complex.exp (f U) ∂μ) ∧
    ∀ L, ‖(∫ U, Complex.exp (f U) ∂μ) - ∑ m ∈ Finset.range L, c m / (m.factorial : ℂ)‖ ≤
      Real.exp K - ∑ m ∈ Finset.range L, K^m / (m.factorial : ℝ) := by
  dsimp only
  let F (m : ℕ) (U : G n) := f U ^ m / (m.factorial : ℂ)
  let g (m : ℕ) := K ^ m / (m.factorial : ℝ)
  let v (m : ℕ) := ∫ U, F m U ∂μ
  have hi (m) : Integrable (F m) μ :=
    ((hcont.pow m).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (m) (U : G n) : ‖F m U‖ ≤ g m := by
    simp only [F, g, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound _) _) (by positivity)
  have hi' (m) : (∫ U, ‖F m U‖ ∂μ) ≤ g m := by
    simpa using integral_mono (hi m).norm (integrable_const (g m)) (hb m)
  have hs : HasSum g (Real.exp K) := by
    simpa [g, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp K
  have hsum := hasSum_integral_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hi' hs.summable)
  have he (U : G n) : (∑' m, F m U) = Complex.exp (f U) := by
    simpa [F, Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (f U)).tsum_eq
  simp_rw [he] at hsum
  have hv (m) : v m = (∫ U, f U^m ∂μ) / (m.factorial : ℂ) := integral_div _ _
  change HasSum v (∫ U, Complex.exp (f U) ∂μ) at hsum
  constructor
  · simpa only [← hv] using hsum
  · intro L
    simp_rw [← hv]
    have hnv (m) : ‖v m‖ ≤ g m := (norm_integral_le_integral_norm _).trans (hi' m)
    have hns := Summable.of_nonneg_of_le (fun m => norm_nonneg (v m)) hnv hs.summable
    have ht := (summable_nat_add_iff L).2 hns
    have hle := (norm_tsum_le_tsum_norm ht).trans
      (ht.tsum_le_tsum (fun i => hnv (i+L)) ((summable_nat_add_iff L).2 hs.summable))
    have hvsum := hsum.summable.sum_add_tsum_nat_add L
    have hgsum := hs.summable.sum_add_tsum_nat_add L
    rw [hsum.tsum_eq] at hvsum
    rw [hs.tsum_eq] at hgsum
    rw [← hvsum, add_sub_cancel_left, ← hgsum, add_sub_cancel_left]
    exact hle

def linearForm {n} (Y : Mat n) : P n := ∑ ij, vars Y ij • X ij

def degreeSet (n k : ℕ) : Finset (Expn n) := ((∑ i, X i : P n)^k).support

theorem multi_ne {n} (a : Expn n) : (a.multinomial : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.multinomial_pos (s:=a.support) (f:=a)).ne'

theorem mem_degreeSet {n k} (a : Expn n) : a ∈ degreeSet n k ↔ a.degree = k := by
  rw [degreeSet, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum_X_pow_of_fintype]
  change ((if a.degree = k then a.multinomial else 0 : ℕ) : ℂ) ≠ 0 ↔ _
  split_ifs <;> simp_all [show a.multinomial ≠ 0 from (Nat.multinomial_pos (s := a.support) (f := a)).ne']

theorem linear_coeff {n} (Y : Mat n) (a : Expn n) (k : ℕ) :
    coeff a (linearForm Y ^ k) =
    if a.degree = k then (a.multinomial : ℂ) * value (mono a) Y else 0 := by
  rw [linearForm, MvPolynomial.coeff_linearCombination_X_pow_of_fintype, mono_eval]
  rfl

theorem pack_linear {n} (Y : Mat n) (k : ℕ) :
    linearForm Y ^ k =
      pack (degreeSet n k) (fun a => (a.multinomial : ℂ) * value (mono a) Y) := by
  have hs : (linearForm Y^k).support ⊆ degreeSet n k := by
    intro a ha
    rw [mem_degreeSet]
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp ha) (by rw [linear_coeff, if_neg h])
  apply value_eq_on_group
  intro U
  rw [value_pack, eval_pad _ _ hs]
  apply Finset.sum_congr rfl
  intro a ha
  rw [linear_coeff, if_pos ((mem_degreeSet a).mp ha)]

theorem linear_eval {n} (Y Z : Mat n) :
    value (linearForm Y) Z = (Y.transpose * Z).trace := by
  simp only [value, linearForm, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_X]
  simp only [vars, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem det_homogeneous (n m : ℕ) : (detP n m).IsHomogeneous (n*m) := by
  apply MvPolynomial.IsHomogeneous.pow
  rw [Matrix.det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro σ hσ
  have h : (∏ i : Fin n, generic n (σ i) i).IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => generic n (σ i) i)
      (fun _ => 1) (fun i _ => isHomogeneous_X ℂ (σ i,i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hi | hi
  · simpa [hi] using h
  · simpa [hi] using h.neg

theorem projected_coeff {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (m k : ℕ) (a : Expn n) (ha : a.degree = k) :
    (a.multinomial : ℂ) * average μ m (mono a) =
      average μ m (linearForm (1 : Mat n)^k) * coeff a (detP n m) := by
  let t := average μ m (linearForm (1 : Mat n)^k)
  let l (b : Expn n) := average μ m (mono b)
  let s := degreeSet n k
  have hpoly : pack s (fun b => (b.multinomial : ℂ) * l b) = t • detP n m := by
    apply value_eq_on_group
    intro V
    have hlin (U : G n) :
        value (linearForm (V : Mat n)^k) U =
          value (linearForm (1 : Mat n)^k) (((Matrix.UnitaryGroup.transpose V) : Mat n) * U) := by
      change eval _ (_ ^ k) = eval _ (_ ^ k)
      rw [map_pow, map_pow]
      congr 1
      change value (linearForm (V : Mat n)) U = value (linearForm (1 : Mat n)) _
      rw [linear_eval, linear_eval, Matrix.transpose_one, one_mul]
      rfl
    have shift := left_shift μ m (linearForm (1 : Mat n)^k) (Matrix.UnitaryGroup.transpose V)
    have hav : average μ m (linearForm (V : Mat n)^k) = (V : Mat n).det^m * t := by
      change (∫ U, detPhase m U * value (linearForm (V : Mat n)^k) U ∂μ) = _
      simp_rw [hlin]
      simpa only [show (((Matrix.UnitaryGroup.transpose V) : Mat n)).det = (V : Mat n).det from Matrix.det_transpose _] using shift
    rw [pack_linear, avg_pack] at hav
    rw [value_pack]
    calc
      _ = ∑ b ∈ s, (b.multinomial : ℂ) * value (mono b) V * l b := by
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = (V : Mat n).det^m * t := hav
      _ = _ := by
        change _ = eval _ (t • detP n m)
        rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
        change _ = t * value (detP n m) V
        rw [value_detP, mul_comm]
  have h := congrArg (coeff a) hpoly
  rw [coeff_pack _ _ _ ((mem_degreeSet a).mpr ha), MvPolynomial.coeff_smul] at h
  exact h

theorem avg_contraction {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (m : ℕ) (p : P n) :
    average μ m p = average μ m (linearForm (1 : Mat n)^(n*m)) * contraction (detP n m) p := by
  classical
  let d := detP n m
  let t := average μ m (linearForm (1 : Mat n)^(n*m))
  let s := p.support ∪ d.support
  have hl (a : Expn n) : average μ m (mono a) = t * coeff a d / (a.multinomial : ℂ) := by
    apply (eq_div_iff (multi_ne a)).mpr
    rw [mul_comm]
    by_cases ha : a.degree = n*m
    · exact projected_coeff μ m (n*m) a ha
    · have h := projected_coeff μ m a.degree a rfl
      have hz := (det_homogeneous n m).coeff_eq_zero ha
      change coeff a d = 0 at hz
      change _ = _ * coeff a d at h
      rw [hz, mul_zero] at h ⊢
      exact h
  have hp : p = pack s (fun a => coeff a p) := by
    apply value_eq_on_group
    intro U
    rw [value_pack]
    exact eval_pad p s Finset.subset_union_left U
  calc
    _ = average μ m (pack s (fun a => coeff a p)) := congrArg (average μ m) hp
    _ = t * ∑ a ∈ s, coeff a d * coeff a p / (a.multinomial : ℂ) := by
      rw [avg_pack, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hl]
      ring
    _ = _ := by
      congr 1
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro a ha hn
      simp [MvPolynomial.notMem_support_iff.mp hn]

theorem direct_average {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (m : ℕ) (p : P n) : contraction (detP n m) (detP n m) ≠ 0 ∧
      average μ m p = contraction (detP n m) p / contraction (detP n m) (detP n m) := by
  have hd := avg_contraction μ m (detP n m)
  have hone : average μ m (detP n m) = 1 := by
    change (∫ U, detPhase m U * value (detP n m) U ∂μ) = 1
    simp only [value_detP, detPhase_cancel, integral_const, probReal_univ, one_smul]
  rw [hone] at hd
  have hn : contraction (detP n m) (detP n m) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hd
    exact one_ne_zero hd
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  rw [avg_contraction μ m p, mul_right_comm, ← hd, one_mul]

instance Haar_right (n) : (normalizedHaar n).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let μ := normalizedHaar n
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have : μ.IsHaarMeasure := by dsimp [μ, normalizedHaar]; infer_instance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def permU {n} (σ : Equiv.Perm (Fin n)) : G n :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

def sqEntry {n} (i j : Fin n) (U : G n) : ℝ := ‖(U : Mat n) i j‖ ^ 2

theorem sqEntry_cont {n} (i j : Fin n) : Continuous (sqEntry i j) :=
  (((continuous_subtype_val : Continuous fun U : G n => (U : Mat n)).matrix_elem i j).norm).pow 2

theorem row_total {n} (U : G n) (i : Fin n) : ∑ j, sqEntry i j U = 1 := by
  have h := congrArg (fun M : Mat n => (M i i).re) U.2.2
  change ((∑ j, (U : Mat n) i j * (starRingEnd ℂ) ((U : Mat n) i j))).re = _ at h
  simpa [sqEntry, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, ← Complex.ofReal_pow] using h

theorem sq_avg {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (i j : Fin n) : (∫ U, sqEntry i j U ∂μ) = 1 / (n:ℝ) := by
  have hj (k : Fin n) : (∫ U, sqEntry i k U ∂μ) = ∫ U, sqEntry i j U ∂μ := by
    let σ := Equiv.swap k j
    rw [← integral_mul_right_eq_self (sqEntry i j) (permU σ)]
    apply integral_congr_ae
    filter_upwards with U
    have hv := congrFun (Matrix.vecMul_permMatrix (R:=ℂ) σ (v:=(U : Mat n) i)) j
    change ((U : Mat n) * σ.permMatrix ℂ) i j = (U : Mat n) i (σ.symm j) at hv
    change ‖(U : Mat n) i k‖^2 = ‖((U : Mat n) * σ.permMatrix ℂ) i j‖^2
    rw [hv]
    simp [σ]
  have h : (∫ U : G n, ∑ k, sqEntry i k U ∂μ) = 1 := by simp only [row_total, integral_const,
    probReal_univ, one_smul]
  rw [integral_finsetSum _ (fun k _ => (sqEntry_cont i k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at h
  simp_rw [hj] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne' : (n:ℝ) ≠ 0)).mpr
    (by simpa [mul_comm] using h)

def envelope {n} (a b : Fin n → ℂ) (U : G n) : ℝ :=
  ∑ i, ∑ j, ‖a i‖ * ‖b j‖ * sqEntry i j U

def rotateU {n} (V W U : G n) : G n := V⁻¹ * U * W

theorem env_cont {n} (a b : Fin n → ℂ) : Continuous (envelope a b) := by
  unfold envelope
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    (sqEntry_cont i j).const_mul _))

def mass {n} (a : Fin n → ℂ) : ℝ := ∑ i, ‖a i‖

theorem env_avg {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (a b : Fin n → ℂ) (V W : G n) :
    (∫ U, envelope a b (rotateU V W U) ∂μ) = mass a * mass b / n := by
  have hi (i j : Fin n) : Integrable (fun U => ‖a i‖ * ‖b j‖ * sqEntry i j U) μ :=
    ((sqEntry_cont i j).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, (fun T : G n => envelope a b (T*W)) (V⁻¹ * U) ∂μ) = _
  rw [integral_mul_left_eq_self (fun T : G n => envelope a b (T*W)) V⁻¹,
    integral_mul_right_eq_self (envelope a b) W]
  unfold envelope
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, sq_avg μ]
  simp [mass, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_assoc]
  rw [Finset.sum_comm]

theorem env_bound {n} (a b : Fin n → ℂ) (B : ℝ) (hb : ∀ j, ‖b j‖ ≤ B) (U : G n) :
    envelope a b U ≤ mass a * B := by
  unfold envelope mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, (‖a i‖ * B) * sqEntry i j U := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, row_total, mul_one]

structure Factors (n : ℕ) where
  left : G n
  right : G n
  diag : Fin n → ℂ

def matrixOf {n} (A : Factors n) : Mat n :=
  (A.left : Mat n) * diagonal A.diag * star (A.right : Mat n)

def pairEnv {n} (A B : Factors n) (U : G n) : ℝ :=
  (envelope A.diag B.diag (rotateU A.right B.left U) +
   envelope A.diag B.diag (rotateU A.left B.right U)) / 2

theorem rotate_cont {n} (V W : G n) : Continuous (rotateU V W) := by unfold rotateU; fun_prop

theorem pair_cont {n} (A B : Factors n) : Continuous (pairEnv A B) :=
  (((env_cont _ _).comp (rotate_cont _ _)).add ((env_cont _ _).comp (rotate_cont _ _))).div_const _

theorem pair_avg {n} (μ : Measure (G n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (A B : Factors n) :
    (∫ U, pairEnv A B U ∂μ) = mass A.diag * mass B.diag / n := by
  have h (X Y : G n) : Integrable (fun U => envelope A.diag B.diag (rotateU X Y U)) μ := ((env_cont A.diag B.diag).comp (rotate_cont X Y)).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  unfold pairEnv
  rw [integral_div, integral_add (h A.right B.left) (h A.left B.right), env_avg, env_avg]
  ring

theorem pair_bound {n} (A B : Factors n) (R : ℝ) (h : ∀ j, ‖B.diag j‖ ≤ R) (U : G n) :
    pairEnv A B U ≤ mass A.diag * R := by
  unfold pairEnv
  linarith [env_bound A.diag B.diag R h (rotateU A.right B.left U),
    env_bound A.diag B.diag R h (rotateU A.left B.right U)]

theorem trace_pair {n} (A B : Factors n) (U : G n) :
    (matrixOf A * (U : Mat n) * matrixOf B * star (U : Mat n)).trace =
      ∑ i, ∑ j, A.diag i * B.diag j * ((rotateU A.right B.left U : Mat n) i j *
        star ((rotateU A.left B.right U : Mat n) i j)) := by
  let X := rotateU A.right B.left U
  let Y := rotateU A.left B.right U
  have he : (matrixOf A * (U : Mat n) * matrixOf B * star (U : Mat n)).trace =
      (diagonal A.diag * (X : Mat n) * diagonal B.diag * star (Y : Mat n)).trace := by
    change (((A.left : Mat n) * diagonal A.diag * star (A.right : Mat n)) * (U : Mat n) *
      ((B.left : Mat n) * diagonal B.diag * star (B.right : Mat n)) * star (U : Mat n)).trace =
      (diagonal A.diag * (star (A.right : Mat n) * (U : Mat n) * (B.left : Mat n)) * diagonal B.diag *
      star (star (A.left : Mat n) * (U : Mat n) * (B.right : Mat n))).trace
    simp only [star_mul, star_star, mul_assoc]
    rw [Matrix.trace_mul_comm (A.left : Mat n)]
    simp only [mul_assoc]
  rw [he]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change A.diag i * (X : Mat n) i j * B.diag j * star ((Y : Mat n) i j) =
    A.diag i * B.diag j * ((X : Mat n) i j * star ((Y : Mat n) i j))
  ring

theorem trace_pair_norm {n} (A B : Factors n) (U : G n) :
    ‖(matrixOf A * (U : Mat n) * matrixOf B * star (U : Mat n)).trace‖ ≤ pairEnv A B U := by
  rw [trace_pair]
  unfold pairEnv envelope
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let X := (rotateU A.right B.left U : Mat n) i j
  let Y := (rotateU A.left B.right U : Mat n) i j
  simp only [norm_mul, norm_star]
  change ‖A.diag i‖ * ‖B.diag j‖ * (‖X‖ * ‖Y‖) ≤
    (‖A.diag i‖ * ‖B.diag j‖ * ‖X‖ ^ 2 + ‖A.diag i‖ * ‖B.diag j‖ * ‖Y‖ ^ 2) / 2
  have h : ‖X‖ * ‖Y‖ ≤ (‖X‖^2 + ‖Y‖^2)/2 := by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
  calc
    _ ≤ (‖A.diag i‖ * ‖B.diag j‖) * ((‖X‖^2 + ‖Y‖^2)/2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem exp_lipschitz (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  have hh := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg ‖z‖) (Real.exp_pos ‖z‖).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  linarith

def integralOf {n} (A B C D : Mat n) : ℂ :=
  ∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n

theorem sparse_bound {n} (A B C D : Factors n) (b d : ℝ)
    (hb : ∀ j, ‖B.diag j‖ ≤ b) (hd : ∀ j, ‖D.diag j‖ ≤ d) :
    ‖integralOf (matrixOf A) (matrixOf B) (matrixOf C) (matrixOf D) - 1‖ ≤
      Real.exp (mass A.diag*b + mass C.diag*d) *
        ((mass A.diag * mass B.diag + mass C.diag * mass D.diag) / n) := by
  let μ := normalizedHaar n
  let f := sharedTrace (matrixOf A) (matrixOf B) (matrixOf C) (matrixOf D)
  let M := mass A.diag*b + mass C.diag*d
  let H (U : G n) := pairEnv A B U + pairEnv C D U
  have hf (U) : ‖f U‖ ≤ H U := (norm_add_le _ _).trans (add_le_add (trace_pair_norm A B U) (trace_pair_norm C D U))
  have hM (U) : H U ≤ M := add_le_add (pair_bound A B b hb U) (pair_bound C D d hd U)
  have hc := (pair_cont A B).add (pair_cont C D)
  have hbound (U) : ‖Complex.exp (f U) - 1‖ ≤ Real.exp M * H U :=
    (exp_lipschitz _).trans (mul_le_mul (Real.exp_le_exp.mpr ((hf U).trans (hM U))) (hf U)
      (norm_nonneg _) (Real.exp_pos _).le)
  have hi : Integrable (fun U => Complex.exp (f U)) μ :=
    (Complex.continuous_exp.comp (shared_cont (matrixOf A) (matrixOf B) (matrixOf C) (matrixOf D))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : integralOf (matrixOf A) (matrixOf B) (matrixOf C) (matrixOf D) - 1 =
      ∫ U, Complex.exp (f U) - 1 ∂μ := by
    rw [integral_sub hi (integrable_const _)]
    simp [integralOf, f, μ]
  rw [he]
  calc
    _ ≤ ∫ U, Real.exp M * H U ∂μ := norm_integral_le_of_norm_le
      ((hc.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall hbound)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      unfold H
      rw [integral_add ((pair_cont A B).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((pair_cont C D).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        pair_avg, pair_avg, add_div]

theorem sparse_limit (A B C D : (n : ℕ) → Factors n) (b d : ℕ → ℝ) (M : ℝ)
    (hb : ∀ n j, ‖(B n).diag j‖ ≤ b n) (hd : ∀ n j, ‖(D n).diag j‖ ≤ d n)
    (hM : ∀ n, mass (A n).diag * b n + mass (C n).diag * d n ≤ M)
    (hsmall : Tendsto (fun n => (mass (A n).diag * mass (B n).diag +
      mass (C n).diag * mass (D n).diag) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => integralOf (matrixOf (A n)) (matrixOf (B n)) (matrixOf (C n))
      (matrixOf (D n))) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hg := tendsto_const_nhds (x:=Real.exp M) |>.mul hsmall
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hg)
  intro n
  apply (sparse_bound (A n) (B n) (C n) (D n) (b n) (d n) (hb n) (hd n)).trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM n))
  dsimp [mass]
  positivity

def scalarExample (n : ℕ) : Mat (n+1) :=
  (if Even n then 0 else ((n+1 : ℕ) : ℂ)⁻¹) • (1 : Mat (n+1))

theorem scalar_example_value (n : ℕ) :
    integralOf (scalarExample n) 1 0 0 = if Even n then 1 else Complex.exp 1 := by
  have hU (U : G (n+1)) :
      sharedTrace (scalarExample n) 1 0 0 U = if Even n then 0 else 1 := by
    unfold sharedTrace scalarExample
    simp only [Matrix.smul_mul, one_mul, mul_one, U.2.2, zero_mul, Matrix.trace_zero, add_zero,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, mul_one, smul_eq_mul]
    split_ifs
    · simp
    · exact inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero n) : ((n+1:ℕ) : ℂ) ≠ 0)
  unfold integralOf
  simp_rw [hU]
  split_ifs <;> simp

theorem scalar_no_limit :
    ¬∃ z : ℂ, Tendsto (fun n => integralOf (scalarExample n) 1 0 0) atTop (𝓝 z) := by
  rintro ⟨z,h⟩
  have h₀ : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2*k) tendsto_id
  have h₁ : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2*k+1) tendsto_id
  have hEven : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 z) := by
    simpa [Function.comp_def, scalar_example_value] using h.comp h₀
  have hOdd : Tendsto (fun _ : ℕ => Complex.exp 1) atTop (𝓝 z) := by
    simpa [Function.comp_def, scalar_example_value, Nat.even_add_one] using h.comp h₁
  have a : (1:ℂ) = z := tendsto_nhds_unique tendsto_const_nhds hEven
  have b : Complex.exp 1 = z := tendsto_nhds_unique tendsto_const_nhds hOdd
  have he := congrArg Complex.re (b.trans a.symm)
  simp [← Complex.ofReal_one, ← Complex.ofReal_exp] at he

end SharedUnitaryProof

open OMA.S_mo_419941 SharedUnitaryProof in
theorem OMA.solution : type_of% @OMA.S_mo_419941.main := by
  intro n A B C D
  let μ := normalizedHaar n
  have hm (m : ℕ) := direct_average μ m (numerator A B C D m)
  have he (m) : moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂μ :=
    (hm m).2.symm.trans (average_num μ A B C D m)
  refine ⟨fun m => ⟨(hm m).1, he m⟩, ?_⟩
  simpa only [he] using exp_integral μ _ (shared_cont A B C D) _ (shared_bound A B C D)
