import OMAReductions.R_mo_304251_R2
import Mathlib

/-!
# A digit factorization, a sign region and a sublinear root bound for Racah sums

Abdelmalek Abdesselam, https://mathoverflow.net/questions/304251,
Conjecture 3 of https://arxiv.org/abs/1903.11147. The registered sum
uses the shifted index in Gerhard Paseman's comments. Credit to
@bigdegenenergy for R2, @ygurski-hash for the recurrence and residual
polynomial in R1, and desk note 1714726 and PR 272607 for the single
packet congruence at p < k < 2p.

Write F(k,a,b) for the convolution in normalization, and put b=m-k.
Cancelling one copy of choose(k,j) in the Racah sum gives the
integer normalization
    choose(3k+1,k) racahSum(k,m)
      = (-1)^(k+m) choose(k+m+1,2k+1) F(k,b+2k+1,b).
For each prime p, F mod p is a product of independent digit values.
A borrow in k-j kills the summand by Lucas's theorem. A carry in a+j
also kills it. This gives a finite test for an entire row even when
the normalization factors themselves are divisible by p.

Unconditional results include
* racah_zero_one, covering all k with digits in {0,1} in any prime base ≥ 5,
* racah_ternary, covering 2k+1 a power of three,
* cover_tail, allowing an arbitrary certified low digit followed by
  any string of zeros and ones,
* racah_small, covering all 3 ≤ k ≤ 130 without a bound on m,
* racah_wedge, proving the exact diagonal sign when 3m² ≤ 4k² + 2k.
  The proof uses a fixed ratio bound throughout a three-term recurrence.
* racah_root_count, bounding the total number of exceptional columns
  in the infinite row k=p+s by 7s+2 for p≥5 prime with 3s+1<p,
* racah_sublinear, proving that the total number of exceptions in the
  entire row k is o(k) as k tends to infinity.

For the last two results, reducing the low polynomial G of degree at
most s modulo p only bounds the number of possible residues. Many
distinct integral roots could reduce to a single residue. To count
them with multiplicity, clear denominators minimally in the full row
and reduce it to a nonzero polynomial P. By the digit rule, P agrees
with a fixed multiple of G away from the 2s+1 carry residues and a
second multiple on those residues. Let D be the product of their
linear factors. Then V = DP = U + (X^p-X)R, with U a multiple of DG
and U,R of degree at most 3s+1. The Wronskian RV'−VR' has degree at
most 6s+2. It is nonzero by the jump at a carry residue where G is
nonzero, or by the identity RV'−VR'=−R² when the scale vanishes.
The full product of all integral root factors divides G(RV'−VR')
after reduction modulo p. Primes in fixed relative intervals give
the asymptotic theorem.

H1 and H2 are sufficient prime covering conjectures for the remaining
odd and even row indices. For each k they involve only primes
2k/3 < p ≤ k and low digits s=k−p < k/3. All the tests have finite
ranges independent of m. Neither conjecture is assumed in the results
above. A failure of coverage would leave open nonvanishing in that row.
-/

/-!
### Primes in fixed relative intervals

Adapted from @dogaozden’s port for Erdős 558, based on work in
PrimeNumberTheoremAnd. Here the Wiener–Ikehara hypotheses are written
as a conjunction and the auxiliary functions are inlined.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/erdos-558.R3.H3.lean#L2-L989 (via LTS Wiki)

section PNTPorts

open Filter Set Real Complex MeasureTheory Function Asymptotics Finset
open scoped Topology ContDiff FourierTransform

theorem integrable_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable (fun x ↦ Real.exp x • g (Real.exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem intervalIntegrable_subset_of_integrableOn' {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by simp)]
  apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem Finset.sum_range_by_parts'' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x : ℝ ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

lemma HasCompactSupport.exists_bound_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)

theorem integrableOn_comp_log_Ioi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (Real.log x))).symm

theorem AntitoneOn.sum_le_integral_of_integrableOn {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn' hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by simp) (by simp) this
      fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert intervalIntegral.sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

theorem LSeriesSummable_of_sum_range_le_and_nonneg {s : ℂ} {f : ℕ → ℝ} {C : ℝ}
    (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k := sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by grind)

theorem Real.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * π)) : ℂ) = (x : ℂ) ^ (t * I) := by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-Real.log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

theorem Finset.sum_mul_le_sum_mul_of_sum_range_le {R : Type*} {f c g : ℕ → R} {n : ℕ}
    [Ring R] [PartialOrder R] [IsOrderedRing R]
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, Finset.sum_range_by_parts'' (fun i ↦ c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))

theorem Real.tendsto_integral_cpow_mul_I_smul_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → E) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(Real.log x / (2 * π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((Real.zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, Real.fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, Real.fourierChar_mul_log_div_two_pi hx]

theorem FourierTransform.fourier_sub {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [FourierTransform E F] [FourierAdd E F] (f g : E) : 𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (AddMonoidHom.mk' 𝓕 FourierAdd.fourier_add) f g

theorem HasCompactSupport.comp_exp {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) (h : 0 ∉ tsupport f) : HasCompactSupport (f ∘ Real.exp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hf ⊢
  exact ⟨Real.tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h,
    Real.tendsto_exp_atTop hf.2⟩

theorem Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo {a b c d : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a d ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ x, ψ x ∈ Icc (c - b) (d - a) := by
  let ψ : ContDiffBump ((b + c) / 2) :=
    ⟨(c - b) / 2 + min (b - a) (d - c) / 3, (c - b) / 2 + 2 * min (b - a) (d - c) / 3,
      by grind, by grind⟩
  have hts : tsupport ψ ⊆ Ioo a d := by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle : (Icc b c).indicator 1 ≤ ψ := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h => grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle' : ⇑ψ ≤ (Ioo a d).indicator 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
  have hint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s : Set ℝ} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← Real.volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← Real.volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'

theorem tsum_mul_indicator_Ico_natCast_div {R : Type*} [TopologicalSpace R] (u v : ℝ)
    (f : ℕ → R) {x : ℝ} [NonAssocSemiring R] (hx : 0 < x) :
    ∑' n : ℕ, f n * (Set.Ico u v).indicator 1 (n / x) = ∑ n ∈ Ico ⌈u * x⌉₊ ⌈v * x⌉₊, f n := by
  rw [tsum_eq_sum (s := Ico ⌈u * x⌉₊ ⌈v * x⌉₊)]
  · refine sum_congr rfl fun n hn ↦ ?_
    simp_all [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀]
  · simp +contextual [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hx]

theorem HasCompactSupport.summable_mul_natCast_div {R : Type*} [TopologicalSpace R]
    {g : ℝ → R} (f : ℕ → R) {x : ℝ} [NonUnitalNonAssocSemiring R]
    (hg : HasCompactSupport g) (hx : x ≠ 0) : Summable fun n : ℕ ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic ⌈M * |x|⌉₊).subset fun n hn ↦ ?_
  have := hM (subset_tsupport _ (right_ne_zero_of_mul hn))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div, Nat.abs_cast,
    div_le_iff₀ (abs_pos.mpr hx)] at this
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))

theorem hasCompactSupport_indicator {α β : Type*} [TopologicalSpace α] [Zero β] {f : α → β}
    {s : Set α} (hs : IsCompact (closure s)) :
    HasCompactSupport (s.indicator f) :=
  hs.of_isClosed_subset isClosed_closure (closure_mono support_indicator_subset)

theorem isLittleO_id_iff_tendsto {𝕜 : Type*} [NormedDivisionRing 𝕜] {l : Filter 𝕜} {f : 𝕜 → 𝕜}
    (hf : f 0 = 0) :
    f =o[l] id ↔ Tendsto (fun x ↦ f x / x) l (𝓝 0) :=
  isLittleO_iff_tendsto fun _ hx ↦ by simp_all

lemma HasSubset.Subset.eventuallySubset {α} {l : Filter α} {s t : Set α} (h : s ⊆ t) :
    s ≤ᶠ[l] t :=
  .of_forall h

theorem eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [OpensMeasurableSpace α] {f : α → E} {a : α} (hf : f =ᶠ[𝓝 a] 0) :
    ∀ᶠ b in 𝓝 a, ∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ := by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [Set.indicator_apply, Set.mem_Ioi]
  by_cases hx : x ∈ uIcc a b
  · simp [show f x = 0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim

end PNTPorts

noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in

lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in

theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap

end

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate

namespace IsWienerIkehara

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ}

lemma C_nonneg (h : 0 ≤ f ∧
    (∀ n : ℕ, ∑ i ∈ .range n, f i ≤ C * n) ∧ ContinuousOn G {s | 1 ≤ s.re} ∧
    EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) : 0 ≤ C :=
  (h.1 0).trans (by simpa using h.2.1 1)

end IsWienerIkehara

namespace WienerIkehara

section FourierSeminorm

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

lemma fourierSeminorm_nonneg : 0 ≤ ((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) := by
  positivity

lemma continuous_fourierSeminorm : Continuous (fun ψ : 𝓢(ℝ, ℂ) => (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) := by
  have h1 := (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm ⟨0, 0⟩
  have h2 := (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm ⟨2, 0⟩
  have hF : Continuous (𝓕 : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) := ContinuousFourier.continuous_fourier
  exact (h1.comp hF).add (h2.comp hF)

lemma norm_fourier_le_fourierSeminorm_mul : ‖𝓕 ψ u‖ ≤ ((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖term f 1 n * 𝓕 ψ ((2 * π)⁻¹ * log (n / x))‖ ≤
      ((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) := by
  have hF := norm_fourier_le_fourierSeminorm_mul ψ ((2 * π)⁻¹ * log (n / x))
  have hT : ‖term f 1 n‖ ≤ ‖f n‖ / n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_of_ne_zero hn]
      simp
  rw [norm_mul]
  calc ‖term f 1 n‖ * ‖𝓕 ψ ((2 * π)⁻¹ * log (n / x))‖
      ≤ (‖f n‖ / n) * (((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
        mul_le_mul hT hF (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 ψ ((2 * π)⁻¹ * u)‖ ≤
      ((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ ((𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0) * (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ norm_fourier_le_fourierSeminorm_mul ψ _)).trans
    (setIntegral_le_integral hint
      (.of_forall fun _ ↦ mul_nonneg (fourierSeminorm_nonneg ψ) (by positivity)))

end FourierSeminorm

section Weight

variable {a c t x : ℝ} {n : ℕ}

lemma weight_nonneg (ht : 0 ≤ t) : 0 ≤ (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹ := by positivity

lemma hasDerivAt_weight (ht : t ≠ 0) : HasDerivAt (fun t : ℝ => (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹)
    (-((2 * π)⁻¹ ^ 2 * (log t + 1) ^ 2 + (1 - (2 * π)⁻¹) * (1 + (2 * π)⁻¹)) * (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹ ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + ((2 * π)⁻¹ * log t) ^ 2))
      (1 + 2 * (2 * π)⁻¹ ^ 2 * log t + ((2 * π)⁻¹ * log t) ^ 2) t := by
    have h2 : HasDerivAt (fun t ↦ 1 + ((2 * π)⁻¹ * log t) ^ 2)
        (2 * ((2 * π)⁻¹ * log t) * ((2 * π)⁻¹ * t⁻¹)) t := by
      have h1 := (((hasDerivAt_log ht).const_mul (2 * π)⁻¹).pow 2).const_add 1
      refine h1.congr_deriv ?_
      push_cast
      ring
    have h3 := (hasDerivAt_id t).mul h2
    refine h3.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hne : t * (1 + ((2 * π)⁻¹ * log t) ^ 2) ≠ 0 := mul_ne_zero ht (by positivity)
  have h4 := this.inv hne
  refine h4.congr_deriv ?_
  field_simp
  ring

lemma antitoneOn_weight : AntitoneOn (fun t : ℝ => (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_weight (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_weight (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < 1 - (2 * π)⁻¹ := by grind [two_le_pi, inv_lt_one_of_one_lt₀]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

lemma integrableOn_mul_weight_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * ((t / c) * (1 + ((2 * π)⁻¹ * log (t / c)) ^ 2))⁻¹) (Ici 0) := by
  have (t) (ht : 0 < t) :
      t⁻¹ • (a * c * (1 + ((2 * π)⁻¹ * (log t - log c)) ^ 2)⁻¹) = a * ((t / c) * (1 + ((2 * π)⁻¹ * log (t / c)) ^ 2))⁻¹ := by
    simp [log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    (fun t ht ↦ this t ht) measurableSet_Ioi

lemma antitoneOn_inv_mul_weight_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹) (Ioc 0 n) := by
  intro u hu v hv huv
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact antitoneOn_weight (div_pos hu.1 hx) (div_pos hv.1 hx) (by gcongr)

lemma integrableOn_inv_mul_weight_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹) (Icc 0 n) :=
  .mono_set (integrableOn_mul_weight_div (by positivity)) Icc_subset_Ici_self

lemma inv_mul_weight_div (hx : x ≠ 0) :
    x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ = (t * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ := by
  grind

lemma inv_mul_weight_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ ≤ 1 := by
  rw [inv_mul_weight_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

lemma antitone_ite_weight (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * ((i / x) * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2))⁻¹ := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · grind
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_weight_div_le_one hx.ne' (mod_cast by grind)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact antitoneOn_weight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by gcongr)

lemma sum_range_ite_weight_le (hx : 1 ≤ x) :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * ((i / x) * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2))⁻¹) ≤
      1 + ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using add_nonneg zero_le_one
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ weight_nonneg ht.le)
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one, zero_add] using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * ((t / x) * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹)
        (by simpa using antitoneOn_inv_mul_weight_div hx₀)
        (by simpa using integrableOn_inv_mul_weight_div hx₀)
    _ = ∫ t in 0..m / x, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (fun t : ℝ => (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹) hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using
          (integrableOn_mul_weight_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ weight_nonneg ht.le)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

end Weight

section Statistics

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

lemma poleTerm_one : ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * φ ((2 * π)⁻¹ * u)) = A * ∫ u in Ici (-log x), φ ((2 * π)⁻¹ * u) := by
  simp

end Statistics

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (h : 0 ≤ f ∧
    (∀ n : ℕ, ∑ i ∈ .range n, f i ≤ C * n) ∧ ContinuousOn G {s | 1 ≤ s.re} ∧
    EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include h hx hσ in
lemma smoothedSum_fourier_eq :
    (∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * (𝓕 ψ) ((2 * π)⁻¹ * log (n / x))) = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-((2 * π)⁻¹ * log (n / x) * t)) • ψ t := by
      simp [fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using (LSeriesSummable_of_sum_range_le_and_nonneg
          h.2.1 h.1 (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp_all
      have hn' : (0 : ℝ) < n := by positivity
      have harg : -((2 * π)⁻¹ * log (n / x) * t) = t * log x / (2 * π) - t * log n / (2 * π) := by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        fourierChar_mul_log_div_two_pi hx, fourierChar_mul_log_div_two_pi hn']
      simp [cpow_add, field, *]

include hx hσ in
lemma poleTerm_fourier_eq :
    ((A : ℂ) * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * (𝓕 ψ) ((2 * π)⁻¹ * u)) = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)).congr_fun
      (fun u _ ↦ by simp only; congr 1; ring) measurableSet_Ioi
  rw [mul_assoc]
  congr 1
  calc
    _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
        ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * ((2 * π)⁻¹ * u))) • ψ t := by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
      congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
        (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * ((2 * π)⁻¹ * u))) =
          ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
      rw [← mul_assoc, hI, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ : ℂ) + (σ - 1 + t * I) = t * I by ring]
      ring

variable {ψ} in
include h hx hσ in

lemma remainder_fourier_eq (hψ : HasCompactSupport ψ) :
    ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * (𝓕 ψ) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * (𝓕 ψ) ((2 * π)⁻¹ * u))) = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).const_cpow (Or.inl (by simp [hx.ne']))
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    h.2.2.1.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [smoothedSum_fourier_eq h ψ hx hσ, poleTerm_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun t ↦ by grind [h.2.2.2 (hσt t)])

end FourierIdentities

section LimitingFourierIdentity

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hx : 1 ≤ x)

include h hx in
lemma bound_sum_log_range (n : ℕ) :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := (IsWienerIkehara.C_nonneg h)
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * ((i / x) * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2))⁻¹) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * ((i / x) * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2))⁻¹) :=
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (h.1 _)] using h.2.1 k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          positivity)
        ((antitone_ite_weight hx₀).antitoneOn _)
    _ ≤ C * (1 + ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹) := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_weight_le hx

include h hx in
lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹ :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    fun n ↦ by simpa using bound_sum_log_range h hx n

include h hx in
lemma tendsto_smoothedSum :
    Tendsto ((fun σ : ℝ => (∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * (𝓕 Ψ) ((2 * π)⁻¹ * log (n / x))))) (𝓝[>] 1) (𝓝 ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 Ψ) ((2 * π)⁻¹ * log (n / x))))) := by
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range h hx).mul_left (((𝓕 Ψ).seminorm ℝ 0 0 + (𝓕 Ψ).seminorm ℝ 2 0))) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      exact (continuous_const.div ((by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ)).const_cpow
        (Or.inl (by simp [hn]))) (fun σ ↦ by simp [hn])).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
lemma tendsto_poleTerm :
    Tendsto ((fun σ : ℝ => ((A : ℂ) * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * (𝓕 Ψ) ((2 * π)⁻¹ * u)))) (𝓝[>] 1) (𝓝 (((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 Ψ) ((2 * π)⁻¹ * u)))) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ ((2 * π)⁻¹ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include h in
lemma tendsto_remainder_one_fourier_of_hasCompactSupport (hΨ : HasCompactSupport Ψ) :
    Tendsto ((fun x : ℝ => ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 Ψ) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 Ψ) ((2 * π)⁻¹ * u))))) atTop (𝓝 0) := by
  refine (tendsto_integral_cpow_mul_I_smul_atTop fun t ↦ G (1 + t * I) * Ψ t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).const_cpow
      (Or.inl (by simp [(zero_lt_one.trans_le hx).ne']))
  have hcont : ContinuousOn (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (Ici 1) := by
    refine continuousOn_integral_of_compact_support hΨ.isCompact ?_ fun σ t _ ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((h.2.2.1.comp (by fun_prop) fun p hp ↦ ?_).mul
      (Ψ.continuous.comp continuous_snd).continuousOn).mul (hcpow.comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  rw [tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_smoothedSum h Ψ hx).sub (tendsto_poleTerm Ψ hx))
    ((hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventuallyEq_nhdsWithin_iff.mpr <| .of_forall fun σ hσ ↦
      remainder_fourier_eq h (by linarith) hσ hΨ)]
  simp only [ofReal_one, smul_eq_mul]
  congr with t
  ring

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

include h hx in
set_option maxHeartbeats 1200000 in
lemma summable_term_mul : Summable fun n ↦ ‖term (fun n : ℕ ↦ (f n : ℂ)) 1 n * 𝓕 Ψ ((2 * π)⁻¹ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range h hx).mul_left (((𝓕 Ψ).seminorm ℝ 0 0 + (𝓕 Ψ).seminorm ℝ 2 0)))

include h hx in

lemma remainder_one_fourier_sub (φ φ' : 𝓢(ℝ, ℂ)) :
    ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 (φ - φ')) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 (φ - φ')) ((2 * π)⁻¹ * u))) = ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 φ) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 φ) ((2 * π)⁻¹ * u))) - ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 φ') ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 φ') ((2 * π)⁻¹ * u))) := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul h ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ ((2 * π)⁻¹ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  simp only [poleTerm_one, ofReal_one]
  simp only [fourier_sub, sub_apply, mul_sub]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include h in

set_option maxHeartbeats 1200000 in
lemma exists_norm_remainder_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 φ) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 φ) ((2 * π)⁻¹ * u)))‖ ≤ ((𝓕 φ).seminorm ℝ 0 0 + (𝓕 φ).seminorm ℝ 2 0) * K := by
  refine ⟨C * (1 + ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹) + |A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹,
    fun φ x hx ↦ ?_⟩
  have h₁ : ‖(∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 φ) ((2 * π)⁻¹ * log (n / x)))‖ ≤
      ((𝓕 φ).seminorm ℝ 0 0 + (𝓕 φ).seminorm ℝ 2 0) * (C * (1 + ∫ t in Ioi 0, (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹)) := by
    rw [ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul h φ hx)).trans ?_
    calc
      _ ≤ ∑' n, ((𝓕 φ).seminorm ℝ 0 0 + (𝓕 φ).seminorm ℝ 2 0) * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul h φ hx).tsum_mono
          ((summable_sum_log_range h hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range h hx)) (fourierSeminorm_nonneg φ)
  have h₂ : ‖((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 φ) ((2 * π)⁻¹ * u))‖ ≤
      ((𝓕 φ).seminorm ℝ 0 0 + (𝓕 φ).seminorm ℝ 2 0) * (|A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹) := by
    simp only [poleTerm_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  grind [norm_sub_le]

include h in
lemma tendsto_remainder_one_fourier : Tendsto ((fun x : ℝ => ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 Ψ) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 Ψ) ((2 * π)⁻¹ * u))))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_remainder_one_le h
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | ((𝓕 (Ψ - φ)).seminorm ℝ 0 0 + (𝓕 (Ψ - φ)).seminorm ℝ 2 0) * K < ε / 2}
    (isOpen_lt ((continuous_fourierSeminorm.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_remainder_one_fourier_of_hasCompactSupport h φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  grind [remainder_one_fourier_sub h hx Ψ φ, norm_sub_norm_le, hK (Ψ - φ) hx]

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hsmooth hsupp hplus in

lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g ((2 * π)⁻¹ * log y) = y * ψ y := by
  let k x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have hk : ContDiff ℝ ∞ k := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := by fun_prop
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have hk' : HasCompactSupport k := by
    have := (hsupp.comp_exp fun h₀ ↦ lt_irrefl (0:ℝ) (Set.mem_Ioi.mp (hplus h₀))).comp_smul two_pi_pos.ne'
    simpa using! this.mul_left
  refine ⟨𝓕⁻ (hk'.toSchwartzMap hk), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, k]
  field_simp
  simp [exp_log hy]

include h hsmooth hsupp hplus in

lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  have hψ₀ : ψ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h₀ ↦ lt_irrefl (0:ℝ) (Set.mem_Ioi.mp (hplus h₀))
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have key : ∀ᶠ x in atTop,
      ((∑' n, term (fun n : ℕ ↦ (f n : ℂ)) (1 : ℝ) n * (𝓕 g) ((2 * π)⁻¹ * log (n / x))) -
        ((A : ℂ) * ↑(x ^ (1 - (1 : ℝ))) * ∫ u in Ici (-log x), (rexp (-u * ((1 : ℝ) - 1)) : ℂ) * (𝓕 g) ((2 * π)⁻¹ * u))) = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually
      (eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero (μ := volume) hψ₀)] with x hx hint
    simp only [poleTerm_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hψ₀.self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_remainder_one_fourier h g).congr' key

end Smooth

include h in

lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth h
    (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
    (by rwa [tsupport, support_comp_eq]; simp))
  simp only [comp_apply, ofRealCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at this
  exact_mod_cast this

lemma exists_cutoff {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ y in Ioi 0, ψ y ∈ Icc (c - b) (d - a) := by
  obtain ⟨ψ, hψ, hcs, hts, hle, hle', hint⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hab hbc hcd
  have hts' : tsupport ψ ⊆ Ioi 0 := hts.trans fun y hy ↦ ha.trans_lt hy.1
  refine ⟨ψ, hψ, hcs, hts', hle, hle', ?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hts' h')]

include h in

theorem _root_.IsWienerIkehara.A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨hint, -⟩⟩ :=
    exists_cutoff zero_le_one one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ₀ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (hle y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real h hψ hcs hts) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (h.1 n) (hψ₀ _)) hx

include h in
lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < A * (1 - 3 * ε) := by
    have : ContinuousWithinAt (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0 := by fun_prop
    exact this (Ioi_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))).exists
  obtain ⟨ψ, hψ, hcs, hts, -, hle, ⟨hint, -⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [(IsWienerIkehara.A_nonneg h)])
    (a := c)), eventually_gt_atTop 0] with N hN _
  have hN₀ : (0 : ℝ) < N := by norm_cast
  refine hN.trans_le ?_
  simp only [comp_apply]
  grw [(hle.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico_natCast_div (hx := hN₀), zero_mul, one_mul, Nat.ceil_zero,
    Nat.ceil_natCast, Nat.Ico_zero_eq_range]
  exacts [h.1 _, hcs.summable_mul_natCast_div f hN₀.ne', (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne']

include h in
lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + 2 * C * ε + ε < c := by
    have : ContinuousWithinAt (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0 := by fun_prop
    exact this (Iio_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨-, hint⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by nlinarith [(IsWienerIkehara.A_nonneg h)]
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN _ hN'
  have hN₀ : (0 : ℝ) < N := by norm_cast
  have hsum : ∑ i ∈ .Ico ⌈2 * ε * N⌉₊ N, f i = ∑' n, f n * indicator (Ico (2 * ε) 1) 1 (n / N) := by
    rw [tsum_mul_indicator_Ico_natCast_div (hx := hN₀), one_mul, Nat.ceil_natCast]
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, hsum, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans hle) _, (by exact hN : (∑' n, f n * ψ (n / N)) / N < _),
    h.2.1, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN']
  · field_simp
    grind
  · exact (IsWienerIkehara.C_nonneg h)
  · positivity
  exacts [h.1 _, (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne',
    hcs.summable_mul_natCast_div f hN₀.ne']

include h in

theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div h, fun _ ↦ eventually_sum_range_div_lt h⟩

include h in

theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div h).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara

end

namespace PNTAux

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology ArithmeticFunction.vonMangoldt

theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_id_iff_tendsto (by simp)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

theorem tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    ⟨residueClass_nonneg a,
      fun N => (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N),
      continuousOn_LFunctionResidueClassAux a,
      fun s hs => by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring⟩

theorem tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

theorem tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

theorem tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1) := by
  simpa using (tendsto_psi_div_atTop.sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
    fun x ↦ by grind [Pi.sub_apply]

theorem exists_prime_of_theta_lt {a b} (hab : θ a < θ b) :
    ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc a b := by
  have : ⌊a⌋₊ ≤ ⌊b⌋₊ := by
    rw [theta_eq_theta_coe_floor a, theta_eq_theta_coe_floor b] at hab
    contrapose! hab
    exact theta_mono (mod_cast hab.le)
  have : θ b = ∑ p ∈ primesLE ⌊b⌋₊ \ primesLE ⌊a⌋₊, log (p : ℝ) + θ a := by
    simp_rw [theta_eq_sum_primesLE, sum_sdiff (primesLE_mono this)]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ ⌊b⌋₊.primesLE \ ⌊a⌋₊.primesLE :=
    nonempty_of_sum_ne_zero <| by simpa [this] using hab.ne'
  simp_rw [Finset.mem_sdiff, mem_primesLE] at hp
  obtain ⟨⟨hpb, hpp⟩, _⟩ := hp
  refine ⟨p, hpp, ?_, ?_⟩
  · grw [lt_floor_add_one a]
    norm_cast
    grind
  · grind [le_floor_iff, one_le_floor_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/erdos-558.R3.H3.lean#L968-L979 (via LTS Wiki)
theorem eventually_exists_prime_mem_Ioc {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc x ((1 + ε) * x) := by
  have : Tendsto (fun x ↦ θ ((1 + ε) * x) / ((1 + ε) * x)) atTop (𝓝 1) :=
    tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  have : Tendsto (fun x ↦ θ ((1 + ε) * x) / x) atTop (𝓝 (1 + ε)) := by
    convert (this.mul_const (1 + ε)).congr' ?_
    · simp
    · filter_upwards [eventually_gt_atTop 0] with x hx; field_simp [hx.ne']
  have : Tendsto (fun x ↦ (θ ((1 + ε) * x) - θ x) / x) atTop (𝓝 ε) := by
    grind [this.sub tendsto_theta_div_atTop]
  filter_upwards [this.eventually_const_lt hε, eventually_gt_atTop 0] with x _ hx
  exact exists_prime_of_theta_lt (by grind [lt_div_iff₀ hx])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/erdos-558.R3.H3.lean#L981-L989 (via LTS Wiki)
theorem eventually_exists_prime_mem_Ioc_sub {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc ((1 - ε) * x) x := by
  wlog hε1 : ε < 1
  · filter_upwards [this (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num), eventually_ge_atTop 0]
      with x ⟨p, hp, h1, h2⟩ hx
    exact ⟨p, hp, by nlinarith, h2⟩
  filter_upwards [(tendsto_id.const_mul_atTop (by linarith : 0 < 1 - ε)).eventually
    (eventually_exists_prime_mem_Ioc hε), eventually_ge_atTop 0] with x ⟨p, hp, h1, h2⟩ hx
  exact ⟨p, hp, h1, h2.trans (by rw [id_eq]; nlinarith [mul_nonneg (sq_nonneg ε) hx])⟩

end PNTAux

namespace OMA.R_mo_304251_R2_H2_R1

open OMA.S_mo_304251
open Finset

/-- The two binomial terms left over after cancelling one copy of
    choose(k,j). This works when either side vanishes as well. -/
lemma choose_identity (k m j : ℕ) (hj : j ≤ k) :
    (k+m+j+1).choose (3*k+1) * (3*k+1).choose k * k.choose j =
    (k+m+1).choose (2*k+1) * (k+m+1+j).choose j * (m-k).choose (k-j) := by
  rw [mul_assoc, Nat.choose_mul hj, ← mul_assoc,
    Nat.choose_mul (show j ≤ 3*k+1 by omega)]
  rw [show k+m+j+1 = k+m+1+j by omega, Nat.add_sub_cancel]
  rw [← Nat.choose_symm (show k-j ≤ 3*k+1-j by omega),
    show 3*k+1-j-(k-j)=2*k+1 by omega]
  rw [mul_assoc, Nat.choose_mul (show 2*k+1 ≤ 3*k+1-j by omega),
    show 3*k+1-j-(2*k+1)=k-j by omega,
    show k+m+1-(2*k+1)=m-k by omega]
  ac_rfl

section Normalized
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma normalization (k m : ℕ) :
    ((3*k+1).choose k : ℤ) * racahSum k m =
      (-1:ℤ)^(k+m) * (k+m+1).choose (2*k+1) * F k (k+m+1) (m-k) := by
  rw [hF,racahSum,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have eq := congrArg (Nat.cast : ℕ → ℤ) (choose_identity k m j
    (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp only [Nat.cast_mul] at eq
  rw [pow_add]
  linear_combination (-1:ℤ)^(k+m) * (-1:ℤ)^j * (k.choose j : ℤ)^2 * eq

include hF in
lemma normalized_zero_iff (k m : ℕ) (h : k ≤ m) :
    racahSum k m = 0 ↔ F k (k+m+1) (m-k) = 0 := by
  have h₁ : ((3*k+1).choose k : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 3*k+1 by omega)).ne'
  have h₂ : ((k+m+1).choose (2*k+1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2*k+1 ≤ k+m+1 by omega)).ne'
  have hu := congrArg (fun x : ℤ => x = 0) (normalization F hF k m)
  simpa only [mul_eq_zero,h₁,h₂,pow_ne_zero _ (show (-1:ℤ) ≠ 0 by decide),false_or] using iff_of_eq hu

include hF in
lemma digit_zero (a b : ℕ) : F 0 a b = 1 := by simp [hF]

include hF in
lemma digit_one (a b : ℕ) : F 1 a b = (b : ℤ) - a - 1 := by
  simp [hF,sum_range_succ]
  ring

end Normalized

section Congruence
variable {p : ℕ} [Fact p.Prime]

lemma lucas (n k : ℕ) : (n.choose k : ZMod p) =
    ((n%p).choose (k%p) : ZMod p) * (n/p).choose (k/p) := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma neg_lucas (j : ℕ) :
    (-1:ZMod p)^j = (-1:ZMod p)^(j%p) * (-1:ZMod p)^(j/p) := by
  have eq : (-1:ZMod p)^p = -1 := by
    have hp := Fact.out (p:=p.Prime)
    rcases hp.eq_two_or_odd with h|h
    · subst p
      rw [neg_sq,one_pow,eq_neg_iff_add_eq_zero,one_add_one_eq_two]
      exact ZMod.natCast_self 2
    · apply Odd.neg_one_pow
      exact Nat.odd_iff.mpr h
  conv_lhs => rw [← Nat.mod_add_div j p,pow_add,pow_mul,eq]

lemma rising_lucas (a j : ℕ) : ((a+j).choose j : ZMod p) =
    ((a%p+j%p).choose (j%p) : ZMod p) * (a/p+j/p).choose (j/p) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hu := Nat.mod_lt a hp
  have hv := Nat.mod_lt j hp
  have eq : a+j=a%p+j%p+p*(a/p+j/p) := by
    rw [mul_add]
    have := Nat.mod_add_div a p
    have := Nat.mod_add_div j p
    omega
  rw [lucas,eq,Nat.add_mul_mod_self_left]
  by_cases h : a%p+j%p < p
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h,zero_add,Nat.mod_eq_of_lt h]
  · have ht : (a%p+j%p)%p < j%p := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.choose_eq_zero_of_lt ht,Nat.cast_zero,zero_mul,
      lucas (a%p+j%p) (j%p),Nat.mod_eq_of_lt hv,Nat.choose_eq_zero_of_lt ht,
      Nat.cast_zero,zero_mul,zero_mul]

lemma subtract_lucas {k j : ℕ} (b : ℕ) (h : j%p ≤ k%p) (hu : j/p ≤ k/p) :
    (b.choose (k-j) : ZMod p) =
      ((b%p).choose (k%p-j%p) : ZMod p) * (b/p).choose (k/p-j/p) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hl : k%p-j%p < p := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hp)
  have he : k-j=k%p-j%p+p*(k/p-j/p) := by
    rw [Nat.mul_sub]
    have hv := Nat.mul_le_mul_left p hu
    have := Nat.mod_add_div k p
    have := Nat.mod_add_div j p
    omega
  rw [lucas,he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
    Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,zero_add]

end Congruence

lemma sum_blocks {R : Type} [AddCommMonoid R] (f : ℕ → R) (p n : ℕ) :
    ∑ j ∈ range (p*n), f j = ∑ u ∈ range n, ∑ v ∈ range p, f (v+p*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [Nat.add_comm])

lemma sum_pad {R : Type} [AddCommMonoid R] (f : ℕ → R) (k n : ℕ) (hn : k ≤ n)
    (hz : ∀ i, k ≤ i → f i = 0) :
    ∑ i ∈ range k, f i = ∑ i ∈ range n, f i := by
  apply sum_subset (range_mono hn)
  exact fun i _ h => hz i (by simpa using h)

section Digits
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
/-- A complete digit rule with no restrictions on the prime or the digits. -/
theorem lucas_step {p : ℕ} (hp : p.Prime) (k a b : ℕ) :
    (F k a b : ZMod p) =
      (F (k%p) (a%p) (b%p) : ZMod p) * F (k/p) (a/p) (b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let g (u v w j : ℕ) : ZMod p :=
    (-1)^j * (u.choose j : ZMod p)^2 * (v+j).choose j * w.choose (u-j)
  have castF (u v w : ℕ) : (F u v w : ZMod p) = ∑ j ∈ range (u+1), g u v w j := by
    simp only [hF,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,g]
  have zero (u v w j : ℕ) (hj : u+1 ≤ j) : g u v w j = 0 := by
    simp [g,Nat.choose_eq_zero_of_lt (show u < j by omega)]
  have hp₀ := hp.pos
  have hk := Nat.mod_lt k hp₀
  have hi : k+1 ≤ p*(k/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div k p
    omega
  rw [castF,castF,castF,sum_pad _ _ _ hi (zero k a b),
    sum_pad _ _ p (show k%p+1 ≤ p by omega) (zero (k%p) (a%p) (b%p)),
    sum_blocks,mul_sum]
  apply sum_congr rfl
  intro u hu
  have hu' : u ≤ k/p := by simpa using hu
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  have hv' := mem_range.mp hv
  let j := v+p*u
  have jm : j%p = v := by simp [j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv']
  have jd : j/p = u := by
    rw [show j = v+p*u from rfl,Nat.add_mul_div_left _ _ hp₀,Nat.div_eq_of_lt hv',zero_add]
  change g k a b j = _
  by_cases h : j%p ≤ k%p
  · unfold g
    rw [neg_lucas j,lucas k j,rising_lucas a j,subtract_lucas b h (by omega),
      jm,jd]
    ring
  · rw [zero _ _ _ v (by omega),zero_mul]
    unfold g
    rw [lucas k j,Nat.choose_eq_zero_of_lt (by omega : k%p < j%p)]
    simp

include hF in
/-- All lower digits and one final tail. -/
theorem lucas_iterate {p : ℕ} (hp : p.Prime) (k a b h : ℕ) :
    (F k a b : ZMod p) =
      (∏ i ∈ range h, (F (k/p^i%p) (a/p^i%p) (b/p^i%p) : ZMod p)) *
      F (k/p^h) (a/p^h) (b/p^h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ = _ := ih
      _ = _ := by
        rw [lucas_step F hF hp (k/p^h) (a/p^h) (b/p^h),prod_range_succ,
          pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul,mul_assoc]

include hF in
theorem lucas_product {p : ℕ} (hp : p.Prime) (k a b h : ℕ) (hk : k < p^h) :
    (F k a b : ZMod p) =
      ∏ i ∈ range h, (F (k/p^i%p) (a/p^i%p) (b/p^i%p) : ZMod p) := by
  rw [lucas_iterate F hF hp k a b h,Nat.div_eq_of_lt hk,digit_zero F hF,
    Int.cast_one,mul_one]

end Digits

lemma next_carry {p k a b c : ℕ} (hp : 0 < p) (ha : a=b+2*k+c)
    (h : 2*(k%p)+c ≤ p) :
    ∃ c' : ℕ, c' ≤ 1 ∧ a/p=b/p+2*(k/p)+c' ∧
      (2*(k%p)+c=p → c'=1) := by
  let r := b%p+2*(k%p)+c
  have hb := Nat.mod_lt b hp
  have hr : r < p*2 := by dsimp [r]; omega
  have he : a=r+p*(b/p+2*(k/p)) := by
    have eq := Nat.mod_add_div b p
    have eq' := Nat.mod_add_div k p
    calc
      a = (b%p+p*(b/p))+2*(k%p+p*(k/p))+c := by rw [eq,eq',ha]
      _ = _ := by unfold r;ring
  refine ⟨r/p,?_,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · rw [he,Nat.add_mul_div_left _ _ hp,Nat.add_comm]
  · intro hs
    have hlo := (Nat.le_div_iff_mul_le hp).mpr (show 1*p ≤ r by dsimp [r]; omega)
    have hhi := (Nat.div_lt_iff_lt_mul hp).mpr (show r < 2*p by omega)
    omega

lemma residue_digit {p k a b c : ℕ} (ha : a=b+2*k+c) :
    a%p=(b%p+2*(k%p)+c)%p := by
  simp [ha,Nat.add_mod,Nat.mul_mod]

lemma next_digit {p k i : ℕ} : k/p/p^i%p = k/p^(i+1)%p := by
  rw [Nat.div_div_eq_div_mul,pow_succ']

section Rows
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma digit_one_safe {p c a b : ℕ}
    (ha : a=(b+2*1+c)%p) (hn : ¬ p ∣ 3+c) : (F 1 a b : ZMod p) ≠ 0 := by
  have hz : ((3+c:ℕ) : ZMod p) ≠ 0 := fun h =>
    hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [digit_one F hF,ha]
  push_cast at hz ⊢
  convert neg_ne_zero.mpr hz using 1
  ring

include hF in
theorem safe_digits {p : ℕ} (hp : p.Prime) (k a b c : ℕ) (ha : a=b+2*k+c)
    (hc : c ≤ 1)
    (hd : ∀ i : ℕ, let d := k / p^i % p
      2*d+1 ≤ p ∧ ∀ t ≤ 1, ∀ r < p,
        (F d ((r+2*d+t)%p) r : ZMod p) ≠ 0) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  induction k using Nat.strong_induction_on generalizing a b c with
  | h k ih =>
    by_cases he : k = 0
    · subst k
      rw [digit_zero F hF,Int.cast_one]
      exact one_ne_zero
    have hs := hd 0
    simp only [pow_zero,Nat.div_one] at hs
    obtain ⟨t,ht,heq,_⟩ := next_carry hp.pos ha (by have := hs.1;omega)
    rw [lucas_step F hF hp,residue_digit (p:=p) ha]
    apply mul_ne_zero (hs.2 c hc (b%p) (Nat.mod_lt _ hp.pos))
    apply ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero he) hp.one_lt) _ _ t heq ht
    intro i
    simpa only [next_digit] using hd (i+1)

end Rows

section ZeroOne
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma zero_one_criterion {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (k a b c : ℕ) (ha : a=b+2*k+c) (hc : c ≤ 1)
    (hd : ∀ i : ℕ, k / p^i % p ≤ 1) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply safe_digits F hF hp k a b c ha hc
  intro i
  have hi := hd i
  dsimp only
  refine ⟨by omega,?_⟩
  intro t ht r _
  rcases (show k/p^i%p=0 ∨ k/p^i%p=1 by omega) with h|h
  · rw [h,digit_zero F hF,Int.cast_one]
    exact one_ne_zero
  · rw [h]
    exact digit_one_safe F hF rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

include hF in
lemma repunit_three (k a b : ℕ) (ha : a=b+2*k+1)
    (hd : ∃ i : ℕ, 2*k+1=3^i) : (F k a b : ZMod 3) ≠ 0 := by
  obtain ⟨i,hi⟩ := hd
  induction i generalizing k a b with
  | zero =>
    have hk : k=0 := by rw [pow_zero] at hi; omega
    rw [hk,digit_zero F hF,Int.cast_one]
    exact one_ne_zero
  | succ i ih =>
    rw [pow_succ] at hi
    have hm : k%3 = 1 := by omega
    obtain ⟨t,_,he,ht⟩ := next_carry (show 0<3 by decide) ha (by omega)
    rw [ht (by omega)] at he
    rw [lucas_step F hF Nat.prime_three,residue_digit (p:=3) ha,hm]
    apply mul_ne_zero
    · exact digit_one_safe F hF rfl (by decide)
    · exact ih _ _ _ he (by omega)

end ZeroOne

/-- All base-p rows with digits in {0,1}, at any prime p ≥ 5. -/
theorem racah_zero_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (k m : ℕ)
    (hm : k ≤ m) (hd : ∀ i : ℕ, k / p^i % p ≤ 1) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  apply zero_one_criterion F (fun _ _ _ => rfl) hp h5 k (k+m+1) (m-k) 1
    (by omega) (by omega) hd
  rw [hz,Int.cast_zero]

/-- All rows whose ternary expansion consists solely of ones. -/
theorem racah_ternary (k m i : ℕ) (hm : k ≤ m) (hi : 2*k+1=3^i) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  apply repunit_three F (fun _ _ _ => rfl) k (k+m+1) (m-k) (by omega) ⟨i,hi⟩
  rw [hz,Int.cast_zero]

section Cert
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma final_digit {p : ℕ} (hp : p.Prime) (k a b : ℕ) (hk : k < p) :
    (F k a b : ZMod p) = F k (a%p) (b%p) := by
  rw [lucas_step F hF hp,Nat.div_eq_of_lt hk,digit_zero F hF,Int.cast_one,mul_one,
    Nat.mod_eq_of_lt hk]

include hF in
lemma two_digits {p : ℕ} (hp : p.Prime) (k a b s q : ℕ)
    (ha : a=b+2*k+1) (hk : k=s+p*q) (hs : 2*s+1 ≤ p) (hq : q < p)
    (lo : ∀ r < p, (F s ((r+2*s+1)%p) r : ZMod p) ≠ 0)
    (hi : ∀ c ≤ 1, ∀ r < p, (F q ((r+2*q+c)%p) r : ZMod p) ≠ 0) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hm⟩ := (Nat.div_mod_unique hp.pos).mpr
    (show s+p*q=k ∧ s < p from ⟨hk.symm,by omega⟩)
  obtain ⟨c,hc,he,_⟩ := next_carry hp.pos ha (by omega)
  rw [lucas_step F hF hp,residue_digit (p:=p) ha,hm,hd]
  apply mul_ne_zero (lo _ (Nat.mod_lt _ hp.pos))
  rw [final_digit F hF hp _ _ _ hq,residue_digit (p:=p) he,hd,Nat.mod_eq_of_lt hq]
  exact hi c hc _ (Nat.mod_lt _ hp.pos)

include hF in
lemma high_one {p : ℕ} (h5 : 5 ≤ p) (t : ℕ) (ht : t ≤ 1) (r : ℕ) :
    (F 1 ((r+2*1+t)%p) r : ZMod p) ≠ 0 :=
  digit_one_safe F hF rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

include hF in
lemma high_zero {p : ℕ} (hp : p.Prime) (t r : ℕ) :
    (F 0 ((r+2*0+t)%p) r : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [digit_zero F hF,Int.cast_one]
  exact one_ne_zero

end Cert

/-- The test for k = s+p q only involves the two digits. A single
    certificate rules out every m ≥ k, with arbitrary higher digits. -/
theorem row_certificate (p s q k : ℕ) (hp : p.Prime) (he : k=s+p*q)
    (hs : 2*s+1 ≤ p) (hq : q < p)
    (lo : ∀ r : Fin p, (∑ j ∈ range (s+1),
      (-1:ℤ)^j * (Nat.fast_choose s j : ℤ)^2 *
      Nat.fast_choose ((r.val+2*s+1)%p+j) j * Nat.fast_choose r.val (s-j)) % p ≠ 0)
    (hi : q=0 ∨ (q=1 ∧ 5 ≤ p) ∨
       ∀ c : Fin 2, ∀ r : Fin p, (∑ j ∈ range (q+1),
        (-1:ℤ)^j * (Nat.fast_choose q j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*q+c.val)%p+j) j * Nat.fast_choose r.val (q-j)) % p ≠ 0)
    (m : ℕ) (hm : k ≤ m) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  have unfoldF (k a b : ℕ) : F k a b = ∑ j ∈ range (k+1),
      (-1:ℤ)^j * (Nat.fast_choose k j : ℤ)^2 *
      Nat.fast_choose (a+j) j * Nat.fast_choose b (k-j) := by
    unfold F
    rw [Nat.choose_eq_fast_choose]
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  suffices (F k (k+m+1) (m-k) : ZMod p) ≠ 0 by exact this (by rw [hz,Int.cast_zero])
  apply two_digits F (fun _ _ _ => rfl) hp _ _ _ s q (by omega) he hs hq
  · intro r hr h
    apply lo ⟨r,hr⟩
    rw [← unfoldF]
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  · intro t ht r hr
    rcases hi with hq|⟨hq,h5⟩|hf
    · rw [hq]
      exact high_zero F (fun _ _ _ => rfl) hp t r
    · rw [hq]
      exact high_one F (fun _ _ _ => rfl) h5 t ht r
    · intro h
      apply hf ⟨t,by omega⟩ ⟨r,hr⟩
      rw [← unfoldF]
      exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

lemma zero_one_pair {p k : ℕ} (hs : k%p ≤ 1)
    (h : ∀ i : ℕ, k/p/p^i%p ≤ 1) : ∀ i : ℕ, k/p^i%p ≤ 1 := by
  intro i
  cases i with
  | zero => simpa using hs
  | succ i => rw [← next_digit]; exact h i

lemma zero_one_stop (p : ℕ) : ∀ i : ℕ, 0/p^i%p ≤ 1 := by simp

theorem power_rows {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (i m : ℕ) (hm : p^i ≤ m) :
    racahSum (p^i) m ≠ 0 := by
  apply racah_zero_one hp h5 _ _ hm
  clear hm
  induction i with
  | zero =>
    rw [pow_zero]
    exact fun j => le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
  | succ i ih =>
    rw [pow_succ']
    apply zero_one_pair
    · simp
    · rwa [Nat.mul_div_cancel_left _ hp.pos]

/- A compact table of primes for the first 128 rows. Entries zero
    use the repunit and binary-digit theorems instead. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem racah_small (k m : ℕ) (hk : 3 ≤ k) (hu : k ≤ 130) (hm : k ≤ m) :
    racahSum k m ≠ 0 := by
  let primes : List ℕ := [
    7, 0, 5, 5, 7, 7, 19, 7, 11, 11, 13, 13, 59, 13, 17, 17,
    19, 19, 17, 17, 23, 23, 0, 23, 83, 23, 29, 29, 31, 31, 29, 11,
    31, 31, 37, 37, 13, 37, 41, 41, 43, 43, 41, 43, 47, 47, 43, 47,
    47, 43, 53, 53, 43, 53, 53, 179, 59, 59, 61, 61, 59, 53, 61, 59,
    67, 67, 59, 61, 71, 71, 73, 73, 71, 67, 73, 71, 79, 79, 73, 73,
    83, 83, 73, 83, 83, 79, 89, 89, 83, 89, 79, 73, 89, 89, 97, 97,
    89, 97, 101, 101, 103, 103, 101, 97, 107, 107, 109, 109, 101, 109, 113, 113,
    109, 113, 113, 109, 109, 113, 109, 113, 113, 113, 113, 107, 127, 127, 109, 0]
  have checked : ∀ i : Fin 128, let n := i.val+3
    let p := primes.getD i.val 0
    let s := n%p
    let q := n/p
    n=4 ∨ n=25 ∨ n=130 ∨
    (p.Prime ∧ 2*s+1 ≤ p ∧ q < p ∧
      (∀ r : Fin p, (∑ j ∈ range (s+1),
        (-1:ℤ)^j * (Nat.fast_choose s j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*s+1)%p+j) j * Nat.fast_choose r.val (s-j)) % p ≠ 0) ∧
      (q=0 ∨ (q=1 ∧ 5 ≤ p) ∨
       ∀ c : Fin 2, ∀ r : Fin p, (∑ j ∈ range (q+1),
        (-1:ℤ)^j * (Nat.fast_choose q j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*q+c.val)%p+j) j * Nat.fast_choose r.val (q-j)) % p ≠ 0)) := by
    unfold primes
    decide +kernel
  have h := checked ⟨k-3,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hk] at h
  rcases h with rfl|rfl|rfl|⟨hp,hs,hq,lo,hi⟩
  · exact racah_ternary 4 m 2 hm (by decide)
  · apply racah_zero_one (show Nat.Prime 5 by decide) (by decide) _ _ hm
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    exact zero_one_stop 5
  · apply racah_zero_one (show Nat.Prime 5 by decide) (by decide) _ _ hm
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    exact zero_one_stop 5
  · exact row_certificate _ _ _ k hp (Nat.mod_add_div _ _).symm hs hq lo hi m hm

/- The recurrence and two initial values are due to @ygurski-hash,
   who checked this telescoping proof in the first reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_mul_right_int (n r : ℕ) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      ((n : ℤ) - (r : ℤ) + 1) * (Nat.choose n (r - 1) : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases h : r' ≤ n
  · have hnat := Nat.choose_succ_right_eq n r'
    have hcast : ((Nat.choose n (r' + 1) * (r' + 1) : ℕ) : ℤ) =
        ((Nat.choose n r' * (n - r') : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hcast ⊢
    linarith
  · have h1 : Nat.choose n (r' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n r' = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_mul_left_int (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      (n : ℤ) * (Nat.choose (n - 1) (r - 1) : ℤ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  have hnat := Nat.add_one_mul_choose_eq n' r'
  have hcast : (((n' + 1) * Nat.choose n' r' : ℕ) : ℤ) =
      ((Nat.choose (n' + 1) (r' + 1) * (r' + 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_cube_shift (k j : ℕ) (hj : j ≤ k) :
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3 =
      ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by
  have hnat := Nat.choose_succ_right_eq k j
  have hcast : ((Nat.choose k (j + 1) * (j + 1) : ℕ) : ℤ) =
      ((Nat.choose k j * (k - j) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hj] at hcast
  have h1 : ((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) =
      ((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ) := by push_cast; linarith
  calc
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3
      = (((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ)) ^ 3 := by ring
    _ = (((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ)) ^ 3 := by rw [h1]
    _ = ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma telescope_term (k x j : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) (hj : j ≤ k) :
    ((x : ℤ) - k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
      ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    ((x : ℤ) + k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) =
    ((-1 : ℤ) ^ (k + (j + 1) + 1) * ((j + 1 : ℕ) : ℤ) ^ 3 *
      (Nat.choose (x + k + (j + 1) - 1) (3 * k) : ℤ) * (Nat.choose k (j + 1) : ℤ) ^ 3) -
    ((-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
      (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3) := by
  set N : ℕ := x + k + j
  set R : ℕ := 3 * k + 1
  have hN : 1 ≤ N := by omega
  have hR : 1 ≤ R := by omega
  have hN1 : x + 1 + k + j = N + 1 := by omega
  have hNm1 : x - 1 + k + j = N - 1 := by omega
  have hG1 : x + k + (j + 1) - 1 = N := by omega
  have hG0 : x + k + j - 1 = N - 1 := by omega
  have hRsub : R - 1 = 3 * k := by omega
  rw [hN1, hNm1, hG1, hG0]
  have hsign1 : (-1 : ℤ) ^ (k + (j + 1) + 1) = (-1 : ℤ) ^ (k + j) := by
    rw [show k + (j + 1) + 1 = (k + j) + 2 by omega, pow_add]; ring
  have hsign0 : (-1 : ℤ) ^ (k + j + 1) = -((-1 : ℤ) ^ (k + j)) := by
    rw [pow_succ]; ring
  rw [hsign1, hsign0]
  have hcube := choose_cube_shift k j hj
  have hrhs :
      (-1 : ℤ) ^ (k + j) * ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose N (3 * k) : ℤ) *
        (Nat.choose k (j + 1) : ℤ) ^ 3 -
      -(-1 : ℤ) ^ (k + j) * (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) *
        (Nat.choose k j : ℤ) ^ 3 =
      (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
         (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ)) := by
    linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose N (3 * k) : ℤ) * hcube
  rw [hrhs]
  have hcore :
      ((x : ℤ) - k) ^ 3 * (Nat.choose (N + 1) R : ℤ) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * (Nat.choose N R : ℤ) +
      ((x : ℤ) + k) ^ 3 * (Nat.choose (N - 1) R : ℤ) =
      ((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
      (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) := by
    have hNR_ne : ((N : ℤ) * (R : ℤ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hNR_ne
    have hpas : (Nat.choose (N + 1) R : ℤ) =
        (Nat.choose N R : ℤ) + (Nat.choose N (3 * k) : ℤ) := by
      have h1 : Nat.choose (N + 1) (3 * k + 1) = Nat.choose N (3 * k) + Nat.choose N (3 * k + 1) :=
        Nat.choose_succ_succ N (3 * k)
      have h2 : (Nat.choose (N + 1) R : ℤ) = (Nat.choose N (3 * k) : ℤ) + (Nat.choose N R : ℤ) := by
        exact_mod_cast h1
      linarith
    have h1 := choose_mul_right_int N R hR
    rw [hRsub] at h1
    have h2 := choose_mul_left_int N R hN hR
    rw [hRsub] at h2
    have h3 := choose_mul_right_int (N - 1) R hR
    rw [hRsub] at h3
    have hNsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
    rw [hNsub] at h3
    have hNdef : (N : ℤ) = (x : ℤ) + (k : ℤ) + (j : ℤ) := by exact_mod_cast rfl
    have hRdef : (R : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast rfl
    have e1 : (N : ℤ) * (R : ℤ) * (Nat.choose N R : ℤ) =
        (N : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination (N : ℤ) * h1
    have e2 : (N : ℤ) * (R : ℤ) * (Nat.choose (N + 1) R : ℤ) =
        (N : ℤ) * ((N : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      rw [hpas]
      linear_combination e1
    have e3 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
        (R : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination -(R : ℤ) * h2 + (R : ℤ) * h1
    have e4 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) R : ℤ) =
        ((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      have htmp : (N : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
          ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by linarith
      linear_combination (N : ℤ) * h3 + ((N : ℤ) - (R : ℤ)) * htmp
    have hpoly :
        ((x : ℤ) - k) ^ 3 * ((N : ℤ) * ((N : ℤ) + 1)) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * ((N : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) +
        ((x : ℤ) + k) ^ 3 * (((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1)) -
        ((k : ℤ) - j) ^ 3 * ((N : ℤ) * (R : ℤ)) -
        (j : ℤ) ^ 3 * ((R : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) = 0 := by
      rw [hNdef, hRdef]; ring
    linear_combination
      ((x : ℤ) - k) ^ 3 * e2 +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * e1 +
      ((x : ℤ) + k) ^ 3 * e4 -
      (j : ℤ) ^ 3 * e3 +
      (Nat.choose N (3 * k) : ℤ) * hpoly
  linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 * hcore

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_eq_sign_mul (k m : ℕ) :
    racahSum k m = (-1 : ℤ) ^ m *
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 := by
  unfold racahSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : k + m + j + 1 = m + 1 + k + j := by omega
  have h2 : (-1 : ℤ) ^ (k + m + j) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_recurrence (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((m : ℤ) + 1 - k) ^ 3 * racahSum k (m + 1) +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) * racahSum k m +
    ((m : ℤ) + 1 + k) ^ 3 * racahSum k (m - 1) = 0 := by
  set x : ℕ := m + 1
  have hx : 1 ≤ x := by omega
  have hsum :
      ((x : ℤ) - k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      ((x : ℤ) + k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    let g : ℕ → ℤ := fun j =>
      (-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
        (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3
    have hcongr :
        (∑ j ∈ Finset.range (k + 1),
          (((x : ℤ) - k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            ((x : ℤ) + k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3))) =
        ∑ j ∈ Finset.range (k + 1), (g (j + 1) - g j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact telescope_term k x j hk hx hjle
    rw [hcongr, Finset.sum_range_sub g (k + 1)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgk : g (k + 1) = 0 := by
      simp [g]
    rw [hgk, hg0, sub_self]
  have hp := racahSum_eq_sign_mul k (m + 1)
  have h0 := racahSum_eq_sign_mul k m
  have hm1 := racahSum_eq_sign_mul k (m - 1)
  have hm1_idx : m - 1 + 1 = m := by omega
  have hsign_m : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
  have hsign_m1 : (-1 : ℤ) ^ (m - 1) = (-1 : ℤ) ^ (m + 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  rw [hm1_idx, hsign_m1] at hm1
  have hmul :
      (-1 : ℤ) ^ (m + 1) *
        (((x : ℤ) - k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        ((x : ℤ) + k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3)) = 0 := by
    rw [hsum, mul_zero]
  have hxcast : (x : ℤ) = (m : ℤ) + 1 := by exact_mod_cast rfl
  have hxm1 : x - 1 = m := by omega
  rw [hxm1, hxcast] at hmul
  dsimp only [x] at hmul
  rw [hp, h0, hm1]
  linear_combination hmul +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) *
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) *
      (by linarith [hsign_m] : (-1 : ℤ) ^ m + (-1 : ℤ) ^ (m + 1) = 0)

/-! ### The two starting values for the sign argument -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_sub_one (k : ℕ) (hk : 1 ≤ k) : racahSum k (k - 1) = 0 := by
  unfold racahSum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt : k + (k - 1) + j + 1 < 3 * k + 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_diag (k : ℕ) : racahSum k k = (-1 : ℤ) ^ k := by
  unfold racahSum
  rw [Finset.sum_range_succ]
  have hzero :
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k + k + j) * (Nat.choose (k + k + j + 1) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hlt : k + k + j + 1 < 3 * k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hzero, zero_add]
  have h3k : k + k + k + 1 = 3 * k + 1 := by omega
  rw [h3k, Nat.choose_self, Nat.choose_self]
  have hs : (-1 : ℤ) ^ (k + k + k) = (-1 : ℤ) ^ k := by
    rw [show k + k + k = 2 * k + k by omega, pow_add, pow_mul]
    norm_num
  rw [hs]; ring

section Wedge

lemma middle_decreases {k x m : ℤ} (hk : 1 ≤ k) (hx : k ≤ x) (hm : x ≤ m) :
    3*k*(k+1)*m-2*m^3 ≤ 3*k*(k+1)*x-2*x^3 := by
  have hk₀ : 0 ≤ k := by omega
  have hx₀ : 0 ≤ x := by omega
  have hm₀ : 0 ≤ m := by omega
  have h : 0 ≤ 2*(m^2+m*x+x^2)-3*k*(k+1) := by
    nlinarith [mul_le_mul hk hx hk₀ hk₀, mul_le_mul hx hx hk₀ hx₀,
      mul_le_mul hx (hx.trans hm) hk₀ hx₀,mul_le_mul (hx.trans hm) (hx.trans hm) hk₀ hm₀]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) h]

lemma cone_transfer {k x m B f g h : ℤ} (hk : 1 ≤ k) (hx : k < x) (hm : x ≤ m)
    (hb : B ≤ 3*k*(k+1)*m-2*m^3) (hb₀ : 0 < B)
    (gap : 4*(m^2-k^2)^3 ≤ B^2)
    (rec : (x-k)^3*h + (2*x^3-3*k*(k+1)*x)*g + (x+k)^3*f = 0)
    (pos : 0 < g) (prev : B*f ≤ 2*(m-k)^3*g) :
    0 < h ∧ B*g ≤ 2*(m-k)^3*h := by
  have hm₀ : 0 ≤ m := by omega
  have hk₀ : 0 ≤ k := by omega
  have hx₀ : 0 ≤ x := by omega
  have hw : B ≤ 3*k*(k+1)*x-2*x^3 :=
    hb.trans (middle_decreases hk hx.le hm)
  have hpow : (x+k)^3 ≤ (m+k)^3 :=
    pow_le_pow_left₀ (by omega) (by omega) _
  have htail : 2*(x+k)^3*f ≤ B*g := by
    apply le_of_mul_le_mul_left _ hb₀
    calc
      B*(2*(x+k)^3*f) = 2*(x+k)^3*(B*f) := by ring
      _ ≤ 2*(x+k)^3*(2*(m-k)^3*g) :=
        mul_le_mul_of_nonneg_left prev (by positivity)
      _ ≤ 2*(m+k)^3*(2*(m-k)^3*g) := by
        have : 0 ≤ m-k := by omega
        exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) (by positivity)
      _ = 4*(m^2-k^2)^3*g := by ring
      _ ≤ B^2*g := mul_le_mul_of_nonneg_right gap pos.le
      _ = B*(B*g) := by ring
  have hstep : B*g ≤ 2*(x-k)^3*h := by
    linarith only [rec,htail,mul_le_mul_of_nonneg_right hw pos.le]
  have hh : 0 < h := by
    by_contra! bad
    have ht : 0 ≤ x-k := by omega
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad))
      ((mul_pos hb₀ pos).trans_le hstep)
  refine ⟨hh,hstep.trans (mul_le_mul_of_nonneg_right ?_ hh.le)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) _) (by decide)

theorem positive_solution (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (f : ℕ → ℤ)
    (initial : 0 < f k) (zero : f (k-1) = 0)
    (rec : ∀ t, k ≤ t →
      ((t:ℤ)+1-k)^3*f (t+1) + (2*((t:ℤ)+1)^3-3*(k:ℤ)*(k+1)*(t+1))*f t +
      ((t:ℤ)+1+k)^3*f (t-1) = 0)
    (B : ℤ) (hb : B ≤ 3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)
    (hb₀ : 0 < B) (gap : 4*((m:ℤ)^2-(k:ℤ)^2)^3 ≤ B^2) :
    0 < f m ∧ B*f (m-1) ≤ 2*((m:ℤ)-k)^3*f m := by
  have all (t : ℕ) (ht : k ≤ t) (hle : t ≤ m) :
      0 < f t ∧ B*f (t-1) ≤ 2*((m:ℤ)-k)^3*f t := by
    induction t, ht using Nat.le_induction with
    | base =>
      have : 0 ≤ (m:ℤ)-k := by omega
      rw [zero,mul_zero]
      exact ⟨initial,by positivity⟩
    | succ t ht ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [Nat.succ_sub_one]
      exact cone_transfer (x:=(t:ℤ)+1) (by omega) (by omega) (by omega)
        hb hb₀ gap (rec t ht) h₁ h₂
  exact all m hm le_rfl

end Wedge

/-- Sign and quantitative lower recurrence ratio throughout the region
    in which the middle coefficient dominates the two side coefficients
    in geometric mean. The bound is tested at the final index only. -/
theorem forbidden_region (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hb : 0 < 3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)
    (gap : 4*((m:ℤ)^2-(k:ℤ)^2)^3 ≤ (3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)^2) :
    0 < (-1:ℤ)^k * racahSum k m ∧
      (3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3) * ((-1:ℤ)^k * racahSum k (m-1)) ≤
        2*((m:ℤ)-k)^3*((-1:ℤ)^k * racahSum k m) := by
  apply positive_solution k m hk hm (fun t => (-1:ℤ)^k * racahSum k t)
    _ _ _ _ le_rfl hb gap
  · rw [racahSum_diag,← sq,pow_right_comm,neg_sq,one_pow,one_pow]
    decide
  · rw [racahSum_sub_one k hk,mul_zero]
  · intro t ht
    linear_combination (-1:ℤ)^k * racahSum_recurrence k t hk (hk.trans ht)

lemma inside_region {k m : ℤ} (hk : 1 ≤ k) (hm : k ≤ m)
    (h : 3*m^2 ≤ 4*k^2 + 2*k) :
    0 < 3*k*(k+1)*m-2*m^3 ∧ 4*(m^2-k^2)^3 ≤ (3*k*(k+1)*m-2*m^3)^2 := by
  have hk₀ : 0 < k := by omega
  have hm₀ : 0 < m := by omega
  have hi : 0 ≤ m^2-k^2 := sub_nonneg.mpr (pow_le_pow_left₀ hk₀.le hm _)
  have bound : 3*(m^2-k^2) ≤ k*(k+2) := by linarith
  have step : (4*k+2)*(m^2-k^2) ≤ (k+2)*m^2 := by
    linarith only [mul_le_mul_of_nonneg_left bound hk₀.le]
  have mid : k*(k+5)*m ≤ 3*(3*k*(k+1)*m-2*m^3) := by
    linarith only [mul_le_mul_of_nonneg_right h hm₀.le]
  have hex : 0 < k*(k+5)*m := by positivity
  refine ⟨by linarith only [mid,hex],?_⟩
  have coeff : 4*(k*(k+2))^2*(k+2) ≤ (4*k+2)*(k*(k+5))^2 := by
    linarith only [show 0 ≤ 18*k^2*(k^2+4*k+1) by positivity]
  have final : (4*k+2)*9*(4*(m^2-k^2)^3) ≤
      (4*k+2)*9*(3*k*(k+1)*m-2*m^3)^2 := by
    calc
      _ = 4*(3*(m^2-k^2))^2*((4*k+2)*(m^2-k^2)) := by ring
      _ ≤ 4*(k*(k+2))^2*((4*k+2)*(m^2-k^2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound _) (by decide))
          (by positivity)
      _ ≤ 4*(k*(k+2))^2*((k+2)*m^2) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = 4*(k*(k+2))^2*(k+2)*m^2 := by ring
      _ ≤ (4*k+2)*(k*(k+5))^2*m^2 := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = (4*k+2)*(k*(k+5)*m)^2 := by ring
      _ ≤ (4*k+2)*(3*(3*k*(k+1)*m-2*m^3))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hex.le mid _) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left final (by positivity)

/-- Every fixed offset, and a linear range of offsets, have the diagonal sign. -/
theorem racah_wedge (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (h : 3*m^2 ≤ 4*k^2 + 2*k) : 0 < (-1:ℤ)^k * racahSum k m := by
  have hw := inside_region (k:=(k:ℤ)) (m:=(m:ℤ)) (by omega) (by omega) (by exact_mod_cast h)
  exact (forbidden_region k m hk hm hw.1 hw.2).1

/-- If the low-digit polynomial at s is root-free modulo p, it covers
    all rows s+p*q whose higher digits are zero or one. -/
theorem cover_tail {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (s q : ℕ) (hs : 2*s+1 ≤ p) (hq : ∀ i : ℕ, q / p^i % p ≤ 1)
    (cert : ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j))
    (m : ℕ) (hm : s+p*q ≤ m) : racahSum (s+p*q) m ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  let k := s+p*q
  let a := k+m+1
  let b := m-k
  have ha : a=b+2*k+1 := by unfold a b k; omega
  have hd : k/p=q := by
    rw [show k = s+p*q by rfl,Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (show s < p by omega),zero_add]
  have hk : k%p=s := by
    rw [show k = s+p*q by rfl,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show s < p by omega)]
  obtain ⟨t,ht,he,_⟩ := next_carry hp.pos ha (by omega)
  intro h
  have hz : (F k a b : ZMod p) = 0 := by
    rw [show F k a b = 0 from
      (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h, Int.cast_zero]
  rw [lucas_step F (fun _ _ _ => rfl) hp,residue_digit (p:=p) ha,hk] at hz
  have hi := zero_one_criterion F (fun _ _ _ => rfl) hp hp₅ _ _ _ _ he ht
    (by rw [hd]; exact hq)
  have lo := (mul_eq_zero.mp hz).resolve_right hi
  apply cert (b%p) (Nat.mod_lt _ hp.pos)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (F s (b%p+2*s+1) (b%p) : ZMod p) = 0
  rw [final_digit F (fun _ _ _ => rfl) hp _ _ _ (by omega),Nat.mod_mod]
  exact lo

theorem covered_row {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (s : ℕ) (hs : 2*s+1 ≤ p)
    (cert : ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j))
    (m : ℕ) (hm : p+s ≤ m) : racahSum (p+s) m ≠ 0 := by
  have h := cover_tail hp hp₅ s 1 hs
    (fun i => le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) cert m (by omega)
  rwa [mul_one,add_comm s] at h

/-! ### Counting all integral zeros in a row -/

section RootBound

open Polynomial

variable {p s : ℕ} [Fact p.Prime]

/-- Clear the factorial denominators of the low-digit test. Degree at
    most s is enough, even for odd s where the leading term cancels. -/
lemma low_polynomial (R : Type) [CommRing R] [IsDomain R] (s : ℕ) :
    ∃ P : R[X], P.natDegree ≤ s ∧ ∀ r : ℕ,
      eval (r : R) P =
        (s.factorial : R) * ((∑ j ∈ range (s+1),
          (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j *
          r.choose (s-j) : ℤ) : R) := by
  let P : ℕ → R[X] := fun j =>
    C ((-1 : R)^j * (s.choose j : R)^3) *
      (descPochhammer R j).comp (X + C ((2*s+1+j : ℕ) : R)) *
      descPochhammer R (s-j)
  refine ⟨∑ j ∈ range (s+1), P j, natDegree_sum_le_of_forall_le _ P ?_, ?_⟩
  · intro j hj
    have hj' : j ≤ s := by simpa using hj
    unfold P
    refine natDegree_mul_le.trans ?_
    refine le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_
    rw [natDegree_C, natDegree_comp, descPochhammer_natDegree, descPochhammer_natDegree,
      natDegree_X_add_C]
    omega
  · intro r
    rw [eval_finsetSum, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s := by simpa using hj
    unfold P
    rw [eval_mul, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C,
      ← Nat.cast_add, show r + (2*s+1+j) = r+2*s+1+j by omega,
      descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.choose_mul_factorial_mul_factorial hj']
    push_cast
    ring

lemma low_constant (hs : 3*s+1 < p) :
    ((∑ j ∈ range (s+1),
       (-1:ℤ)^j * (s.choose j : ℤ)^2 * (0+2*s+1+j).choose j *
       (0:ℕ).choose (s-j) : ℤ) : ZMod p) ≠ 0 := by
  rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
  · simp only [zero_add, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_pow, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_neg, Int.cast_one]
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [show 2*s+1+s = 3*s+1 by omega, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hp := Fact.out (p:=p.Prime)
    apply (not_le.mpr hs) <| hp.dvd_factorial.mp ?_
    rw [← Nat.choose_mul_factorial_mul_factorial (show s ≤ 3*s+1 by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · intro j hj hne
    simp [Nat.choose_eq_zero_of_lt (show 0 < s-j by simp at hj; omega)]

end RootBound

section RootEstimate
open Polynomial

/-- Integer polynomials may lose their leading terms after reduction.
    The multiplicity of a reduced root still counts all distinct integer
    roots above it. -/
lemma linear_products {R : Type} [CommRing R] [IsDomain R] {ι : Type}
    (S : Finset ι) (g : ι → R) (hg : Function.Injective g)
    (P : R[X]) (hz : ∀ i ∈ S, P.eval (g i) = 0) :
    ∏ i ∈ S, (X - C (g i)) ∣ P := by
  by_cases h : P = 0
  · exact h.symm ▸ dvd_zero _
  rw [prod_eq_multiset_prod]
  change (S.val.map ((fun x : R => X - C x) ∘ g)).prod ∣ P
  rw [← Multiset.map_map]
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots h _).mpr
  apply (Multiset.le_iff_subset (S.nodup.map hg)).mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  exact (mem_roots h).mpr (hz i hi)

variable {p : ℕ} [Fact p.Prime]

lemma finite_field_ideal (V : (ZMod p)[X]) (h : ∀ x, V.eval x = 0) :
    (X^p - X) ∣ V := by
  let D : (ZMod p)[X] := ∏ x : ZMod p, (X-C x)
  have he : D = X^p - X := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le
    · exact monic_prod_X_sub_C (id : ZMod p → ZMod p) univ
    · exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out (p:=p.Prime)).one_lt)
    · exact linear_products univ (id : ZMod p → ZMod p) Function.injective_id _ (by simp [ZMod.pow_card])
    · rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out (p:=p.Prime)).one_lt]
      exact le_of_eq (by simp [D,natDegree_finsetProd_X_sub_C_eq_card,ZMod.card])
  rw [← he]
  exact linear_products univ (id : ZMod p → ZMod p) Function.injective_id _ (fun i _ => h i)

/-- Minimal clearing of denominators ensures the reduced polynomial
    is nonzero even when a naive factorial normalization vanishes. -/
lemma minimal_polynomial_scale (f : ℕ → ℤ) (n : ℕ)
    (hex : ∃ a : ℕ, 0 < a ∧ ∃ P : ℤ[X], P.natDegree ≤ n ∧
      ∀ i : ℕ, P.eval (i:ℤ) = (a:ℤ)*f i)
    (h0 : (f 0 : ZMod p) ≠ 0) :
    ∃ a : ℕ, ∃ P : ℤ[X], P.natDegree ≤ n ∧ (∀ i : ℕ, P.eval (i:ℤ) = (a:ℤ)*f i) ∧
      P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  classical
  let a := Nat.find hex
  obtain ⟨ha,P,hP,h⟩ := Nat.find_spec hex
  refine ⟨a,P,hP,h,?_⟩
  intro hz
  have hd : C (p:ℤ) ∣ P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [coeff_map] using congrArg (fun Q => coeff Q j) hz
  obtain ⟨Q,rfl⟩ := hd
  have hp := Fact.out (p:=p.Prime)
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [natDegree_C_mul hp'] at hP
  have ht : (a:ZMod p) * f 0 = 0 := by
    have eq := congrArg (Int.castRingHom (ZMod p)) (h 0)
    change ((Nat.find hex : ℕ) : ZMod p) * f 0 = 0
    simpa [eval_mul,eval_C] using eq.symm
  have hd' := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ht).resolve_right h0)
  obtain ⟨b,hb⟩ := hd'
  have hba : Nat.find hex = p*b := hb
  have hb' : 0 < b := Nat.pos_of_ne_zero (fun e => by rw [hba,e,mul_zero] at ha; omega)
  have hleast : a ≤ b := by
    apply Nat.find_min' hex
    refine ⟨hb',Q,hP,fun i => ?_⟩
    apply mul_left_cancel₀ hp'
    simpa only [eval_mul,eval_C,hba,Nat.cast_mul,mul_assoc] using h i
  rw [hb] at hleast
  nlinarith [hp.one_lt]

end RootEstimate

section Frobenius
open Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- Weighting a derivative by a polynomial that vanishes on each
    residue compensates for losing one linear factor there. -/
lemma weighted_derivative (S : Finset ℕ) (G V : (ZMod p)[X])
    (hd : ∏ i ∈ S, (X - C (i : ZMod p)) ∣ V)
    (hz : ∀ i ∈ S, G.eval (i : ZMod p) = 0) :
    ∏ i ∈ S, (X - C (i : ZMod p)) ∣ G * derivative V := by
  obtain ⟨T,rfl⟩ := hd
  rw [derivative_mul,mul_add]
  apply dvd_add
  · rw [← mul_assoc,derivative_prod_finset,mul_sum]
    apply dvd_mul_of_dvd_left
    refine dvd_sum fun i hi => ?_
    rw [derivative_X_sub_C,mul_one]
    have hi' : X - C (i:ZMod p) ∣ G := dvd_iff_isRoot.mpr (hz i hi)
    conv_lhs => rw [← mul_prod_erase _ _ hi]
    exact mul_dvd_mul_right hi' _
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma frobenius_quotient {n : ℕ} (U V : (ZMod p)[X])
    (hu : U.natDegree ≤ n) (hv : V.natDegree ≤ p+n)
    (he : ∀ x, U.eval x = V.eval x) :
    ∃ R : (ZMod p)[X], R.natDegree ≤ n ∧ V = U + (X^p-X)*R := by
  obtain ⟨R,hr⟩ := finite_field_ideal (V-U) (fun x => by rw [eval_sub,he,sub_self])
  refine ⟨R,?_,by rw [← hr]; ring⟩
  by_cases h : R = 0
  · simp [h]
  have hh := (Fact.out (p:=p.Prime)).one_lt
  have hdeg : (V-U).natDegree ≤ p+n :=
    (natDegree_sub_le _ _).trans (max_le hv (by omega))
  rw [hr,natDegree_mul (FiniteField.X_pow_card_sub_X_ne_zero _ hh) h,
    FiniteField.X_pow_card_sub_X_natDegree_eq _ hh] at hdeg
  omega

lemma derivative_quotient {R U V : (ZMod p)[X]} (h : V = U + (X^p-X)*R) :
    derivative V = derivative U - R + (X^p-X)*derivative R := by
  rw [h,derivative_add,derivative_mul,derivative_sub,derivative_X_pow,
    ZMod.natCast_self, map_zero,zero_mul,derivative_X]
  ring

/-- The high powers cancel in this Wronskian. -/
lemma wronskian_degree {n : ℕ} {U V R : (ZMod p)[X]}
    (hu : U.natDegree ≤ n) (hr : R.natDegree ≤ n) (h : V = U + (X^p-X)*R) :
    (R * derivative V - V * derivative R).natDegree ≤ 2*n := by
  have hw : R * derivative V - V * derivative R =
      R * (derivative U - R) - U * derivative R := by
    rw [derivative_quotient h,h]
    ring
  rw [hw]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · refine natDegree_mul_le.trans ?_
    have hu' := natDegree_derivative_le U
    have hs := natDegree_sub_le (derivative U) R
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le R
    omega

lemma wronskian_bound {n s : ℕ} (S : Finset ℕ) (G U V R : (ZMod p)[X]) (hg : G ≠ 0)
    (hG : G.natDegree ≤ s) (hu : U.natDegree ≤ n) (hr : R.natDegree ≤ n)
    (h : V = U + (X^p-X)*R) (hw : R * derivative V - V * derivative R ≠ 0)
    (hd : ∏ i ∈ S, (X - C (i : ZMod p)) ∣ V)
    (hz : ∀ i ∈ S, G.eval (i : ZMod p) = 0) :
    S.card ≤ 2*n+s := by
  have hdiv : ∏ i ∈ S, (X - C (i : ZMod p)) ∣
      (R * derivative V - V * derivative R)*G := by
    rw [sub_mul, mul_assoc, mul_comm (derivative V)]
    exact dvd_sub (dvd_mul_of_dvd_right (weighted_derivative S G V hd hz) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hl := natDegree_le_of_dvd hdiv (mul_ne_zero hw hg)
  rw [natDegree_finsetProd_X_sub_C_eq_card] at hl
  exact hl.trans (natDegree_mul_le.trans (Nat.add_le_add (wronskian_degree hu hr h) hG))

end Frobenius

section Jump

open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma simple_point (T : Finset (ZMod p)) {x : ZMod p} (hx : x ∈ T) :
    let D : (ZMod p)[X] := ∏ t ∈ T, (X-C t)
    eval x D = 0 ∧ eval x (derivative D) ≠ 0 := by
  dsimp only
  rw [← prod_erase_mul _ _ hx,derivative_mul]
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
    derivative_X_sub_C, eval_add, zero_add, mul_one, true_and, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro y hy
  exact sub_ne_zero.mpr (mem_erase.mp hy).1.symm

/-- If the two column values of the digit multiplier differ, the
    Wronskian is nonzero at a point where the value changes. Even
    when the scale reduces to zero it is the negative of a nonzero
    square. -/
lemma jump_wronskian {U V R : (ZMod p)[X]} (hv : V ≠ 0)
    (h : V = U + (X^p-X)*R)
    (hj : U = 0 ∨ ∃ x, eval x V = 0 ∧ eval x (derivative V) ≠ 0 ∧
      eval x (derivative U) ≠ eval x (derivative V)) :
    R * derivative V - V * derivative R ≠ 0 := by
  rcases hj with hu|⟨x,hx,hv',hne⟩
  · have hr : R ≠ 0 := fun hz => hv (by rw [h,hu,hz,mul_zero,add_zero])
    have hw : R * derivative V - V * derivative R = -(R^2) := by
      rw [derivative_quotient h,h,hu,map_zero]
      ring
    rw [hw]
    exact neg_ne_zero.mpr (pow_ne_zero _ hr)
  · have hr : eval x R ≠ 0 := by
      intro hr
      apply hne
      rw [derivative_quotient h,eval_add,eval_sub,eval_mul,eval_sub,eval_pow,
        eval_X,ZMod.pow_card,sub_self,zero_mul,add_zero,hr,sub_zero]
    intro hw
    have he := congrArg (eval x) hw
    rw [eval_sub,eval_mul,eval_mul,hx,zero_mul,sub_zero,eval_zero] at he
    exact mul_ne_zero hr hv' he

/-- An integer root count from two different proportionality constants
    on complementary sets of residues. The product over S is taken with
    multiplicity even when several members have the same residue. -/
lemma two_values {s : ℕ} (S : Finset ℕ) (T : Finset (ZMod p))
    (P G : (ZMod p)[X]) (hp : P ≠ 0) (hg : G ≠ 0)
    (hP : P.natDegree ≤ p+s) (hG : G.natDegree ≤ s)
    (ht : s < T.card) (a b : ZMod p) (hab : a = 0 ∨ b ≠ 0 ∧ a ≠ b)
    (he : ∀ x, eval x P = (if x ∈ T then b else a) * eval x G)
    (hd : ∏ i ∈ S, (X - C (i : ZMod p)) ∣ P)
    (hz : ∀ i ∈ S, G.eval (i : ZMod p) = 0) :
    S.card ≤ 2*(T.card+s)+s := by
  let D : (ZMod p)[X] := ∏ t ∈ T, (X-C t)
  let U := D * (C a * G)
  let V := D * P
  have hdg : D.natDegree = T.card :=
    natDegree_finsetProd_X_sub_C_eq_card T id
  have hd0 : D ≠ 0 := (monic_prod_X_sub_C id T).ne_zero
  have hu : U.natDegree ≤ T.card+s := by
    refine natDegree_mul_le.trans (Nat.add_le_add hdg.le (natDegree_mul_le.trans ?_))
    rw [natDegree_C,zero_add]
    exact hG
  have hv : V.natDegree ≤ p+(T.card+s) := by
    refine natDegree_mul_le.trans ?_
    omega
  have heq : ∀ x, eval x U = eval x V := by
    intro x
    unfold U V
    rw [eval_mul,eval_mul,eval_C,eval_mul,he]
    by_cases hx : x ∈ T
    · rw [show eval x D = 0 from (simple_point T hx).1,zero_mul,zero_mul]
    · rw [if_neg hx]
  obtain ⟨R,hr,h⟩ := frobenius_quotient U V hu hv heq
  refine wronskian_bound S G U V R hg hG hu hr h ?_ (dvd_mul_of_dvd_right hd _) hz
  apply jump_wronskian (mul_ne_zero hd0 hp) h
  rcases hab with rfl|⟨hb,hab⟩
  · left
    simp [U]
  right
  obtain ⟨x,hx,hg'⟩ : ∃ x ∈ T, eval x G ≠ 0 := by
    by_contra! he'
    have hdiv : D ∣ G := linear_products T id Function.injective_id G he'
    have := natDegree_le_of_dvd hdiv hg
    omega
  obtain ⟨hx',hx''⟩ := simple_point T hx
  change eval x D = 0 at hx'
  change eval x (derivative D) ≠ 0 at hx''
  refine ⟨x,?_,?_,?_⟩
  · rw [eval_mul,hx',zero_mul]
  · rw [derivative_mul,eval_add,eval_mul,eval_mul,hx',zero_mul,add_zero,he,if_pos hx]
    exact mul_ne_zero hx'' (mul_ne_zero hb hg')
  · simp only [U,derivative_mul,eval_add,eval_mul,eval_C,hx',zero_mul,add_zero,he,if_pos hx]
    exact fun eq => hab (mul_right_cancel₀ hg' (mul_left_cancel₀ hx'' eq))

end Jump

section DigitValues
open Polynomial
variable {p s : ℕ} [Fact p.Prime]

lemma carry_interval (hs : 3*s+1 < p) :
    ∃ T : Finset (ZMod p), T.card = 2*s+1 ∧
      ∀ i : ℕ, (i:ZMod p) ∈ T ↔ p ≤ i%p+2*s+1 := by
  let I := Ico (p-(2*s+1)) p
  refine ⟨I.image Nat.cast,?_,?_⟩
  · rw [card_image_of_injOn]
    · unfold I
      rw [Nat.card_Ico]
      omega
    · intro a ha b hb he
      obtain ⟨_,ha'⟩ := mem_Ico.mp ha
      obtain ⟨_,hb'⟩ := mem_Ico.mp hb
      simpa [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] using
        congrArg ZMod.val he
  intro i
  have hi := Nat.mod_lt i (show 0 < p by omega)
  constructor
  · intro he
    obtain ⟨a,ha,ha'⟩ := mem_image.mp he
    obtain ⟨hal,hau⟩ := mem_Ico.mp ha
    have heq : a = i%p := by
      simpa [ZMod.val_natCast_of_lt hau,ZMod.val_natCast] using congrArg ZMod.val ha'
    omega
  · intro he
    exact mem_image.mpr ⟨i%p,mem_Ico.mpr ⟨by omega,hi⟩,ZMod.natCast_mod _ _⟩

lemma packet_values (F : ℕ → ℕ → ℕ → ℤ)
    (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
      (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))
    (hs : 3*s+1 < p) (b : ℕ) :
    (F (p+s) (b+2*(p+s)+1) b : ZMod p) =
      (if p ≤ b%p+2*s+1 then (-4:ZMod p) else -3) *
      (F s (b%p+2*s+1) (b%p) : ZMod p) := by
  have hp := Fact.out (p:=p.Prime)
  have hb := Nat.mod_lt b hp.pos
  let r := b%p+2*s+1
  have ha : b+2*(p+s)+1 = r + p*(b/p+2) := by
    have := Nat.mod_add_div b p
    unfold r
    rw [Nat.mul_add p]
    omega
  have hd : (p+s)/p = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ hp.pos, Nat.div_eq_of_lt (show s < p by omega)]
  have hm : (p+s)%p = s := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  rw [lucas_step F hF hp,hd,hm,ha,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp.pos,
      digit_one F hF,final_digit F hF hp s (b%p+2*s+1) (b%p) (by omega),Nat.mod_mod,mul_comm]
  congr 1
  split_ifs with h
  · have he : r/p = 1 := by
      have : 1 ≤ r/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by unfold r; omega)
      have : r/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by unfold r; omega)
      omega
    rw [he]
    push_cast
    ring
  · rw [Nat.div_eq_of_lt (show r < p by exact not_le.mp h)]
    push_cast
    ring

lemma packet_units (h5 : 5 ≤ p) : (-4:ZMod p) ≠ 0 ∧ (-3:ZMod p) ≠ 0 := by
  have aux (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n:ZMod p) ≠ 0 :=
    fun h => (not_le.mpr hn') (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp h))
  constructor
  · exact neg_ne_zero.mpr (by simpa using aux 4 (by decide) (by omega))
  · exact neg_ne_zero.mpr (by simpa using aux 3 (by decide) (by omega))

end DigitValues

section IntegralRoots
open Polynomial

variable {p s : ℕ} [Fact p.Prime]

/-- Reduction of an integer-valued polynomial to a nonzero polynomial
    over the prime field, keeping all the root factors. -/
lemma reduce_with_roots (f : ℕ → ℤ) (S : Finset ℕ) (n : ℕ)
    (hex : ∃ a : ℕ, 0 < a ∧ ∃ P : ℤ[X], P.natDegree ≤ n ∧
      ∀ i : ℕ, P.eval (i:ℤ) = (a:ℤ)*f i)
    (h0 : (f 0 : ZMod p) ≠ 0) (hz : ∀ i ∈ S, f i = 0) :
    ∃ (a : ZMod p) (P : (ZMod p)[X]), P ≠ 0 ∧ P.natDegree ≤ n ∧
      (∀ i : ℕ, P.eval (i:ZMod p) = a * f i) ∧
      ∏ i ∈ S, (X - C (i:ZMod p)) ∣ P := by
  obtain ⟨a,P,hP,h,hn⟩ := minimal_polynomial_scale f n hex h0
  let φ := Int.castRingHom (ZMod p)
  refine ⟨a,P.map φ,hn,natDegree_map_le.trans hP,?_,?_⟩
  · intro i
    simp [h,φ]
  · have hd : ∏ i ∈ S, (X - C (i:ℤ)) ∣ P :=
      linear_products S Nat.cast Nat.cast_injective P (fun i hi => by rw [h,hz i hi,mul_zero])
    simpa [Polynomial.map_prod,φ] using Polynomial.map_dvd φ hd

lemma root_packet (S : Finset ℕ) (f : ℕ → ℤ) (G : (ZMod p)[X])
    (h5 : 5 ≤ p) (hs : 3*s+1 < p)
    (hex : ∃ a : ℕ, 0 < a ∧ ∃ P : ℤ[X], P.natDegree ≤ p+s ∧
      ∀ i : ℕ, P.eval (i:ℤ) = (a:ℤ)*f i)
    (hg : G.eval 0 ≠ 0) (hG : G.natDegree ≤ s)
    (hv : ∀ i : ℕ, (f i : ZMod p) =
      (if p ≤ i%p+2*s+1 then (-4:ZMod p) else -3) * eval (i:ZMod p) G)
    (hz : ∀ i ∈ S, f i = 0) : S.card ≤ 7*s+2 := by
  obtain ⟨h4,h3⟩ := packet_units h5
  have h0 : (f 0 : ZMod p) ≠ 0 := by
    rw [hv,Nat.zero_mod,Nat.cast_zero,if_neg (by omega)]
    exact mul_ne_zero h3 hg
  obtain ⟨a,P,hP,hdeg,he,hd⟩ := reduce_with_roots f S (p+s) hex h0 hz
  obtain ⟨T,ht,ht'⟩ := carry_interval hs
  have hgn : G ≠ 0 := fun he => hg (by rw [he,eval_zero])
  have hb : 2*(T.card+s)+s = 7*s+2 := by omega
  rw [← hb]
  refine two_values S T P G hP hgn hdeg hG (by omega) (a*(-3)) (a*(-4)) ?_ ?_ hd ?_
  · by_cases h : a = 0
    · left; simp [h]
    · right
      refine ⟨mul_ne_zero h h4,fun eq => ?_⟩
      have : (1:ZMod p) = 0 := by linear_combination mul_left_cancel₀ h eq
      exact one_ne_zero this
  · intro x
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, (i:ZMod p) = x := ⟨x.val, ZMod.natCast_zmod_val _⟩
    simp only [he,hv,ht',← mul_assoc]
    split <;> rfl
  · intro i hi
    have heq := hv i
    rw [hz i hi,Int.cast_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (by split <;> assumption)

end IntegralRoots

/-- The total number of possible zeros above a row k=p+s is
    O(s+1), with no upper bound imposed on m. -/
theorem racah_root_count {p s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hs : 3*s+1 < p)
    (S : Finset ℕ) (hz : ∀ b ∈ S, racahSum (p+s) (p+s+b) = 0) :
    S.card ≤ 7*s+2 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  let f := fun b : ℕ => (s.factorial : ℤ) * F (p+s) (b+2*(p+s)+1) b
  obtain ⟨G,hG,hg⟩ := low_polynomial (ZMod p) s
  refine root_packet S f G h5 hs ?_ ?_ hG ?_ ?_
  · obtain ⟨P,hP,he⟩ := low_polynomial ℤ (p+s)
    refine ⟨(p+s).factorial,Nat.factorial_pos _, Polynomial.C (s.factorial : ℤ)*P,?_,?_⟩
    · apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C,zero_add]
      exact hP
    · intro i
      rw [Polynomial.eval_mul,Polynomial.eval_C,he]
      simp only [Int.cast_id,f,F]
      ring
  · rw [← Nat.cast_zero (R:=ZMod p),hg,Nat.cast_zero]
    apply mul_ne_zero _ (low_constant hs)
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial]
    omega
  · intro i
    unfold f
    rw [Int.cast_mul,Int.cast_natCast,packet_values F (fun _ _ _ => rfl) hs]
    rw [← ZMod.natCast_mod i p,hg]
    unfold F
    ring
  · intro b hb
    have he := (normalized_zero_iff F (fun _ _ _ => rfl) (p+s) (p+s+b)
      (by omega)).mp (hz b hb)
    rw [show p+s+(p+s+b)+1=b+2*(p+s)+1 by omega, Nat.add_sub_cancel_left] at he
    unfold f
    rw [he,mul_zero]

/-- An exact finite exceptional set, without a cutoff on the column. -/
theorem racah_exceptions {p s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hs : 3*s+1 < p) :
    ∃ E : Finset ℕ, (∀ m : ℕ, m ∈ E ↔ p+s ≤ m ∧ racahSum (p+s) m = 0) ∧
      E.card ≤ 7*s+2 := by
  let S : Set ℕ := {b | racahSum (p+s) (p+s+b) = 0}
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨T,ht,ht'⟩ := Set.Infinite.exists_subset_card_eq hinf (7*s+3)
    have := racah_root_count hp h5 hs T (fun b hb => ht hb)
    omega
  have hcard := racah_root_count hp h5 hs hS.toFinset
    (fun b hb => hS.mem_toFinset.mp hb)
  refine ⟨hS.toFinset.image (fun b => p+s+b),?_,card_image_le.trans hcard⟩
  intro m
  rw [mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨by omega,hS.mem_toFinset.mp hb⟩
  · rintro ⟨hm,hz⟩
    refine ⟨m-(p+s),hS.mem_toFinset.mpr ?_,by omega⟩
    change racahSum _ _ = 0
    rwa [Nat.add_sub_of_le hm]

open Filter in
/-- The total number of integral zeros in a row, counting all columns
    m ≥ k at once, is o(k). No covering hypothesis is used. -/
theorem racah_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ,
      (∀ m : ℕ, m ∈ E ↔ k ≤ m ∧ racahSum k m = 0) ∧ (E.card : ℝ) < ε * k := by
  let δ := min (1/8:ℝ) (ε/14)
  have hδ : 0 < δ := by unfold δ; positivity
  have hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (PNTAux.eventually_exists_prime_mem_Ioc_sub hδ)
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (4/ε))
  filter_upwards [hp,hk,eventually_ge_atTop 8] with k ⟨p,hp,hpk,hkp⟩ he hk
  have h₁ : (7:ℝ)*k < 8*p := by
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ 1/8 by exact min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) k)]
  have h₁' : 7*k < 8*p := by exact_mod_cast h₁
  have h₂ : p ≤ k := by exact_mod_cast hkp
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨E,hE,hc⟩ := racah_exceptions (s:=s) hp (by omega) (by omega)
  refine ⟨E,hE,?_⟩
  have h₃ : (E.card:ℝ) ≤ 7*s+2 := by exact_mod_cast hc
  have h₄ : (4:ℝ) < ε * ((p+s:ℕ):ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp he
  have h₅ := mul_le_mul_of_nonneg_right (show δ ≤ ε/14 by exact min_le_right _ _)
    (Nat.cast_nonneg (α:=ℝ) (p+s))
  push_cast at hpk h₅ h₄ ⊢
  linarith

/-- Even offsets at an odd prime. This is a statement about one row
    index at a time, with a finite search independent of m. -/
def H1 : Prop :=
  ∀ k : ℕ, 131 ≤ k → Odd k → ∃ p s : ℕ,
    p.Prime ∧ 5 ≤ p ∧ 2*s+1 ≤ p ∧ k = p+s ∧
    ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j)

/-- Odd offsets at an odd prime. In this case the coefficient of
    degree s in the low-digit polynomial cancels by reflection. -/
def H2 : Prop :=
  ∀ k : ℕ, 131 ≤ k → Even k → ∃ p s : ℕ,
    p.Prime ∧ 5 ≤ p ∧ 2*s+1 ≤ p ∧ k = p+s ∧
    ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j)

theorem main : H1 → H2 → OMA.R_mo_304251_R2.H2 := by
  intro odd even k m hk hm
  by_cases h : k ≤ 130
  · exact racah_small k m hk h hm
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨p,s,hp,h5,hs,rfl,cert⟩ := even k (by omega) he
    exact covered_row hp h5 s hs cert m hm
  · obtain ⟨p,s,hp,h5,hs,rfl,cert⟩ := odd k (by omega) ho
    exact covered_row hp h5 s hs cert m hm

end OMA.R_mo_304251_R2_H2_R1
