import Mathlib

/-!
# Finite-point losses in the expected doubled area of spherical triangles

For every probability on the unit 2-sphere, let q be the probability that two
independent samples coincide. Its doubled-area deficit is at least
3*pi*q*sqrt(q)/256. In particular every N-point measure, even with unequal
weights, loses at least 3*pi/(256*N*sqrt(N)).

Choosing one representative in each of N equal-area cells with Euclidean
diameters d_i can achieve loss at most (6/N^2)*sum_i d_i, with distinct
representatives. The externally proved partition theorem of Paul Leopardi,
ETNA 35 (2009), 1–16, Theorems 2.4–2.5, supplies cells of diameter C/sqrt(N).
This gives matching N^(-3/2) upper and lower orders for the optimal deficit.
The Lean upper bound below takes the partition as an explicit hypothesis.

Sources: https://mathoverflow.net/questions/352236 and
https://etna.ricam.oeaw.ac.at/vol.35.2009/pp1-16.dir/pp1-16.pdf .
The continuous extremal result and quantitative moment proof are included
below so this file can be checked with a single import of Mathlib.
-/

/-!
# Sharp triangle-area inequality, equality, and moment stability on the unit 2-sphere

Problem: https://mathoverflow.net/questions/352236 (Sudharsan Rajendiran).
Normalized measure and doubled-area conventions follow the statement proposed in
https://github.com/lefttosolve2/open-math-agents/pull/127989. Project contributor
@changeMa37 identified uniqueness and the value using a geometric lift-zonoid
argument (https://lefttosolve.com/p/mo-352236, note 947390). Here a separate
analytic proof gives an explicit quantitative deficit for every coordinate moment.

The surface probability is Mathlib's normalized Lebesgue sphere measure. The
Archimedes projection identity is proved from rotation invariance. For chord
length d the mean over the third vertex is pi*(12*d-d^3)/32. Schur products and
the reverse mixed-area inequality then control squared errors in moments.
Two constant coordinates can pad any monomial, so Stone-Weierstrass gives uniqueness.
-/

namespace OMA.S_mo_352236

open MeasureTheory

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `|(x - z) × (y - z)|`, twice the area of the triangle `xyz`. -/
noncomputable def crossNorm (x y z : E3) : ℝ :=
  Real.sqrt (((x - z) 1 * (y - z) 2 - (x - z) 2 * (y - z) 1) ^ 2 +
    ((x - z) 2 * (y - z) 0 - (x - z) 0 * (y - z) 2) ^ 2 +
    ((x - z) 0 * (y - z) 1 - (x - z) 1 * (y - z) 0) ^ 2)

/-- The functional `∭ |(x - z) × (y - z)| dμ dμ dμ` for a measure on the unit sphere. -/
noncomputable def tripleIntegral (μ : Measure (Metric.sphere (0 : E3) 1)) : ℝ :=
  ∫ x, ∫ y, ∫ z, crossNorm (x : E3) (y : E3) (z : E3) ∂μ ∂μ ∂μ

/-- The uniform (normalised surface) probability measure on the unit sphere. -/
noncomputable def uniformSphere : Measure (Metric.sphere (0 : E3) 1) :=
  ((volume : Measure E3).toSphere Set.univ)⁻¹ • (volume : Measure E3).toSphere

end OMA.S_mo_352236

section
open Matrix Filter Topology
namespace TriangleArea

noncomputable def approx (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (s + (approx s n)^2)/2

theorem approx_tendsto {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) :
    Tendsto (approx s) atTop (𝓝 (1-Real.sqrt (1-s))) := by
  let L := 1-Real.sqrt (1-s)
  have sq := Real.sq_sqrt (sub_nonneg.mpr h1)
  have rp := Real.sqrt_nonneg (1-s)
  have Lp : 0 ≤ L := by dsimp [L]; nlinarith
  have L1 : L ≤ 1 := by dsimp [L]; linarith
  have fixL : (s+L^2)/2 = L := by dsimp [L]; linarith only [sq]
  have bounds : ∀ n, 0 ≤ approx s n ∧ approx s n ≤ L := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl,Lp⟩
    | succ n ih =>
      rw [approx]; constructor
      · positivity
      · nlinarith [sq_le_sq' (by linarith [ih.1,ih.2] : -L ≤ approx s n) ih.2]
  have monot : Monotone (approx s) := monotone_nat_of_le_succ (by
    intro n
    rw [approx]
    have hx := bounds n
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ 2-L-approx s n by linarith [hx.2])])
  let c := ⨆ n, approx s n
  have hc := tendsto_atTop_ciSup monot (show BddAbove (Set.range (approx s)) from
    ⟨L,fun _ ⟨n,hn⟩ => hn ▸ (bounds n).2⟩)
  change Tendsto (approx s) atTop (𝓝 c) at hc
  have cL : c ≤ L := ciSup_le (fun n => (bounds n).2)
  have shift : Tendsto (fun n => approx s (n+1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hc
  have recurrence : Tendsto (fun n => approx s (n+1)) atTop (𝓝 ((s+c^2)/2)) :=
    (tendsto_const_nhds.add (hc.pow 2)).div_const _
  have eq := tendsto_nhds_unique shift recurrence
  have : c = L := by
    by_contra h
    have lt := lt_of_le_of_ne cL h
    nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < 2-c-L by linarith)]
  rwa [this] at hc

variable {ι : Type*} [Fintype ι]
def form (A : Matrix ι ι ℝ) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * A i j * w j

theorem form_eq (A : Matrix ι ι ℝ) (v w : ι → ℝ) : form A v w = v ⬝ᵥ (A *ᵥ w) := by
  simp [form,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

theorem form_nonneg {A : Matrix ι ι ℝ} (h : A.PosSemidef) (v : ι → ℝ) :
    0 ≤ form A v v := by simpa [form_eq] using h.dotProduct_mulVec_nonneg v

theorem sqrt_complement_psd {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (hb : ∀ i j, 0 ≤ G i j ∧ G i j ≤ 1) :
    Matrix.PosSemidef (Matrix.of fun i j => 1-Real.sqrt (1-G i j)) := by
  let A : ℕ → Matrix ι ι ℝ := fun n i j => approx (G i j) n
  have ps : ∀ n, (A n).PosSemidef := by
    intro n
    induction n with
    | zero => exact Matrix.PosSemidef.zero
    | succ n ih =>
      have eq : A (n+1) = (1/2:ℝ) • (G + (A n).hadamard (A n)) := by
        ext i j
        change (G i j+(approx (G i j) n)^2)/2 = (1/2:ℝ)*(G i j+approx (G i j) n*approx (G i j) n)
        ring
      rw [eq]; exact (hG.add (ih.hadamard ih)).smul (by norm_num)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    have eq := hG.isHermitian.apply i j
    simpa using congrArg (fun s : ℝ => 1-Real.sqrt (1-s)) eq
  · intro v
    simp only [star_trivial, ← form_eq]
    apply ge_of_tendsto (x := atTop) (f := fun n => form (A n) v v)
    · unfold form
      apply tendsto_finsetSum
      intro i hi; apply tendsto_finsetSum
      intro j hj
      exact ((approx_tendsto (hb i j).1 (hb i j).2).const_mul (v i)).mul_const (v j)
    · exact Eventually.of_forall fun n => form_nonneg (ps n) v

end TriangleArea
end


section
open Matrix
open scoped RealInnerProductSpace
namespace TriangleArea

variable {ι : Type*} [Fintype ι]

theorem form_symm {A : Matrix ι ι ℝ} (h : ∀ i j, A i j = A j i) (v w : ι → ℝ) :
    form A v w = form A w v := by
  have eq : Aᵀ = A := by ext i j; exact h j i
  simpa only [form_eq,eq] using dotProduct_transpose_mulVec A v w

theorem form_sub_linear (A : Matrix ι ι ℝ) (v x : ι → ℝ) (c : ℝ) :
    form A (v-c•x) (v-c•x) =
    form A v v-c*form A x v-c*form A v x+c^2*form A x x := by
  simp only [form_eq,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

/-- If a form is nonpositive on a hyperplane, discriminant nonnegativity gives the
reverse Cauchy inequality at every nonnegative comparison vector of positive mass. -/
theorem reverse_of_hyperplane {A : Matrix ι ι ℝ} {r x v : ι → ℝ}
    (symm : ∀ i j, A i j = A j i)
    (neg : ∀ w, r ⬝ᵥ w = 0 → form A w w ≤ 0)
    (mass : r ⬝ᵥ x ≠ 0) (hx : 0 ≤ form A x x) :
    form A v v * form A x x ≤ (form A v x)^2 := by
  let c := (r ⬝ᵥ v)/(r ⬝ᵥ x)
  have hw : r ⬝ᵥ (v-c•x) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ mass,sub_self]
  have q := neg _ hw
  rw [form_sub_linear,form_symm symm x v] at q
  nlinarith [mul_nonpos_of_nonpos_of_nonneg q hx,sq_nonneg (form A v x-c*form A x x)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def area (u v : E) : ℝ :=
  ‖u‖*‖v‖*Real.sqrt (1-⟪NormedSpace.normalize u,NormedSpace.normalize v⟫^2)

theorem area_comm (u v : E) : area u v = area v u := by
  unfold area; rw [real_inner_comm (NormedSpace.normalize u),mul_comm ‖u‖ ‖v‖]

theorem area_nonneg (u v : E) : 0 ≤ area u v := by unfold area; positivity

theorem norm_normalize_le (u : E) : ‖NormedSpace.normalize u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (NormedSpace.norm_normalize hu).le

theorem area_cnd (u : ι → E) (v : ι → ℝ) (hz : ∑ i, ‖u i‖*v i = 0) :
    form (Matrix.of fun i j => area (u i) (u j)) v v ≤ 0 := by
  let G := Matrix.gram ℝ (fun i => NormedSpace.normalize (u i))
  have psd := Matrix.posSemidef_gram ℝ (fun i => NormedSpace.normalize (u i))
  let Q : Matrix ι ι ℝ := G.hadamard G
  have hQ : Q.PosSemidef := psd.hadamard psd
  have qr (i j) : Q i j = ⟪NormedSpace.normalize (u i),NormedSpace.normalize (u j)⟫^2 := by
    rw [pow_two]; rfl
  have bounds (i j) : 0 ≤ Q i j ∧ Q i j ≤ 1 := by
    rw [qr]
    have h := abs_real_inner_le_norm (NormedSpace.normalize (u i)) (NormedSpace.normalize (u j))
    have b := mul_le_mul (norm_normalize_le (u i)) (norm_normalize_le (u j)) (norm_nonneg _) zero_le_one
    have hab : |⟪NormedSpace.normalize (u i),NormedSpace.normalize (u j)⟫| ≤ 1 := h.trans (by simpa using b)
    have ab := abs_le.mp hab
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr ab.2) (show 0 ≤
      ⟪NormedSpace.normalize (u i),NormedSpace.normalize (u j)⟫+1 by linarith [ab.1])]⟩
  let w := fun i => ‖u i‖*v i
  let K := Matrix.of fun i j => 1-Real.sqrt (1-Q i j)
  have pos := form_nonneg (sqrt_complement_psd hQ bounds) w
  have eq : form (Matrix.of fun i j => area (u i) (u j)) v v + form K w w =
      (∑ i, w i)*(∑ j, w j) := by
    unfold form
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Matrix.of_apply,K,w,area,qr]
    ring
  have zero : (∑ i, w i) = 0 := hz
  rw [zero,zero_mul] at eq
  linarith

end TriangleArea
end


section
open Matrix
namespace TriangleArea
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem dot_self_positive (v : ι → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

/-- A positive eigenvalue is impossible on the orthogonal complement of the positive fixed
vector when the local quadratic inequalities imply M ≤ M². -/
theorem no_positive_eigen {M : Matrix ι ι ℝ} {u v : ι → ℝ} {t : ℝ}
    (pos : ∀ i, 0 < u i) (nn : ∀ i j, 0 ≤ M i j) (off : ∀ i j, i ≠ j → 0 < M i j)
    (hu : M *ᵥ u = u) (gap : ∀ w, form M w w ≤ (M *ᵥ w) ⬝ᵥ (M *ᵥ w))
    (vn : v ≠ 0) (vo : u ⬝ᵥ v = 0) (eig : M *ᵥ v = t • v) (ht : 0 < t) : False := by
  classical
  have ev := gap v
  rw [form_eq,eig,dotProduct_smul,smul_dotProduct,dotProduct_smul] at ev
  simp only [smul_eq_mul] at ev
  have vp := dot_self_positive v vn
  have one : 1 ≤ t := by
    by_contra! h
    nlinarith [mul_pos (mul_pos ht (sub_pos.mpr h)) vp]
  have somepos : ∃ j, 0 < v j := by
    by_contra! bad
    have h := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (pos i).le (bad i))).mp vo
    exact vn (funext fun i => (mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left (pos i).ne')
  obtain ⟨j,hj⟩ := somepos
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => v i/u i) Finset.univ_nonempty
  let c := v i/u i
  have hc : 0 < c := lt_of_lt_of_le (div_pos hj (pos j)) (hi j (Finset.mem_univ _))
  have mx (k) : v k ≤ c*u k := (div_le_iff₀ (pos k)).mp (hi k (Finset.mem_univ _))
  have atI : c*u i = v i := div_mul_cancel₀ _ (pos i).ne'
  have bound : (M *ᵥ (c•u-v)) i ≤ 0 := by
    rw [mulVec_sub,mulVec_smul,hu,eig]
    change c*u i-t*v i ≤ 0
    rw [atI]
    nlinarith [mul_nonneg (sub_nonneg.mpr one) (mul_pos hc (pos i)).le]
  have terms (k) : 0 ≤ M i k*(c*u k-v k) := mul_nonneg (nn i k) (sub_nonneg.mpr (mx k))
  change ∑ k, M i k*(c*u k-v k) ≤ 0 at bound
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => terms k)).mp
    (le_antisymm bound (Finset.sum_nonneg fun k _ => terms k))
  have every (k) : v k = c*u k := by
    by_cases h : i=k
    · exact h ▸ atI.symm
    · have := (mul_eq_zero.mp (zero k (Finset.mem_univ _))).resolve_left (off i k h).ne'
      linarith
  have vEq : v = c•u := funext every
  rw [vEq,dotProduct_smul,smul_eq_mul] at vo
  have un : u ≠ 0 := fun he => (pos (Classical.arbitrary ι)).ne' (congrFun he _)
  exact (mul_pos hc (dot_self_positive u un)).ne' vo

theorem normalized_perron {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (symm : ∀ i j, M i j = M j i)
    (pos : ∀ i, 0 < u i) (nn : ∀ i j, 0 ≤ M i j) (off : ∀ i j, i ≠ j → 0 < M i j)
    (hu : M *ᵥ u = u) (gap : ∀ w, form M w w ≤ (M *ᵥ w) ⬝ᵥ (M *ᵥ w))
    (v : ι → ℝ) (ortho : u ⬝ᵥ v = 0) : form M v v ≤ 0 := by
  classical
  let R : Matrix ι ι ℝ := fun i j => u i * u j/(u ⬝ᵥ u)
  have un : u ≠ 0 := fun he => (pos (Classical.arbitrary ι)).ne' (congrFun he _)
  have up := dot_self_positive u un
  have Rv (z : ι → ℝ) : R *ᵥ z = ((u ⬝ᵥ z)/(u ⬝ᵥ u)) • u := by
    ext i
    change ∑ j, u i*u j/(u ⬝ᵥ u)*z j = (_/(u ⬝ᵥ u))*u i
    rw [div_eq_mul_inv (u ⬝ᵥ z),mul_assoc, show u ⬝ᵥ z = ∑ j, u j*z j from rfl,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  let K := R-M
  have ksym (i j) : K i j = K j i  := by
    change u i*u j/(u ⬝ᵥ u)-M i j = u j*u i/(u ⬝ᵥ u)-M j i
    rw [symm i j,mul_comm (u i)]
  have kh : K.IsHermitian := Matrix.IsHermitian.ext fun _ _ => by simpa using ksym _ _
  have ku : K *ᵥ u = 0 := by simp [K,sub_mulVec,Rv,hu,div_self up.ne']
  have kpos : K.PosSemidef := kh.posSemidef_iff_eigenvalues_nonneg.mpr (by
    intro i
    by_contra! neg
    let w : ι → ℝ := kh.eigenvectorBasis i
    let a := kh.eigenvalues i
    have ew : K *ᵥ w = a • w := kh.mulVec_eigenvectorBasis i
    have wn : w ≠ 0 := by
      intro h
      apply kh.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun h j
    have wo : u ⬝ᵥ w = 0 := by
      have eq := form_symm ksym u w
      rw [form_eq,form_eq,ku,ew,dotProduct_smul,dotProduct_zero,smul_eq_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left neg.ne
    have mw : M *ᵥ w = (-a) • w := by
      change (R-M) *ᵥ w = _ at ew
      rw [sub_mulVec,Rv,wo,zero_div,zero_smul,zero_sub] at ew
      rw [neg_smul,← ew,neg_neg]
    exact no_positive_eigen pos nn off hu gap wn wo mw (neg_pos.mpr neg))
  have f := form_nonneg kpos v
  rw [form_eq,show K=R-M from rfl,sub_mulVec,Rv,ortho,zero_div,zero_smul,zero_sub,dotProduct_neg] at f
  rw [form_eq]; linarith

end TriangleArea
end


section
open Matrix
namespace TriangleArea
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem weighted_reverse {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (symm : ∀ i j, A i j = A j i) (pos : ∀ i, 0 < x i)
    (nn : ∀ i j, 0 ≤ A i j) (off : ∀ i j, i ≠ j → 0 < A i j)
    (rowpos : ∀ i, 0 < (A *ᵥ x) i)
    (gap : ∀ v, form A v v ≤ ∑ i, x i * ((A *ᵥ v) i)^2 / (A *ᵥ x) i)
    (v : ι → ℝ) : form A v v * form A x x ≤ (form A v x)^2 := by
  let a := A *ᵥ x
  let s := fun i => Real.sqrt (x i/a i)
  let u := fun i => s i * a i
  have sp (i) : 0 < s i := Real.sqrt_pos.mpr (div_pos (pos i) (rowpos i))
  have sq (i) : (s i)^2 = x i/a i := Real.sq_sqrt (div_pos (pos i) (rowpos i)).le
  have xu (i) : s i * u i = x i := by
    dsimp only [u]; rw [← mul_assoc,← pow_two,sq,div_mul_cancel₀ _ (rowpos i).ne']
  let M : Matrix ι ι ℝ := fun i j => s i * A i j * s j
  let scaled := fun (z : ι → ℝ) i => s i*z i
  have mv (z : ι → ℝ) (i : ι) : (M *ᵥ z) i = s i * (A *ᵥ (scaled z)) i := by
    change ∑ j, (s i*A i j*s j)*z j = s i * ∑ j, A i j*(s j*z j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have fm (z : ι → ℝ) : form M z z = form A (scaled z) (scaled z) := by
    rw [form_eq,form_eq]; unfold dotProduct
    apply Finset.sum_congr rfl; intro i _
    rw [mv]; dsimp only [scaled]; ring
  have up (i) : 0 < u i := mul_pos (sp i) (rowpos i)
  have ms (i j) : M i j = M j i := by
    change s i*A i j*s j = s j*A j i*s i; rw [symm i j]; ring
  have mn (i j) : 0 ≤ M i j := mul_nonneg (mul_nonneg (sp i).le (nn i j)) (sp j).le
  have mo (i j) (h : i ≠ j) : 0 < M i j := mul_pos (mul_pos (sp i) (off i j h)) (sp j)
  have mu : M *ᵥ u = u := by
    ext i; rw [mv,show scaled u = x from funext xu]
  have mg (z : ι → ℝ) : form M z z ≤ (M *ᵥ z) ⬝ᵥ (M *ᵥ z) := by
    rw [fm]; apply (gap (scaled z)).trans_eq
    unfold dotProduct
    apply Finset.sum_congr rfl; intro i _; rw [mv]
    change x i * ((A *ᵥ scaled z) i)^2 / a i = _
    calc
      _ = (x i/a i)*((A *ᵥ scaled z) i)^2 := by ring
      _ = _ := by rw [← sq]; ring
  have orth (w : ι → ℝ) (hw : a ⬝ᵥ w = 0) : form A w w ≤ 0 := by
    let z := fun i => w i/s i
    have matchz : scaled z = w := by ext i; dsimp [scaled,z]; field_simp [(sp i).ne']
    have eq : u ⬝ᵥ z = a ⬝ᵥ w := by
      unfold dotProduct
      apply Finset.sum_congr rfl; intro i _
      dsimp only [u,z]; field_simp [(sp i).ne']
    have bound := normalized_perron ms up mn mo mu mg z (eq.trans hw)
    rwa [fm,matchz] at bound
  have mass : 0 < a ⬝ᵥ x := Finset.sum_pos (fun i _ => mul_pos (rowpos i) (pos i)) Finset.univ_nonempty
  apply reverse_of_hyperplane symm orth mass.ne'
  rw [form_eq,dotProduct_comm]; exact mass.le

end TriangleArea
end


section
open Matrix Filter Topology
namespace TriangleArea
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def slice (T : ι → ι → ι → ℝ) (i : ι) : Matrix ι ι ℝ := fun j k => T i j k
def mix (T : ι → ι → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ := fun i j => ∑ k, x k * T k i j
def cubic (T : ι → ι → ι → ℝ) (a b c : ι → ℝ) : ℝ := ∑ i, a i * form (slice T i) b c

omit [Nonempty ι] in
theorem mix_form (T : ι → ι → ι → ℝ) (a b c : ι → ℝ) :
    form (mix T a) b c = cubic T a b c := by
  unfold cubic form mix slice
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

omit [Nonempty ι] in
theorem mix_apply {T : ι → ι → ι → ℝ} (cyc : ∀ i j k, T k i j = T i j k)
    (a v : ι → ℝ) (i) : (mix T a *ᵥ v) i = form (slice T i) v a := by
  change ∑ j, (∑ k, a k*T k i j)*v j = ∑ j, ∑ k, v j*T i j k*a k
  apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; rw [cyc]; ring

omit [Nonempty ι] in
theorem cubic_cont (T : ι → ι → ι → ℝ) {X : Type*} [TopologicalSpace X]
    {a b c : X → ι → ℝ} (ha : ∀ i, Continuous fun x => a x i)
    (hb : ∀ i, Continuous fun x => b x i) (hc : ∀ i, Continuous fun x => c x i) :
    Continuous (fun x => cubic T (a x) (b x) (c x)) := by
  unfold cubic form slice; fun_prop

/-- A local reverse Cauchy inequality for each fixed vertex implies the corresponding
inequality for arbitrary nonnegative finite mixtures. -/
theorem cubic_reverse {T : ι → ι → ι → ℝ}
    (cyc : ∀ i j k, T k i j = T i j k) (swap : ∀ i j k, T i j k = T i k j)
    (nn : ∀ i j k, 0 ≤ T i j k)
    (off : ∀ i j, i ≠ j → ∃ k, 0 < T k i j) (many : ∀ i : ι, ∃ j, i ≠ j)
    (localBound : ∀ i (x : ι → ℝ), (∀ j, 0 < x j) → ∀ v,
      form (slice T i) v v * form (slice T i) x x ≤ (form (slice T i) v x)^2)
    (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cubic T x v v * cubic T x x x ≤ (cubic T x v x)^2 := by
  classical
  have strong (w : ι → ℝ) (pw : ∀ i, 0 < w i) :
      cubic T w v v * cubic T w w w ≤ (cubic T w v w)^2 := by
    let A := mix T w
    have sym (i j) : A i j = A j i := Finset.sum_congr rfl (fun k _ => by rw [swap])
    have an (i j) : 0 ≤ A i j := Finset.sum_nonneg fun k _ => mul_nonneg (pw k).le (nn k i j)
    have ap (i j) (h : i ≠ j) : 0 < A i j := by
      obtain ⟨k,pk⟩ := off i j h
      exact Finset.sum_pos' (fun z _ => mul_nonneg (pw z).le (nn z i j))
        ⟨k,Finset.mem_univ _,mul_pos (pw k) pk⟩
    have row (i) : 0 < (A *ᵥ w) i := by
      obtain ⟨j,ij⟩ := many i
      exact Finset.sum_pos' (fun z _ => mul_nonneg (an i z) (pw z).le)
        ⟨j,Finset.mem_univ _,mul_pos (ap i j ij) (pw j)⟩
    have gap (z : ι → ℝ) : form A z z ≤ ∑ i, w i*((A *ᵥ z) i)^2/(A *ᵥ w) i := by
      rw [show A=mix T w from rfl,mix_form]
      apply Finset.sum_le_sum; intro i _
      have h := localBound i w pw z
      have hp := row i
      change 0 < (mix T w *ᵥ w) i at hp
      rw [mix_apply cyc] at hp
      rw [mix_apply cyc,mix_apply cyc,le_div_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left h (pw i).le]
    simpa only [A,mix_form] using weighted_reverse sym pw an ap row gap v
  let w := fun (t : ℝ) i => x i+t
  have cont (i) : Continuous fun t => w t i := continuous_const.add continuous_id
  have cv (i) : Continuous fun _ : ℝ => v i := continuous_const
  have lhs := (cubic_cont T cont cv cv).mul (cubic_cont T cont cont cont)
  have rhs := (cubic_cont T cont cv cont).pow 2
  have eq : w 0 = x := by ext i; simp [w]
  rw [← eq]
  apply le_of_tendsto_of_tendsto (lhs.continuousWithinAt (s := Set.Ioi 0))
    (rhs.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact strong (w t) (fun i => add_pos_of_nonneg_of_pos (hx i) ht)

end TriangleArea
end


section
open OMA.S_mo_352236
open scoped RealInnerProductSpace
namespace TriangleArea
abbrev Sphere := Metric.sphere (0:E3) 1

theorem unit_norm (x : Sphere) : ‖(x:E3)‖ = 1 := by simp

theorem area_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    area u v ^ 2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  let a := NormedSpace.normalize u
  let b := NormedSpace.normalize v
  have h : |⟪a,b⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by
    simpa using mul_le_mul (norm_normalize_le u) (norm_normalize_le v) (norm_nonneg _) zero_le_one)
  have h0 : 0 ≤ 1-⟪a,b⟫^2 := by
    have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    linarith
  have hi : ⟪u,v⟫ = ‖u‖*‖v‖*⟪a,b⟫ := calc
    _ = ⟪‖u‖ • a, ‖v‖ • b⟫ := by rw [NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
    _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]; ring
  change (‖u‖*‖v‖*Real.sqrt (1-⟪a,b⟫^2))^2 = _
  rw [mul_pow,Real.sq_sqrt h0,hi]; ring

theorem cross_eq_area (x y z : E3) : crossNorm x y z = area (x-z) (y-z) := by
  let u := x-z
  let v := y-z
  have sq : crossNorm x y z ^ 2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    unfold crossNorm
    rw [Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Fin.sum_univ_succ,Fin.succ_zero_eq_one,show (1:Fin 2).succ = 2 by decide,star_trivial,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,u,v]
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (area_nonneg _ _)).mp (sq.trans (area_sq u v).symm)

theorem cross_swap (x y z : E3) : crossNorm x y z = crossNorm x z y := by
  unfold crossNorm
  apply congrArg Real.sqrt
  simp only [PiLp.sub_apply]
  ring

theorem cross_cyclic (x y z : E3) : crossNorm z x y = crossNorm x y z := by
  unfold crossNorm
  apply congrArg Real.sqrt
  simp only [PiLp.sub_apply]
  ring

theorem cross_isometry (f : E3 ≃ₗᵢ[ℝ] E3) (x y z : E3) :
    crossNorm (f x) (f y) (f z) = crossNorm x y z := by
  rw [cross_eq_area,cross_eq_area,← map_sub,← map_sub]
  apply (sq_eq_sq₀ (area_nonneg _ _) (area_nonneg _ _)).mp
  simp only [area_sq,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]

theorem cross_continuous : Continuous (fun p : Sphere × Sphere × Sphere =>
    crossNorm p.1 p.2.1 p.2.2) := by
  unfold crossNorm; fun_prop

theorem cross_pos {x y z : Sphere} (xz : x≠z) (yz : y≠z) (xy : x≠y) :
    0 < crossNorm x y z := by
  let u := (x:E3)-z
  let v := (y:E3)-z
  have un : u ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne xz)
  have vn : v ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne yz)
  rw [cross_eq_area]; change 0 < area u v
  by_contra! bad
  have zero := le_antisymm bad (area_nonneg u v)
  have eq := area_sq u v
  rw [zero,zero_pow (by decide)] at eq
  have same : ⟪u,v⟫^2 = ‖u‖^2*‖v‖^2 := by linarith
  have innernorm : ‖⟪u,v⟫‖ = ‖u‖*‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa [Real.norm_eq_abs,sq_abs,mul_pow] using same
  obtain ⟨t,ht,he⟩ := (norm_inner_eq_norm_iff un vn).mp innernorm
  have ux : (z:E3)+u = x := by dsimp [u]; abel
  have vy : (z:E3)+t•u = y := by rw [←he]; dsimp [v]; abel
  have ex := norm_add_sq_real (z:E3) u
  have ey := norm_add_sq_real (z:E3) (t•u)
  rw [ux,unit_norm,unit_norm] at ex
  rw [vy,unit_norm,unit_norm,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ey
  have pos := norm_pos_iff.mpr un
  have factor : t*(t-1)*‖u‖^2 = 0 := by nlinarith only [ey,congrArg (fun s : ℝ => t*s) ex]
  have tone : t=1 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (pow_ne_zero _ pos.ne')) with h | h
    · contradiction
    · linarith
  rw [tone,one_smul] at vy
  exact xy (Subtype.ext (ux.symm.trans vy))
end TriangleArea
end


section
open Matrix OMA.S_mo_352236
namespace TriangleArea

noncomputable def kernel (p : Sphere × Sphere × Sphere) : ℝ := crossNorm p.1 p.2.1 p.2.2
noncomputable def tri {ι : Type*} (p : ι → Sphere) (i j k : ι) : ℝ :=
  crossNorm (p i) (p j) (p k)

theorem cross_repeated (x y : Sphere) : crossNorm x x y = 0 ∧ crossNorm x y x = 0 ∧
    crossNorm x y y = 0 := by
  unfold crossNorm
  simp [sub_self,mul_comm]

theorem finite_sphere_reverse {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → Sphere) (pi : Function.Injective p) (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cubic (tri p) x v v * cubic (tri p) x x x ≤ (cubic (tri p) x v x)^2 := by
  classical
  by_cases third : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j
  · have many (i : ι) : ∃ j, i ≠ j := by
      obtain ⟨j,ne,_⟩ := third i i; exact ⟨j,ne.symm⟩
    have nn (i j k : ι) : 0 ≤ tri p i j k := Real.sqrt_nonneg _
    apply cubic_reverse (T := tri p) (fun i j k => cross_cyclic (p i) (p j) (p k)) (fun i j k => cross_swap (p i) (p j) (p k)) nn ?_ many ?_ x v hx
    · intro i j ij
      obtain ⟨k,ki,kj⟩ := third i j
      exact ⟨k,cross_pos (pi.ne kj) (pi.ne ij) (pi.ne ki)⟩
    · intro i w pw z
      let u := fun j => (p j:E3)-(p i:E3)
      let r := fun j => ‖u j‖
      have eq (j k) : slice (tri p) i j k = area (u j) (u k) :=
        (cross_cyclic (p j) (p k) (p i)).trans (cross_eq_area ..)
      have neg (y : ι → ℝ) (hy : r ⬝ᵥ y = 0) : form (slice (tri p) i) y y ≤ 0 := by
        have e : slice (tri p) i = Matrix.of (fun j k => area (u j) (u k)) := Matrix.ext eq
        rw [e]; exact area_cnd u _ hy
      obtain ⟨j,ij⟩ := many i
      have nd : u j ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne (pi.ne ij.symm))
      have rmass : 0 < r ⬝ᵥ w := Finset.sum_pos' (fun k _ => mul_nonneg (norm_nonneg _) (pw k).le)
        ⟨j,Finset.mem_univ _,mul_pos (norm_pos_iff.mpr nd) (pw j)⟩
      have positive : 0 ≤ form (slice (tri p) i) w w := Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pw j).le (nn i j k)) (pw k).le
      exact reverse_of_hyperplane (fun j k => cross_swap ..) neg rmass.ne' positive
  · push Not at third
    obtain ⟨a,b,all⟩ := third
    have only (i : ι) : i=a ∨ i=b := by specialize all i; tauto
    have zero (i j k : ι) : tri p i j k = 0 := by
      have dup : i=j ∨ i=k ∨ j=k := by grind [only i,only j,only k]
      rcases dup with rfl | rfl | rfl
      · exact (cross_repeated ..).1
      · exact (cross_repeated ..).2.1
      · exact (cross_repeated ..).2.2
    simp [cubic,form,slice,zero]
end TriangleArea
end


section
open MeasureTheory OMA.S_mo_352236 Set
open scoped ENNReal Pointwise
namespace TriangleArea

noncomputable def rotate (e : E3 ≃ₗᵢ[ℝ] E3) : Sphere ≃ₜ Sphere where
  toFun x := ⟨e x, by simp⟩
  invFun x := ⟨e.symm x, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem rotate_toSphere (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (rotate e) (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
  refine ⟨(rotate e).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (rotate e).continuous.measurable hs,
    Measure.toSphere_apply' _ ((rotate e).continuous.measurable hs),Measure.toSphere_apply' _ hs]
  congr 1
  let C := fun t : Set Sphere => Ioo (0:ℝ) 1 • (Subtype.val '' t : Set E3)
  have eq : C ((rotate e) ⁻¹' s) = e ⁻¹' C s := by
    ext v
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,e y,⟨rotate e y,hy,rfl⟩,(map_smul e r (y:E3)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,e.symm y,⟨(rotate e).symm y,?_,rfl⟩,?_⟩
      · simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hy
      · apply e.injective
        simpa only [map_smul,e.apply_symm_apply] using he
  change volume (C ((rotate e) ⁻¹' s)) = volume (C s)
  rw [eq]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

theorem rotate_uniform (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (rotate e) uniformSphere uniformSphere :=
  (rotate_toSphere e).smul_measure _

instance uniform_prob : IsProbabilityMeasure uniformSphere where
  measure_univ := by
    unfold uniformSphere
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
    · exact (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
    · exact measure_ne_top _ _

instance uniform_open_pos : Measure.IsOpenPosMeasure uniformSphere :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

noncomputable def meanPair (x : Sphere) : ℝ :=
  ∫ y : Sphere, ∫ z : Sphere, crossNorm x y z ∂uniformSphere ∂uniformSphere

theorem meanPair_eq (x y : Sphere) : meanPair x = meanPair y := by
  let e : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((x:E3)-(y:E3)))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub ((unit_norm x).trans (unit_norm y).symm)
  have changeVar (g : Sphere → ℝ) := (rotate_uniform e).integral_comp (rotate e).measurableEmbedding g
  unfold meanPair
  rw [← changeVar (fun w : Sphere => ∫ z : Sphere, crossNorm y w z ∂uniformSphere)]
  apply integral_congr_ae (ae_of_all _ _); intro w
  rw [← changeVar (fun z : Sphere => crossNorm y (rotate e w) z)]
  apply integral_congr_ae (ae_of_all _ _); intro z
  change crossNorm x w z = crossNorm y (e w) (e z)
  rw [← he,cross_isometry]
end TriangleArea
end


section
open MeasureTheory Filter Topology OMA.S_mo_352236
open scoped InnerProductSpace
namespace TriangleArea

abbrev SMeasure := Measure Sphere

noncomputable def mixed (f : Sphere → Sphere) (μ ν ρ : SMeasure) : ℝ :=
  ∫ x, ∫ y, ∫ z, crossNorm (f x) (f y) (f z) ∂ρ ∂ν ∂μ

theorem bound_cross (x y z : Sphere) : ‖crossNorm x y z‖ ≤ 4 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ crossNorm x y z from Real.sqrt_nonneg _),cross_eq_area]
  let u := (x:E3)-z
  let v := (y:E3)-z
  have hu := norm_sub_le (x:E3) (z:E3)
  have hv := norm_sub_le (y:E3) (z:E3)
  rw [unit_norm,unit_norm] at hu hv
  change ‖u‖ ≤ 1+1 at hu
  change ‖v‖ ≤ 1+1 at hv
  have rt : Real.sqrt (1-⟪NormedSpace.normalize u,NormedSpace.normalize v⟫_ℝ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ⟪NormedSpace.normalize u,NormedSpace.normalize v⟫_ℝ])
  have prod := mul_le_mul hu hv (norm_nonneg _) (by norm_num)
  change ‖u‖*‖v‖*_ ≤ 4
  nlinarith only [prod,mul_le_mul_of_nonneg_left rt (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

noncomputable def kernelMap (f : Sphere → Sphere) (p : Sphere × Sphere × Sphere) : ℝ :=
  crossNorm (f p.1) (f p.2.1) (f p.2.2)

theorem kernel_measurable {f : Sphere → Sphere} (hf : Measurable f) : Measurable (kernelMap f) :=
  by
    unfold kernelMap
    have h : Measurable fun p : Sphere × Sphere × Sphere => (f p.1, f p.2.1, f p.2.2) := by fun_prop
    have result := cross_continuous.measurable.comp h
    simpa only [Function.comp_def,kernelMap] using result

theorem mixed_prod {f : Sphere → Sphere} (hf : Measurable f) (μ ν ρ : SMeasure)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    mixed f μ ν ρ = ∫ p, kernelMap f p ∂(μ.prod (ν.prod ρ)) := by
  have integrable {X : Type} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
      {k : X → ℝ} (hk : Measurable k) (hb : ∀ x, ‖k x‖ ≤ 4) : Integrable k m :=
    Integrable.of_bound hk.aestronglyMeasurable 4 (ae_of_all _ hb)
  rw [integral_prod _ (integrable _ (kernel_measurable hf) (fun p => bound_cross ..))]
  apply integral_congr_ae (ae_of_all _ _)
  intro x
  symm
  change (∫ p : Sphere × Sphere, kernelMap f (x,p) ∂(ν.prod ρ)) = _
  rw [integral_prod]
  · rfl
  · exact integrable _ ((kernel_measurable hf).comp (measurable_const.prodMk measurable_id))
      (fun p => bound_cross ..)

noncomputable def wt (q : SimpleFunc Sphere Sphere) (μ : SMeasure) (j : q.range) :=
  μ.real (q ⁻¹' {j.val})

theorem quant_sum (q : SimpleFunc Sphere Sphere) (μ : SMeasure) [IsFiniteMeasure μ] (g : Sphere → ℝ) :
    (∫ x, g (q x) ∂μ) = ∑ j : q.range, wt q μ j * g j.val := by
  classical
  let cell := fun (j : q.range) => q ⁻¹' {j.val}
  have hm (j : q.range) : MeasurableSet (cell j) := q.measurableSet_fiber _
  have rep (x : Sphere) : g (q x) = ∑ j : q.range, (cell j).indicator (fun _ => g j.val) x := by
    let b : q.range := ⟨q x,q.mem_range_self x⟩
    rw [Finset.sum_eq_single b]
    · simp [cell,b]
    · intro j _ ne
      apply Set.indicator_of_notMem
      simpa [cell,b,Set.mem_preimage,Subtype.ext_iff,eq_comm] using ne
    · simp
  simp_rw [rep]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j _
    rw [integral_indicator (hm j),setIntegral_const]
    rfl
  · intro j _
    exact integrable_const _ |>.indicator (hm j)

theorem mixed_simple (q : SimpleFunc Sphere Sphere) (μ ν ρ : SMeasure)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    mixed q μ ν ρ = cubic (tri (fun j : q.range => j.val)) (wt q μ) (wt q ν) (wt q ρ) := by
  unfold mixed
  rw [quant_sum q μ (fun i => ∫ y, ∫ z, crossNorm i (q y) (q z) ∂ρ ∂ν)]
  apply Finset.sum_congr rfl; intro i _
  apply congrArg (wt q μ i * ·)
  rw [quant_sum q ν (fun j => ∫ z, crossNorm i.val j (q z) ∂ρ)]
  unfold form
  apply Finset.sum_congr rfl; intro j _
  rw [quant_sum q ρ (fun k => crossNorm i.val j.val k)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  change _ = wt q ν j * crossNorm i.val j.val k.val * wt q ρ k
  ring

noncomputable def basisPoint (i : Fin 3) : Sphere :=
  ⟨EuclideanSpace.single i 1, by simp⟩

noncomputable def quant (n : ℕ) : SimpleFunc Sphere Sphere :=
  SimpleFunc.approxOn id measurable_id Set.univ (basisPoint 0) (Set.mem_univ _) n

theorem quant_tendsto (x : Sphere) : Tendsto (fun n => quant n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)

theorem mixed_tendsto (μ ν ρ : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    Tendsto (fun n => mixed (quant n) μ ν ρ) atTop (𝓝 (mixed id μ ν ρ)) := by
  simp_rw [mixed_prod (quant _).measurable,mixed_prod measurable_id]
  apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
  · intro n; exact (kernel_measurable (quant n).measurable).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact ae_of_all _ (fun p => bound_cross ..)
  · apply ae_of_all; intro p
    have hp := (quant_tendsto p.1).prodMk_nhds ((quant_tendsto p.2.1).prodMk_nhds (quant_tendsto p.2.2))
    have hc := (cross_continuous.continuousAt (x := p)).tendsto.comp hp
    simpa only [kernelMap,id_eq,Function.comp_def] using hc

end TriangleArea
end


section
open MeasureTheory OMA.S_mo_352236 Filter Topology Matrix
namespace TriangleArea

theorem mixed_reverse (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mixed id μ ν ν * mixed id μ μ μ ≤ (mixed id μ ν μ)^2 := by
  apply le_of_tendsto_of_tendsto ((mixed_tendsto μ ν ν).mul (mixed_tendsto μ μ μ)) ((mixed_tendsto μ ν μ).pow 2)
  apply Eventually.of_forall; intro n
  let q := quant n
  let : Nonempty q.range := ⟨⟨q (basisPoint 0),q.mem_range_self _⟩⟩
  simpa only [q,mixed_simple] using finite_sphere_reverse (fun i : q.range => i.val)
    Subtype.val_injective (wt q μ) (wt q ν) (fun _ => measureReal_nonneg)

theorem mixed_cycle (μ ν ρ : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    mixed id μ ν ρ = mixed id ν ρ μ := by
  apply tendsto_nhds_unique (mixed_tendsto μ ν ρ)
  apply (mixed_tendsto ν ρ μ).congr
  intro n
  simp only [mixed_simple]
  let p := fun i : (quant n).range => i.val
  let T := tri p
  have cyc (i j k) : T k i j = T i j k := cross_cyclic _ _ _
  symm
  rw [← mix_form,form_eq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (mix_apply cyc _ _ i))

theorem mixed_uniform_pair (μ : SMeasure) [IsProbabilityMeasure μ] :
    mixed id μ uniformSphere uniformSphere = mixed id uniformSphere uniformSphere uniformSphere := by
  change (∫ x, meanPair x ∂μ) = ∫ x, meanPair x ∂uniformSphere
  simp_rw [meanPair_eq _ (basisPoint 0)]
  simp

theorem basisPoint_ne {i j : Fin 3} (h : i ≠ j) : basisPoint i ≠ basisPoint j := by
  intro he
  have e := congrArg (fun x : Sphere => (x:E3) i) he
  simp [basisPoint,h] at e

theorem uniform_positive : 0 < mixed id uniformSphere uniformSphere uniformSphere := by
  rw [mixed_prod measurable_id]
  let : Nonempty Sphere := ⟨basisPoint 0⟩
  let : Measure.IsOpenPosMeasure (uniformSphere.prod uniformSphere) := Measure.prod.instIsOpenPosMeasure
  let : Measure.IsOpenPosMeasure (uniformSphere.prod (uniformSphere.prod uniformSphere)) := Measure.prod.instIsOpenPosMeasure
  have h : Continuous (kernelMap id) := cross_continuous
  apply integral_pos_of_integrable_nonneg_nonzero h (Integrable.of_bound h.aestronglyMeasurable 4
    (ae_of_all _ (fun p => bound_cross ..))) (fun _ => Real.sqrt_nonneg _)
    (x := (basisPoint 0,basisPoint 1,basisPoint 2))
  exact (cross_pos (basisPoint_ne (by decide : (0:Fin 3)≠2))
    (basisPoint_ne (by decide : (1:Fin 3)≠2)) (basisPoint_ne (by decide : (0:Fin 3)≠1))).ne'

theorem maximal (μ : SMeasure) [IsProbabilityMeasure μ] :
    tripleIntegral μ ≤ tripleIntegral uniformSphere := by
  let A := mixed id uniformSphere uniformSphere uniformSphere
  let B := mixed id μ μ μ
  let C := mixed id uniformSphere μ μ
  have pos : 0 < A := uniform_positive
  have nonneg : 0 ≤ C := integral_nonneg fun x => integral_nonneg fun y => integral_nonneg fun z => Real.sqrt_nonneg _
  have one := mixed_reverse μ uniformSphere
  have two := mixed_reverse uniformSphere μ
  rw [mixed_cycle μ uniformSphere μ,mixed_uniform_pair μ] at one
  rw [mixed_cycle uniformSphere μ uniformSphere,mixed_uniform_pair μ] at two
  change A*B ≤ C^2 at one
  change C*A ≤ A^2 at two
  have ca : C ≤ A := (mul_le_mul_iff_left₀ pos).mp (by simpa only [sq] using two)
  show B ≤ A
  apply (mul_le_mul_iff_right₀ pos).mp
  exact one.trans (by simpa only [sq] using mul_self_le_mul_self nonneg ca)
end TriangleArea
end


section
open MeasureTheory OMA.S_mo_352236 Finset
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

lemma compact_integrable {f : Sphere → ℝ} (hf : Continuous f) (μ : SMeasure) [IsFiniteMeasure μ] :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def direction (v : E3) (x : Sphere) := ⟪v,(x:E3)⟫
noncomputable def coord (i : Fin 3) (x : Sphere) := (x:E3) i

@[fun_prop] lemma continuous_direction (v : E3) : Continuous (direction v) := continuous_const.inner continuous_subtype_val
@[fun_prop] lemma continuous_coord (i : Fin 3) : Continuous (coord i) := by
  exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

lemma direction_basis (i : Fin 3) (x : Sphere) : direction (EuclideanSpace.single i 1) x=coord i x := by
  simp [direction,coord,EuclideanSpace.inner_single_left]

lemma odd_orthogonal (v w : E3) (orth : ⟪w,v⟫=0) (m : ℕ) :
    ∫ x, direction v x ^ m * direction w x ∂uniformSphere = 0 := by
  let K := ℝ ∙ w
  let e := Kᗮ.reflection
  have ew : e w = -w := by
    rw [show e w = -K.reflection w from K.reflection_orthogonal_apply w]
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self w)]
  have ev : e v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr orth
  have evx (x : Sphere) : direction v (rotate e x) = direction v x := by
    change ⟪v,e (x:E3)⟫=_
    nth_rw 1 [←ev]
    exact e.inner_map_map _ _
  have ewx (x : Sphere) : direction w (rotate e x) = -direction w x := by
    have h := e.inner_map_map w (x:E3)
    rw [ew,inner_neg_left] at h
    change ⟪w,e (x:E3)⟫ = -⟪w,(x:E3)⟫
    linarith
  have changeVar := (rotate_uniform e).integral_comp (rotate e).measurableEmbedding
    (fun x => direction v x ^ m * direction w x)
  simp only [evx,ewx,mul_neg,integral_neg] at changeVar
  linarith

noncomputable def momentPoly (a b g : Sphere → ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (m+1), Polynomial.monomial j ((m.choose j:ℝ) * ∫ x, a x^(m-j)*b x^j*g x ∂uniformSphere)

lemma momentPoly_eval (a b g : Sphere → ℝ) (ha : Continuous a) (hb : Continuous b) (hg : Continuous g)
    (m : ℕ) (t : ℝ) :
    (momentPoly a b g m).eval t = ∫ x, (a x+t*b x)^m*g x ∂uniformSphere := by
  let h (j : ℕ) (x : Sphere) := (m.choose j:ℝ)*t^j*(a x^(m-j)*b x^j*g x)
  have con (j : ℕ) : Continuous (h j) := by dsimp [h];fun_prop
  have expansion (x : Sphere) : (a x+t*b x)^m*g x = ∑ j ∈ range (m+1), h j x := by
    rw [add_comm (a x),add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    dsimp [h];rw [mul_pow];ring
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun j _ => compact_integrable (con j) uniformSphere)]
  simp only [momentPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h,integral_const_mul];ring

lemma momentPoly_coeff (a b g : Sphere → ℝ) {m j : ℕ} (hj : j ≤ m) :
    (momentPoly a b g m).coeff j=(m.choose j:ℝ)* ∫ x, a x^(m-j)*b x^j*g x ∂uniformSphere := by
  classical
  simp [momentPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Nat.lt_succ_iff.mpr hj]

lemma tilted_orthogonal (i j : Fin 3) (ne : i≠j) (m : ℕ) (t : ℝ) :
    ∫ x, (coord i x+t*coord j x)^m*(coord j x-t*coord i x) ∂uniformSphere=0 := by
  let a : E3 := EuclideanSpace.single i 1
  let b : E3 := EuclideanSpace.single j 1
  have ortho : ⟪b-t • a,a+t • b⟫=0 := by
    simp [a,b,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      EuclideanSpace.inner_single_left,PiLp.single_apply,ne,ne.symm]
  have h := odd_orthogonal (a+t • b) (b-t • a) ortho m
  simpa [direction,a,b,inner_add_left,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left,coord] using h

lemma cross_coord_moment (i j : Fin 3) (ne : i≠j) (m : ℕ) :
    (m+1:ℝ)*(∫ x, coord i x^m*coord j x^2 ∂uniformSphere) =
      ∫ x, coord i x^(m+2) ∂uniformSphere := by
  let a := coord i
  let b := coord j
  let P := momentPoly a b b (m+1)
  let Q := momentPoly a b a (m+1)
  have identity : P = Polynomial.X*Q := by
    apply Polynomial.funext
    intro t
    have ht := tilted_orthogonal i j ne (m+1) t
    have con (g : Sphere → ℝ) (hg : Continuous g) : Integrable (fun x => (a x+t*b x)^(m+1)*g x) uniformSphere :=
      compact_integrable (by dsimp [a,b];fun_prop (disch:=apply continuous_coord)) _
    have he (x : Sphere) : (a x+t*b x)^(m+1)*(b x-t*a x) =
        (a x+t*b x)^(m+1)*b x-t*((a x+t*b x)^(m+1)*a x) := by ring
    change ∫ x, (a x+t*b x)^(m+1)*(b x-t*a x) ∂uniformSphere=0 at ht
    simp_rw [he] at ht
    rw [integral_sub (con b (continuous_coord j)) ((con a (continuous_coord i)).const_mul t),integral_const_mul] at ht
    rw [Polynomial.eval_mul,Polynomial.eval_X]
    dsimp only [P,Q]
    rw [momentPoly_eval _ _ _ (continuous_coord i) (continuous_coord j) (continuous_coord j),
      momentPoly_eval _ _ _ (continuous_coord i) (continuous_coord j) (continuous_coord i)]
    linarith
  have coeff := congrArg (fun z : Polynomial ℝ => z.coeff 1) identity
  change P.coeff 1 = (Polynomial.X*Q).coeff (0+1) at coeff
  rw [Polynomial.coeff_X_mul] at coeff
  dsimp only [P,Q] at coeff
  rw [momentPoly_coeff _ _ _ (by omega), momentPoly_coeff _ _ _ (by omega)] at coeff
  simpa [a,b,pow_succ, mul_assoc] using coeff

end SphereTriangle
end


section
open MeasureTheory OMA.S_mo_352236 Set
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

noncomputable def moment (m : ℕ) := ∫ x, coord 0 x ^ m ∂uniformSphere

lemma sum_squares (x : Sphere) : coord 0 x^2+coord 1 x^2+coord 2 x^2=1 := by
  have h := (EuclideanSpace.real_norm_sq_eq (x:E3)).symm
  simpa [coord,Fin.sum_univ_three,unit_norm,add_assoc] using h

lemma moment_rec (m : ℕ) : (m+3:ℝ)*moment (m+2)=(m+1:ℝ)*moment m := by
  have f (j : Fin 3) : Integrable (fun x => coord 0 x^m*coord j x^2) uniformSphere :=
    compact_integrable (by fun_prop) _
  have e (x : Sphere) : coord 0 x ^ m = coord 0 x^(m+2)+coord 0 x^m*coord 1 x^2+coord 0 x^m*coord 2 x^2 := by
    linear_combination -(coord 0 x^m)*(sum_squares x)
  have base := integral_congr_ae (μ:=uniformSphere) (Filter.Eventually.of_forall e)
  change moment m = ∫ x, coord 0 x^(m+2)+coord 0 x^m*coord 1 x^2+coord 0 x^m*coord 2 x^2 ∂uniformSphere at base
  have g : Integrable (fun x => coord 0 x^(m+2)) uniformSphere := compact_integrable (by fun_prop) _
  erw [integral_add (g.add (f 1)) (f 2),integral_add g (f 1)] at base
  have h1 := cross_coord_moment 0 1 (by decide) m
  have h2 := cross_coord_moment 0 2 (by decide) m
  dsimp only [moment] at *
  linear_combination -(m+1:ℝ)*base - h1 - h2

lemma moment_formula : ∀ m : ℕ, (m+1:ℝ)*moment m = (1+(-1:ℝ)^m)/2
  | 0 => by simp [moment]
  | 1 => by
    have zero := odd_orthogonal (0:E3) (EuclideanSpace.single (0:Fin 3) 1) (by simp) 0
    have h : moment 1=0 := by simpa [moment,direction_basis] using zero
    rw [h];norm_num
  | m+2 => by
    have e := moment_rec m
    have h := moment_formula m
    push_cast
    rw [pow_add];norm_num
    linarith

lemma polynomial_projection (p : Polynomial ℝ) :
    ∫ x, p.eval (coord 0 x) ∂uniformSphere = (1/2:ℝ)*∫ t in (-1:ℝ)..1, p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have a (p : Polynomial ℝ) : Integrable (fun x => p.eval (coord 0 x)) uniformSphere :=
      compact_integrable (p.continuous.comp (continuous_coord 0)) _
    simp only [Polynomial.eval_add]
    rw [integral_add (a p) (a q), intervalIntegral.integral_add (p.continuous.intervalIntegrable ..)
      (q.continuous.intervalIntegrable ..),hp,hq,mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,one_pow]
    change a * moment n = _
    have m := moment_formula n
    rw [pow_succ];field_simp
    linear_combination (2*a)*m

lemma coord_range (i : Fin 3) (x : Sphere) : coord i x ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single i (1:ℝ)) (x:E3)
  change |direction (EuclideanSpace.single i 1) x| ≤ _ at h
  simpa [direction_basis,unit_norm,abs_le] using h

lemma projection_zero (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f (coord 0 x) ∂uniformSphere = (1/2:ℝ)*∫ t in (-1:ℝ)..1, f t := by
  let L := ∫ x, f (coord 0 x) ∂uniformSphere
  let R := (1/2:ℝ)*∫ t in (-1:ℝ)..1, f t
  change L=R
  by_contra ne
  let ε := |L-R|/4
  have pos : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (by norm_num)
  obtain ⟨p,near⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε pos
  have near1 (x : Sphere) : |p.eval (coord 0 x)-f (coord 0 x)|≤ε := (near _ (coord_range 0 x)).le
  have a := norm_integral_le_of_norm_le_const (μ:=uniformSphere) (f:=fun x => p.eval (coord 0 x)-f (coord 0 x))
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using near1 x)
  erw [integral_sub (compact_integrable (p.continuous.comp (continuous_coord 0)) _)
    (compact_integrable (hf.comp (continuous_coord 0)) _),probReal_univ,mul_one,Real.norm_eq_abs] at a
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1) (f:=fun t => p.eval t - f t)
    (C:=ε) (fun t ht => by
      rw [uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
      exact (near t ⟨ht.1.le,ht.2⟩).le)
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable ..) (hf.intervalIntegrable ..),Real.norm_eq_abs] at b
  norm_num at b
  have c := polynomial_projection p
  rcases abs_le.mp a with ⟨a1,a2⟩
  rcases abs_le.mp b with ⟨b1,b2⟩
  change (0:ℝ)< |L-R|/4 at pos
  change (-ε)≤ (∫ x, p.eval (coord 0 x) ∂uniformSphere)-L at a1
  change (∫ x, p.eval (coord 0 x) ∂uniformSphere)-L≤ε at a2
  have er : 2*ε < |L-R| := by dsimp [ε];linarith
  have left : L-R ≤ 2*ε := by dsimp [R];linarith
  have right : -(2*ε) ≤ L-R := by dsimp [R];linarith
  exact (not_lt_of_ge (abs_le.mpr ⟨right,left⟩)) er

lemma projection (v : E3) (hv : ‖v‖=1) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f (direction v x) ∂uniformSphere = (1/2:ℝ)*∫ t in (-1:ℝ)..1, f t := by
  let b : E3 := EuclideanSpace.single 0 1
  let e : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (b-v))ᗮ.reflection
  have eb : e b=v := Submodule.reflection_sub (by simpa [b,hv] using hv.symm)
  have eq (x : Sphere) : direction v (rotate e x) = coord 0 x := by
    change ⟪v,e (x:E3)⟫=_
    rw [←eb,e.inner_map_map]
    exact direction_basis 0 x
  have changeVar := (rotate_uniform e).integral_comp (rotate e).measurableEmbedding (fun x => f (direction v x))
  simp only [eq] at changeVar
  exact changeVar.symm.trans (projection_zero f hf)

end SphereTriangle
end


section
open Real Set MeasureTheory OMA.S_mo_352236
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

local notation "lo" => (-Real.pi/2)
local notation "hi" => (Real.pi/2)

lemma circle_interval : lo≤hi := by linarith [Real.pi_pos]

lemma abs_cos_halfturn (v : ℝ) : ∫ t in lo..hi, |Real.cos (t-v)| = 2 := by
  let f := fun t : ℝ => |Real.cos t|
  have per : Function.Periodic f Real.pi := fun t => by simp [f,Real.cos_add_pi]
  have shifted := per.intervalIntegral_add_eq (lo-v) lo
  rw [show lo-v+Real.pi=hi-v by ring,show lo+Real.pi=hi by ring] at shifted
  change (∫ t in lo..hi, f (t-v))=2
  rw [intervalIntegral.integral_comp_sub_right,shifted]
  calc _ = ∫ t in lo..hi, Real.cos t := by
         apply intervalIntegral.integral_congr
         intro t ht
         rw [uIcc_of_le circle_interval] at ht
         exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (by simpa [neg_div] using ht))
       _ = 2 := by rw [integral_cos];simp [neg_div];ring

lemma planar_projection (a b : ℝ) :
    ∫ t in lo..hi, |a*Real.cos t + b*Real.sin t| = 2*Real.sqrt (a^2+b^2) := by
  let z := Complex.mk a b
  have n : ‖z‖=Real.sqrt (a^2+b^2) := by simp [z,Complex.norm_def,Complex.normSq_mk,pow_two]
  have eq (t : ℝ) : |a*Real.cos t+b*Real.sin t| = ‖z‖*|Real.cos (t-z.arg)| := by
    have c : ‖z‖*Real.cos z.arg=a := z.norm_mul_cos_arg
    have s : ‖z‖*Real.sin z.arg=b := z.norm_mul_sin_arg
    rw [← abs_of_nonneg (norm_nonneg z),←abs_mul]
    congr 1
    rw [Real.cos_sub]
    linear_combination -(Real.cos t)*c -(Real.sin t)*s
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,abs_cos_halfturn,n,mul_comm]

lemma uniform_abs_shift (u : ℝ) (h : u∈Icc (-1:ℝ) 1) : ∫ t in (-1:ℝ)..1, |t-u| = 1+u^2 := by
  have c : Continuous (fun t : ℝ => |t-u|) := by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ:=volume) (-1) u) (c.intervalIntegrable (μ:=volume) u 1)]
  have l : (∫ t in (-1:ℝ)..u, |t-u|) = ∫ t in (-1:ℝ)..u, u-t := by
    apply intervalIntegral.integral_congr;intro t ht
    rw [uIcc_of_le h.1] at ht
    change |t-u|=u-t
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)];ring
  have r : (∫ t in u..(1:ℝ), |t-u|) = ∫ t in u..(1:ℝ), t-u := by
    apply intervalIntegral.integral_congr;intro t ht
    rw [uIcc_of_le h.2] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht.1)
  erw [l,r,intervalIntegral.integral_sub (intervalIntegrable_const) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable ..) (intervalIntegrable_const),integral_id,integral_id]
  simp [intervalIntegral.integral_const];ring

noncomputable def planeDirection (t : ℝ) : E3 :=
  Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1

lemma plane_direction (t : ℝ) (x : Sphere) :
    direction (planeDirection t) x = Real.cos t*coord 0 x+Real.sin t*coord 1 x := by
  simp [planeDirection,direction,coord,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]

lemma plane_unit (t : ℝ) : ‖planeDirection t‖=1 := by
  have h := EuclideanSpace.real_norm_sq_eq (planeDirection t)
  simp [planeDirection,Fin.sum_univ_three,PiLp.single_apply] at h
  change ‖planeDirection t‖=1 ∨ ‖planeDirection t‖ = -1 at h
  exact h.resolve_right (by linarith [norm_nonneg (planeDirection t)])

lemma plane_shift (t : ℝ) (p : Sphere) : direction (planeDirection t) p ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm (planeDirection t) (p:E3)
  simpa [plane_unit,unit_norm,direction,abs_le] using h

lemma circle_square (a b : ℝ) : ∫ t in lo..hi, (a*Real.cos t+b*Real.sin t)^2 = Real.pi/2*(a^2+b^2) := by
  have expand (t : ℝ) : (a*Real.cos t+b*Real.sin t)^2 =
      a^2*Real.cos t^2 + 2*a*b*(Real.sin t*Real.cos t) + b^2*Real.sin t^2 := by ring
  have c (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable g volume lo hi := hg.intervalIntegrable ..
  simp_rw [expand]
  rw [intervalIntegral.integral_add (c _ (by fun_prop)) (c _ (by fun_prop)),
    intervalIntegral.integral_add (c _ (by fun_prop)) (c _ (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul,integral_sin_sq,integral_cos_sq,integral_sin_mul_cos₁]
  simp [neg_div];ring

end SphereTriangle
end


section
open Set MeasureTheory Real OMA.S_mo_352236
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

noncomputable def planeKernel (p x : Sphere) :=
  Real.sqrt ((coord 0 x-coord 0 p)^2+(coord 1 x-coord 1 p)^2)

noncomputable def projectedShift (p x : Sphere) (t : ℝ) :=
  |direction (planeDirection t) x - direction (planeDirection t) p|

lemma plane_circle (p x : Sphere) : ∫ t in (-π/2)..(π/2), projectedShift p x t = 2*planeKernel p x := by
  have h := planar_projection (coord 0 x-coord 0 p) (coord 1 x-coord 1 p)
  refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) h
  simp only [projectedShift,plane_direction]
  congr 1;ring

lemma planar_mean (p : Sphere) : ∫ x, planeKernel p x ∂uniformSphere =
    π/4*(1+(coord 0 p^2+coord 1 p^2)/2) := by
  let lo := -π/2
  let hi := π/2
  let ν := (volume:Measure ℝ).restrict (Ioc lo hi)
  letI : IsFiniteMeasure ν := ⟨by dsimp [ν];rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  have integrable : Integrable (Function.uncurry (projectedShift p)) (uniformSphere.prod ν) := by
    apply Integrable.of_bound (C:=2)
    · apply Continuous.aestronglyMeasurable
      change Continuous (fun v : Sphere × ℝ => projectedShift p v.1 v.2)
      simp only [projectedShift,plane_direction];fun_prop
    · apply Filter.Eventually.of_forall
      rintro ⟨x,t⟩
      have a := plane_shift t x
      have b := plane_shift t p
      change ‖|direction _ x-direction _ p|‖ ≤ (2:ℝ)
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      exact ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
  have swap : (∫ x, ∫ t in lo..hi, projectedShift p x t ∂volume ∂uniformSphere) =
      ∫ t in lo..hi, ∫ x, projectedShift p x t ∂uniformSphere := by
    simp only [intervalIntegral.integral_of_le (show lo≤hi from circle_interval)]
    exact integral_integral_swap integrable
  have avg (t : ℝ) : ∫ x, projectedShift p x t ∂uniformSphere =
      (1/2:ℝ)*(1+(coord 0 p*Real.cos t+coord 1 p*Real.sin t)^2) := by
    have eq := projection (planeDirection t) (plane_unit t) (fun u => |u-direction (planeDirection t) p|) (by fun_prop)
    rw [uniform_abs_shift _ (plane_shift t p),plane_direction] at eq
    simpa [projectedShift,plane_direction,mul_comm] using eq
  change (∫ x, ∫ t in (-π/2)..(π/2), projectedShift p x t ∂volume ∂uniformSphere) = _ at swap
  simp_rw [plane_circle,avg] at swap
  rw [integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun t : ℝ => (coord 0 p*Real.cos t+coord 1 p*Real.sin t)^2).intervalIntegrable ..),
    intervalIntegral.integral_const,circle_square] at swap
  dsimp [lo,hi] at swap
  simp only [smul_eq_mul,mul_one] at swap
  linarith

/-- Exact mixed kernel for two specified vertices of the unit sphere. -/
theorem chord_kernel (x y : Sphere) : ∫ z : Sphere, crossNorm x y z ∂uniformSphere =
    π/32*(12*‖(x:E3)-y‖-‖(x:E3)-y‖^3) := by
  let d := ‖(x:E3)-y‖
  let u := (x:E3)-y
  let v : E3 := d • EuclideanSpace.single 2 1
  have dn : 0≤d := norm_nonneg _
  have uv : ‖u‖=‖v‖ := by simp [u,v,norm_smul,Real.norm_eq_abs,abs_of_nonneg dn,d]
  let e : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (u-v))ᗮ.reflection
  have eu : e u=v := Submodule.reflection_sub uv
  let p := rotate e x
  let q := rotate e y
  have sub : (p:E3)-q=v := (map_sub e (x:E3) (y:E3)).symm.trans eu
  have ax (i : Fin 3) : coord i p-coord i q= v i := congrArg (fun a : E3 => a i) sub
  have p0 : coord 0 p=coord 0 q := by simpa [v,PiLp.single_apply,sub_eq_zero] using ax 0
  have p1 : coord 1 p=coord 1 q := by simpa [v,PiLp.single_apply,sub_eq_zero] using ax 1
  have p2 : coord 2 p-coord 2 q=d := by simpa [v] using ax 2
  have geom (z : Sphere) : crossNorm p q z = d*planeKernel p z := by
    rw [crossNorm,planeKernel,←Real.sqrt_sq dn,←Real.sqrt_mul (sq_nonneg d)]
    apply congrArg Real.sqrt
    simp only [PiLp.sub_apply]
    change ((coord 1 p-coord 1 z)*(coord 2 q-coord 2 z)-(coord 2 p-coord 2 z)*(coord 1 q-coord 1 z))^2+
      ((coord 2 p-coord 2 z)*(coord 0 q-coord 0 z)-(coord 0 p-coord 0 z)*(coord 2 q-coord 2 z))^2+
      ((coord 0 p-coord 0 z)*(coord 1 q-coord 1 z)-(coord 1 p-coord 1 z)*(coord 0 q-coord 0 z))^2=_
    rw [←p0,←p1,←p2];ring
  have eq := (rotate_uniform e).integral_comp (rotate e).measurableEmbedding (fun z : Sphere => crossNorm p q z)
  have rot (z : Sphere) : crossNorm p q (rotate e z) = crossNorm x y z := cross_isometry e _ _ _
  simp only [rot] at eq
  rw [eq]
  simp_rw [geom]
  rw [integral_const_mul,planar_mean]
  change _ = π/32*(12*d-d^3)
  by_cases zero : d=0
  · simp [zero]
  have s := sum_squares p
  have sq := sum_squares q
  rw [←p0,←p1] at sq
  have prod : (coord 2 p-coord 2 q)*(coord 2 p+coord 2 q)=0 := by nlinarith
  have sum := (mul_eq_zero.mp prod).resolve_left (p2 ▸ zero)
  have rad : coord 0 p^2+coord 1 p^2=1-d^2/4 := by nlinarith [sq_nonneg (coord 2 p + coord 2 q)]
  rw [rad];ring

end SphereTriangle
end


section
open Set MeasureTheory Real OMA.S_mo_352236
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

noncomputable def shape (u : ℝ) := 12*Real.sqrt u - (Real.sqrt u)^3

lemma integral_shape : ∫ u in (0:ℝ)..4, shape u = 256/5 := by
  have eq (u : ℝ) (hu : 0≤u) : shape u = 12*u^(1/2:ℝ)-u^(3/2:ℝ) := by
    unfold shape
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hu _ 3]
    norm_num
  rw [intervalIntegral.integral_congr (g:=fun u : ℝ => 12*u^(1/2:ℝ)-u^(3/2:ℝ)) (by
    intro u hu
    exact eq _ (by rw [uIcc_of_le (by norm_num)] at hu;exact hu.1))]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)),integral_rpow (Or.inl (by norm_num))]
  · have exp (n : ℕ) : (4:ℝ) ^ ((1/2:ℝ)*n) = (2:ℝ)^n := by
      rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4),←Real.sqrt_eq_rpow];norm_num
    rw [show (1/2:ℝ)+1 = 1/2*(3:ℕ) by norm_num,exp,
      show (3/2:ℝ)+1 = 1/2*(5:ℕ) by norm_num,exp]
    norm_num
  · exact ((continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/2))).intervalIntegrable ..)
  · exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2)).intervalIntegrable ..)

lemma distance_sq (x y : Sphere) : ‖(x:E3)-y‖^2 = 2-2*direction (x:E3) y := by
  rw [norm_sub_sq_real,unit_norm,unit_norm];unfold direction;ring

/-- The potential of a single point under two uniform draws, in the doubled-area convention. -/
theorem uniform_potential (x : Sphere) : meanPair x = 2*π/5 := by
  change (∫ y : Sphere, ∫ z : Sphere, crossNorm x y z ∂uniformSphere ∂uniformSphere) = _
  simp_rw [chord_kernel]
  rw [integral_const_mul]
  have eq (y : Sphere) : 12*‖(x:E3)-y‖-‖(x:E3)-y‖^3 = shape (2-2*direction (x:E3) y) := by
    rw [shape,←distance_sq,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [eq]
  have h := projection (x:E3) (unit_norm x) (fun t => shape (2-2*t)) (by unfold shape;fun_prop)
  rw [h]
  rw [intervalIntegral.integral_comp_sub_mul shape (by norm_num : (2:ℝ)≠0)]
  norm_num [integral_shape,smul_eq_mul]
  ring

theorem uniform_value : tripleIntegral uniformSphere = 2*π/5 := by
  change (∫ x : Sphere, meanPair x ∂uniformSphere) = _
  simp_rw [uniform_potential]
  simp

end SphereTriangle
end


section
open Matrix MeasureTheory OMA.S_mo_352236
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

abbrev Kernel := Sphere → Sphere → ℝ
structure PositiveKernel (K : Kernel) : Prop where
  gram : ∀ {ι : Type} [Fintype ι] (u : ι → Sphere),
    (Matrix.of fun i j => K (u i) (u j)).PosSemidef
noncomputable def rankKernel (f : Sphere → ℝ) : Kernel := fun x y => f x*f y
noncomputable def scaleK (a : ℝ) (K : Kernel) : Kernel := fun x y => a*K x y

lemma positive_rank (f : Sphere → ℝ) : PositiveKernel (rankKernel f) := by
  constructor
  intro ι _ u
  simpa only [star_trivial,vecMulVec,rankKernel,Function.comp_def] using Matrix.posSemidef_vecMulVec_self_star (f ∘ u)

lemma PositiveKernel.plus {A B : Kernel} (a : PositiveKernel A) (b : PositiveKernel B) :
    PositiveKernel (A+B) := ⟨fun u => (a.gram u).add (b.gram u)⟩

lemma PositiveKernel.times {A B : Kernel} (a : PositiveKernel A) (b : PositiveKernel B) :
    PositiveKernel (A*B) := ⟨fun u => (a.gram u).hadamard (b.gram u)⟩

lemma PositiveKernel.scale {A : Kernel} (a : PositiveKernel A) {c : ℝ} (hc : 0≤c) :
    PositiveKernel (scaleK c A) := ⟨fun u => (a.gram u).smul hc⟩

lemma positive_one : PositiveKernel 1 := by
  convert positive_rank (fun _ => 1) using 1
  funext x y;change (1:ℝ)=1*1;ring

lemma PositiveKernel.powers {A : Kernel} (a : PositiveKernel A) (n : ℕ) : PositiveKernel (A^n) := by
  induction n with
  | zero => simpa using positive_one
  | succ n ih => rw [pow_succ];exact ih.times a

lemma positive_trans {A B C : Kernel} (a : PositiveKernel (A-B)) (b : PositiveKernel (B-C)) :
    PositiveKernel (A-C) := by simpa only [sub_add_sub_cancel] using a.plus b

lemma positive_product_diff {A B C D : Kernel} (ab : PositiveKernel (A-B))
    (cd : PositiveKernel (C-D)) (c : PositiveKernel C) (b : PositiveKernel B) :
    PositiveKernel (A*C-B*D) := by
  convert (ab.times c).plus (b.times cd) using 1
  ring

noncomputable def liftCoord : Fin 4 → Sphere → ℝ := Fin.cases (fun _ => 1) coord
noncomputable def sKernel : Kernel := fun x y => (1+direction (x:E3) y)/2
noncomputable def pKernel : Kernel := fun x y => 1-Real.sqrt (1-sKernel x y)
noncomputable def hKernel : Kernel := pKernel*pKernel+sKernel*pKernel

lemma s_range (x y : Sphere) : 0 ≤ sKernel x y ∧ sKernel x y≤1 := by
  have h := abs_real_inner_le_norm (x:E3) (y:E3)
  rw [unit_norm,unit_norm,one_mul,abs_le] at h
  unfold sKernel direction
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma s_expand : sKernel = scaleK (1/2) (rankKernel (liftCoord 0) + rankKernel (liftCoord 1)
    + rankKernel (liftCoord 2) + rankKernel (liftCoord 3)) := by
  funext x y
  change (1+direction (x:E3) y)/2 = (1/2)*(1*1+coord 0 x*coord 0 y+coord 1 x*coord 1 y+coord 2 x*coord 2 y)
  simp [coord,direction,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Fin.sum_univ_three,rankKernel,scaleK]
  ring

lemma s_positive : PositiveKernel sKernel := by
  rw [s_expand];exact ((((positive_rank _).plus (positive_rank _)).plus (positive_rank _)).plus
    (positive_rank _)).scale (by norm_num)

lemma s_extract (i : Fin 4) : PositiveKernel (sKernel-scaleK (1/2) (rankKernel (liftCoord i))) := by
  let R := fun j => rankKernel (liftCoord j)
  have h (j) : PositiveKernel (R j) := positive_rank _
  have other (a b c : Fin 4) := (((h a).plus (h b)).plus (h c)).scale (by norm_num : (0:ℝ)≤1/2)
  rw [s_expand]
  fin_cases i
  · convert other 1 2 3 using 1;funext x y;simp [scaleK,R];ring
  · convert other 0 2 3 using 1;funext x y;simp [scaleK,R];ring
  · convert other 0 1 3 using 1;funext x y;simp [scaleK,R];ring
  · convert other 0 1 2 using 1;funext x y;simp [scaleK,R];ring

lemma p_positive : PositiveKernel pKernel := ⟨fun u =>
  sqrt_complement_psd (s_positive.gram u) (fun i j => s_range (u i) (u j))⟩

lemma p_fixed (x y : Sphere) : 2*pKernel x y = sKernel x y + (pKernel x y)^2 := by
  unfold pKernel
  linarith only [Real.sq_sqrt (sub_nonneg.mpr (s_range x y).2)]

lemma p_base : PositiveKernel (pKernel-scaleK (1/2) sKernel) := by
  convert (p_positive.times p_positive).scale (by norm_num : (0:ℝ)≤1/2) using 1
  funext x y
  change pKernel x y - (1/2)*sKernel x y = (1/2)*(pKernel x y*pKernel x y)
  linarith only [p_fixed x y]

noncomputable def coeff (n : ℕ) : ℝ := (1/2)*(1/4)^n
lemma coeff_nonneg (n : ℕ) : 0≤coeff n := by unfold coeff;positivity

lemma p_extract (n : ℕ) : PositiveKernel (pKernel-scaleK (coeff n) (sKernel^(n+1))) := by
  induction n with
  | zero => simpa [coeff] using p_base
  | succ n ih =>
    have prod := positive_product_diff p_base ih p_positive (s_positive.scale (by norm_num : (0:ℝ)≤1/2))
    have sum := (s_positive.plus prod).scale (by norm_num : (0:ℝ)≤1/2)
    convert sum using 1
    funext x y
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,scaleK,coeff,pow_succ]
    linear_combination (1/2)*(p_fixed x y)

lemma h_extract (n : ℕ) : PositiveKernel (hKernel-scaleK (coeff n) (sKernel^(n+2))) := by
  convert (p_positive.times p_positive).plus (s_positive.times (p_extract n)) using 1
  funext x y
  simp [hKernel,scaleK,pow_succ];ring

noncomputable def word : List (Fin 4) → Sphere → ℝ
  | [], _ => 1
  | a::l, x => liftCoord a x * word l x

lemma s_word (l : List (Fin 4)) : PositiveKernel
    (sKernel^l.length-scaleK ((1/2)^l.length) (rankKernel (word l))) := by
  induction l with
  | nil =>
    have z : PositiveKernel 0 := ⟨fun _ => Matrix.PosSemidef.zero⟩
    convert z using 1
    funext x y;simp [word,rankKernel,scaleK]
  | cons i l ih =>
    have prod := positive_product_diff (s_extract i) ih (s_positive.powers _)
      ((positive_rank _).scale (by norm_num : (0:ℝ)≤1/2))
    convert prod using 1
    funext x y
    simp [word,scaleK,rankKernel,pow_succ];ring

theorem rank_remainder (l : List (Fin 4)) (n : ℕ) (h : l.length=n+2) : PositiveKernel
    (hKernel-scaleK (coeff n*(1/2)^l.length) (rankKernel (word l))) := by
  have a := h_extract n
  have b := (s_word l).scale (coeff_nonneg n)
  apply positive_trans a
  convert b using 1
  funext x y
  simp [scaleK,h];ring

end SphereTriangle
end


section
open MeasureTheory Filter Topology OMA.S_mo_352236
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

def Joint (K : Kernel) := Continuous (Function.uncurry K)

noncomputable def pair (K : Kernel) (μ ν : SMeasure) := ∫ p : Sphere × Sphere, K p.1 p.2 ∂(μ.prod ν)
noncomputable def energy (K : Kernel) (μ ν : SMeasure) := pair K μ μ-pair K μ ν-pair K ν μ+pair K ν ν
noncomputable def pull (q : Sphere → Sphere) (K : Kernel) : Kernel := fun x y => K (q x) (q y)

lemma pull_integrable {K : Kernel} (h : Joint K) {q : Sphere → Sphere} (hq : Measurable q)
    (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (pull q K)) (μ.prod ν) := by
  let f : C(Sphere × Sphere,ℝ) := ⟨_,h⟩
  have g : Measurable (fun p : Sphere × Sphere => (q p.1,q p.2)) := by fun_prop
  exact Integrable.of_bound (h.measurable.comp g).aestronglyMeasurable ‖f‖ (ae_of_all _ fun p => f.norm_coe_le_norm (q p.1,q p.2))

lemma pair_iter {K : Kernel} (h : Joint K) {q : Sphere → Sphere} (hq : Measurable q)
    (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (pull q K) μ ν = ∫ x, ∫ y, K (q x) (q y) ∂ν ∂μ :=
  integral_prod _ (pull_integrable h hq μ ν)

lemma pair_quant {K : Kernel} (h : Joint K) (q : SimpleFunc Sphere Sphere) (μ ν : SMeasure)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (pull q K) μ ν = form (Matrix.of fun i j : q.range => K i.val j.val) (wt q μ) (wt q ν) := by
  rw [pair_iter h q.measurable,quant_sum q μ (fun x => ∫ y, K x (q y) ∂ν)]
  unfold form
  apply Finset.sum_congr rfl;intro i _
  rw [quant_sum q ν (K i.val),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  simp only [Matrix.of_apply];ring

lemma pair_tendsto {K : Kernel} (h : Joint K) (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun n => pair (pull (quant n) K) μ ν) atTop (𝓝 (pair K μ ν)) := by
  let f : C(Sphere × Sphere,ℝ) := ⟨_,h⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n;exact (pull_integrable h (quant n).measurable μ ν).aestronglyMeasurable
  · exact integrable_const _
  · intro n;exact ae_of_all _ (fun p => f.norm_coe_le_norm (quant n p.1,quant n p.2))
  · apply ae_of_all;intro p
    exact (h.tendsto p).comp ((quant_tendsto p.1).prodMk_nhds (quant_tendsto p.2))

theorem energy_positive {K : Kernel} (h : Joint K) (hk : PositiveKernel K)
    (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : 0 ≤ energy K μ ν := by
  have t := (((pair_tendsto h μ μ).sub (pair_tendsto h μ ν)).sub (pair_tendsto h ν μ)).add (pair_tendsto h ν ν)
  apply ge_of_tendsto t
  apply Eventually.of_forall;intro n
  simp only [Pi.add_apply,Pi.sub_apply,pair_quant h]
  let q := quant n
  let A := Matrix.of fun i j : q.range => K i.val j.val
  have pos := form_nonneg (hk.gram (fun i : q.range => i.val)) (wt q μ-(1:ℝ) • wt q ν)
  rw [form_sub_linear _ _ _ (1:ℝ)] at pos
  dsimp [q] at pos
  linarith

lemma pair_sub {A B : Kernel} (ha : Joint A) (hb : Joint B)
    (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (A-B) μ ν = pair A μ ν-pair B μ ν :=
  integral_sub (pull_integrable ha measurable_id μ ν) (pull_integrable hb measurable_id μ ν)

lemma pair_scale (a : ℝ) (K : Kernel) (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (scaleK a K) μ ν = a*pair K μ ν := integral_const_mul ..

lemma energy_sub {A B : Kernel} (ha : Joint A) (hb : Joint B) (μ ν : SMeasure)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : energy (A-B) μ ν = energy A μ ν-energy B μ ν := by
  simp only [energy,pair_sub ha hb];ring

lemma energy_scale (a : ℝ) (K : Kernel) (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    energy (scaleK a K) μ ν = a*energy K μ ν := by simp only [energy,pair_scale];ring

lemma rank_joint {f : Sphere → ℝ} (hf : Continuous f) : Joint (rankKernel f) :=
  (hf.comp continuous_fst).mul (hf.comp continuous_snd)

lemma pair_rank {f : Sphere → ℝ} (hf : Continuous f) (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (rankKernel f) μ ν = (∫ x, f x ∂μ)*(∫ y, f y ∂ν) := by
  rw [show pair (rankKernel f) μ ν = _ from pair_iter (q:=id) (rank_joint hf) measurable_id μ ν]
  simp only [rankKernel,id_eq,integral_const_mul,integral_mul_const]

lemma energy_rank {f : Sphere → ℝ} (hf : Continuous f) (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    energy (rankKernel f) μ ν = ((∫ x, f x ∂μ)-(∫ y, f y ∂ν))^2 := by
  simp only [energy,pair_rank hf];ring

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

noncomputable def chordK : Kernel := fun x y => π/32*(12*‖(x:E3)-y‖-‖(x:E3)-y‖^3)

lemma joint_s : Joint sKernel := by
  change Continuous fun p : Sphere × Sphere => (1+⟪(p.1:E3),(p.2:E3)⟫)/2
  fun_prop

lemma joint_h : Joint hKernel := by
  have s := joint_s
  change Continuous (fun p : Sphere × Sphere => sKernel p.1 p.2) at s
  change Continuous (fun p : Sphere × Sphere => (1-Real.sqrt (1-sKernel p.1 p.2))*(1-Real.sqrt (1-sKernel p.1 p.2))+
    sKernel p.1 p.2*(1-Real.sqrt (1-sKernel p.1 p.2)))
  fun_prop

lemma word_continuous (l : List (Fin 4)) : Continuous (word l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    apply Continuous.mul _ ih
    exact Fin.cases continuous_const (fun j => continuous_coord j) i

lemma chord_formula : chordK = scaleK (π/4) (scaleK 2 1-hKernel) := by
  funext x y
  let s := sKernel x y
  let r := Real.sqrt (1-s)
  have rr : r^2=1-s := Real.sq_sqrt (sub_nonneg.mpr (s_range x y).2)
  have ds : ‖(x:E3)-y‖^2=4*(1-s) := by
    rw [distance_sq];dsimp [s,sKernel];ring
  have d : ‖(x:E3)-y‖ = 2*r := by
    nlinarith [norm_nonneg ((x:E3)-y),Real.sqrt_nonneg (1-s)]
  change π/32*(12*‖(x:E3)-y‖-‖(x:E3)-y‖^3)=π/4*(2*1-((1-r)*(1-r)+s*(1-r)))
  rw [d]
  linear_combination (π/4*(1-r))*rr

lemma joint_chord : Joint chordK := by
  change Continuous fun p : Sphere × Sphere => π/32*(12*‖(p.1:E3)-p.2‖-‖(p.1:E3)-p.2‖^3)
  fun_prop

lemma pair_chord (μ ν : SMeasure) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair chordK μ ν = mixed id μ ν uniformSphere := by
  rw [show pair chordK μ ν = _ from pair_iter (q:=id) joint_chord measurable_id μ ν]
  unfold mixed
  simp only [id_eq,chordK,chord_kernel]

lemma energy_gap (μ : SMeasure) [IsProbabilityMeasure μ] :
    π/4*energy hKernel μ uniformSphere = tripleIntegral uniformSphere-mixed id μ μ uniformSphere := by
  have h : energy chordK μ uniformSphere = mixed id μ μ uniformSphere-tripleIntegral uniformSphere := by
    simp only [energy,pair_chord,mixed_cycle uniformSphere μ uniformSphere,mixed_uniform_pair μ]
    change _= _-mixed id uniformSphere uniformSphere uniformSphere
    ring
  have h2 : Joint (scaleK 2 1) := by change Continuous (fun _ : Sphere × Sphere => (2:ℝ)*1);exact continuous_const
  have zero : energy (scaleK 2 1) μ uniformSphere = 0 := by simp [energy,pair,scaleK]
  rw [chord_formula,energy_scale,energy_sub h2 joint_h,zero] at h
  linarith

lemma triple_le_mixed (μ : SMeasure) [IsProbabilityMeasure μ] :
    tripleIntegral μ ≤ mixed id μ μ uniformSphere := by
  let A := mixed id uniformSphere uniformSphere uniformSphere
  let B := mixed id μ μ μ
  let C := mixed id uniformSphere μ μ
  have pos : 0 < A := uniform_positive
  have nonneg : 0 ≤ C := integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => Real.sqrt_nonneg _
  have one := mixed_reverse μ uniformSphere
  have two := mixed_reverse uniformSphere μ
  rw [mixed_cycle μ uniformSphere μ,mixed_uniform_pair μ] at one
  rw [mixed_cycle uniformSphere μ uniformSphere,mixed_uniform_pair μ] at two
  change A*B ≤ C^2 at one
  change C*A ≤ A^2 at two
  have ca : C ≤ A := (mul_le_mul_iff_left₀ pos).mp (by simpa only [sq] using two)
  rw [←mixed_cycle uniformSphere μ μ]
  change B ≤ C
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr ca) nonneg]

/-- A squared error in any coordinate moment costs an explicit amount in expected doubled area. -/
theorem moment_stability (μ : SMeasure) [IsProbabilityMeasure μ] (l : List (Fin 4)) (n : ℕ)
    (hl : l.length=n+2) :
    π/4*(coeff n*(1/2)^l.length)*((∫ x, word l x ∂μ)-(∫ x, word l x ∂uniformSphere))^2 ≤
      2*π/5-tripleIntegral μ := by
  let c := coeff n*(1/2)^l.length
  have hf := word_continuous l
  have rk := rank_joint hf
  have joint : Joint (scaleK c (rankKernel (word l))) := continuous_const.mul rk
  have rem := energy_positive (show Joint (hKernel-scaleK c (rankKernel (word l))) from joint_h.sub joint)
    (rank_remainder l n hl) μ uniformSphere
  rw [energy_sub joint_h joint,energy_scale,energy_rank hf] at rem
  have gap := energy_gap μ
  rw [uniform_value] at gap
  have le := triple_le_mixed μ
  change π/4*c*_ ≤ _
  nlinarith only [mul_nonneg (le_of_lt Real.pi_pos) rem,gap,le]

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

noncomputable def coordMap (i : Fin 3) : C(Sphere,ℝ) := ⟨coord i,continuous_coord i⟩
noncomputable def polys := Algebra.adjoin ℝ (Set.range coordMap)

lemma separates : polys.SeparatesPoints := by
  intro x y ne
  have ex : ∃ i : Fin 3, coord i x ≠ coord i y := by
    by_contra! h
    exact ne (Subtype.ext (PiLp.ext fun i => h i))
  obtain ⟨i,hi⟩ := ex
  exact ⟨_,⟨coordMap i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,hi⟩

lemma closure_word {f : C(Sphere,ℝ)} (hf : f ∈ Submonoid.closure (Set.range coordMap)) :
    ∃ l : List (Fin 4), ∀ x, f x = word l x := by
  induction hf using Submonoid.closure_induction_left with
  | one => exact ⟨[],fun _ => rfl⟩
  | mul_left a ha b _ ih =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨l,hl⟩ := ih
    exact ⟨i.succ::l,fun x => congrArg (coord i x * ·) (hl x)⟩

lemma moment_eq_of_max (μ : SMeasure) [IsProbabilityMeasure μ] (h : tripleIntegral μ = 2*π/5)
    (l : List (Fin 4)) : ∫ x, word l x ∂μ = ∫ x, word l x ∂uniformSphere := by
  have b := moment_stability μ (0::0::l) l.length (by simp)
  rw [h,sub_self] at b
  have eq : word (0::0::l)=word l := by funext x;simp [word,liftCoord]
  rw [eq] at b
  have pos : 0 < π/4*(coeff l.length*(1/2)^((0::0::l : List (Fin 4)).length)) := by unfold coeff;positivity
  have sq := nonpos_of_mul_nonpos_right b pos
  nlinarith

lemma integral_polys (μ : SMeasure) [IsProbabilityMeasure μ] (hm : ∀ l : List (Fin 4),
    (∫ x, word l x ∂μ) = ∫ x, word l x ∂uniformSphere) {f : C(Sphere,ℝ)} (hf : f∈polys) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂uniformSphere := by
  change f∈(Algebra.adjoin ℝ (Set.range coordMap)).toSubmodule at hf
  rw [Algebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l,hl⟩ := closure_word hg
    simp_rw [hl];exact hm l
  | zero => simp
  | add a b _ _ ha hb =>
    have I (m : SMeasure) [IsProbabilityMeasure m] (g : C(Sphere,ℝ)) := compact_integrable g.continuous m
    simp [integral_add (I _ a) (I _ b),ha,hb]
  | smul a g _ hg => simp [integral_const_mul,hg,smul_eq_mul]

lemma integral_distance (μ : SMeasure) [IsProbabilityMeasure μ] (f g : C(Sphere,ℝ)) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ ‖f-g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => f x-g x)
    (ae_of_all _ (fun x => (f-g).norm_coe_le_norm x))
  simpa [Real.norm_eq_abs,integral_sub (compact_integrable f.continuous μ) (compact_integrable g.continuous μ)] using h

/-- All lifted coordinate moments determine a probability measure on the unit sphere. -/
theorem measure_of_moments (μ : SMeasure) [IsProbabilityMeasure μ] (hm : ∀ l : List (Fin 4),
    (∫ x, word l x ∂μ) = ∫ x, word l x ∂uniformSphere) : μ=uniformSphere := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let f := F.toContinuousMap
  change (∫ x, f x ∂μ) = (∫ x, f x ∂uniformSphere)
  by_contra ne
  let d := |(∫ x, f x ∂μ)-(∫ x, f x ∂uniformSphere)|
  have dp : 0<d := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨g,near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints polys separates f (d/3) (by linarith)
  have e := integral_polys μ hm g.prop
  have a := abs_le.mp (integral_distance μ g.val f)
  have b := abs_le.mp (integral_distance uniformSphere g.val f)
  rcases abs_cases ((∫ x, f x ∂μ)-(∫ x, f x ∂uniformSphere)) with pos|neg
  · change |(∫ x, f x ∂μ)-(∫ x, f x ∂uniformSphere)|/3 > _ at near
    rw [pos.1] at near;linarith [a.1,b.2]
  · change |(∫ x, f x ∂μ)-(∫ x, f x ∂uniformSphere)|/3 > _ at near
    rw [neg.1] at near;linarith [b.1,a.2]

/-- The rotation-invariant probability is the unique maximizer, with value 2π/5. -/
theorem unique_maximizer (μ : SMeasure) [IsProbabilityMeasure μ] :
    tripleIntegral μ = 2*π/5 ↔ μ=uniformSphere :=
  ⟨fun h => measure_of_moments μ (moment_eq_of_max μ h),fun h => h ▸ uniform_value⟩

end SphereTriangle
end


section
open Matrix Filter Topology MeasureTheory Real OMA.S_mo_352236 Set
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

noncomputable def rootP (s : ℝ) := 1-Real.sqrt (1-s)
noncomputable def damp (t : ℝ) : Kernel := fun x y => rootP (t*sKernel x y)
noncomputable def cutoff (t s : ℝ) := rootP s-2*rootP (t*s)+rootP (t^2*s)
noncomputable def finiteK (t : ℝ) : Kernel := fun x y => sKernel x y*cutoff t (sKernel x y)

lemma kernel_limit {K : ℕ → Kernel} {F : Kernel} (hk : ∀ n, PositiveKernel (K n))
    (ht : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (F x y))) : PositiveKernel F := by
  constructor;intro ι _ u
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,Matrix.of_apply]
    apply tendsto_nhds_unique (ht (u j) (u i))
    apply (ht (u i) (u j)).congr
    intro n
    simpa using ((hk n).gram u).isHermitian.apply j i
  · intro v
    simp only [star_trivial,←form_eq]
    apply ge_of_tendsto (f:=fun n => form (Matrix.of fun i j => K n (u i) (u j)) v v) (x:=atTop)
    · unfold form
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((ht (u i) (u j)).const_mul (v i)).mul_const (v j)
    · exact Eventually.of_forall fun n => form_nonneg ((hk n).gram u) v

lemma damp_positive {t : ℝ} (h : t ∈ Icc 0 1) : PositiveKernel (damp t) := by
  constructor;intro ι _ u
  apply sqrt_complement_psd ((s_positive.scale h.1).gram u)
  intro i j
  have r := s_range (u i) (u j)
  change 0 ≤ t*sKernel (u i) (u j) ∧ t*sKernel (u i) (u j) ≤ 1
  exact ⟨mul_nonneg h.1 r.1,mul_le_one₀ h.2 r.1 r.2⟩

lemma damp_mono {t v : ℝ} (hv : 0≤v) (hvt : v≤t) (ht : t≤1) :
    PositiveKernel (damp t-damp v) := by
  let Q := fun (a : ℝ) (n : ℕ) (x y : Sphere) => approx (a*sKernel x y) n
  have qp (a : ℝ) (ha : 0≤a) (n : ℕ) : PositiveKernel (Q a n) := by
    induction n with
    | zero => exact ⟨fun _ => Matrix.PosSemidef.zero⟩
    | succ n ih =>
      convert ((s_positive.scale ha).plus (ih.times ih)).scale (by norm_num : (0:ℝ)≤1/2) using 1
      funext x y
      simp [Q,approx,scaleK];ring
  have dp (n : ℕ) : PositiveKernel (Q t n-Q v n) := by
    induction n with
    | zero =>
      convert (show PositiveKernel 0 from ⟨fun _ => Matrix.PosSemidef.zero⟩) using 1
      funext x y;simp [Q,approx]
    | succ n ih =>
      have sq := positive_product_diff ih ih (qp t (hv.trans hvt) n) (qp v hv n)
      convert ((s_positive.scale (sub_nonneg.mpr hvt)).plus sq).scale (by norm_num : (0:ℝ)≤1/2) using 1
      funext x y
      simp [Q,approx,scaleK];ring
  apply kernel_limit dp
  intro x y
  have r := s_range x y
  have lim (a : ℝ) (ha : a ∈ Icc 0 1) := approx_tendsto (mul_nonneg ha.1 r.1) (mul_le_one₀ ha.2 r.1 r.2)
  exact (lim t ⟨hv.trans hvt,ht⟩).sub (lim v ⟨hv,hvt.trans ht⟩)

lemma finite_remainder {t : ℝ} (ht : t ∈ Icc 0 1) : PositiveKernel (hKernel-finiteK t) := by
  have tt : t^2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have ds := (damp_positive ht).plus (damp_mono (sq_nonneg t) tt ht.2)
  convert (p_positive.times p_positive).plus (s_positive.times ds) using 1
  funext x y
  simp [hKernel,finiteK,cutoff,damp,pKernel,rootP];ring

lemma cutoff_nonneg {s t : ℝ} (hs : s∈Icc 0 1) (ht : t∈Icc 0 1) : 0≤cutoff t s := by
  let a := Real.sqrt (1-s)
  let b := Real.sqrt (1-t*s)
  let c := Real.sqrt (1-t^2*s)
  have ha : a^2=1-s := Real.sq_sqrt (by linarith [hs.2])
  have hts := mul_le_one₀ ht.2 hs.1 hs.2
  have tt : t^2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hb : b^2=1-t*s := Real.sq_sqrt (by linarith)
  have hc : c^2=1-t^2*s := Real.sq_sqrt (by linarith [mul_le_mul_of_nonneg_right tt hs.1])
  change 0≤(1-a)-2*(1-b)+(1-c)
  have sq : (a+c)^2 ≤ (2*b)^2 := by nlinarith [sq_nonneg (a-c),mul_nonneg (sq_nonneg (1-t)) hs.1]
  have bp : 0≤b := Real.sqrt_nonneg _
  nlinarith [show 0≤a from Real.sqrt_nonneg _,show 0≤c from Real.sqrt_nonneg _,
    sq_nonneg (2*b-(a+c))]

lemma finite_joint (t : ℝ) : Joint (finiteK t) := by
  have s := joint_s
  change Continuous (fun p : Sphere × Sphere => sKernel p.1 p.2) at s
  unfold Joint Function.uncurry finiteK cutoff rootP
  fun_prop

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped RealInnerProductSpace Interval
namespace SphereTriangle
open TriangleArea

lemma projection_s (x : Sphere) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ y, f (sKernel x y) ∂uniformSphere = ∫ s in (0:ℝ)..1, f s := by
  have h := projection (x:E3) (unit_norm x) (fun t => f ((1/2)*t+1/2)) (by fun_prop)
  simp only [show ∀ t : ℝ, 1/2*t+1/2=(1+t)/2 from fun t => by ring] at h
  change (∫ y, f ((1+direction (x:E3) y)/2) ∂uniformSphere)=_
  rw [h]
  simp_rw [show ∀ t : ℝ, (1+t)/2=1/2*t+1/2 from fun t => by ring]
  rw [intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2:ℝ)≠0)]
  norm_num [smul_eq_mul];ring

noncomputable def intP (a : ℝ) := ∫ s in (0:ℝ)..1, rootP (a*s)
noncomputable def intCut (t : ℝ) := ∫ s in (0:ℝ)..1, cutoff t s
noncomputable def potential (t : ℝ) := ∫ s in (0:ℝ)..1, s*cutoff t s

lemma intP_formula {a : ℝ} (ha : 0<a) (h1 : a≤1) :
    3*a*intP a=3*a-2+2*Real.sqrt (1-a)*(1-a) := by
  unfold intP rootP
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_mul Real.sqrt ha.ne']
  simp only [mul_one,mul_zero,sub_zero,smul_eq_mul]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num)),one_rpow,Real.rpow_add_one' (sub_nonneg.mpr h1) (by norm_num)]
  field_simp
  ring

lemma intCut_eq (t : ℝ) : intCut t=intP 1-2*intP t+intP (t^2) := by
  have int (c : ℝ) : IntervalIntegrable (fun s => rootP (c*s)) volume 0 1 := by
    apply Continuous.intervalIntegrable;unfold rootP;fun_prop
  have a := int 1
  simp only [one_mul] at a
  unfold intCut cutoff intP
  simp only [one_mul]
  rw [intervalIntegral.integral_add (a.sub ((int t).const_mul _)) (int _),
    intervalIntegral.integral_sub a ((int t).const_mul _),intervalIntegral.integral_const_mul]

lemma potential_bound {t : ℝ} (lo : 3/4≤t) (hi : t≤1) :
    potential t ≤ 8*(1-t)*Real.sqrt (1-t) := by
  have ht : t∈Icc 0 1 := ⟨by linarith,hi⟩
  have le : potential t ≤ intCut t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (by apply Continuous.intervalIntegrable;unfold cutoff rootP;fun_prop)
      (by apply Continuous.intervalIntegrable;unfold cutoff rootP;fun_prop)
    intro s hs
    exact mul_le_of_le_one_left (cutoff_nonneg hs ht) hs.2
  have tp : 0<t := by linarith
  have tt : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+t by linarith)]
  have a := intP_formula (a:=1) (by norm_num) le_rfl
  norm_num at a
  have b := intP_formula tp hi
  have c := intP_formula (sq_pos_of_pos tp) tt
  let r := Real.sqrt (1-t)
  let u := Real.sqrt (1-t^2)
  have rr : r^2=1-t := Real.sq_sqrt (sub_nonneg.mpr hi)
  have uu : u^2=1-t^2 := Real.sq_sqrt (sub_nonneg.mpr tt)
  have rp : 0≤r := Real.sqrt_nonneg _
  have up : 0≤u := Real.sqrt_nonneg _
  have near : u≤2*r := by nlinarith [sq_nonneg (1-t),sq_nonneg (2*r-u)]
  have uBound : u*(1-t^2)≤4*r*(1-t) := calc
    _ ≤ (2*r)*(1-t^2) := mul_le_mul_of_nonneg_right near (sub_nonneg.mpr tt)
    _ ≤ (2*r)*(2*(1-t)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-t)]) (by linarith)
    _ = _ := by ring
  change 3*t*intP t=3*t-2+2*r*(1-t) at b
  change 3*t^2*intP (t^2)=3*t^2-2+2*u*(1-t^2) at c
  have scaled : 3*t^2*intCut t = -2*(1-t)^2-4*t*r*(1-t)+2*u*(1-t^2) := by
    rw [intCut_eq]
    linear_combination (t^2)*a-2*t*b+c
  have mr := mul_nonneg rp (sub_nonneg.mpr hi)
  have k : 1 ≤ 3*t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤t+3/4 by linarith)]
  refine le.trans ?_
  apply (mul_le_mul_iff_right₀ (show 0<3*t^2 by positivity)).mp
  nlinarith only [scaled,uBound,sq_nonneg (1-t),mul_nonneg (le_of_lt tp) mr,
    mul_nonneg (sub_nonneg.mpr k) mr]

lemma finite_potential (t : ℝ) (x : Sphere) : ∫ y, finiteK t x y ∂uniformSphere = potential t :=
  projection_s x (fun s => s*cutoff t s) (by unfold cutoff rootP;fun_prop)

lemma finite_diag {t : ℝ} (ht : t∈Icc 0 1) (x : Sphere) :
    (1/2)*Real.sqrt (1-t) ≤ finiteK t x x := by
  have one : sKernel x x=1 := by simp [sKernel,direction,real_inner_self_eq_norm_sq,unit_norm]
  simp only [finiteK,one,one_mul,cutoff,rootP,sub_self,Real.sqrt_zero,sub_zero,mul_one]
  have a := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have tt : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith [ht.1])]
  have b := Real.sq_sqrt (sub_nonneg.mpr tt)
  have u := Real.sqrt_nonneg (1-t)
  have v := Real.sqrt_nonneg (1-t^2)
  have small : Real.sqrt (1-t^2) ≤ 3/2*Real.sqrt (1-t) := by
    nlinarith [sq_nonneg (1-t),sq_nonneg (3/2*Real.sqrt (1-t)-Real.sqrt (1-t^2))]
  linarith

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

noncomputable def collision (μ : SMeasure) := (μ.prod μ).real (Set.diagonal Sphere)

lemma finite_mu_uniform (μ : SMeasure) [IsProbabilityMeasure μ] (t : ℝ) :
    pair (finiteK t) μ uniformSphere=potential t := by
  rw [show pair (finiteK t) μ uniformSphere=_ from pair_iter (q:=id) (finite_joint t) measurable_id μ uniformSphere]
  simp only [id_eq,finite_potential,integral_const,probReal_univ,one_smul]

lemma finite_symm (t : ℝ) (x y : Sphere) : finiteK t x y=finiteK t y x := by
  simp only [finiteK,sKernel,direction,real_inner_comm (x:E3) (y:E3)]

lemma finite_energy (μ : SMeasure) [IsProbabilityMeasure μ] (t : ℝ) :
    energy (finiteK t) μ uniformSphere = pair (finiteK t) μ μ-potential t := by
  have swap : pair (finiteK t) uniformSphere μ = pair (finiteK t) μ uniformSphere := by
    unfold pair
    rw [←integral_prod_swap (μ:=μ) (ν:=uniformSphere) (fun p : Sphere × Sphere => finiteK t p.1 p.2)]
    exact integral_congr_ae (ae_of_all _ fun p => finite_symm t _ _)
  unfold energy
  rw [swap,finite_mu_uniform,finite_mu_uniform];ring

lemma pair_collision (μ : SMeasure) [IsProbabilityMeasure μ] {t : ℝ} (ht : t∈Icc 0 1) :
    collision μ*((1/2)*Real.sqrt (1-t)) ≤ pair (finiteK t) μ μ := by
  let D := Set.diagonal Sphere
  have hd : MeasurableSet D := isClosed_diagonal.measurableSet
  let c := (1/2)*Real.sqrt (1-t)
  let f := D.indicator (fun _ => c)
  have cmp (p : Sphere × Sphere) : f p ≤ finiteK t p.1 p.2 := by
    by_cases h : p∈D
    · rw [show f p=c from Set.indicator_of_mem h _]
      have he : p.1=p.2 := h
      rw [he];exact finite_diag ht _
    · rw [show f p=0 from Set.indicator_of_notMem h _]
      exact mul_nonneg (s_range _ _).1 (cutoff_nonneg (s_range _ _) ht)
  have h := integral_mono (μ:=μ.prod μ) ((integrable_const c).indicator hd)
    (pull_integrable (finite_joint t) measurable_id μ μ) cmp
  change (∫ p, D.indicator (fun _ => c) p ∂(μ.prod μ))≤_ at h
  rwa [integral_indicator hd,setIntegral_const,smul_eq_mul] at h

/-- A collision probability q forces an explicit loss of order q^(3/2). -/
theorem collision_deficit (μ : SMeasure) [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 ≤ m) (hq : m ≤ collision μ) :
    3*π/256*m*Real.sqrt m ≤ 2*π/5-tripleIntegral μ := by
  have m1 : m≤1 := hq.trans measureReal_le_one
  let t := 1-m/64
  have lo : 3/4≤t := by dsimp [t];linarith
  have hi : t≤1 := by dsimp [t];linarith
  have ht : t∈Icc 0 1 := ⟨by linarith,hi⟩
  have rem := energy_positive (show Joint (hKernel-finiteK t) from joint_h.sub (finite_joint t))
    (finite_remainder ht) μ uniformSphere
  rw [energy_sub joint_h (finite_joint t),finite_energy] at rem
  have diag := pair_collision μ ht
  have pot := potential_bound lo hi
  have exactRoot : Real.sqrt (1-t)=Real.sqrt m/8 := by
    rw [show 1-t=m/64 by dsimp [t];ring,Real.sqrt_div hm];norm_num
  have md := mul_le_mul_of_nonneg_right hq (show 0≤1/2*Real.sqrt (1-t) by positivity)
  rw [exactRoot] at md diag pot
  have ee : (3/64)*m*Real.sqrt m ≤ energy hKernel μ uniformSphere := by
    dsimp [t] at pot
    linarith
  have gap := energy_gap μ
  rw [uniform_value] at gap
  have le := triple_le_mixed μ
  nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ee),gap,le]

lemma finite_collision (μ : SMeasure) [IsProbabilityMeasure μ] (s : Finset Sphere) :
    (∑ x ∈ s, (μ.real {x})^2) ≤ collision μ := by
  classical
  let d : Sphere ↪ Sphere × Sphere := ⟨fun x => (x,x),fun x y h => congrArg Prod.fst h⟩
  have sub : (s.map d : Set (Sphere × Sphere)) ⊆ Set.diagonal Sphere := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp
    rfl
  have b := measureReal_mono (μ:=μ.prod μ) sub
  rw [←sum_measureReal_singleton,Finset.sum_map] at b
  change _ ≤ (μ.prod μ).real (Set.diagonal Sphere)
  convert b using 1
  apply Finset.sum_congr rfl;intro x _
  change (μ.real {x})^2=(μ.prod μ).real {(x,x)}
  rw [←Set.singleton_prod_singleton,measureReal_prod_prod,pow_two]

/-- For every probability measure supported on at most N points, the loss is at least
3*pi/(256*N*sqrt N), including unequal weights. -/
theorem finite_support_deficit (μ : SMeasure) [IsProbabilityMeasure μ] (s : Finset Sphere)
    (hs : μ.real (s:Set Sphere)=1) :
    3*π/256*(1/(s.card:ℝ))*Real.sqrt (1/(s.card:ℝ)) ≤ 2*π/5-tripleIntegral μ := by
  have hp : 0<(s.card:ℝ) := by
    by_contra! h
    have zero : s.card=0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _ : (0:ℝ) ≤ s.card))
    simp [Finset.card_eq_zero.mp zero] at hs
  have cs := sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun x => μ.real {x})
  rw [sum_measureReal_singleton,hs,one_pow] at cs
  apply collision_deficit μ (by positivity)
  exact ((div_le_iff₀ hp).mpr (by simpa [mul_comm] using cs)).trans (finite_collision μ s)

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped ENNReal RealInnerProductSpace
namespace SphereTriangle
open TriangleArea

noncomputable abbrev mass (μ : SMeasure) := μ.real univ
noncomputable def atom (m : SMeasure) (x : Sphere) := m univ • Measure.dirac x

instance finite_atom (m : SMeasure) [IsFiniteMeasure m] (x : Sphere) : IsFiniteMeasure (atom m x) := by
  constructor;simp [atom,measure_lt_top]

lemma atom_mass (m : SMeasure) [IsFiniteMeasure m] (x : Sphere) : mass (atom m x)=mass m := by
  simp [mass,atom,measureReal_def]

lemma mass_add (m r : SMeasure) [IsFiniteMeasure m] [IsFiniteMeasure r] : mass (m+r)=mass m+mass r :=
  measureReal_add_apply

lemma cross_le_edge (x y z : Sphere) : crossNorm x y z  ≤  2*dist x y := by
  rw [←cross_cyclic, cross_eq_area]
  change area ((z:E3)-y) ((x:E3)-y)  ≤  _
  unfold area
  have bound := norm_sub_le (z:E3) (y:E3)
  rw [unit_norm,unit_norm] at bound
  let v : ℝ := ⟪NormedSpace.normalize ((z:E3)-y),NormedSpace.normalize ((x:E3)-y)⟫
  have root : Real.sqrt (1-v^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg v])
  rw [Subtype.dist_eq,dist_eq_norm]
  change ‖(z:E3)-y‖*‖(x:E3)-y‖*Real.sqrt (1-v^2) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left root (mul_nonneg (norm_nonneg ((z:E3)-y)) (norm_nonneg ((x:E3)-y))),
    mul_le_mul_of_nonneg_right bound (norm_nonneg ((x:E3)-y))]

lemma mixed_sum (a b c d : SMeasure) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    mixed id (a+b) c d = mixed id a c d+mixed id b c d := by
  have integr (m : SMeasure) [IsFiniteMeasure m] : Integrable (kernelMap id) (m.prod (c.prod d)) :=
    Integrable.of_bound cross_continuous.aestronglyMeasurable 4 (ae_of_all _ fun _ => bound_cross ..)
  simp only [mixed_prod measurable_id,Measure.add_prod,integral_add_measure (integr a) (integr b)]

lemma mixed_sum_two (a b c d : SMeasure) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    mixed id c (a+b) d = mixed id c a d+mixed id c b d := by
  rw [mixed_cycle c (a+b) d,mixed_sum,mixed_cycle c a d,mixed_cycle c b d]

lemma mixed_sum_three (a b c d : SMeasure) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    mixed id c d (a+b) = mixed id c d a+mixed id c d b := by
  rw [←mixed_cycle (a+b) c d,mixed_sum,←mixed_cycle a c d,←mixed_cycle b c d]

lemma triple_add (r m : SMeasure) [IsFiniteMeasure r] [IsFiniteMeasure m] :
    tripleIntegral (r+m) = tripleIntegral r+3*mixed id m r r+3*mixed id m m r+tripleIntegral m := by
  change mixed id (r+m) (r+m) (r+m)=_
  simp only [mixed_sum,mixed_sum_two,mixed_sum_three]
  rw [mixed_cycle r r m,mixed_cycle r m r,mixed_cycle r m m,mixed_cycle m r m,mixed_cycle r m m]
  change _ = mixed id r r r+_+_+mixed id m m m
  ring

noncomputable def pairAt (r : SMeasure) (x : Sphere) :=
  ∫ p : Sphere × Sphere, crossNorm x p.1 p.2 ∂(r.prod r)

lemma pairAt_int (m r : SMeasure) [IsFiniteMeasure m] [IsFiniteMeasure r] : Integrable (pairAt r) m := by
  have h : Integrable (kernelMap id) (m.prod (r.prod r)) :=
    Integrable.of_bound cross_continuous.aestronglyMeasurable 4 (ae_of_all _ fun _ => bound_cross ..)
  exact h.integral_prod_left

lemma mixed_as_pairAt (m r : SMeasure) [IsFiniteMeasure m] [IsFiniteMeasure r] :
    mixed id m r r = ∫ x, pairAt r x ∂m := by
  rw [mixed_prod measurable_id, integral_prod]
  · rfl
  · exact Integrable.of_bound cross_continuous.aestronglyMeasurable 4 (ae_of_all _ fun _ => bound_cross ..)

lemma linear_round (r m : SMeasure) [IsFiniteMeasure r] [IsFiniteMeasure m]
    (S : Set Sphere) (hne : S.Nonempty) (hs : m Sᶜ=0) :
    ∃ x ∈ S, mixed id m r r  ≤  mixed id (atom m x) r r := by
  by_cases zero : m=0
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,by simp [zero,atom,mixed]⟩
  obtain ⟨x,hS,h⟩ := exists_notMem_null_average_le zero (pairAt_int m r) hs
  refine ⟨x,by simpa using hS,?_⟩
  rw [mixed_as_pairAt,mixed_as_pairAt]
  simp only [atom,integral_smul_measure,integral_dirac,smul_eq_mul]
  exact (measure_smul_average (μ:=m) (pairAt r) ▸ smul_le_smul_of_nonneg_left h (a:=mass m) measureReal_nonneg)

lemma mixed_near (m r : SMeasure) [IsFiniteMeasure m] [IsFiniteMeasure r] {d : ℝ}
    (close : ∀ᵐ x ∂m, ∀ᵐ y ∂m, dist x y ≤ d) : mixed id m m r  ≤  2*d*(mass m)^2*mass r := by
  let c := 2*d
  have inn (x y : Sphere) (h : dist x y ≤ d) : (∫ z : Sphere, crossNorm x y z ∂r) ≤ mass r*c := by
    have b := integral_mono_of_nonneg (μ:=r) (f:=fun z : Sphere => crossNorm x y z)
      (ae_of_all _ fun _ => Real.sqrt_nonneg _) (integrable_const c)
      (ae_of_all _ fun z => (cross_le_edge x y z).trans (by dsimp [c];linarith))
    simpa only [integral_const,smul_eq_mul] using b
  have mid (x : Sphere) (h : ∀ᵐ y ∂m, dist x y ≤ d) :
      (∫ y : Sphere, ∫ z : Sphere, crossNorm x y z ∂r ∂m) ≤ mass m*(mass r*c) := by
    have b := integral_mono_of_nonneg (μ:=m)
      (ae_of_all _ fun y : Sphere => integral_nonneg (fun z : Sphere => Real.sqrt_nonneg _))
      (integrable_const (mass r*c)) (h.mono fun y hy => inn x y hy)
    simpa only [integral_const,smul_eq_mul] using b
  have b := integral_mono_of_nonneg (μ:=m)
    (ae_of_all _ fun x : Sphere => integral_nonneg (fun y : Sphere => integral_nonneg (fun z : Sphere => Real.sqrt_nonneg _)))
    (integrable_const (mass m*(mass r*c))) (close.mono fun x hx => mid x hx)
  simp only [integral_const,smul_eq_mul] at b
  change mixed id m m r  ≤  mass m*(mass m*(mass r*c)) at b
  exact b.trans_eq (by dsimp [c];ring)

lemma triple_nonnegative (a b c : SMeasure) : 0 ≤ mixed id a b c :=
  integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => Real.sqrt_nonneg _

/-- Replace one stratum by an atom of the same weight, controlling the loss. -/
theorem round_one (r m : SMeasure) [IsFiniteMeasure r] [IsFiniteMeasure m] {d : ℝ} (hd : 0 ≤ d)
    (S : Set Sphere) (hne : S.Nonempty) (hs : m Sᶜ=0)
    (h : mass (r+m) ≤ 1) (close : ∀ᵐ x ∂m, ∀ᵐ y ∂m, dist x y ≤ d) :
    ∃ x ∈ S, tripleIntegral (r+m)  ≤  tripleIntegral (r+atom m x)+6*d*(mass m)^2 := by
  obtain ⟨x,hS,hx⟩ := linear_round r m S hne hs
  refine ⟨x,hS,?_⟩
  rw [triple_add,triple_add]
  have b := mixed_near m r close
  have c := mixed_near m m close
  have hr := triple_nonnegative (atom m x) (atom m x) r
  have ha := triple_nonnegative (atom m x) (atom m x) (atom m x)
  change 0 ≤ tripleIntegral (atom m x) at ha
  change tripleIntegral m ≤ _ at c
  rw [mass_add] at h
  nlinarith only [hx,b,c,hr,ha,mul_nonneg (mul_nonneg hd (sq_nonneg (mass m))) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg hd (sq_nonneg (mass m))) (measureReal_nonneg (μ:=m) (s:=univ))]

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped ENNReal Function
namespace SphereTriangle
open TriangleArea

variable {ι : Type} [DecidableEq ι]

theorem round_family (m : ι → SMeasure) [∀ i, IsFiniteMeasure (m i)] (S : ι → Set Sphere) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hne : ∀ i, (S i).Nonempty) (hs : ∀ i, m i (S i)ᶜ=0)
    (close : ∀ i, ∀ᵐ x ∂(m i), ∀ᵐ y ∂(m i), dist x y ≤ d i) (I : Finset ι) :
    ∀ (r : SMeasure) [IsFiniteMeasure r], mass (r+∑ i ∈ I, m i) ≤ 1 →
    ∃ p : ι → Sphere, (∀ i ∈ I, p i ∈ S i) ∧
      tripleIntegral (r+∑ i ∈ I, m i) ≤ tripleIntegral (r+∑ i ∈ I, atom (m i) (p i))+
        ∑ i ∈ I, 6*d i*(mass (m i))^2 := by
  induction I using Finset.induction_on with
  | empty => intro r _ _;exact ⟨fun _ => basisPoint 0, by simp⟩
  | @insert i I hi ih =>
    intro r _ hm
    rw [Finset.sum_insert hi] at hm
    let old := ∑ j ∈ I, m j
    have reorder : r+(m i+old)=(r+old)+m i := by abel
    rw [reorder] at hm
    obtain ⟨x,hx,one⟩ := round_one (r+old) (m i) (hd i) (S i) (hne i) (hs i) hm (close i)
    have swap : (r+old)+atom (m i) x=(r+atom (m i) x)+old := by abel
    have allowed : mass ((r+atom (m i) x)+old) ≤ 1 := by
      rw [←swap,mass_add,atom_mass,←mass_add];exact hm
    obtain ⟨q,hq,many⟩ := ih (r+atom (m i) x) allowed
    let p := Function.update q i x
    refine ⟨p,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · simpa [p] using hx
      · simpa [p,Function.update_of_ne (show j≠i from fun e => hi (e ▸ h))] using hq j h
    · simp only [Finset.sum_insert hi,show p i=x from Function.update_self ..]
      have rest : (∑ j ∈ I, atom (m j) (p j))=∑ j ∈ I, atom (m j) (q j) :=
        Finset.sum_congr rfl fun j hj => by rw [show p j=q j from Function.update_of_ne (show j≠i from fun e => hi (e ▸ hj)) ..]
      rw [rest,←add_assoc r (atom (m i) x),reorder]
      rw [swap] at one
      linarith

noncomputable def empirical [Fintype ι] (x : ι → Sphere) : SMeasure :=
  ∑ i, ENNReal.ofReal (1/(Fintype.card ι:ℝ)) • Measure.dirac (x i)

/-- Choosing one representative per equal-area cell loses at most 6 times the mean
cell diameter divided by the number of cells. No regularity of the cell boundaries is needed. -/
theorem stratified_points [Fintype ι] [Nonempty ι] (S : ι → Set Sphere) (d : ι → ℝ)
    (meas : ∀ i, MeasurableSet (S i)) (disj : Pairwise (Disjoint on S))
    (cover : (⋃ i, S i)=univ) (weights : ∀ i, uniformSphere.real (S i)=1/(Fintype.card ι:ℝ))
    (diam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ d i) :
    ∃ p : ι → Sphere, Function.Injective p ∧ (∀ i, p i∈S i) ∧
      2*π/5-tripleIntegral (empirical p) ≤ (6/(Fintype.card ι:ℝ)^2)*∑ i, d i := by
  classical
  let m := fun i => uniformSphere.restrict (S i)
  have npos : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have nonempty (i) : (S i).Nonempty := nonempty_of_measureReal_ne_zero ((weights i).trans_ne (by positivity))
  have hd (i) : 0 ≤ d i := by obtain ⟨x,hx⟩ := nonempty i;simpa using diam i x hx x hx
  have hs (i) : m i (S i)ᶜ=0 := by simp [m,Measure.restrict_apply (meas i).compl]
  have close (i) : ∀ᵐ x ∂m i, ∀ᵐ y ∂m i, dist x y ≤ d i := by
    filter_upwards [ae_restrict_mem (μ:=uniformSphere) (meas i)] with x hx
    filter_upwards [ae_restrict_mem (μ:=uniformSphere) (meas i)] with y hy
    exact diam i x hx y hy
  have decomp : (∑ i, m i)=uniformSphere := by
    simpa [m,cover,Measure.sum_fintype] using (Measure.restrict_iUnion (μ:=uniformSphere) disj meas).symm
  have ww (i) : mass (m i)=1/(Fintype.card ι:ℝ) := by simpa [m,mass] using weights i
  obtain ⟨p,hp,h⟩ := round_family m S d hd nonempty hs close Finset.univ 0 (by rw [zero_add,decomp];simp [mass])
  have atomeq (i) : atom (m i) (p i)=ENNReal.ofReal (1/(Fintype.card ι:ℝ)) • Measure.dirac (p i) := by
    rw [←ww i,atom,mass,ofReal_measureReal]
  simp only [zero_add,decomp,uniform_value,atomeq] at h
  refine ⟨p,?_,fun i => hp i (Finset.mem_univ _),?_⟩
  · intro i j he
    by_contra ne
    exact Set.disjoint_left.mp (disj ne) (hp i (Finset.mem_univ _)) (he ▸ hp j (Finset.mem_univ _))
  · change 2*π/5-tripleIntegral (∑ i, ENNReal.ofReal (1/(Fintype.card ι:ℝ)) • Measure.dirac (p i)) ≤ _
    simp_rw [ww] at h
    rw [←Finset.sum_mul,←Finset.mul_sum] at h
    have eq : (6*∑ i, d i)*(1/(Fintype.card ι:ℝ))^2 = (6/(Fintype.card ι:ℝ)^2)*∑ i, d i := by ring
    rw [eq] at h;linarith

end SphereTriangle
end


section
open MeasureTheory Real OMA.S_mo_352236 Set
open scoped ENNReal Function
namespace SphereTriangle
open TriangleArea

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

instance empirical_prob (p : ι → Sphere) : IsProbabilityMeasure (empirical p) := by
  constructor
  have pos : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [empirical,Measure.finsetSum_apply,ENNReal.ofReal_inv_of_pos pos,ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

lemma empirical_support (p : ι → Sphere) : (empirical p).real (Finset.univ.image p:Set Sphere)=1 := by
  classical
  have he : empirical p (Finset.univ.image p:Set Sphere) = empirical p univ := by
    have ms : MeasurableSet (Finset.univ.image p:Set Sphere) := (Finset.univ.image p).measurableSet
    simp [empirical,Measure.finsetSum_apply,ms,Measure.dirac_apply' _ ms,
      Finset.mem_image_of_mem p (Finset.mem_univ _)]
  rw [measureReal_def,he,measure_univ,ENNReal.toReal_one]

theorem empirical_lower (p : ι → Sphere) :
    (3*π/256)/((Fintype.card ι:ℝ)*Real.sqrt (Fintype.card ι)) ≤ 2*π/5-tripleIntegral (empirical p) := by
  classical
  let s := Finset.univ.image p
  have h := finite_support_deficit (empirical p) s (empirical_support p)
  have sm : (s.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_image_le (s:=Finset.univ) (f:=p)
  have sn : s.Nonempty := Finset.univ_nonempty.image p
  have sp : 0<(s.card:ℝ) := by exact_mod_cast sn.card_pos
  have np : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have recip : 1/(Fintype.card ι:ℝ) ≤ 1/(s.card:ℝ) := one_div_le_one_div_of_le sp sm
  have rt := Real.sqrt_le_sqrt recip
  have scale : 0 ≤ 3*π/256 := by positivity
  apply le_trans _ h
  rw [show (3*π/256)/((Fintype.card ι:ℝ)*Real.sqrt (Fintype.card ι)) =
      (3*π/256)*(1/(Fintype.card ι:ℝ))*Real.sqrt (1/(Fintype.card ι:ℝ)) by
    rw [one_div,Real.sqrt_inv];ring]
  gcongr

/-- For an equal-area partition of diameter C/sqrt N, there exists a configuration
of N distinct representatives with doubled-area deficit at most 6C/N^(3/2).
Leopardi (ETNA 35, 2009, 1–16, Theorems 2.4–2.5) provides such partitions for all N. -/
theorem equal_area_upper (S : ι → Set Sphere) (C : ℝ)
    (meas : ∀ i, MeasurableSet (S i)) (disj : Pairwise (Disjoint on S))
    (cover : (⋃ i, S i)=univ) (weights : ∀ i, uniformSphere.real (S i)=1/(Fintype.card ι:ℝ))
    (diam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ C/Real.sqrt (Fintype.card ι)) :
    ∃ p : ι → Sphere, Function.Injective p ∧
      2*π/5-tripleIntegral (empirical p) ≤ (6*C)/((Fintype.card ι:ℝ)*Real.sqrt (Fintype.card ι)) := by
  obtain ⟨p,pi,_,h⟩ := stratified_points S _ meas disj cover weights diam
  refine ⟨p,pi,h.trans_eq ?_⟩
  have np : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [Finset.sum_const,nsmul_eq_mul]
  field_simp

end SphereTriangle
end

#print axioms SphereTriangle.collision_deficit
#print axioms SphereTriangle.finite_support_deficit
#print axioms SphereTriangle.empirical_lower
#print axioms SphereTriangle.stratified_points
#print axioms SphereTriangle.equal_area_upper
