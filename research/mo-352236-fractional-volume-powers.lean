import Mathlib

/-!
# Fractional moments of spherical triangle area and three-vector volume

Bilyk, Ferizović, Glazyrin, Matzke, Park and Vlasiuk conjectured that
uniform surface probability maximizes these two geometric functionals for
0 < q < 2 in all admissible dimensions. See "Optimal Measures for Multivariate
Geometric Potentials" (https://arxiv.org/abs/2303.14258), Introduction and §5.
The q=2 endpoint is in that paper. For q=1, see also the lift-zonoid argument
of @changeMa37 on https://lefttosolve.com/p/mo-352236 (note 947390).

This file proves the three-input case, including all 0 < q ≤ 2. Triangle
area is doubled, which scales the functional by 2^q. Frame volume is the
square root of the Gram determinant. Both statements allow every Borel
probability, including discrete measures and antipodal atoms.

For each fixed first input, the two-input slice reduces to a projected
parallelogram kernel. Its normalized angle factor has a positive Schur-power
expansion after taking the complement. A finite mixed-form reverse Cauchy
inequality then follows by a local-to-global eigenvalue argument. Private
orthogonal coordinates approximate arbitrary frame configurations by ones
with independent triples. Approximation of measures by finite-range maps
and rotational invariance give the global maxima.
-/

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
open scoped RealInnerProductSpace
namespace TriangleArea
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
end TriangleArea
end


section
open Matrix Filter Topology Polynomial
namespace SpherePowers
open TriangleArea

lemma choose_rec (a : ℝ) (n : ℕ) :
    (n+1:ℝ)*Ring.choose a (n+1)=(a-n)*Ring.choose a n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a (n+1)
  rw [descPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_sub,Polynomial.smeval_X,
    Ring.descPochhammer_eq_factorial_smul_choose] at h
  simp [nsmul_eq_mul,Nat.factorial_succ,Polynomial.smeval_natCast] at h
  have fac : (n.factorial:ℝ)≠0 := by positivity
  apply (mul_left_cancel₀ fac)
  linear_combination -h

noncomputable def coef (a : ℝ) (n : ℕ) := -((-1:ℝ)^(n+1)*Ring.choose a (n+1))

lemma coef_nonnegative {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) (n : ℕ) : 0 ≤ coef a n := by
  induction n with
  | zero => simpa [coef] using ha
  | succ n ih =>
    have eq : (n+2:ℝ)*coef a (n+1)=(n+1-a)*coef a n := by
      have h := choose_rec a (n+1)
      push_cast at h
      unfold coef
      rw [pow_succ (-1:ℝ) (n+1)]
      linear_combination (-1:ℝ)^(n+1)*h
    have pos : 0<(n+2:ℝ) := by positivity
    have ok := mul_nonneg (show 0 ≤ (n+1:ℝ)-a by linarith [Nat.cast_nonneg (α:=ℝ) n]) ih
    rw [←eq] at ok
    exact nonneg_of_mul_nonneg_right ok pos

lemma power_hasSum {s : ℝ} (hs : 0 ≤ s) (ht : s<1) (a : ℝ) :
    HasSum (fun n : ℕ => coef a n*s^(n+1)) (1-(1-s)^a) := by
  have ball : (-s) ∈ Metric.eball (0:ℝ) 1 := by
    change edist (-s) 0 < 1
    simpa [edist_dist,Real.dist_eq,abs_of_nonneg hs,ENNReal.ofReal_lt_one] using ht
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=a) |>.hasSum ball
  have series : HasSum (fun n : ℕ => Ring.choose a n * (-s)^n) ((1-s)^a) := by
    simpa only [binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,zero_add,sub_eq_add_neg] using h
  have tail := ((hasSum_nat_add_iff' 1).mpr series).neg
  have vals (n : ℕ) : coef a n*s^(n+1)= -(Ring.choose a (n+1)*(-s)^(n+1)) := by
    unfold coef;rw [show -s=(-1)*s by ring,mul_pow];ring
  simp_rw [vals]
  convert tail using 0 <;> congr 1
  simp

variable {ι : Type*} [Fintype ι]
lemma psd_limit {A : ℕ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (ps : ∀ n, (A n).PosSemidef)
    (lim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) : B.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext;intro i j
    simp only [star_trivial]
    apply tendsto_nhds_unique (lim j i)
    exact (lim i j).congr (fun n => by simpa using (ps n).isHermitian.apply j i)
  · intro v;simp only [star_trivial,←form_eq]
    apply ge_of_tendsto (f:=fun n => form (A n) v v) (x:=atTop)
    · unfold form;exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((lim i j).const_mul (v i)).mul_const (v j)
    · exact Eventually.of_forall fun n => form_nonneg (ps n) v

lemma power_psd_inside {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) {G : Matrix ι ι ℝ}
    (hg : G.PosSemidef) (bounds : ∀ i j, 0  ≤  G i j ∧ G i j < 1) :
    (Matrix.of fun i j => 1-(1-G i j)^a).PosSemidef := by
  let Q := fun (n : ℕ) => Matrix.of (fun i j => G i j^(n+1))
  have ps (n : ℕ) : (Q n).PosSemidef := by
    induction n with
    | zero => rw [show Q 0=G by ext i j;simp [Q]];exact hg
    | succ n ih =>
      rw [show Q (n+1)=(Q n).hadamard G by ext i j;simp [Q,pow_succ,Matrix.hadamard_apply]]
      exact ih.hadamard hg
  let A := fun N => ∑ n ∈ Finset.range N, coef a n • Q n
  apply psd_limit (A:=A) (fun N => Matrix.posSemidef_sum _ (fun n _ => (ps n).smul (coef_nonnegative ha h1 n)))
  intro i j
  simpa [A,Q,Matrix.sum_apply] using (power_hasSum (bounds i j).1 (bounds i j).2 a).tendsto_sum_nat

/-- The entrywise transform 1-(1-s)^a preserves positivity on positive
semidefinite matrices with entries in [0,1], including the endpoints. -/
theorem power_complement {a : ℝ} (ha : 0<a) (h1 : a ≤ 1) {G : Matrix ι ι ℝ}
    (hg : G.PosSemidef) (bounds : ∀ i j, 0  ≤  G i j ∧ G i j  ≤  1) :
    (Matrix.of fun i j => 1-(1-G i j)^a).PosSemidef := by
  let t := fun n : ℕ => 1-1/((n:ℝ)+1)
  have bt (n : ℕ) : 0  ≤  t n ∧ t n < 1 := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    dsimp [t];constructor
    · have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ) ≤ n+1)
      linarith
    · have : 0<1/((n:ℝ)+1) := by positivity
      linarith
  have lt : Tendsto t atTop (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have ins (n : ℕ) := power_psd_inside ha.le h1 (hg.smul (bt n).1)
    (fun i j => show 0  ≤  t n*G i j ∧ t n*G i j<1 from
      ⟨mul_nonneg (bt n).1 (bounds i j).1,lt_of_le_of_lt (mul_le_of_le_one_right (bt n).1 (bounds i j).2) (bt n).2⟩)
  apply psd_limit ins;intro i j
  have lc := lt.mul_const (G i j)
  have diff := (tendsto_const_nhds (x:=(1:ℝ))).sub lc
  have powlim := (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp diff
  simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub powlim

end SpherePowers
end


section
open MeasureTheory Filter Topology Matrix
namespace CompactMixed
open TriangleArea

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

abbrev Kernel (X : Type) [TopologicalSpace X] := C(X × X × X,ℝ)
noncomputable def val (K : Kernel X) (x y z : X) := K (x,y,z)
noncomputable def mix3 (K : Kernel X) (q : X → X) (a b c : Measure X) :=
  ∫ x, ∫ y, ∫ z, val K (q x) (q y) (q z) ∂c ∂b ∂a
noncomputable def wgt (q : SimpleFunc X X) (a : Measure X) (j : q.range) := a.real (q ⁻¹' {j.val})
noncomputable def quantize (n : ℕ) : SimpleFunc X X :=
  SimpleFunc.approxOn id measurable_id Set.univ (Classical.arbitrary X) (Set.mem_univ _) n
lemma quantize_tendsto (x : X) : Tendsto (fun n => quantize n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)

lemma integral_quant (q : SimpleFunc X X) (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) :
    (∫ x, g (q x) ∂μ) = ∑ j : q.range, wgt q μ j * g j.val := by
  classical
  let cell := fun (j : q.range) => q ⁻¹' {j.val}
  have hm (j : q.range) : MeasurableSet (cell j) := q.measurableSet_fiber _
  have rep (x : X) : g (q x) = ∑ j : q.range, (cell j).indicator (fun _ => g j.val) x := by
    let b : q.range := ⟨q x,q.mem_range_self x⟩
    rw [Finset.sum_eq_single b]
    · simp [cell,b]
    · intro j _ ne
      apply Set.indicator_of_notMem
      simpa [cell,b,Set.mem_preimage,Subtype.ext_iff,eq_comm] using ne
    · simp
  simp_rw [rep]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl;intro j _
    rw [integral_indicator (hm j),setIntegral_const];rfl
  · intro j _;exact (integrable_const _).indicator (hm j)

lemma mix_simple (K : Kernel X) (q : SimpleFunc X X) (μ ν ρ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    mix3 K q μ ν ρ = cubic (fun i j k : q.range => val K i.val j.val k.val) (wgt q μ) (wgt q ν) (wgt q ρ) := by
  unfold mix3
  rw [integral_quant q μ (fun i => ∫ y, ∫ z, val K i (q y) (q z) ∂ρ ∂ν)]
  apply Finset.sum_congr rfl; intro i _
  apply congrArg (wgt q μ i * ·)
  rw [integral_quant q ν (fun j => ∫ z, val K i.val j (q z) ∂ρ)]
  unfold form
  apply Finset.sum_congr rfl; intro j _
  rw [integral_quant q ρ (fun k => val K i.val j.val k),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  change _ = wgt q ν j * val K i.val j.val k.val * wgt q ρ k
  ring

lemma mix_prod (K : Kernel X) {q : X → X} (hq : Measurable q) (μ ν ρ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    mix3 K q μ ν ρ = ∫ p : X × X × X, K (q p.1,q p.2.1,q p.2.2) ∂μ.prod (ν.prod ρ) := by
  have m : Measurable (fun p : X × X × X => K (q p.1,q p.2.1,q p.2.2)) := by fun_prop
  rw [integral_prod _ (Integrable.of_bound m.aestronglyMeasurable ‖K‖ (ae_of_all _ (fun p => K.norm_coe_le_norm _)))]
  apply integral_congr_ae (ae_of_all _ _);intro x
  symm;rw [integral_prod]
  · rfl
  · exact Integrable.of_bound ((m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      ‖K‖ (ae_of_all _ fun p => K.norm_coe_le_norm (q x,q p.1,q p.2))

lemma mix_tendsto (K : Kernel X) (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    Tendsto (fun n => mix3 K (quantize n) μ ν ρ) atTop (𝓝 (mix3 K id μ ν ρ)) := by
  simp_rw [mix_prod K (quantize _).measurable,mix_prod K measurable_id]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖K‖)
  · intro n;apply Measurable.aestronglyMeasurable;fun_prop (disch := exact (quantize n).measurable)
  · exact integrable_const _
  · intro n;exact ae_of_all _ (fun p => K.norm_coe_le_norm _)
  · apply ae_of_all;intro p
    exact (K.continuous.tendsto p).comp ((quantize_tendsto p.1).prodMk_nhds
      ((quantize_tendsto p.2.1).prodMk_nhds (quantize_tendsto p.2.2)))

def FiniteReverse (K : Kernel X) : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → X),
  Function.Injective p → ∀ x v : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ v i) →
  let T := fun i j k => val K (p i) (p j) (p k)
  cubic T x v v*cubic T x x x ≤ (cubic T x v x)^2

lemma mix_reverse (K : Kernel X) (fin : FiniteReverse K) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mix3 K id μ ν ν * mix3 K id μ μ μ ≤ (mix3 K id μ ν μ)^2 := by
  apply le_of_tendsto_of_tendsto ((mix_tendsto K μ ν ν).mul (mix_tendsto K μ μ μ)) ((mix_tendsto K μ ν μ).pow 2)
  apply Eventually.of_forall;intro n
  let q : SimpleFunc X X := quantize n
  let : Nonempty q.range := ⟨⟨_,q.mem_range_self (Classical.arbitrary X)⟩⟩
  simpa only [mix_simple] using fin (fun i : q.range => i.val) Subtype.val_injective (wgt q μ) (wgt q ν)
    (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)

lemma mix_cycle (K : Kernel X) (cyc : ∀ x y z, val K z x y=val K x y z) (μ ν ρ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] : mix3 K id μ ν ρ = mix3 K id ν ρ μ := by
  apply tendsto_nhds_unique (mix_tendsto K μ ν ρ)
  apply (mix_tendsto K ν ρ μ).congr;intro n
  simp only [mix_simple]
  let p := fun i : (quantize (X:=X) n).range => i.val
  let T := fun i j k => val K (p i) (p j) (p k)
  have cc (i j k) : T k i j=T i j k := cyc .. 
  symm;rw [←mix_form,form_eq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (mix_apply cc _ _ i))

theorem maximizes (K : Kernel X) (fin : FiniteReverse K) (cyc : ∀ x y z, val K z x y=val K x y z)
    (nn : ∀ x y z, 0 ≤ val K x y z) (σ μ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (pos : 0 < mix3 K id σ σ σ)
    (pot : ∀ x y, (∫ b, ∫ c, val K x b c ∂σ ∂σ)=∫ b, ∫ c, val K y b c ∂σ ∂σ) :
    mix3 K id μ μ μ ≤ mix3 K id σ σ σ := by
  have flat (ν : Measure X) [IsProbabilityMeasure ν] : mix3 K id ν σ σ=mix3 K id σ σ σ := by
    unfold mix3;simp only [id_eq];simp_rw [pot _ (Classical.arbitrary X)];simp
  let A := mix3 K id σ σ σ
  let B := mix3 K id μ μ μ
  let C := mix3 K id σ μ μ
  have cn : 0 ≤ C := integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => nn .. 
  have one := mix_reverse K fin μ σ
  have two := mix_reverse K fin σ μ
  rw [mix_cycle K cyc μ σ μ,flat μ] at one
  rw [mix_cycle K cyc σ μ σ,flat μ] at two
  change A*B ≤ C^2 at one
  change C*A ≤ A^2 at two
  have ca : C ≤ A := (mul_le_mul_iff_left₀ pos).mp (by simpa only [sq] using two)
  apply (mul_le_mul_iff_right₀ pos).mp
  exact one.trans (by simpa only [sq] using mul_self_le_mul_self cn ca)

end CompactMixed
end


section
open Matrix
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def areaPow (q : ℝ) (u v : E) : ℝ := (area u v)^q
noncomputable def triangle (q : ℝ) (x y z : E) : ℝ := areaPow q (x-z) (y-z)

lemma area_cont : Continuous (fun p : E × E => area p.1 p.2) := by
  have eq : (fun p : E × E => area p.1 p.2) = (fun p => Real.sqrt (‖p.1‖^2*‖p.2‖^2-⟪p.1,p.2⟫^2)) := by
    funext p;rw [←area_sq,Real.sqrt_sq (area_nonneg ..)]
  rw [eq];fun_prop

lemma triangle_cont {q : ℝ} (hq : 0 ≤ q) : Continuous (fun p : E × E × E => triangle q p.1 p.2.1 p.2.2) :=
  (Real.continuous_rpow_const hq).comp (area_cont.comp <|
    (continuous_fst.sub (continuous_snd.snd)).prodMk (continuous_snd.fst.sub continuous_snd.snd))

lemma heron (x y z : E) :
    4*(area (x-z) (y-z))^2 =
    2*‖x-z‖^2*‖y-z‖^2+2*‖x-y‖^2*‖y-z‖^2+2*‖x-y‖^2*‖x-z‖^2-‖x-y‖^4-‖x-z‖^4-‖y-z‖^4 := by
  have h := norm_sub_sq_real (x-z) (y-z)
  rw [show x-z-(y-z)=x-y by abel] at h
  have eq : ⟪x-z,y-z⟫=(‖x-z‖^2+‖y-z‖^2-‖x-y‖^2)/2 := by linarith
  rw [area_sq,eq];ring

lemma triangle_cycle (q : ℝ) (x y z : E) : triangle q z x y=triangle q x y z := by
  apply congrArg (fun t : ℝ => t^q)
  apply (sq_eq_sq₀ (area_nonneg ..) (area_nonneg ..)).mp
  have a := heron z x y
  rw [norm_sub_rev z y,norm_sub_rev z x] at a
  linarith only [a,heron x y z]

lemma triangle_swap (q : ℝ) (x y z : E) : triangle q x y z=triangle q x z y := by
  calc
    _ = triangle q y x z := by unfold triangle areaPow;rw [area_comm (x-z) (y-z)]
    _ = _ := triangle_cycle q x z y

lemma triangle_isom {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (q : ℝ) (x y z : E) : triangle q (e x) (e y) (e z)=triangle q x y z := by
  unfold triangle areaPow
  apply congrArg (fun t : ℝ => t^q)
  apply (sq_eq_sq₀ (area_nonneg ..) (area_nonneg ..)).mp
  simp only [area_sq,←map_sub,e.norm_map,e.inner_map_map]

lemma angle_range (u v : E) : 0 ≤ ⟪NormedSpace.normalize u,NormedSpace.normalize v⟫^2 ∧
     ⟪NormedSpace.normalize u,NormedSpace.normalize v⟫^2 ≤ 1 := by
  have h := abs_real_inner_le_norm (NormedSpace.normalize u) (NormedSpace.normalize v)
  have b := mul_le_mul (norm_normalize_le u) (norm_normalize_le v) (norm_nonneg _) zero_le_one
  have ab := abs_le.mp (h.trans (by simpa using b))
  exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr ab.2) (show 0 ≤
    ⟪NormedSpace.normalize u,NormedSpace.normalize v⟫+1 by linarith [ab.1])]⟩

lemma area_pow_formula (q : ℝ) (u v : E) : areaPow q u v =
    ‖u‖^q*‖v‖^q*(1-⟪NormedSpace.normalize u,NormedSpace.normalize v⟫^2)^(q/2) := by
  unfold areaPow area
  rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),Real.sqrt_eq_rpow,
    ←Real.rpow_mul (sub_nonneg.mpr (angle_range u v).2)]
  congr 2;ring

lemma area_pow_cnd {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0<q) (h2 : q≤2) (u : ι → E) (v : ι → ℝ)
    (hz : ∑ i, ‖u i‖^q*v i=0) :
    form (Matrix.of fun i j => areaPow q (u i) (u j)) v v ≤ 0 := by
  let G := Matrix.gram ℝ (fun i => NormedSpace.normalize (u i))
  have psd := Matrix.posSemidef_gram ℝ (fun i => NormedSpace.normalize (u i))
  let Q : Matrix ι ι ℝ := G.hadamard G
  have pq : Q.PosSemidef := psd.hadamard psd
  have qr (i j) : Q i j = ⟪NormedSpace.normalize (u i),NormedSpace.normalize (u j)⟫^2 := by rw [sq];rfl
  let w := fun i => ‖u i‖^q*v i
  let K := Matrix.of fun i j => 1-(1-Q i j)^(q/2)
  have pos := form_nonneg (power_complement (a:=q/2) (by linarith) (by linarith) pq
    (fun i j => by rw [qr];exact angle_range ..)) w
  have eq : form (Matrix.of fun i j => areaPow q (u i) (u j)) v v + form K w w =
      (∑ i, w i)*(∑ j, w j) := by
    unfold form
    rw [←Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    simp only [Matrix.of_apply,K,w,area_pow_formula,qr];ring
  have zero : (∑ i, w i)=0 := hz
  rw [zero,zero_mul] at eq
  linarith

end SpherePowers
end


section
open Matrix
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev U (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

lemma unit (x : U E) : ‖(x:E)‖=1 := by simpa using x.prop

lemma triangle_pos {q : ℝ} {x y z : U E} (xz : x≠z) (yz : y≠z) (xy : x≠y) :
    0<triangle q (x:E) (y:E) (z:E) := by
  apply Real.rpow_pos_of_pos
  let u := (x:E)-z
  let v := (y:E)-z
  have un : u≠0 := sub_ne_zero.mpr (Subtype.coe_injective.ne xz)
  have vn : v≠0 := sub_ne_zero.mpr (Subtype.coe_injective.ne yz)
  change 0 < area u v
  by_contra! bad
  have zero := le_antisymm bad (area_nonneg u v)
  have eq := area_sq u v
  rw [zero,zero_pow (by decide)] at eq
  have same : ⟪u,v⟫^2=‖u‖^2*‖v‖^2 := by linarith
  have innernorm : ‖⟪u,v⟫‖=‖u‖*‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa [Real.norm_eq_abs,sq_abs,mul_pow] using same
  obtain ⟨t,ht,he⟩ := (norm_inner_eq_norm_iff un vn).mp innernorm
  have ux : (z:E)+u=x := by dsimp [u];abel
  have vy : (z:E)+t•u=y := by rw [←he];dsimp [v];abel
  have ex := norm_add_sq_real (z:E) u
  have ey := norm_add_sq_real (z:E) (t•u)
  rw [ux,unit,unit] at ex
  rw [vy,unit,unit,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ey
  have pos := norm_pos_iff.mpr un
  have factor : t*(t-1)*‖u‖^2=0 := by nlinarith only [ey,congrArg (fun s : ℝ => t*s) ex]
  have tone : t=1 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (pow_ne_zero _ pos.ne')) with h|h
    · contradiction
    · linarith
  rw [tone,one_smul] at vy
  exact xy (Subtype.ext (ux.symm.trans vy))

lemma local_reverse {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0<q) (h2 : q≤2) (u : ι → E) (hn : ∃ j, u j≠0)
    {A : Matrix ι ι ℝ} (eq : A=Matrix.of (fun j k => areaPow q (u j) (u k)))
    (w : ι → ℝ) (pw : ∀ i, 0<w i) (v : ι → ℝ) :
    form A v v*form A w w ≤ (form A v w)^2 := by
  let r := fun i => ‖u i‖^q
  have neg (z : ι → ℝ) (hz : r ⬝ᵥ z=0) : form A z z≤0 := by rw [eq];exact area_pow_cnd hq h2 u z hz
  obtain ⟨j,uj⟩ := hn
  have positive : 0<r ⬝ᵥ w := Finset.sum_pos' (fun i _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (pw i).le)
    ⟨j,Finset.mem_univ _,mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr uj) _) (pw j)⟩
  have nn : 0 ≤ form A w w := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    rw [eq,Matrix.of_apply]
    exact mul_nonneg (mul_nonneg (pw i).le (Real.rpow_nonneg (area_nonneg ..) q)) (pw j).le
  apply reverse_of_hyperplane _ neg positive.ne' nn
  intro i j;rw [eq];change (area (u i) (u j))^q=(area (u j) (u i))^q
  rw [area_comm]

noncomputable def triK (q : ℝ) (hq : 0≤q) : CompactMixed.Kernel (U E) where
  toFun p := triangle q (p.1:E) p.2.1 p.2.2
  continuous_toFun := (triangle_cont hq).comp <| (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd.fst).prodMk (continuous_subtype_val.comp continuous_snd.snd))

lemma triangle_repeat {q : ℝ} (hq : 0<q) (x y : E) :
    triangle q x x y=0 ∧ triangle q x y x=0 ∧ triangle q x y y=0 := by
  have e : triangle q x y x=0 := by simp [triangle,areaPow,area,Real.zero_rpow hq.ne']
  have f : triangle q x y y=0 := by simp [triangle,areaPow,area,Real.zero_rpow hq.ne']
  exact ⟨(triangle_swap q x x y).trans e,e,f⟩

theorem triangle_finite {q : ℝ} (hq : 0<q) (h2 : q≤2) :
    CompactMixed.FiniteReverse (triK (E:=E) q hq.le) := by
  classical
  intro ι _ _ p pi x v hx hv
  let T := fun i j k => triangle q (p i:E) (p j:E) (p k:E)
  change cubic T x v v*cubic T x x x ≤ (cubic T x v x)^2
  by_cases third : ∀ i j : ι, ∃ k, k≠i ∧ k≠j
  · have many (i : ι) : ∃ j, i≠j := by obtain ⟨j,h,_⟩ := third i i;exact ⟨j,h.symm⟩
    apply cubic_reverse (T:=T) (fun _ _ _ => triangle_cycle ..) (fun _ _ _ => triangle_swap ..)
      (fun _ _ _ => Real.rpow_nonneg (area_nonneg ..) _) ?_ many ?_ x v hx
    · intro i j ij;obtain ⟨k,ki,kj⟩ := third i j
      exact ⟨k,triangle_pos (pi.ne kj) (pi.ne ij) (pi.ne ki)⟩
    · intro i w pw z
      let u := fun j => (p j:E)-p i
      obtain ⟨j,ne⟩ := many i
      apply local_reverse hq h2 u ⟨j,sub_ne_zero.mpr (Subtype.coe_injective.ne (pi.ne ne.symm))⟩ _ w pw z
      ext j k
      exact triangle_cycle q (p j:E) (p k:E) (p i:E)
  · push Not at third
    obtain ⟨a,b,all⟩ := third
    have only (i : ι) : i=a ∨ i=b := by specialize all i;tauto
    have zero (i j k) : T i j k=0 := by
      have dup : i=j ∨ i=k ∨ j=k := by grind [only i,only j,only k]
      rcases dup with rfl|rfl|rfl
      · exact (triangle_repeat hq ..).1
      · exact (triangle_repeat hq ..).2.1
      · exact (triangle_repeat hq ..).2.2
    simp [cubic,form,slice,zero]

end SpherePowers
end


section
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace SpherePowers
open CompactMixed

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := U (V n)
variable {n : ℕ} [NeZero n]

instance sphere_nonempty : Nonempty (S n) := ⟨⟨EuclideanSpace.single (0:Fin n) 1,by simp⟩⟩

noncomputable def surface (n : ℕ) : Measure (S n) :=
  ((volume : Measure (V n)).toSphere univ)⁻¹ • (volume : Measure (V n)).toSphere

instance surface_prob : IsProbabilityMeasure (surface n) where
  measure_univ := by
    unfold surface
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
    · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
    · exact measure_ne_top _ _

instance surface_open : Measure.IsOpenPosMeasure (surface n) :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

noncomputable def rot {d : ℕ} (e : V d ≃ₗᵢ[ℝ] V d) : S d ≃ₜ S d where
  toFun x := ⟨e x,by simp⟩
  invFun x := ⟨e.symm x,by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma rot_invariant (e : V n ≃ₗᵢ[ℝ] V n) : MeasurePreserving (rot e) (surface n) (surface n) := by
  apply MeasurePreserving.smul_measure
  refine ⟨(rot e).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (rot e).continuous.measurable hs,
    Measure.toSphere_apply' _ ((rot e).continuous.measurable hs),Measure.toSphere_apply' _ hs]
  congr 1
  let C := fun t : Set (S n) => Ioo (0:ℝ) 1 • (Subtype.val '' t : Set (V n))
  have eq : C ((rot e) ⁻¹' s) = e ⁻¹' C s := by
    ext v;constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,e y,⟨rot e y,hy,rfl⟩,(map_smul e r (y:V n)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,e.symm y,⟨(rot e).symm y,?_,rfl⟩,?_⟩
      · simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hy
      · apply e.injective
        simpa only [map_smul,e.apply_symm_apply] using he
  change volume (C ((rot e) ⁻¹' s)) = volume (C s)
  rw [eq]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

theorem invariant_max (K : CompactMixed.Kernel (S n)) (fin : FiniteReverse K)
    (cyc : ∀ x y z, val K z x y=val K x y z) (nn : ∀ x y z, 0 ≤ val K x y z)
    (symm : ∀ e : V n ≃ₗᵢ[ℝ] V n, ∀ x y z, val K (rot e x) (rot e y) (rot e z)=val K x y z)
    (μ : Measure (S n)) [IsProbabilityMeasure μ] :
    mix3 K id μ μ μ ≤ mix3 K id (surface n) (surface n) (surface n) := by
  let σ := surface n
  by_cases nz : ∃ x y z, 0 < val K x y z
  · obtain ⟨x,y,z,hp⟩ := nz
    have pos : 0 < mix3 K id σ σ σ := by
      rw [mix_prod K measurable_id]
      let : Measure.IsOpenPosMeasure (σ.prod σ) := Measure.prod.instIsOpenPosMeasure
      let : Measure.IsOpenPosMeasure (σ.prod (σ.prod σ)) := Measure.prod.instIsOpenPosMeasure
      exact integral_pos_of_integrable_nonneg_nonzero K.continuous
        (Integrable.of_bound K.continuous.aestronglyMeasurable ‖K‖ (ae_of_all _ K.norm_coe_le_norm))
        (fun p => nn p.1 p.2.1 p.2.2) (x:=(x,y,z)) hp.ne'
    apply maximizes K fin cyc nn σ μ pos
    intro x y
    let e : V n ≃ₗᵢ[ℝ] V n := (ℝ ∙ ((x:V n)-(y:V n)))ᗮ.reflection
    have he : rot e x=y := Subtype.ext (Submodule.reflection_sub ((unit x).trans (unit y).symm))
    have cv (g : S n → ℝ) := (rot_invariant e).integral_comp (rot e).measurableEmbedding g
    rw [←cv (fun w => ∫ z, val K y w z ∂σ)]
    apply integral_congr_ae (ae_of_all _ _);intro w
    rw [←cv (fun z => val K y (rot e w) z)]
    apply integral_congr_ae (ae_of_all _ _);intro z
    rw [←he,symm]
  · push Not at nz
    have zero (x y z) : val K x y z=0 := le_antisymm (nz x y z) (nn x y z)
    simp [mix3,zero]

/-- Uniform surface probability maximizes the expected qth power of the doubled
triangle area on every Euclidean unit sphere, for all real powers 0 < q ≤ 2. -/
theorem triangle_max (μ : Measure (S n)) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (h2 : q ≤ 2) :
    (∫ x, ∫ y, ∫ z, triangle q (x:V n) y z ∂μ ∂μ ∂μ) ≤
    ∫ x, ∫ y, ∫ z, triangle q (x:V n) y z ∂surface n ∂surface n ∂surface n :=
  invariant_max (triK q hq.le) (triangle_finite hq h2) (fun _ _ _ => triangle_cycle ..)
    (fun _ _ _ => Real.rpow_nonneg (TriangleArea.area_nonneg ..) _)
    (fun _ _ _ _ => triangle_isom ..) μ

end SpherePowers
end


section
open Matrix
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three by three Gram determinant of the column vectors. -/
noncomputable def gram3 (x y z : E) :=
  ‖x‖^2*‖y‖^2*‖z‖^2 + 2*⟪x,y⟫*⟪y,z⟫*⟪z,x⟫ -
    ‖x‖^2*⟪y,z⟫^2-‖y‖^2*⟪z,x⟫^2-‖z‖^2*⟪x,y⟫^2

/-- qth power of the Euclidean 3-volume of the parallelepiped. -/
noncomputable def frame (q : ℝ) (x y z : E) := (Real.sqrt (gram3 x y z))^q

lemma gram_cycle (x y z : E) : gram3 z x y=gram3 x y z := by unfold gram3;ring

lemma gram_swap (x y z : E) : gram3 x z y=gram3 x y z := by
  unfold gram3;rw [real_inner_comm x z,real_inner_comm z y,real_inner_comm y x];ring

lemma frame_cont {q : ℝ} (hq : 0 ≤ q) : Continuous (fun p : E × E × E => frame q p.1 p.2.1 p.2.2) := by
  unfold frame gram3
  apply (Real.continuous_rpow_const hq).comp
  fun_prop

lemma frame_isom {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (q : ℝ) (x y z : E) : frame q (e x) (e y) (e z)=frame q x y z := by
  simp only [frame,gram3,e.norm_map,e.inner_map_map]

noncomputable def orthPart (x y : E) := y-(⟪x,y⟫/‖x‖^2) • x

lemma norm_orth {x : E} (hx : x≠0) (y : E) : ‖orthPart x y‖^2=‖y‖^2-⟪x,y⟫^2/‖x‖^2 := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [orthPart,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_comm y x]
  field_simp;ring

lemma inner_orth {x : E} (hx : x≠0) (y z : E) :
    ⟪orthPart x y,orthPart x z⟫=⟪y,z⟫-⟪x,y⟫*⟪x,z⟫/‖x‖^2 := by
  have hn := norm_ne_zero_iff.mpr hx
  simp only [orthPart,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y x,real_inner_self_eq_norm_sq]
  field_simp;ring

lemma gram_area {x : E} (hx : x≠0) (y z : E) :
    gram3 x y z=‖x‖^2*(area (orthPart x y) (orthPart x z))^2 := by
  have hn := norm_ne_zero_iff.mpr hx
  simp only [gram3,area_sq,norm_orth hx,inner_orth hx,real_inner_comm z x]
  field_simp;ring

lemma gram_nonnegative (x y z : E) : 0 ≤ gram3 x y z := by
  by_cases hx : x=0
  · simp [hx,gram3]
  · rw [gram_area hx];positivity

lemma frame_slice {x : E} (hx : x≠0) (q : ℝ) (y z : E) :
    frame q x y z=‖x‖^q*areaPow q (orthPart x y) (orthPart x z) := by
  unfold frame areaPow
  rw [gram_area hx,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (area_nonneg ..),Real.mul_rpow (norm_nonneg _) (area_nonneg ..)]

lemma frame_repeat {q : ℝ} (hq : 0<q) (x y : E) : frame q x x y=0 ∧ frame q x y x=0 ∧ frame q y x x=0 := by
  have zero (u v : E) : gram3 u u v=0 := by
    unfold gram3;rw [real_inner_self_eq_norm_sq,real_inner_comm v u];ring
  have e : gram3 x y x=0 := (gram_swap x x y).trans (zero x y)
  have f : gram3 y x x=0 := (gram_cycle x x y).trans (zero x y)
  simp [frame,zero,e,f,Real.zero_rpow hq.ne']

lemma scaled_local {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0<q) (h2 : q≤2) (c : ℝ) (u : ι → E)
    (nu : ∃ j, u j≠0) {A : Matrix ι ι ℝ} (eq : A=c • Matrix.of (fun j k => areaPow q (u j) (u k)))
    (w : ι → ℝ) (pw : ∀ i, 0<w i) (v : ι → ℝ) :
    form A v v*form A w w ≤ (form A v w)^2 := by
  let B := Matrix.of (fun j k => areaPow q (u j) (u k))
  have b := local_reverse hq h2 u nu (A:=B) rfl w pw v
  have scale (i j : ι → ℝ) : form A i j=c*form B i j := by
    rw [eq,form_eq,form_eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [scale,scale,scale]
  nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr b)]

/-- A nondegenerate finite family satisfies the mixed frame-volume inequality in any inner product space. -/
theorem frame_generic {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ} (hq : 0<q) (h2 : q≤2)
    (p : ι → E) (nonzero : ∀ i, p i≠0)
    (general : ∀ i j k, i≠j → i≠k → j≠k → 0 < gram3 (p i) (p j) (p k)) (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let T := fun i j k => frame q (p i) (p j) (p k)
    cubic T x v v*cubic T x x x ≤ (cubic T x v x)^2 := by
  classical
  let T := fun i j k => frame q (p i) (p j) (p k)
  change cubic T x v v*cubic T x x x ≤ (cubic T x v x)^2
  by_cases third : ∀ i j : ι, ∃ k, k≠i ∧ k≠j
  · have many (i : ι) : ∃ j, i≠j := by obtain ⟨j,h,_⟩ := third i i;exact ⟨j,h.symm⟩
    apply cubic_reverse (T:=T) (fun i j k => by simp only [T,frame,gram_cycle (p i) (p j) (p k)])
      (fun i j k => by simp only [T,frame,gram_swap (p i) (p j) (p k)])
      (fun _ _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_ many ?_ x v hx
    · intro i j ij;obtain ⟨k,ki,kj⟩ := third i j
      exact ⟨k,Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (general k i j ki kj ij)) q⟩
    · intro i w pw z
      obtain ⟨j,ij⟩ := many i
      obtain ⟨k,ki,kj⟩ := third i j
      have nu : orthPart (p i) (p j)≠0 := by
        intro bad
        have f := general i j k ij ki.symm kj.symm
        rw [gram_area (nonzero i),bad,area] at f;simp at f
      apply scaled_local hq h2 (‖p i‖^q) (fun j => orthPart (p i) (p j)) ⟨j,nu⟩ _ w pw z
      ext j k;exact frame_slice (nonzero i) q _ _
  · push Not at third
    obtain ⟨a,b,all⟩ := third
    have only (i : ι) : i=a ∨ i=b := by specialize all i;tauto
    have zero (i j k) : T i j k=0 := by
      have dup : i=j ∨ i=k ∨ j=k := by grind [only i,only j,only k]
      rcases dup with rfl|rfl|rfl
      · exact (frame_repeat hq ..).1
      · exact (frame_repeat hq ..).2.1
      · exact (frame_repeat hq ..).2.2
    simp [cubic,form,slice,zero]

end SpherePowers
end


section
open Matrix Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea CompactMixed

set_option maxHeartbeats 1200000 in
noncomputable def frameK {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℝ) (hq : 0 ≤ q) :
    CompactMixed.Kernel (U E) where
  toFun p := frame q (p.1:E) p.2.1 p.2.2
  continuous_toFun := by
    let f : U E × U E × U E → E × E × E := fun p => (p.1.val,p.2.1.val,p.2.2.val)
    have hf : Continuous f := by dsimp [f];fun_prop
    change Continuous ((fun v : E × E × E => frame q v.1 v.2.1 v.2.2) ∘ f)
    exact Continuous.comp (g:=fun v : E × E × E => frame q v.1 v.2.1 v.2.2) (f:=f) (frame_cont (E:=E) hq) hf

section regularize
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
abbrev Aug (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] :=
  WithLp 2 (E × EuclideanSpace ℝ ι)
noncomputable def aug (p : ι → U E) (t : ℝ) (i : ι) : Aug E ι := WithLp.toLp 2 ((p i:E),EuclideanSpace.single i t)

lemma aug_inner (p : ι → U E) (t : ℝ) (i j : ι) :
    ⟪aug p t i,aug p t j⟫ = ⟪(p i:E),(p j:E)⟫ + if i=j then t^2 else 0 := by
  change ⟪(p i:E),(p j:E)⟫ + ⟪EuclideanSpace.single i t,EuclideanSpace.single j t⟫ =
    ⟪(p i:E),(p j:E)⟫ + _
  rw [EuclideanSpace.inner_single_left]
  by_cases h : i=j
  · subst j;simp [pow_two]
  · simp [PiLp.single_apply,h,Ne.symm h]

lemma aug_norm (p : ι → U E) (t : ℝ) (i : ι) : ‖aug p t i‖^2=1+t^2 := by
  rw [←real_inner_self_eq_norm_sq,aug_inner]
  simp [real_inner_self_eq_norm_sq,unit]

lemma aug_nz (p : ι → U E) (t : ℝ) (i : ι) : aug p t i≠0 := by
  intro eq
  have h := aug_norm p t i
  rw [eq,norm_zero,zero_pow (by decide)] at h
  nlinarith [sq_nonneg t]

lemma unit_inner_sq (x y : U E) : ⟪(x:E),(y:E)⟫^2 ≤ 1 := by
  have h := abs_real_inner_le_norm (x:E) (y:E)
  simp only [unit,one_mul,abs_le] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ ⟪(x:E),(y:E)⟫+1 by linarith [h.1])]

lemma aug_pos (p : ι → U E) {t : ℝ} (ht : 0<t) (i j k : ι) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    0 < gram3 (aug p t i) (aug p t j) (aug p t k) := by
  let a := ⟪(p i:E),(p j:E)⟫
  let b := ⟪(p j:E),(p k:E)⟫
  let c := ⟪(p k:E),(p i:E)⟫
  have base := gram_nonnegative (p i:E) (p j:E) (p k:E)
  simp only [gram3,unit,one_pow,one_mul] at base
  have sum : 0 ≤ 3-a^2-b^2-c^2 := by
    linarith [unit_inner_sq (p i) (p j),unit_inner_sq (p j) (p k),unit_inner_sq (p k) (p i)]
  simp only [gram3,aug_norm,aug_inner,if_neg ij,if_neg jk,if_neg ik.symm,add_zero]
  change 0 < (1+t^2)*(1+t^2)*(1+t^2)+2*a*b*c-(1+t^2)*b^2-(1+t^2)*c^2-(1+t^2)*a^2
  change 0 ≤ 1+2*a*b*c-b^2-c^2-a^2 at base
  nlinarith only [base,mul_nonneg (sq_nonneg t) sum,pow_pos ht 4,pow_pos ht 6]

lemma aug_frame_zero (p : ι → U E) (q : ℝ) (i j k : ι) :
    frame q (aug p 0 i) (aug p 0 j) (aug p 0 k)=frame q (p i:E) (p j:E) (p k:E) := by
  simp only [frame,gram3,aug_norm,aug_inner,zero_pow (by decide : (2:ℕ)≠0),ite_self,add_zero,unit,one_pow]

lemma aug_frame_cont (p : ι → U E) {q : ℝ} (hq : 0 ≤ q) (i j k : ι) :
    Continuous fun t => frame q (aug p t i) (aug p t j) (aug p t k) := by
  unfold frame gram3
  simp_rw [aug_norm,aug_inner]
  apply (Real.continuous_rpow_const hq).comp
  split_ifs <;> fun_prop

end regularize

theorem frame_finite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : ℝ} (hq : 0<q) (h2 : q≤2) :
    FiniteReverse (frameK (E:=E) q hq.le) := by
  classical
  intro ι _ _ p _ x v hx _
  let T := fun t i j k => frame q (aug p t i) (aug p t j) (aug p t k)
  have ct (a b c : ι → ℝ) : Continuous (fun t : ℝ => cubic (T t) a b c) := by
    unfold cubic form slice
    have f (i j k : ι) : Continuous (fun t : ℝ => T t i j k) := aug_frame_cont p hq.le i j k
    fun_prop
  have lim (a b c : ι → ℝ) : Tendsto (fun t : ℝ => cubic (T t) a b c) (𝓝[>] 0)
      (𝓝 (cubic (fun i j k => frame q (p i:E) (p j:E) (p k:E)) a b c)) := by
    have eq : T 0 = fun i j k => frame q (p i:E) (p j:E) (p k:E) := funext fun i => funext fun j => funext fun k => aug_frame_zero p q i j k
    rw [←eq];exact (ct a b c).continuousWithinAt
  apply le_of_tendsto_of_tendsto ((lim x v v).mul (lim x x x)) ((lim x v x).pow 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact frame_generic hq h2 (aug p t) (aug_nz p t) (aug_pos p ht) x v hx

/-- Uniform probability maximizes the qth moment of three-vector parallelepiped
volume on every unit sphere, for all 0<q≤2, including measures with antipodal atoms. -/
theorem frame_max {n : ℕ} [NeZero n] (μ : Measure (S n)) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0<q) (h2 : q≤2) :
    (∫ x, ∫ y, ∫ z, frame q (x:V n) y z ∂μ ∂μ ∂μ) ≤
    ∫ x, ∫ y, ∫ z, frame q (x:V n) y z ∂surface n ∂surface n ∂surface n :=
  invariant_max (frameK q hq.le) (frame_finite hq h2) (fun x y z => by change (Real.sqrt _)^q=_;simp [frameK,val,frame,gram_cycle x.val y.val z.val])
    (fun _ _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (fun _ _ _ _ => frame_isom ..) μ

end SpherePowers
end

#print axioms SpherePowers.power_complement
#print axioms SpherePowers.triangle_max
#print axioms SpherePowers.frame_max
