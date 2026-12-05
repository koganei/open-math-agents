import OMAStatements.S_mo_352236

/-!
# Expected area of inscribed triangles

For a finite configuration, every fixed-vertex area matrix is nonpositive on
a hyperplane. An eigenvalue argument passes this property to the mixed form.
Finite-range approximations then give a reverse Cauchy inequality for arbitrary
sphere measures. The normalized surface measure has constant two-vertex
potential by orthogonal invariance, which gives the asserted maximum.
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

theorem OMA.solution : type_of% @OMA.S_mo_352236.main := by
  intro μ hμ
  exact TriangleArea.maximal μ
