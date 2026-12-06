import Mathlib

/-!
# Equality in the fractional spherical volume inequalities

For a common Borel probability law on the unit sphere of real d-dimensional
Euclidean space, draw k independent points. For 0<q<2:

* With 2 ≤ k ≤ d+1 the uniform surface law is the unique maximizer of the
  expected q-th power of the geometric volume of the (k−1)-simplex.
* With 2 ≤ k ≤ d the expected q-th power of the k-dimensional parallelepiped
  volume is maximal precisely when the average of the law and its antipodal
  image equals uniform surface measure. The orientations along the lines
  are free.

The final public theorems are `VolumeSlots.simplex_equality` and
`VolumeSlots.frame_equality`. They strengthen the maximization statement
asked in Bilyk et al., https://arxiv.org/abs/2303.14258. At q=2 that paper
classifies the larger equality families. The code includes the complete
maximization proof so the certificate can be checked as a single file.
-/

/-!
# Uniform probability maximizes fractional volume moments on spheres

The conjecture in the introduction and §2.5 of Bilyk, Ferizović, Glazyrin,
Matzke, Park and Vlasiuk, *Optimal Measures for Multivariate Geometric
Potentials*, https://arxiv.org/abs/2303.14258, asks about every number of
inputs and both the simplex and the parallelepiped. For every positive
dimension, every number k ≥ 1 of i.i.d. points, and every real 0 < q ≤ 2,
the theorems `VolumeSlots.simplex_max` and `VolumeSlots.parallelepiped_max`
below bound the expected q-th powers of the usual Euclidean volumes by
their expectations under normalized surface measure. The simplex uses
the edge Gram determinant and the conventional (k−1)! divisor. Finite,
atomic and singular laws are included. The q=2 endpoint is known from
the paper. For q=1 see also @changeMa37's different lift-zonoid argument
for simplices in project note 947390 at https://lefttosolve.com/p/mo-352236.

## Proof

Put a=q/2. For a finite family of vectors and an ordered tuple of labels let
T be det(G+rI)^a, where G is the Gram matrix of the selected tuple, r>0.
The added diagonal is indexed by positions in the tuple, so T is positive
even on repeated labels. Its symmetry follows from simultaneous row and
column permutations. On fixing the first vector x, the Schur complement
factors out (‖x‖²+r)^a. The remaining coefficient is the same regularized
kernel on the orthogonal projections of (y,0) perpendicular to (x,√r).

For two free inputs write dᵢ=‖xᵢ‖²+r and uᵢ=xᵢ/√dᵢ. The coefficient is
dᵢ^a dⱼ^a (1−⟨uᵢ,uⱼ⟩²)^a. The power series of 1−(1−s)^a has nonnegative
coefficients for 0<a≤1. Schur products and passage to the boundary give
a positive semidefinite matrix when s=⟨uᵢ,uⱼ⟩². Consequently the two-input
form is nonpositive on the hyperplane ∑ᵢ dᵢ^a vᵢ=0.

This yields reverse Cauchy inequalities after arbitrarily many positive
weight contractions by induction. The induction uses the following cubic
step. If each slice of a positive symmetric cubic tensor has at most one
positive direction, its contraction A by a positive vector w does too.
Indeed, summing the conditional reverse inequalities gives
vᵀAv ≤ ∑ᵢ wᵢ(Av)ᵢ²/(Aw)ᵢ. With diagonal Dᵢᵢ=√(wᵢ/(Aw)ᵢ), the symmetric matrix
M=DAD satisfies M≤M² and has a strictly positive fixed vector. A positive
eigenvalue must be at least 1; the maximum-ratio argument shows its only
positive eigenspace is the fixed line. The Schur-complement formula gives
the induction hypothesis on every fixed slice.

For two weight vectors v,w let bⱼ be the contraction with j copies of v and
k−j copies of w. Then bⱼ bⱼ₊₂ ≤ bⱼ₊₁², hence bₖ b₀^(k−1) ≤ b₁^k. Continuity
extends the inequality to r=0 and all nonnegative weights. Finite-range
approximation and dominated convergence pass it to arbitrary finite Borel
measures on compact metric spaces. When w is uniform on the sphere, the
one-point potential is constant by rotation invariance. Thus b₁=b₀ for
every probability v, proving the parallelepiped assertion.

For a simplex lift x to (x,1/t). Subtract the first vector from all the
others and multiply that first vector by t. The new Gram determinant is
t² times the lifted Gram determinant. At t=0 the first vector becomes a
unit normal to the horizontal edge vectors, so this determinant tends to
the edge Gram determinant. Positive scalar multiples and pointwise limits
of the finite supporting inequality give the simplex inequality. Each
argument above is proved in this file, without an additional axiom.
-/

section
open Matrix
namespace TriangleArea
variable {ι : Type*} [Fintype ι]
def form (A : Matrix ι ι ℝ) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * A i j * w j

theorem form_eq (A : Matrix ι ι ℝ) (v w : ι → ℝ) : form A v w = v ⬝ᵥ (A *ᵥ w) := by
  simp [form,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

theorem form_nonneg {A : Matrix ι ι ℝ} (h : A.PosSemidef) (v : ι → ℝ) :
    0 ≤ form A v v := by simpa [form_eq] using h.dotProduct_mulVec_nonneg v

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

noncomputable def wgt (q : SimpleFunc X X) (a : Measure X) (j : q.range) := a.real (q ⁻¹' {j.val})
noncomputable def quantize (n : ℕ) : SimpleFunc X X :=
  SimpleFunc.approxOn id measurable_id Set.univ (Classical.arbitrary X) (Set.mem_univ _) n
lemma quantize_tendsto (x : X) : Tendsto (fun n => quantize n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)

end CompactMixed
end


section
open Matrix
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev U (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

lemma unit (x : U E) : ‖(x:E)‖=1 := by simpa using x.prop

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

end SpherePowers
end


section
open Matrix
open scoped RealInnerProductSpace
namespace SpherePowers
open TriangleArea
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def orthPart (x y : E) := y-(⟪x,y⟫/‖x‖^2) • x

lemma inner_orth {x : E} (hx : x≠0) (y z : E) :
    ⟪orthPart x y,orthPart x z⟫=⟪y,z⟫-⟪x,y⟫*⟪x,z⟫/‖x‖^2 := by
  have hn := norm_ne_zero_iff.mpr hx
  simp only [orthPart,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y x,real_inner_self_eq_norm_sq]
  field_simp;ring

end SpherePowers
end


section
open Matrix Filter Topology
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers

def firstEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|i) <;> rfl
  right_inv := by intro i;exact Fin.cases rfl (fun _ => rfl) i

lemma perm_positions {α : Type*} {l r : List α} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, r.get (e i)=l.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | @cons a l r h ih =>
    obtain ⟨e,he⟩ := ih
    let f := (firstEquiv l.length).symm.trans ((Equiv.sumCongr (Equiv.refl Unit) e).trans (firstEquiv r.length))
    refine ⟨f,fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · rfl
    · exact he j
  | swap a b l =>
    let f : Fin (l.length+2) ≃ Fin (l.length+2) := Equiv.swap 0 1
    refine ⟨f,fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i⟩
    · simp [f]
    · simp [f]
    · have h := Equiv.swap_apply_of_ne_of_ne (a:=0) (b:=1) (x:=k.succ.succ) (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)
      simp [f,h]
  | trans a b ia ib =>
    obtain ⟨e,he⟩ := ia;obtain ⟨f,hf⟩ := ib
    exact ⟨e.trans f,fun i => (hf (e i)).trans (he i)⟩

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def regularGram (r : ℝ) {k : ℕ} (p : Fin k → E) := Matrix.gram ℝ p + r • (1:Matrix (Fin k) (Fin k) ℝ)
noncomputable def volumeList (r a : ℝ) (p : ι → E) (l : List ι) :=
  (regularGram r (fun i => p (l.get i))).det ^ a

lemma regular_apply (r : ℝ) {k : ℕ} (p : Fin k → E) (i j : Fin k) :
    regularGram r p i j = ⟪p i,p j⟫ + if i=j then r else 0 := by
  by_cases h : i=j <;> simp [regularGram,Matrix.gram_apply,Matrix.one_apply,h]

lemma regular_perm (r : ℝ) {j k : ℕ} (e : Fin j ≃ Fin k) (p : Fin k → E) :
    (regularGram r (p ∘ e)).det=(regularGram r p).det := by
  rw [←Matrix.det_submatrix_equiv_self e (regularGram r p)]
  congr 1;ext i j;simp [regular_apply,Function.comp_def,Matrix.submatrix_apply]

lemma volume_perm (r a : ℝ) (p : ι → E) {u v : List ι} (h : u.Perm v) :
    volumeList r a p u=volumeList r a p v := by
  obtain ⟨e,he⟩ := perm_positions h
  have f : (fun i => p (u.get i))=(fun j => p (v.get j)) ∘ e := funext fun i => congrArg p (he i).symm
  rw [volumeList,volumeList,f,regular_perm]

lemma regular_positive {r : ℝ} (hr : 0<r) {k : ℕ} (p : Fin k → E) : 0 < (regularGram r p).det := by
  have a := Matrix.posSemidef_gram ℝ p
  have b : (r • (1:Matrix (Fin k) (Fin k) ℝ)).PosDef := Matrix.PosDef.one.smul hr
  exact (Matrix.PosDef.posSemidef_add a b).det_pos

lemma regular_nonnegative {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (p : Fin k → E) : 0 ≤ (regularGram r p).det :=
  ((Matrix.posSemidef_gram ℝ p).add ((Matrix.PosSemidef.one (n:=Fin k)).smul hr)).det_nonneg

lemma list_cont (a : ℝ) (ha : 0 ≤ a) (p : ι → E) (l : List ι) : Continuous (fun r => volumeList r a p l) := by
  unfold volumeList regularGram
  apply (Real.continuous_rpow_const ha).comp
  apply Continuous.matrix_det
  fun_prop

noncomputable def raised (r : ℝ) (x : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x,Real.sqrt r)
noncomputable def horizontal (x : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x,0)
noncomputable def projected (r : ℝ) (x y : E) := orthPart (raised r x) (horizontal y)

lemma raised_norm {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖raised r x‖^2=‖x‖^2+r := by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪x,x⟫+⟪Real.sqrt r,Real.sqrt r⟫=_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp [Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr]

lemma projected_inner {r : ℝ} (hr : 0<r) (x y z : E) :
    ⟪projected r x y,projected r x z⟫=⟪y,z⟫-⟪x,y⟫*⟪x,z⟫/(‖x‖^2+r) := by
  have nz : raised r x≠0 := by
    intro h;have a := raised_norm hr.le x;rw [h,norm_zero,zero_pow (by decide)] at a;nlinarith [sq_nonneg ‖x‖]
  rw [projected,projected,inner_orth nz,raised_norm hr.le]
  change (⟪y,z⟫+⟪(0:ℝ),0⟫)-(⟪x,y⟫+⟪Real.sqrt r,(0:ℝ)⟫)*(⟪x,z⟫+⟪Real.sqrt r,(0:ℝ)⟫)/_=_
  simp

end VolumeSlots
end


section
open Matrix
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers TriangleArea
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma regular_cons {r : ℝ} (hr : 0<r) {k : ℕ} (x : E) (p : Fin k → E) :
    (regularGram r (Fin.cons x p)).det=(‖x‖^2+r)*(regularGram r (fun j => projected r x (p j))).det := by
  classical
  let d := ‖x‖^2+r
  have dn : d≠0 := (show 0<d by dsimp [d];positivity).ne'
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => d
  let B : Matrix Unit (Fin k) ℝ := Matrix.of fun _ j => ⟪x,p j⟫
  let C : Matrix (Fin k) Unit ℝ := Matrix.of fun i _ => ⟪p i,x⟫
  let D := regularGram r p
  let AI : Matrix Unit Unit ℝ := Matrix.of fun _ _ => d⁻¹
  letI : Invertible A := {
    invOf := AI
    invOf_mul_self := by ext i j;simp [A,AI,Matrix.mul_apply,dn,Matrix.one_apply]
    mul_invOf_self := by ext i j;simp [A,AI,Matrix.mul_apply,dn,Matrix.one_apply] }
  let e := firstEquiv k
  have block : (regularGram r (Fin.cons x p)).submatrix e e=Matrix.fromBlocks A B C D := by
    ext i j
    rcases i with u|i <;> rcases j with w|j
    · change regularGram r (Fin.cons x p) 0 0=d
      simp [regular_apply,d,real_inner_self_eq_norm_sq]
    · change regularGram r (Fin.cons x p) 0 j.succ=⟪x,p j⟫
      simp [regular_apply,Ne.symm (Fin.succ_ne_zero j)]
    · change regularGram r (Fin.cons x p) i.succ 0=⟪p i,x⟫
      simp [regular_apply]
    · change regularGram r (Fin.cons x p) i.succ j.succ=regularGram r p i j
      simp [regular_apply]
  rw [←Matrix.det_submatrix_equiv_self e,block,Matrix.det_fromBlocks₁₁,Matrix.det_unique]
  change d*_ = d*_
  congr 1
  apply congrArg Matrix.det
  ext i j
  change D i j-(C*AI*B) i j=_
  simp only [D,regular_apply,projected_inner hr,Matrix.mul_apply,Finset.univ_unique,
    Finset.sum_singleton,C,AI,B,Matrix.of_apply]
  rw [real_inner_comm (p i) x]
  dsimp [d];ring

lemma volume_cons {r : ℝ} (hr : 0<r) (a : ℝ) (p : ι → E) (i : ι) (l : List ι) :
    volumeList r a p (i::l)=(‖p i‖^2+r)^a * volumeList r a (fun j => projected r (p i) (p j)) l := by
  have eq : (fun j => p ((i::l).get j))=Fin.cons (p i) (fun j => p (l.get j)) := by
    funext j;exact Fin.cases rfl (fun _ => rfl) j
  rw [volumeList,eq,regular_cons hr,Real.mul_rpow (by positivity) (regular_nonnegative hr.le _)]
  rfl

lemma volume_two (r a : ℝ) (p : ι → E) (i j : ι) :
    volumeList r a p [i,j]=((‖p i‖^2+r)*(‖p j‖^2+r)-⟪p i,p j⟫^2)^a := by
  unfold volumeList
  rw [Matrix.det_fin_two]
  simp only [regular_apply]
  change ((⟪p i,p i⟫+(if (0:Fin 2)=0 then r else 0))*(⟪p j,p j⟫+(if (1:Fin 2)=1 then r else 0))-
    (⟪p i,p j⟫+(if (0:Fin 2)=1 then r else 0))*(⟪p j,p i⟫+(if (1:Fin 2)=0 then r else 0)))^a=_
  simp [real_inner_self_eq_norm_sq,real_inner_comm (p j) (p i),sq]

noncomputable def factor (r : ℝ) (x : E) := ‖x‖^2+r
noncomputable def normalized (r : ℝ) (x : E) := (Real.sqrt (factor r x))⁻¹ • x

lemma norm_normalized {r : ℝ} (hr : 0<r) (x : E) : ‖normalized r x‖ ≤ 1 := by
  have hp : 0<factor r x := by unfold factor;positivity
  have rt := Real.sqrt_pos.mpr hp
  unfold normalized
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rt),inv_mul_le_iff₀ rt, mul_one]
  apply Real.le_sqrt_of_sq_le
  unfold factor;linarith

lemma two_factor {r : ℝ} (hr : 0<r) (a : ℝ) (p : ι → E) (i j : ι) :
    volumeList r a p [i,j]=(factor r (p i))^a*(factor r (p j))^a*
      (1-⟪normalized r (p i),normalized r (p j)⟫^2)^a := by
  have di : 0<factor r (p i) := by unfold factor;positivity
  have dj : 0<factor r (p j) := by unfold factor;positivity
  have ni := norm_normalized hr (p i)
  have nj := norm_normalized hr (p j)
  have b := (abs_real_inner_le_norm (normalized r (p i)) (normalized r (p j))).trans
    (mul_le_mul ni nj (norm_nonneg _) zero_le_one)
  have bb : 0 ≤ 1-⟪normalized r (p i),normalized r (p j)⟫^2 := by
    rw [one_mul,abs_le] at b
    nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (show 0 ≤ ⟪normalized r (p i),normalized r (p j)⟫+1 by linarith [b.1])]
  rw [volume_two,←Real.mul_rpow di.le dj.le,←Real.mul_rpow (mul_nonneg di.le dj.le) bb]
  apply congrArg (fun t : ℝ => t^a)
  change factor r (p i)*factor r (p j)-_=_
  simp only [normalized,real_inner_smul_left,real_inner_smul_right,mul_pow,inv_pow,Real.sq_sqrt di.le,Real.sq_sqrt dj.le]
  field_simp

end VolumeSlots
end


section
open Matrix Filter Topology
namespace VolumeSlots
open TriangleArea
variable {ι : Type} [Fintype ι]
abbrev W (ι : Type) := ι → ℝ
abbrev Tensor (ι : Type) := List ι → ℝ
def Sym (T : Tensor ι) := ∀ {u v : List ι}, u.Perm v → T u=T v
noncomputable def contract (T : Tensor ι) : List (W ι) → Tensor ι
  | [], u => T u
  | w::ws, u => ∑ i, w i*contract T ws (i::u)

lemma contract_sym {T : Tensor ι} (h : Sym T) (w : List (W ι)) : Sym (contract T w) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    intro u v hu
    exact Finset.sum_congr rfl (fun i _ => congrArg (a i * ·) (ih (hu.cons i)))

lemma contract_congr {T R : Tensor ι} (h : ∀ l, T l=R l) (w : List (W ι)) (u : List ι) :
    contract T w u=contract R w u := by rw [funext h]

lemma contract_scale (c : ℝ) (T : Tensor ι) (w : List (W ι)) (u : List ι) :
    contract (fun l => c*T l) w u=c*contract T w u := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    simp only [contract,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring

lemma contract_cons {T : Tensor ι} (h : Sym T) (w : List (W ι)) (i : ι) (u : List ι) :
    contract T w (i::u)=contract (fun l => T (i::l)) w u := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    apply Finset.sum_congr rfl;intro j _
    apply congrArg (a j * ·)
    exact ((contract_sym h w) (List.Perm.swap _ _ _)).trans (ih (j::u))

lemma contract_slots {T : Tensor ι} (h : Sym T) {a b : List (W ι)} (ab : a.Perm b) (u : List ι) :
    contract T a u=contract T b u := by
  induction ab generalizing u with
  | nil => rfl
  | cons w _ ih => exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (ih _)
  | swap a b w =>
    simp only [contract,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [(contract_sym h w) (List.Perm.swap j i u)]
    ring
  | trans _ _ ih jh => exact (ih u).trans (jh u)

lemma contract_pos [Nonempty ι] {T : Tensor ι} (hp : ∀ u, 0 < T u) (w : List (W ι))
    (hw : ∀ a ∈ w, ∀ i, 0 < a i) (u : List ι) : 0 < contract T w u := by
  induction w generalizing u with
  | nil => exact hp u
  | cons a w ih =>
    exact Finset.sum_pos (fun i _ => mul_pos (hw a (by simp) i)
      (ih (fun b hb => hw b (by simp [hb])) (i::u))) Finset.univ_nonempty

noncomputable def pairMatrix (T : Tensor ι) (w : List (W ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => contract T w [i,j]

lemma eval_form {T : Tensor ι} (h : Sym T) (w : List (W ι)) (a b : W ι) :
    contract T (a::b::w) []=form (pairMatrix T w) a b := by
  simp only [contract,form,Finset.mul_sum,pairMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [(contract_sym h w) (List.Perm.swap i j [])]
  ring

def Reverse (A : Matrix ι ι ℝ) := ∀ (w v : W ι), (∀ i, 0<w i) →
  form A v v*form A w w ≤ (form A v w)^2

lemma reverse_scale (c : ℝ) {A : Matrix ι ι ℝ} (h : Reverse A) : Reverse (c • A) := by
  intro w v pw
  have sc (a b : W ι) : form (c • A) a b=c*form A a b := by
    rw [form_eq,form_eq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [sc,sc,sc]
  nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (h w v pw))]

/-- A positive cubic tensor whose slices have the reverse Cauchy property preserves
that property after contraction with any strictly positive weight. -/
lemma contract_reverse [Nonempty ι] (T : ι → ι → ι → ℝ) (cyc : ∀ i j k, T k i j=T i j k)
    (sw : ∀ i j k, T i j k=T i k j) (pos : ∀ i j k, 0<T i j k)
    (localR : ∀ i, Reverse (slice T i)) (a : W ι) (pa : ∀ i, 0<a i) : Reverse (mix T a) := by
  classical
  by_cases nt : Nontrivial ι
  · letI := nt
    let A := mix T a
    have nn (i j) : 0<A i j := Finset.sum_pos (fun k _ => mul_pos (pa k) (pos k i j)) Finset.univ_nonempty
    have sy (i j) : A i j=A j i := Finset.sum_congr rfl (fun k _ => congrArg (a k * ·) (sw k i j))
    have base (v : W ι) : form A v v * form A a a ≤ (form A v a)^2 := by
      simp only [A,mix_form]
      exact cubic_reverse cyc sw (fun i j k => (pos i j k).le) (fun i j _ => ⟨i,pos i i j⟩)
        (fun i => exists_ne i |>.imp fun j h => h.symm)
        (fun i x px v => localR i x v px) a v (fun i => (pa i).le)
    have positive (w v : W ι) (pw : ∀ i, 0<w i) (pv : ∀ i, 0<v i) : 0 < form A w v :=
      Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => mul_pos (mul_pos (pw i) (nn i j)) (pv j)) Finset.univ_nonempty)
        Finset.univ_nonempty
    have neg (z : W ι) (hz : (A *ᵥ a) ⬝ᵥ z=0) : form A z z ≤ 0 := by
      have h := base z
      rw [dotProduct_comm,←form_eq] at hz
      rw [hz,zero_pow (by decide)] at h
      exact nonpos_of_mul_nonpos_left h (positive a a pa pa)
    intro w v pw
    apply reverse_of_hyperplane sy neg _ (positive w w pw pw).le
    rw [dotProduct_comm,←form_eq];exact (positive w a pw pa).ne'
  · letI : Subsingleton ι := not_nontrivial_iff_subsingleton.mp nt
    letI : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    intro w v _
    simp [form,Finset.univ_unique];ring_nf;exact le_rfl

end VolumeSlots
end


section
open Matrix
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers TriangleArea
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma reverse_two {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (h1 : a ≤ 1) (p : ι → E) :
    Reverse (pairMatrix (volumeList r a p) []) := by
  classical
  let A := pairMatrix (volumeList r a p) []
  let d := fun i => (factor r (p i))^a
  have dp (i) : 0 < d i := Real.rpow_pos_of_pos (by unfold factor;positivity) _
  let f := fun i => normalized r (p i)
  let G := Matrix.gram ℝ f
  let Q := G.hadamard G
  have psd := Matrix.posSemidef_gram ℝ f
  have pq : Q.PosSemidef := psd.hadamard psd
  have qr (i j) : Q i j=⟪f i,f j⟫^2 := by rw [sq];rfl
  have bd (i j) : 0 ≤ Q i j ∧ Q i j ≤ 1 := by
    rw [qr]
    have t := mul_le_mul (norm_normalized hr (p i)) (norm_normalized hr (p j)) (norm_nonneg _) zero_le_one
    have b := abs_le.mp ((abs_real_inner_le_norm (f i) (f j)).trans (by simpa [f] using t))
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (show 0 ≤ ⟪f i,f j⟫+1 by linarith [b.1])]⟩
  let K := Matrix.of (fun i j => 1-(1-Q i j)^a)
  have sy (i j) : A i j=A j i := volume_perm r a p (List.Perm.swap _ _ [])
  have neg (v : W ι) (hz : d ⬝ᵥ v=0) : form A v v ≤ 0 := by
    let w := fun i => d i*v i
    have pos := form_nonneg (power_complement ha h1 pq bd) w
    have eq : form A v v+form K w w=(∑ i,w i)*(∑ j,w j) := by
      unfold form
      rw [←Finset.sum_add_distrib,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro i _
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _
      change v i*volumeList r a p [i,j]*v j+(d i*v i)*(1-(1-Q i j)^a)*(d j*v j)=_
      rw [two_factor hr,qr]
      dsimp [w,d,f];ring
    change 0 ≤ form K w w at pos
    change (∑ i,w i)=0 at hz
    rw [hz,zero_mul] at eq;linarith
  intro w v hw
  apply reverse_of_hyperplane sy neg
  · exact (Finset.sum_pos (fun i _ => mul_pos (dp i) (hw i)) Finset.univ_nonempty).ne'
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i).le (Real.rpow_nonneg (regular_nonnegative hr.le _) _)) (hw j).le

theorem regular_AF {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (h1 : a ≤ 1)
    (ws : List (W ι)) (hw : ∀ w ∈ ws, ∀ i, 0 < w i) :
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : ι → F),
      Reverse (pairMatrix (volumeList r a p) ws) := by
  induction ws with
  | nil => intro F _ _ p;exact reverse_two hr ha h1 p
  | cons w ws ih =>
    intro F _ _ p
    let T := volumeList r a p
    have sy : Sym T := fun h => volume_perm r a p h
    have pw := hw w (by simp)
    have pws : ∀ v ∈ ws, ∀ i, 0 < v i := fun v hv => hw v (by simp [hv])
    let H := fun i j k => contract T ws [i,j,k]
    have cyc (i j k) : H k i j=H i j k :=
      contract_sym sy ws (((List.Perm.swap i k [j]).trans ((List.Perm.swap j k []).cons i)))
    have sw (i j k) : H i j k=H i k j := contract_sym sy ws ((List.Perm.swap k j []).cons i)
    have pos (i j k) : 0 < H i j k := contract_pos (fun _ => Real.rpow_pos_of_pos (regular_positive hr _) _) ws pws _
    have sr (i) : Reverse (slice H i) := by
      let R := volumeList r a (fun j => projected r (p i) (p j))
      let c := (‖p i‖^2+r)^a
      have eq : slice H i=c • pairMatrix R ws := by
        ext j k
        change contract T ws (i::[j,k])=c*contract R ws [j,k]
        rw [contract_cons sy,contract_congr (volume_cons hr a p i),contract_scale]
      rw [eq]
      exact reverse_scale c (ih pws _)
    exact contract_reverse H cyc sw pos sr w pw

end VolumeSlots
end


section
open Matrix Filter Topology
namespace VolumeSlots
open TriangleArea
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def moment (T : Tensor ι) (v w : W ι) (j k : ℕ) :=
  contract T (List.replicate j v ++ List.replicate k w) []

lemma mixed_logconcave {T : Tensor ι} (sy : Sym T) (v w : W ι) (j k : ℕ)
    (rev : Reverse (pairMatrix T (List.replicate j v ++ List.replicate k w))) (pw : ∀ i, 0 < w i) :
    moment T v w (j+2) k * moment T v w j (k+2) ≤ (moment T v w (j+1) (k+1))^2 := by
  let L := List.replicate j v ++ List.replicate k w
  have hvv : moment T v w (j+2) k=form (pairMatrix T L) v v := by
    rw [←eval_form sy];simp [moment,L,List.replicate_succ]
  have hww : moment T v w j (k+2)=form (pairMatrix T L) w w := by
    rw [←eval_form sy];unfold moment
    simp only [List.replicate_succ]
    apply contract_slots sy
    exact List.perm_middle.trans (List.perm_middle.cons w)
  have hvw : moment T v w (j+1) (k+1)=form (pairMatrix T L) v w := by
    rw [←eval_form sy];unfold moment
    simp only [List.replicate_succ,List.cons_append]
    exact contract_slots sy (List.perm_middle.cons v) _
  rw [hvv,hww,hvw];exact rev w v pw

lemma supporting_scalar (n : ℕ) (f : ℕ → ℝ) (pos : ∀ j ≤ n+1, 0 < f j)
    (lc : ∀ j < n, f (j+2)*f j ≤ f (j+1)^2) : f (n+1)*f 0^n ≤ f 1^(n+1) := by
  have ratio (j : ℕ) (hj : j ≤ n) : f (j+1)/f j ≤ f 1/f 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      apply le_trans _ (ih (by omega))
      rw [div_le_div_iff₀ (pos (j+1) (by omega)) (pos j (by omega))]
      simpa [sq] using lc j (by omega)
  have bound (j : ℕ) (hj : j ≤ n) : f (j+1)*f 0^j ≤ f 1^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := (div_le_div_iff₀ (pos (j+1) (by omega)) (pos 0 (by omega))).mp (ratio (j+1) hj)
      calc
        _ = (f (j+2)*f 0)*f 0^j := by ring
        _ ≤ (f 1*f (j+1))*f 0^j := mul_le_mul_of_nonneg_right step (pow_nonneg (pos 0 (by omega)).le _)
        _ = f 1*(f (j+1)*f 0^j) := by ring
        _ ≤ f 1*f 1^(j+1) := mul_le_mul_of_nonneg_left (ih (by omega)) (pos 1 (by omega)).le
        _ = _ := by ring
  exact bound n le_rfl

theorem regular_supporting {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (h1 : a ≤ 1)
    (p : ι → E) (v w : W ι) (pv : ∀ i, 0 < v i) (pw : ∀ i, 0 < w i) (n : ℕ) :
    moment (volumeList r a p) v w (n+1) 0 * moment (volumeList r a p) v w 0 (n+1)^n ≤
      moment (volumeList r a p) v w 1 n^(n+1) := by
  let T := volumeList r a p
  let f := fun j => moment T v w j (n+1-j)
  have pwl (j k) : ∀ b ∈ List.replicate j v ++ List.replicate k w, ∀ i, 0 < b i := by
    intro b hb
    rcases List.mem_append.mp hb with hv|hw
    · simpa [(List.eq_of_mem_replicate hv)] using pv
    · simpa [(List.eq_of_mem_replicate hw)] using pw
  have fp (j) (_ : j ≤ n+1) : 0 < f j :=
    contract_pos (T:=T) (fun _ => Real.rpow_pos_of_pos (regular_positive hr _) _) _ (pwl j (n+1-j)) _
  have lc (j) (hj : j < n) : f (j+2)*f j ≤ f (j+1)^2 := by
    let k := n-1-j
    have h := mixed_logconcave (T:=T) (fun h => volume_perm _ _ _ h) v w j k
      (regular_AF hr ha h1 _ (pwl j k) p) pw
    simpa only [f,show n+1-(j+2)=k by dsimp [k];omega,
      show n+1-j=k+2 by dsimp [k];omega,show n+1-(j+1)=k+1 by dsimp [k];omega] using h
  simpa [f,T] using supporting_scalar n f fp lc

lemma contract_cont {T : ℝ → Tensor ι} (hT : ∀ u, Continuous (fun t => T t u))
    (ws : List (W ι)) (u : List ι) :
    Continuous (fun t => contract (T t) (ws.map (fun w i => w i+t)) u) := by
  induction ws generalizing u with
  | nil => exact hT u
  | cons a ws ih =>
    simp only [List.map_cons,contract]
    exact continuous_finsetSum _ fun i _ => (continuous_const.add continuous_id).mul (ih (i::u))

lemma moment_cont {a : ℝ} (ha : 0 ≤ a) (p : ι → E) (v w : W ι) (j k : ℕ) :
    Continuous (fun t => moment (volumeList t a p) (fun i => v i+t) (fun i => w i+t) j k) := by
  simpa [moment,List.map_replicate] using contract_cont (fun u => list_cont a ha p u)
    (List.replicate j v ++ List.replicate k w) []

theorem finite_supporting {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (p : ι → E)
    (v w : W ι) (pv : ∀ i, 0 ≤ v i) (pw : ∀ i, 0 ≤ w i) (n : ℕ) :
    moment (volumeList 0 a p) v w (n+1) 0 * moment (volumeList 0 a p) v w 0 (n+1)^n ≤
      moment (volumeList 0 a p) v w 1 n^(n+1) := by
  have h := le_of_tendsto_of_tendsto
    (((moment_cont ha.le p v w (n+1) 0).mul ((moment_cont ha.le p v w 0 (n+1)).pow n)).continuousWithinAt
      (s:=Set.Ioi 0) (x:=0))
    (((moment_cont ha.le p v w 1 n).pow (n+1)).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => regular_supporting ht ha h1 p
      (fun i => v i+t) (fun i => w i+t) (fun i => add_pos_of_nonneg_of_pos (pv i) ht)
      (fun i => add_pos_of_nonneg_of_pos (pw i) ht) n))
  simpa only [Pi.mul_apply,Pi.pow_apply,add_zero] using h
end VolumeSlots
end


section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace VolumeSlots
open CompactMixed
variable {ι : Type} [Fintype ι]

noncomputable def discrete {k : ℕ} (w : Fin k → W ι) (K : (Fin k → ι) → ℝ) :=
  ∑ z : Fin k → ι, (∏ j, w j (z j))*K z

lemma contract_discrete {k : ℕ} (w : Fin k → W ι) (T : Tensor ι) (sy : Sym T) :
    contract T (List.ofFn w) []=discrete w (fun z => T (List.ofFn z)) := by
  classical
  induction k generalizing T with
  | zero => simp [discrete,List.ofFn_zero,contract,Finset.univ_unique]
  | succ k ih =>
    rw [List.ofFn_succ]
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
    let F := fun z : Fin (k+1) → ι => (∏ j, w j (z j))*T (List.ofFn z)
    change (∑ i, w 0 i*contract T _ [i])=∑ z,F z
    rw [←e.sum_comp F,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro i _
    rw [contract_cons sy,ih (fun j => w j.succ) (fun l => T (i::l)) (fun h => sy (h.cons i))]
    unfold discrete
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro z _
    change _=(∏ j,w j (Fin.cons (α:=fun _ => ι) i z j))*T (List.ofFn (Fin.cons (α:=fun _ => ι) i z))
    rw [Fin.prod_univ_succ,List.ofFn_succ]
    simp [mul_assoc]

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
abbrev PiKernel (k : ℕ) (X : Type) [TopologicalSpace X] := C(Fin k → X,ℝ)
noncomputable def piMix {k : ℕ} (K : PiKernel k X) (q : X → X) (μ : Fin k → Measure X) :=
  ∫ z, K (q ∘ z) ∂Measure.pi μ

lemma pi_quant {k : ℕ} (q : SimpleFunc X X) (μ : Fin k → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (K : PiKernel k X) : piMix K q μ=discrete (fun j => wgt q (μ j)) (fun z => K (fun j => (z j).val)) := by
  classical
  let cell := fun (z : Fin k → q.range) => Set.univ.pi (fun j => q ⁻¹' {(z j).val})
  have hm z : MeasurableSet (cell z) := MeasurableSet.univ_pi (fun j => q.measurableSet_fiber _)
  have rep (z : Fin k → X) : K (q ∘ z)=∑ f : Fin k → q.range, (cell f).indicator (fun _ => K (fun j => (f j).val)) z := by
    let a := fun j => (⟨q (z j),q.mem_range_self _⟩ : q.range)
    have eq (f : Fin k → q.range) : z ∈ cell f ↔ f=a := by
      simp only [cell,Set.mem_univ_pi,Set.mem_preimage,Set.mem_singleton_iff]
      constructor
      · intro h;exact funext (fun j => Subtype.ext (h j).symm)
      · rintro rfl;exact fun _ => rfl
    rw [Finset.sum_eq_single a]
    · rw [Set.indicator_of_mem ((eq a).mpr rfl)];rfl
    · intro b _ ne;exact Set.indicator_of_notMem (fun h => ne ((eq _).mp h)) _ 
    · simp
  unfold piMix discrete
  simp_rw [rep]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl;intro z _
    rw [integral_indicator (hm _),setIntegral_const]
    simp only [cell,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,smul_eq_mul,wgt]
  · intro z _;exact (integrable_const _).indicator (hm z)

lemma pi_quant_tendsto {k : ℕ} (K : PiKernel k X) (μ : Fin k → Measure X) [∀ j, IsFiniteMeasure (μ j)] :
    Tendsto (fun n => piMix K (quantize n) μ) atTop (𝓝 (piMix K id μ)) := by
  unfold piMix
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖K‖)
  · intro n;apply Measurable.aestronglyMeasurable
    exact K.continuous.measurable.comp (measurable_pi_iff.mpr fun j => (quantize n).measurable.comp (measurable_pi_apply j))
  · exact integrable_const _
  · intro n;exact ae_of_all _ (fun p => K.norm_coe_le_norm _)
  · apply ae_of_all;intro p
    exact (K.continuous.tendsto p).comp (tendsto_pi_nhds.mpr (fun j => quantize_tendsto (p j)))

end VolumeSlots
end


section
open MeasureTheory Filter Topology Set Matrix
namespace VolumeSlots
open CompactMixed SpherePowers
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

def tagged {α : Type} {n : ℕ} (v w : α) : Fin (n+1) → α := Fin.cons v fun _ => w
lemma tag_map {α β : Type} {n : ℕ} (h : α → β) (v w : α) :
    (fun j : Fin (n+1) => h (tagged v w j))=tagged (h v) (h w) :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

def FiniteSupport {n : ℕ} (K : PiKernel (n+1) X) := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → X) (v w : W ι), (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) →
    let F := fun z : Fin (n+1) → ι => K (p ∘ z)
    discrete (fun _ => v) F*discrete (fun _ => w) F^n ≤ discrete (tagged v w) F^(n+1)

noncomputable def frameEnergy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (a : ℝ) (p : Fin k → E) := (Matrix.gram ℝ p).det ^ a

lemma list_ofFn_energy {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (a : ℝ) (p : ι → E) (z : Fin k → ι) :
    volumeList 0 a p (List.ofFn z)=frameEnergy a (p ∘ z) := by
  let e : Fin (List.ofFn z).length ≃ Fin k := finCongr List.length_ofFn
  have eq : (fun i => p ((List.ofFn z).get i))=(p ∘ z) ∘ e := funext fun i => congrArg p (List.get_ofFn z i)
  rw [volumeList,eq,regular_perm]
  simp [frameEnergy,regularGram]

lemma frame_continuous {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) : Continuous (frameEnergy (E:=E) (k:=k) a) := by
  unfold frameEnergy
  apply (Real.continuous_rpow_const ha).comp
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => by simp only [Matrix.gram_apply];fun_prop

noncomputable def frameMap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (p : C(X,E)) : PiKernel k X :=
  ⟨fun z => frameEnergy a (p ∘ z),(frame_continuous ha).comp (continuous_pi fun j => p.continuous.comp (continuous_apply j))⟩

lemma frame_support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {a : ℝ}
    (ha : 0 < a) (h1 : a ≤ 1) (p : C(X,E)) : FiniteSupport (frameMap (k:=n+1) ha.le p) := by
  intro ι _ _ f v w pv pw
  let T := volumeList 0 a (p ∘ f)
  have sy : Sym T := fun h => volume_perm _ _ _ h
  let F := fun z : Fin (n+1) → ι => frameEnergy a ((p ∘ f) ∘ z)
  have conv (g : Fin (n+1) → W ι) : discrete g F=contract T (List.ofFn g) [] := by
    rw [contract_discrete g T sy]
    simp only [T,list_ofFn_energy,F]
  change discrete (fun _ => v) F*discrete (fun _ => w) F^n ≤ discrete (tagged v w) F^(n+1)
  rw [conv,conv,conv]
  simp only [List.ofFn_const,tagged,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_const]
  simpa [moment,T,List.replicate_one,List.replicate_succ] using finite_supporting ha h1 (p ∘ f) v w pv pw n

instance tagged_finite {n : ℕ} (μ σ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    ∀ i : Fin (n+1), IsFiniteMeasure (tagged μ σ i) :=
  fun i => Fin.cases (inferInstanceAs (IsFiniteMeasure μ)) (fun _ => inferInstanceAs (IsFiniteMeasure σ)) i

theorem measure_support {n : ℕ} (K : PiKernel (n+1) X) (fin : FiniteSupport K) (μ σ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] : piMix K id (fun _ => μ)*piMix K id (fun _ => σ)^n ≤
      piMix K id (tagged μ σ)^(n+1) := by
  apply le_of_tendsto_of_tendsto ((pi_quant_tendsto K (fun _ => μ)).mul ((pi_quant_tendsto K (fun _ => σ)).pow n))
    ((pi_quant_tendsto K (tagged μ σ)).pow (n+1))
  apply Eventually.of_forall;intro j
  let q : SimpleFunc X X := quantize j
  let : Nonempty q.range := ⟨⟨_,q.mem_range_self (Classical.arbitrary X)⟩⟩
  change piMix K q _ * piMix K q _ ^ n ≤ piMix K q _ ^ (n+1)
  simp only [pi_quant,tag_map]
  exact fin Subtype.val (wgt q μ) (wgt q σ) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
end VolumeSlots
end


section
open MeasureTheory Filter Topology Matrix
namespace VolumeSlots
open CompactMixed SpherePowers
variable {d n : ℕ} [NeZero d]

lemma mixed_split {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K : PiKernel (n+1) X) (μ σ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    piMix K id (tagged μ σ) = ∫ x, ∫ z, K (Fin.cons (α:=fun _ => X) x z) ∂Measure.pi (fun _ : Fin n => σ) ∂μ := by
  let G := fun z : X × (Fin n → X) => K (Fin.cons (α:=fun _ => X) z.1 z.2)
  have hG : Continuous G := K.continuous.comp (continuous_pi (fun i => Fin.cases continuous_fst
    (fun j => (continuous_apply j).comp continuous_snd) i))
  have eq : piMix K id (tagged μ σ)=∫ z, G z ∂μ.prod (Measure.pi (fun _ : Fin n => σ)) := by
    unfold piMix
    rw [←((measurePreserving_piFinSuccAbove (tagged (n:=n) μ σ) 0).symm).integral_comp']
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,tagged,G]
  rw [eq,integral_prod _ (Integrable.of_bound hG.aestronglyMeasurable ‖K‖ (ae_of_all _ (fun _ => K.norm_coe_le_norm _)))]

theorem sphere_max {K : PiKernel (n+1) (S d)} (fin : FiniteSupport K)
    (nn : ∀ z, 0 ≤ K z) (inv : ∀ (e : V d ≃ₗᵢ[ℝ] V d) (z : Fin (n+1) → S d), K ((rot e) ∘ z)=K z)
    (μ : Measure (S d)) [IsProbabilityMeasure μ] :
    piMix K id (fun _ => μ) ≤ piMix K id (fun _ => surface d) := by
  let σ := surface d
  let ν := Measure.pi (fun _ : Fin n => σ)
  let pot := fun x : S d => ∫ z, K (Fin.cons (α:=fun _ => S d) x z) ∂ν
  have flat (x y : S d) : pot x=pot y := by
    let e : V d ≃ₗᵢ[ℝ] V d := (ℝ ∙ ((x:V d)-(y:V d)))ᗮ.reflection
    have he : rot e x=y := Subtype.ext (Submodule.reflection_sub ((unit x).trans (unit y).symm))
    let R := Homeomorph.piCongrRight (fun _ : Fin n => rot e)
    have mp : MeasurePreserving R ν ν := measurePreserving_pi _ _ (fun _ => rot_invariant e)
    dsimp only [pot]
    rw [←mp.integral_comp R.measurableEmbedding (fun z => K (Fin.cons (α:=fun _ => S d) y z))]
    apply integral_congr_ae (ae_of_all _ _);intro z
    have eq : Fin.cons (α:=fun _ => S d) y (R z)=(rot e) ∘ (Fin.cons (α:=fun _ => S d) x z) :=
      funext (fun i => Fin.cases he.symm (fun _ => rfl) i)
    rw [eq,inv]
  have constantMix (τ : Measure (S d)) [IsProbabilityMeasure τ] :
      piMix K id (tagged τ σ)=pot (Classical.arbitrary (S d)) := by
    rw [mixed_split]
    change (∫ x, pot x ∂τ)=_
    simp_rw [flat _ (Classical.arbitrary (S d))];simp
  have tag : (tagged (n:=n) σ σ)=(fun _ => σ) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  have mk := (constantMix μ).trans (constantMix σ).symm
  rw [tag] at mk
  by_cases nz : ∃ z, 0 < K z
  · obtain ⟨z,hz⟩ := nz
    letI : Measure.IsOpenPosMeasure σ := surface_open
    letI : Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin (n+1) => σ)) := Measure.pi.isOpenPosMeasure _
    have pos : 0 < piMix K id (fun _ => σ) := 
      integral_pos_of_integrable_nonneg_nonzero K.continuous
        (Integrable.of_bound K.continuous.aestronglyMeasurable ‖K‖ (ae_of_all _ K.norm_coe_le_norm))
        nn hz.ne'
    have h := measure_support K fin μ σ
    rw [mk,pow_succ] at h
    apply le_of_mul_le_mul_right _ (pow_pos pos n)
    calc
      _ ≤ _ := h
      _ = _ := mul_comm _ _
  · push Not at nz
    have zero (z) : K z=0 := le_antisymm (nz z) (nn z)
    simp [piMix,zero]

end VolumeSlots
end


section
open Matrix Filter Topology
open scoped RealInnerProductSpace
namespace VolumeSlots
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

noncomputable def crossGram (p q : Fin (n+1) → E) := Matrix.of (fun i j => ⟪p i,q j⟫)
noncomputable def baseDiff (p : Fin (n+1) → E) : Fin (n+1) → E := Fin.cons (p 0) (fun j => p j.succ-p 0)

lemma cross_shift (p q : Fin (n+1) → E) : (crossGram (baseDiff p) q).det=(crossGram p q).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ => (-1:ℝ)) 0 rfl
  intro i j
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [crossGram,baseDiff]
  · simp [crossGram,baseDiff,inner_sub_left];ring

lemma det_shift (p : Fin (n+1) → E) : (Matrix.gram ℝ (baseDiff p)).det=(Matrix.gram ℝ p).det := by
  have tr (v w : Fin (n+1) → E) : (crossGram v w)ᵀ=crossGram w v := by
    ext i j;exact real_inner_comm _ _
  change (crossGram (baseDiff p) (baseDiff p)).det=(crossGram p p).det
  rw [cross_shift,←Matrix.det_transpose (crossGram p (baseDiff p)),tr,cross_shift]

lemma det_scaled (t : ℝ) (p : Fin (n+1) → E) :
    (Matrix.gram ℝ (fun i => (Fin.cons (α:=fun _ => ℝ) t (fun _ => 1) i) • p i)).det=t^2*(Matrix.gram ℝ p).det := by
  classical
  let d : Fin (n+1) → ℝ := Fin.cons t fun _ => 1
  let D := Matrix.diagonal d
  have eq : Matrix.gram ℝ (fun i => d i • p i)=D*(Matrix.gram ℝ p)*D := by
    ext i j
    simp [D,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  change (Matrix.gram ℝ (fun i => d i • p i)).det=_
  rw [eq,Matrix.det_mul,Matrix.det_mul]
  have hd : D.det=t := by simp [D,Matrix.det_diagonal,d,Fin.prod_univ_succ]
  rw [hd];ring

noncomputable def liftVec (h : ℝ) (x : E) := WithLp.toLp 2 (x,h)
noncomputable def affineRep (t : ℝ) (p : Fin (n+1) → E) : Fin (n+1) → WithLp 2 (E × ℝ) :=
  Fin.cons (liftVec 1 (t • p 0)) (fun j => liftVec 0 (p j.succ-p 0))
noncomputable def simplexEnergy (a : ℝ) (p : Fin (n+1) → E) := frameEnergy a (fun j : Fin n => p j.succ-p 0)

lemma lift_scaled {t : ℝ} (ht : t≠0) (p : Fin (n+1) → E) :
    (Matrix.gram ℝ (affineRep t p)).det=t^2*(Matrix.gram ℝ (liftVec t⁻¹ ∘ p)).det := by
  let v := liftVec t⁻¹ ∘ p
  have eq : affineRep t p=fun i => (Fin.cons (α:=fun _ => ℝ) t (fun _ => 1) i) • baseDiff v i := by
    funext i;refine Fin.cases ?_ (fun j => ?_) i
    · apply WithLp.ofLp_injective;ext <;> simp [affineRep,baseDiff,liftVec,v,ht]
    · apply WithLp.ofLp_injective;ext <;> simp [affineRep,baseDiff,liftVec,v]
  rw [eq,det_scaled,det_shift]

lemma lift_zero (p : Fin (n+1) → E) :
    (Matrix.gram ℝ (affineRep 0 p)).det=(Matrix.gram ℝ (fun j : Fin n => p j.succ-p 0)).det := by
  let A := Matrix.gram ℝ (affineRep 0 p)
  have e0 : A 0 0=1 := by
    change ⟪(0:ℝ) • p 0,0 • p 0⟫+⟪(1:ℝ),(1:ℝ)⟫=1
    simp
  have ez (j : Fin n) : A 0 j.succ=0 := by
    change ⟪(0:ℝ) • p 0,p j.succ-p 0⟫+⟪(1:ℝ),(0:ℝ)⟫=0
    simp
  have minor : A.submatrix Fin.succ Fin.succ=Matrix.gram ℝ (fun j : Fin n => p j.succ-p 0) := by
    ext i j
    change ⟪p i.succ-p 0,p j.succ-p 0⟫+⟪(0:ℝ),(0:ℝ)⟫=_
    simp [Matrix.gram_apply]
  change A.det=_
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [e0,ez,minor]

lemma affine_tendsto {a : ℝ} (ha : 0 ≤ a) (p : Fin (n+1) → E) :
    Tendsto (fun t : ℝ => (t^2)^a * frameEnergy a (liftVec t⁻¹ ∘ p)) (𝓝[>] 0) (𝓝 (simplexEnergy a p)) := by
  let G := fun t => frameEnergy a (affineRep t p)
  have cg : Continuous G := (frame_continuous ha).comp <| continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun t : ℝ => WithLp.toLp 2 (t • p 0,(1:ℝ)))
      fun_prop
    · exact continuous_const
  have eq : G 0=simplexEnergy a p := congrArg (fun x : ℝ => x^a) (lift_zero p)
  rw [←eq]
  apply cg.continuousWithinAt.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := congrArg (fun u : ℝ => u^a) (lift_scaled (ne_of_gt ht) p)
  simpa [G,frameEnergy,Real.mul_rpow (sq_nonneg t) (Matrix.posSemidef_gram ℝ _).det_nonneg] using h

end VolumeSlots
end


section
open Matrix Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers
variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma discrete_scale {k : ℕ} {ι : Type} [Fintype ι] (w : Fin k → W ι) (c : ℝ) (F : (Fin k → ι) → ℝ) :
    discrete w (fun z => c*F z)=c*discrete w F := by
  unfold discrete;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z _;ring

lemma discrete_limit {k : ℕ} {ι : Type} [Fintype ι] (w : Fin k → W ι)
    (F : ℝ → (Fin k → ι) → ℝ) (G : (Fin k → ι) → ℝ)
    (lim : ∀ z, Tendsto (fun t => F t z) (𝓝[>] 0) (𝓝 (G z))) :
    Tendsto (fun t => discrete w (F t)) (𝓝[>] 0) (𝓝 (discrete w G)) :=
  tendsto_finsetSum _ fun z _ => (lim z).const_mul _

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X]
noncomputable def simplexMap {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (p : C(X,E)) : PiKernel (n+1) X :=
  ⟨fun z => simplexEnergy a (p ∘ z),(frame_continuous ha).comp <| continuous_pi fun j =>
    (p.continuous.comp (continuous_apply j.succ)).sub (p.continuous.comp (continuous_apply 0))⟩

lemma simplex_support {n : ℕ} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (p : C(X,E)) :
    FiniteSupport (simplexMap (n:=n) ha.le p) := by
  intro ι _ _ f v w pv pw
  let G := fun z : Fin (n+1) → ι => simplexEnergy a (p ∘ f ∘ z)
  let L := fun (t : ℝ) (z : Fin (n+1) → ι) => frameEnergy a (liftVec t⁻¹ ∘ p ∘ f ∘ z)
  let F := fun t z => (t^2)^a*L t z
  have lim (z) : Tendsto (fun t => F t z) (𝓝[>] 0) (𝓝 (G z)) := affine_tendsto ha.le _
  apply le_of_tendsto_of_tendsto ((discrete_limit (fun _ => v) F G lim).mul ((discrete_limit (fun _ => w) F G lim).pow n))
    ((discrete_limit (tagged v w) F G lim).pow (n+1))
  apply Eventually.of_forall;intro t
  let P : C(X,WithLp 2 (E × ℝ)) := ⟨fun x => liftVec t⁻¹ (p x),by
    change Continuous (fun x => WithLp.toLp 2 (p x,t⁻¹));fun_prop⟩
  have h := frame_support (n:=n) ha h1 P f v w pv pw
  change discrete (fun _ => v) (L t)*discrete (fun _ => w) (L t)^n ≤ discrete (tagged v w) (L t)^(n+1) at h
  let c := (t^2)^a
  have cp : 0 ≤ c := Real.rpow_nonneg (sq_nonneg t) a
  change discrete _ (fun z => c*L t z)*discrete _ (fun z => c*L t z)^n ≤ discrete _ (fun z => c*L t z)^(n+1)
  simp only [discrete_scale,mul_pow]
  calc
    _ = c^(n+1)*(discrete (fun _ => v) (L t)*discrete (fun _ => w) (L t)^n) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg cp _)

noncomputable def parallelepipedVolume {k : ℕ} (p : Fin k → E) := Real.sqrt (Matrix.gram ℝ p).det
noncomputable def simplexVolume {n : ℕ} (p : Fin (n+1) → E) :=
  parallelepipedVolume (fun j : Fin n => p j.succ-p 0) / n.factorial

lemma volume_rpow {k : ℕ} (p : Fin k → E) (q : ℝ) : (parallelepipedVolume p)^q=frameEnergy (q/2) p := by
  unfold parallelepipedVolume frameEnergy
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Matrix.posSemidef_gram ℝ p).det_nonneg]
  congr 1;ring

lemma energy_iso {k : ℕ} (p : Fin k → E) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    frameEnergy a (e ∘ p)=frameEnergy a p := by
  have eq : Matrix.gram ℝ (e ∘ p)=Matrix.gram ℝ p := by ext i j;exact e.inner_map_map _ _
  rw [frameEnergy,eq];rfl

variable {d n : ℕ} [NeZero d]
noncomputable def inclusion (d : ℕ) : C(S d,V d) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Bilyk–Ferizović–Glazyrin–Matzke–Park–Vlasiuk sphere conjecture for
parallelepipeds. All arities and all probability measures, including atomic ones. -/
theorem parallelepiped_max (q : ℝ) (hq : 0 < q) (h2 : q ≤ 2) (μ : Measure (S d)) [IsProbabilityMeasure μ] :
    (∫ z : Fin (n+1) → S d, (parallelepipedVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => μ)) ≤
      ∫ z : Fin (n+1) → S d, (parallelepipedVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => surface d) := by
  let a := q/2
  have ha : 0 < a := by dsimp [a];linarith
  have h1 : a ≤ 1 := by dsimp [a];linarith
  let K := frameMap (k:=n+1) ha.le (inclusion d)
  have inv (e : V d ≃ₗᵢ[ℝ] V d) (z : Fin (n+1) → S d) : K (rot e ∘ z)=K z := energy_iso _ a e
  simp_rw [volume_rpow]
  exact sphere_max (K:=K) (frame_support ha h1 _) (fun z => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) inv μ

/-- The same conjecture for geometric n-simplex volumes, with the usual n! normalization. -/
theorem simplex_max (q : ℝ) (hq : 0 < q) (h2 : q ≤ 2) (μ : Measure (S d)) [IsProbabilityMeasure μ] :
    (∫ z : Fin (n+1) → S d, (simplexVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => μ)) ≤
      ∫ z : Fin (n+1) → S d, (simplexVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => surface d) := by
  let a := q/2
  have ha : 0 < a := by dsimp [a];linarith
  have h1 : a ≤ 1 := by dsimp [a];linarith
  let K := simplexMap (n:=n) ha.le (inclusion d)
  have inv (e : V d ≃ₗᵢ[ℝ] V d) (z : Fin (n+1) → S d) : K (rot e ∘ z)=K z := by
    change frameEnergy a (fun j => e (z j.succ)-e (z 0))=_
    simp only [←map_sub]
    exact energy_iso _ a e
  have main := sphere_max (K:=K) (simplex_support ha h1 _)
    (fun z => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) inv μ
  have fac : 0 ≤ (n.factorial:ℝ)^q := Real.rpow_nonneg (by positivity) _
  have eq (z : Fin (n+1) → S d) : (simplexVolume (Subtype.val ∘ z))^q=K z/(n.factorial:ℝ)^q := by
    unfold simplexVolume
    rw [Real.div_rpow (show 0 ≤ parallelepipedVolume _ by exact Real.sqrt_nonneg _) (by positivity),volume_rpow];rfl
  simp_rw [eq]
  rw [integral_div,integral_div]
  exact div_le_div_of_nonneg_right main fac

end VolumeSlots
end
/-!
## Equality argument

For any fixed positive measures in k−2 positions, the remaining two-place
form satisfies reverse Cauchy. This holds for signed finite test
combinations by a common finite approximation. For a maximizer μ and
uniform σ, let bⱼ denote the energy with j copies of μ and k−j copies of σ.
Here b₀=b₁=bₖ. If their common value is positive then every bⱼ is positive:
a nonnegative continuous one-point potential with positive μ integral also
has positive σ integral. Consecutive log-concavity now gives b₂=b₀.

Write δ=μ−σ and Q for the remaining two-place form with uniform background.
From Q(δ,σ)=Q(δ,δ)=0 and reverse Cauchy, testing arbitrary real combinations
of σ, μ and a third law τ gives Q(δ,τ)=0. In particular we may take a
point mass. After fixing that point, the resulting form R again has
R(δ,σ)=0, hence R(δ,δ)≤0. Its average over the fixed point is Q(δ,δ)=0.
Continuity and full support imply R(δ,δ)=0 at every point. Degenerate
slices with zero uniform integral vanish identically. Repeating the
argument proves that μ and σ give the same one-point potential for *every*
choice of the other k−1 points.

For a simplex, fix one anchor y and reflect it across the hyperplanes
perpendicular to arbitrary directions u₁,…,uₖ₋₂ to make the other anchors.
Their edges from y are scalar multiples of those directions. After
cancelling these factors, and extending by continuity, the two laws agree
on the volume moments of frames (x−y,u₁,…,uₖ₋₂) for every choice of the
directions. Averaging uniform directions gives a positive constant times
‖x−y‖^q by homogeneity and rotations. Consequently the two laws have equal
chord potentials. The strictly positive coefficients of 1−(1−s)^(q/2),
applied to s=(1+⟨x,y⟩)/2, yield equality of every coordinate monomial
moment; Stone–Weierstrass identifies the laws.

For a frame, averaging the last k−2 directions and fixing y gives a
positive constant times (1−⟨x,y⟩²)^(q/2). This follows by subtracting the
component of x along y and rotating the resulting orthogonal pair.
The same strict power series now yields all moments of the quadratic
coordinates xᵢxⱼ. All even monomial moments coincide with uniform, and
antipodal symmetrization makes odd moments zero. Conversely, changing the
sign of any input preserves the Gram determinant, proving sufficiency.
-/

section
open MeasureTheory
namespace CompactMixed
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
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

end CompactMixed
end


section
open scoped RealInnerProductSpace
namespace SpherePowers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma norm_orth {x : E} (hx : x≠0) (y : E) : ‖orthPart x y‖^2=‖y‖^2-⟪x,y⟫^2/‖x‖^2 := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [orthPart,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_comm y x]
  field_simp;ring

end SpherePowers
end


section
open Matrix Filter Topology
namespace VolumeSlots
open TriangleArea
variable {X E ι : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slots {α : Type} {n : ℕ} (v w : α) (h : Fin n → α) : Fin (n+2) → α :=
  Fin.cons v (Fin.cons w h)
lemma slots_map {α β : Type} {n : ℕ} (g : α → β) (v w : α) (h : Fin n → α) :
    (fun j => g (slots v w h j))=slots (g v) (g w) (fun j => g (h j)) :=
  funext fun j => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j

noncomputable def bi {n : ℕ} (F : (Fin (n+2) → ι) → ℝ) (h : Fin n → W ι) (v w : W ι) :=
  discrete (slots v w h) F

def MixedAF {n : ℕ} (K : (Fin (n+2) → X) → ℝ) := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → X) (h : Fin n → W ι) (w v : W ι), (∀ j i, 0 ≤ h j i) → (∀ i, 0 ≤ w i) →
    let F := fun z => K (p ∘ z)
    bi F h v v * bi F h w w ≤ (bi F h v w)^2

lemma bi_form {n : ℕ} (T : Tensor ι) (sy : Sym T) (h : Fin n → W ι) (v w : W ι) :
    bi (fun z => T (List.ofFn z)) h v w = form (pairMatrix T (List.ofFn h)) v w := by
  rw [bi,←contract_discrete _ T sy,←eval_form sy]
  simp [slots,List.ofFn_succ]

theorem frame_mixed {n : ℕ} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    MixedAF (frameEnergy (E:=E) (k:=n+2) a) := by
  classical
  intro I _ _ p h w v ph pw
  let T := fun t => volumeList t a p
  let H := fun t (j : Fin n) (i : I) => h j i+t
  let Wt := fun (t : ℝ) (i : I) => w i+t
  let F := fun t (z : Fin (n+2) → I) => T t (List.ofFn z)
  let B := fun t (u v : W I) => bi (F t) (H t) u v
  have ct (u v : ℝ → W I) (hu : ∀ i, Continuous fun t => u t i) (hv : ∀ i, Continuous fun t => v t i) :
      Continuous (fun t => B t (u t) (v t)) := by
    dsimp only [B]
    unfold bi discrete
    apply continuous_finsetSum;intro z _
    apply Continuous.mul _ (list_cont a ha.le p _)
    apply continuous_finsetProd;intro j _
    refine Fin.cases (hu (z 0)) (fun j => Fin.cases (hv (z 1)) (fun i => ?_) j) j
    exact continuous_const.add continuous_id
  have cv (i) : Continuous (fun _ : ℝ => v i) := continuous_const
  have cw (i) : Continuous (fun t => Wt t i) := continuous_const.add continuous_id
  have reg (t : ℝ) (ht : 0 < t) : B t v v*B t (Wt t) (Wt t) ≤ (B t v (Wt t))^2 := by
    have sy : Sym (T t) := fun h => volume_perm t a p h
    have hp : ∀ b ∈ List.ofFn (H t), ∀ i, 0 < b i := by
      intro b hb;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact fun i => add_pos_of_nonneg_of_pos (ph j i) ht
    simp only [B,F,bi_form _ sy]
    exact regular_AF ht ha h1 _ hp p (Wt t) v (fun i => add_pos_of_nonneg_of_pos (pw i) ht)
  have lim := le_of_tendsto_of_tendsto
    (((ct _ _ cv cv).mul (ct _ _ cw cw)).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (((ct _ _ cv cw).pow 2).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (eventually_of_mem self_mem_nhdsWithin reg)
  simpa only [Pi.mul_apply,Pi.pow_apply,B,T,F,H,Wt,add_zero,list_ofFn_energy] using lim

theorem simplex_mixed {n : ℕ} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    MixedAF (simplexEnergy (E:=E) (n:=n+1) a) := by
  intro I _ _ p h w v ph pw
  let G := fun z : Fin (n+2) → I => simplexEnergy a (p ∘ z)
  let L := fun (t : ℝ) (z : Fin (n+2) → I) => frameEnergy a (liftVec t⁻¹ ∘ p ∘ z)
  let F := fun t z => (t^2)^a*L t z
  have lim (z) : Tendsto (fun t => F t z) (𝓝[>] 0) (𝓝 (G z)) := affine_tendsto ha.le _
  apply le_of_tendsto_of_tendsto ((discrete_limit (slots v v h) F G lim).mul (discrete_limit (slots w w h) F G lim))
    ((discrete_limit (slots v w h) F G lim).pow 2)
  apply Eventually.of_forall;intro t
  have H := frame_mixed ha h1 (liftVec t⁻¹ ∘ p) h w v ph pw
  change bi (L t) h v v * bi (L t) h w w ≤ (bi (L t) h v w)^2 at H
  dsimp only [F]
  simp only [discrete_scale]
  change _*bi (L t) h v v * (_*bi (L t) h w w) ≤ (_*bi (L t) h v w)^2
  nlinarith only [mul_nonneg (sq_nonneg ((t^2)^a)) (sub_nonneg.mpr H)]

end VolumeSlots
end


section
open Matrix MeasureTheory Filter Topology
namespace VolumeSlots
open TriangleArea CompactMixed
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma discrete_cons {n : ℕ} (v : W ι) (h : Fin n → W ι) (F : (Fin (n+1) → ι) → ℝ) :
    discrete (Fin.cons v h) F=∑ i, v i*discrete h (fun z => F (Fin.cons (α:=fun _ => ι) i z)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
  unfold discrete
  rw [←e.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z _
  change (∏ j, Fin.cons (α:=fun _ => W ι) v h j (Fin.cons (α:=fun _ => ι) i z j))*_=_
  rw [Fin.prod_univ_succ]
  simp [e,Fin.consEquiv,mul_assoc]

noncomputable def freeMatrix {n : ℕ} (F : (Fin (n+2) → ι) → ℝ) (h : Fin n → W ι) :=
  Matrix.of (fun i j => discrete h (fun z => F (slots i j z)))

lemma bi_free {n : ℕ} (F : (Fin (n+2) → ι) → ℝ) (h : Fin n → W ι) (v w : W ι) :
    bi F h v w=form (freeMatrix F h) v w := by
  simp only [bi,slots,discrete_cons,form,Finset.mul_sum,freeMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

lemma compressed_form (A : Matrix ι ι ℝ) (m : κ → W ι) (v w : W κ) :
    form (Matrix.of fun i j => form A (m i) (m j)) v w =
      form A ((Matrix.of m)ᵀ *ᵥ v) ((Matrix.of m)ᵀ *ᵥ w) := by
  let M := Matrix.of m
  have eq : Matrix.of (fun i j => form A (m i) (m j))=M * A * Mᵀ := by
    ext i j
    simp only [form,Matrix.of_apply,Matrix.mul_apply,M,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [eq,form_eq,form_eq]
  change v ⬝ᵥ (M*A*Mᵀ) *ᵥ w = (Mᵀ *ᵥ v) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ w)
  simp only [←Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec];simp only [Matrix.mulVec_transpose]


variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
instance slots_finite {n : ℕ} (μ ν : Measure X) (h : Fin n → Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [∀ j, IsFiniteMeasure (h j)] : ∀ j, IsFiniteMeasure (slots μ ν h j) :=
  fun j => Fin.cases (inferInstanceAs (IsFiniteMeasure μ)) (fun j => Fin.cases (inferInstanceAs (IsFiniteMeasure ν)) (fun j => inferInstanceAs (IsFiniteMeasure (h j))) j) j

noncomputable def measureBi {n : ℕ} (K : PiKernel (n+2) X) (h : Fin n → Measure X) (μ ν : Measure X) :=
  piMix K id (slots μ ν h)

theorem measure_mixed {n : ℕ} (K : PiKernel (n+2) X) (hK : MixedAF K) (h : Fin n → Measure X)
    [∀ j, IsFiniteMeasure (h j)] (η : κ → Measure X) [∀ i, IsFiniteMeasure (η i)] (w v : W κ)
    (pw : ∀ i, 0 ≤ w i) :
    let A := Matrix.of (fun i j => measureBi K h (η i) (η j))
    form A v v * form A w w ≤ (form A v w)^2 := by
  let A := Matrix.of (fun i j => measureBi K h (η i) (η j))
  let B := fun t => Matrix.of (fun i j => piMix K (quantize t) (slots (η i) (η j) h))
  have cv (u v : W κ) : Tendsto (fun t => form (B t) u v) atTop (𝓝 (form A u v)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((pi_quant_tendsto K (slots (η i) (η j) h)).const_mul (u i)).mul_const (v j)
  apply le_of_tendsto_of_tendsto ((cv v v).mul (cv w w)) ((cv v w).pow 2)
  apply Eventually.of_forall;intro t
  let q : SimpleFunc X X := quantize t
  let : Nonempty q.range := ⟨⟨_,q.mem_range_self (Classical.arbitrary X)⟩⟩
  let m := fun i => wgt q (η i)
  let H := fun j => wgt q (h j)
  let F := fun z : Fin (n+2) → q.range => K (fun j => (z j).val)
  let baseW := (Matrix.of m)ᵀ *ᵥ w
  let V := (Matrix.of m)ᵀ *ᵥ v
  have co (u v : W κ) : form (B t) u v=form (freeMatrix F H) ((Matrix.of m)ᵀ *ᵥ u) ((Matrix.of m)ᵀ *ᵥ v) := by
    rw [←compressed_form]
    congr 1;ext i j
    change piMix K q (slots (η i) (η j) h)=_
    rw [pi_quant,slots_map]
    exact bi_free F H (m i) (m j)
  change form (B t) v v*form (B t) w w ≤ (form (B t) v w)^2
  rw [co,co,co]
  simp only [←bi_free]
  exact hK Subtype.val H baseW V (fun _ _ => measureReal_nonneg)
    (fun _ => Finset.sum_nonneg (fun j _ => mul_nonneg measureReal_nonneg (pw j)))

end VolumeSlots
end


section
open MeasureTheory Filter Topology Set
namespace VolumeSlots
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
abbrev Law (X : Type) [MeasurableSpace X] := ProbabilityMeasure X
noncomputable def obs {k : ℕ} (K : PiKernel k X) (l : Fin k → Law X) :=
  ∫ z, K z ∂Measure.pi (fun j => (l j : Measure X))
def SymK {k : ℕ} (K : PiKernel k X) := ∀ (e : Equiv.Perm (Fin k)) (z : Fin k → X), K (z ∘ e)=K z

noncomputable def freeze {k : ℕ} (K : PiKernel (k+1) X) (x : X) : PiKernel k X :=
  ⟨fun z => K (Fin.cons (α:=fun _ => X) x z),K.continuous.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)⟩

lemma obs_split {k : ℕ} (K : PiKernel (k+1) X) (u : Law X) (l : Fin k → Law X) :
    obs K (Fin.cons u l)=∫ x, obs (freeze K x) l ∂(u : Measure X) := by
  let μ := fun j : Fin (k+1) => (Fin.cons (α:=fun _ => Law X) u l j : Measure X)
  let ν := Measure.pi (fun j : Fin k => (l j : Measure X))
  let F := fun z : X × (Fin k → X) => K (Fin.cons (α:=fun _ => X) z.1 z.2)
  have cf : Continuous F := K.continuous.comp (continuous_pi (fun i => Fin.cases continuous_fst
    (fun j => (continuous_apply j).comp continuous_snd) i))
  have eq : obs K (Fin.cons u l)=∫ z, F z ∂(u : Measure X).prod ν := by
    change (∫ z, K z ∂Measure.pi μ)=_
    rw [←((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,μ,ν,F]
  rw [eq,integral_prod _ (Integrable.of_bound cf.aestronglyMeasurable ‖K‖ (ae_of_all _ (fun _ => K.norm_coe_le_norm _)))]
  rfl

lemma obs_freeze_cont {k : ℕ} (K : PiKernel (k+1) X) (l : Fin k → Law X) :
    Continuous (fun x => obs (freeze K x) l) := by
  apply continuous_iff_continuousAt.mpr;intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖K‖)
  · exact Eventually.of_forall fun y => (freeze K y).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun z => K.norm_coe_le_norm _
  · exact integrable_const _
  · apply ae_of_all;intro z
    exact (K.continuous.comp (continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i)).tendsto x

lemma obs_dirac {k : ℕ} (K : PiKernel (k+1) X) (x : X) (l : Fin k → Law X) :
    obs K (Fin.cons (diracProba x) l)=obs (freeze K x) l := by rw [obs_split];simp [diracProba]

lemma obs_perm {k : ℕ} {K : PiKernel k X} (sy : SymK K) (e : Equiv.Perm (Fin k)) (l : Fin k → Law X) :
    obs K (l ∘ e)=obs K l := by
  let m := fun j => (l j : Measure X)
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin k => X) e
  have eq (z : Fin k → X) : f z=z ∘ e.symm := by
    funext i;obtain ⟨j,rfl⟩ := e.surjective i
    simpa [f] using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) e z j
  have h := (measurePreserving_piCongrLeft m e).integral_comp' (fun z => K z)
  simp only [←show f=MeasurableEquiv.piCongrLeft (fun _ : Fin k => X) e from rfl,eq] at h
  simp_rw [sy e.symm] at h
  exact h

lemma freeze_sym {k : ℕ} {K : PiKernel (k+1) X} (sy : SymK K) (x : X) : SymK (freeze K x) := by
  intro e z
  let g := (firstEquiv k).symm.trans ((Equiv.sumCongr (Equiv.refl Unit) e).trans (firstEquiv k))
  have eq : (Fin.cons (α:=fun _ => X) x z) ∘ g=Fin.cons x (z ∘ e) := funext fun j => Fin.cases rfl (fun _ => rfl) j
  exact (congrArg K eq.symm).trans (sy g _)

lemma obs_swap {k : ℕ} {K : PiKernel (k+2) X} (sy : SymK K) (u v : Law X) (l : Fin k → Law X) :
    obs K (slots u v l)=obs K (slots v u l) := by
  let e := Equiv.swap (0:Fin (k+2)) 1
  have eq : (slots v u l) ∘ e=slots u v l := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i
    · simp [e,slots,Function.comp_apply]
    · simp [e,slots,Function.comp_apply]
    · simp [e,slots,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b.succ) (Fin.succ_succ_ne_one b)]
  rw [←eq];exact obs_perm sy e _

lemma obs_second_swap {k : ℕ} {K : PiKernel (k+3) X} (sy : SymK K) (u v w : Law X) (l : Fin k → Law X) :
    obs K (Fin.cons u (slots v w l))=obs K (Fin.cons u (slots w v l)) := by
  rw [obs_split,obs_split]
  exact integral_congr_ae (ae_of_all _ fun x => obs_swap (freeze_sym sy x) v w l)

lemma move_head {k : ℕ} {K : PiKernel (k+3) X} (sy : SymK K) (u v w : Law X) (l : Fin k → Law X) :
    obs K (Fin.cons w (slots u v l))=obs K (slots u v (Fin.cons w l)) :=
  (obs_swap sy w u (Fin.cons v l)).trans (obs_second_swap sy u w v l)

end VolumeSlots
end


section
open Matrix MeasureTheory Filter Topology
namespace VolumeSlots
open TriangleArea
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
noncomputable def pairLaw {n : ℕ} (K : PiKernel (n+2) X) (h : Fin n → Law X) (u v : Law X) := obs K (slots u v h)

structure Certified {n : ℕ} (K : PiKernel (n+2) X) : Prop where
  symm : SymK K
  nonneg : ∀ z, 0 ≤ K z
  reverse : ∀ (h : Fin n → Law X) (η : Fin 3 → Law X) (w v : W (Fin 3)), (∀ i, 0 ≤ w i) →
    let A := Matrix.of (fun i j => pairLaw K h (η i) (η j))
    form A v v * form A w w ≤ (form A v w)^2

lemma lift_cert {n : ℕ} {K : PiKernel (n+2) X} (sy : SymK K) (nn : ∀ z, 0 ≤ K z) (h : MixedAF K) :
    Certified K := by
  refine ⟨sy,nn,?_⟩
  intro l η w v pw
  have eq (i j) : pairLaw K l (η i) (η j)=measureBi K (fun t => (l t : Measure X)) (η i) (η j) := by
    unfold pairLaw obs measureBi piMix;rw [slots_map];rfl
  simpa only [eq] using measure_mixed K h (fun t => (l t : Measure X)) (fun i => (η i : Measure X)) w v pw

lemma Certified.freeze {n : ℕ} {K : PiKernel (n+3) X} (hK : Certified K) (x : X) : Certified (VolumeSlots.freeze K x) := by
  refine ⟨freeze_sym hK.symm x,fun z => hK.nonneg _,?_⟩
  intro l η w v pw
  have eq (u v : Law X) : pairLaw (VolumeSlots.freeze K x) l u v=pairLaw K (Fin.cons (diracProba x) l) u v :=
    (obs_dirac K x (slots u v l)).symm.trans (move_head hK.symm _ _ _ _)
  simpa only [eq] using hK.reverse (Fin.cons (diracProba x) l) η w v pw

noncomputable def Q {n : ℕ} (K : PiKernel (n+2) X) (σ u v : Law X) := pairLaw K (fun _ => σ) u v
def NullAt {n : ℕ} (K : PiKernel (n+2) X) (μ σ : Law X) :=
  Q K σ μ σ=Q K σ σ σ ∧ Q K σ μ μ=Q K σ σ σ

lemma obs_const_pair {n : ℕ} (K : PiKernel (n+2) X) (σ : Law X) :
    Q K σ σ σ=obs K (fun _ => σ) := by
  apply congrArg (obs K)
  exact funext (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i)

lemma eq_zero_of_pure {n : ℕ} {K : PiKernel (n+2) X} (hk : ∀ z, 0 ≤ K z) (σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (h : ¬0 < Q K σ σ σ) : ∀ z, K z=0 := by
  intro z;by_contra ne
  apply h
  rw [obs_const_pair]
  letI : Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin (n+2) => (σ : Measure X))) := Measure.pi.isOpenPosMeasure _
  exact integral_pos_of_integrable_nonneg_nonzero K.continuous
    (Integrable.of_bound K.continuous.aestronglyMeasurable ‖K‖ (ae_of_all _ K.norm_coe_le_norm)) hk ne

lemma null_pair_le {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (eq : Q K σ μ σ=Q K σ σ σ) : Q K σ μ μ ≤ Q K σ σ σ := by
  by_cases hp : 0 < Q K σ σ σ
  · let η : Fin 3 → Law X := ![σ,μ,σ]
    have h := hk.reverse (fun _ => σ) η ![1,0,0] ![0,1,0] (by intro i;fin_cases i <;> norm_num)
    change form _ _ _ * form _ _ _ ≤ (form _ _ _)^2 at h
    have conv (u v : Law X) : pairLaw K (fun _ => σ) u v=Q K σ u v := rfl
    simp [form,Fin.sum_univ_three,η,conv,eq] at h
    by_contra! bad
    nlinarith only [h,mul_pos hp (sub_pos.mpr bad)] 
  · have h := eq_zero_of_pure hk.nonneg σ hp
    simp [Q,pairLaw,obs,h]

lemma null_row {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (null : NullAt K μ σ) (τ : Law X) :
    Q K σ μ τ=Q K σ σ τ := by
  by_cases hp : 0 < Q K σ σ σ
  · let η : Fin 3 → Law X := ![σ,μ,τ]
    have sy (u v : Law X) : Q K σ u v=Q K σ v u := obs_swap hk.symm u v _
    let B := Q K σ σ σ
    let d := Q K σ μ τ - Q K σ σ τ
    by_contra ne
    have dn : d≠0 := sub_ne_zero.mpr ne
    let t := ((Q K σ σ τ)^2-Q K σ τ τ*B+1)/(2*B*d)
    have tn : t*(2*B*d)=(Q K σ σ τ)^2-Q K σ τ τ*B+1 :=
      div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hp.ne') dn)
    have h := hk.reverse (fun _ => σ) η ![1,0,0] ![-t,t,1] (by intro i;fin_cases i <;> norm_num)
    change form _ _ _ * form _ _ _ ≤ (form _ _ _)^2 at h
    have conv (u v : Law X) : pairLaw K (fun _ => σ) u v=Q K σ u v := rfl
    simp [form,Fin.sum_univ_three,η,conv,sy σ μ,sy τ μ,sy τ σ,null.1,null.2] at h
    dsimp only [B,d] at tn
    nlinarith only [tn,h]
  · have h := eq_zero_of_pure hk.nonneg σ hp
    simp [Q,pairLaw,obs,h]

end VolumeSlots
end


section
open Matrix MeasureTheory Filter Topology
namespace VolumeSlots
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

lemma freeze_null {n : ℕ} {K : PiKernel (n+3) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (null : NullAt K μ σ) (x : X) : NullAt (freeze K x) μ σ := by
  let K' := fun y => freeze K y
  let l := fun _ : Fin n => σ
  have constl : Fin.cons σ l=(fun _ : Fin (n+1) => σ) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  have pin (y : X) (u : Law X) : Q (K' y) σ u σ=Q K σ u (diracProba y) := by
    change obs (freeze K y) (slots u σ l)=obs K (slots u (diracProba y) (fun _ => σ))
    rw [←obs_dirac]
    change obs K (slots (diracProba y) u (Fin.cons σ l))=_
    rw [obs_swap hk.symm (diracProba y) u,constl]
  have cross (y) : Q (K' y) σ μ σ=Q (K' y) σ σ σ := (pin y μ).trans ((null_row hk μ σ null _).trans (pin y σ).symm)
  have gap (y) : Q (K' y) σ μ μ ≤ Q (K' y) σ σ σ := null_pair_le (hk.freeze y) μ σ (cross y)
  have integ (u v : Law X) : (∫ y, Q (K' y) σ u v ∂(σ : Measure X))=Q K σ u v := by
    change (∫ y, obs (freeze K y) (slots u v l) ∂(σ : Measure X))=_
    rw [←obs_split,move_head hk.symm,constl];rfl
  have ct (u v : Law X) : Continuous (fun y => Q (K' y) σ u v) := obs_freeze_cont K (slots u v l)
  have ig (u v : Law X) : Integrable (fun y => Q (K' y) σ u v) (σ : Measure X) :=
    (ct u v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨cross x,?_⟩
  by_contra ne
  let g := fun y => Q (K' y) σ σ σ-Q (K' y) σ μ μ
  have gp : 0 < ∫ y, g y ∂(σ : Measure X) :=
    integral_pos_of_integrable_nonneg_nonzero ((ct σ σ).sub (ct μ μ)) ((ig σ σ).sub (ig μ μ))
      (fun y => sub_nonneg.mpr (gap y)) (x:=x) (sub_ne_zero.mpr (Ne.symm ne))
  dsimp only [g] at gp
  rw [integral_sub (ig σ σ) (ig μ μ),integ,integ,null.2,sub_self] at gp
  exact lt_irrefl _ gp

lemma all_null {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (null : NullAt K μ σ) (a : Fin (n+1) → X) :
    obs K (Fin.cons μ (fun j => diracProba (a j)))=obs K (Fin.cons σ (fun j => diracProba (a j))) := by
  induction n with
  | zero =>
    have eq : (fun j => diracProba (a j))=Fin.cons (diracProba (a 0)) (fun _ : Fin 0 => σ) :=
      funext fun j => Fin.cases rfl (fun z => Fin.elim0 z) j
    rw [eq];exact null_row hk μ σ null _
  | succ n ih =>
    let x := a 0
    let l := fun j : Fin (n+1) => diracProba (a j.succ)
    have eq : (fun j => diracProba (a j))=Fin.cons (diracProba x) l := funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [eq]
    change obs K (slots μ (diracProba x) l)=obs K (slots σ (diracProba x) l)
    rw [obs_swap hk.symm μ,obs_swap hk.symm σ]
    simpa only [slots,obs_dirac,l] using ih (K:=freeze K x) (hk.freeze x) (freeze_null hk μ σ null x) (fun j => a j.succ)

lemma obs_all_dirac {k : ℕ} (K : PiKernel k X) (p : Fin k → X) : obs K (fun j => diracProba (p j))=K p := by
  induction k with
  | zero =>
    have eq (z : Fin 0 → X) : K z=K p := congrArg K (Subsingleton.elim _ _)
    unfold obs;simp_rw [eq];simp
  | succ k ih =>
    have eq : (fun j => diracProba (p j))=Fin.cons (diracProba (p 0)) (fun j => diracProba (p j.succ)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [eq,obs_dirac,ih]
    apply congrArg K
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- All conditional first potentials agree once the two top mixed moments agree. -/
theorem pinned_potentials {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (null : NullAt K μ σ) (a : Fin (n+1) → X) :
    (∫ x, K (Fin.cons (α:=fun _ => X) x a) ∂(μ : Measure X))=
      ∫ x, K (Fin.cons (α:=fun _ => X) x a) ∂(σ : Measure X) := by
  have h := all_null hk μ σ null a
  simpa only [obs_split,obs_all_dirac,freeze,ContinuousMap.coe_mk] using h

end VolumeSlots
end


section
open Matrix MeasureTheory Filter Topology
namespace VolumeSlots
open TriangleArea
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

lemma obs_perm_list {k : ℕ} {K : PiKernel k X} (sy : SymK K) {u v : Fin k → Law X}
    (perm : (List.ofFn u).Perm (List.ofFn v)) : obs K u=obs K v := by
  obtain ⟨e,he⟩ := perm_positions perm
  let a : Fin (List.ofFn u).length ≃ Fin k := finCongr List.length_ofFn
  let b : Fin (List.ofFn v).length ≃ Fin k := finCongr List.length_ofFn
  let g := a.symm.trans (e.trans b)
  have eq : v ∘ g=u := by
    funext i;have h := he (a.symm i)
    simp only [List.get_ofFn] at h
    exact h
  exact eq ▸ obs_perm sy g v

def bucket {α : Type} (k j : ℕ) (μ σ : α) : Fin k → α := fun i => if i.val<j then μ else σ
lemma ofFn_bucket {α : Type} (k j : ℕ) (μ σ : α) (hj : j ≤ k) :
    List.ofFn (bucket k j μ σ)=List.replicate j μ ++ List.replicate (k-j) σ := by
  induction k generalizing j with
  | zero => have : j=0 := by omega
            simp [this]
  | succ k ih =>
    cases j with
    | zero => simp [bucket,List.ofFn_const,List.replicate_succ]
    | succ j =>
      rw [List.ofFn_succ,List.replicate_succ]
      simp only [bucket,Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.val_succ,Nat.succ_lt_succ_iff,
        List.cons_append,Nat.succ_sub_succ]
      exact congrArg (List.cons μ) (ih j (by omega))

lemma swap_law_positive {k : ℕ} {K : PiKernel (k+1) X} (nn : ∀ z, 0 ≤ K z) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (h : Fin k → Law X) (pos : 0 < obs K (Fin.cons μ h)) :
    0 < obs K (Fin.cons σ h) := by
  rw [obs_split] at pos ⊢
  let f := fun x => obs (freeze K x) h
  have fn (x) : 0 ≤ f x := integral_nonneg fun _ => nn _
  have ex : ∃ x, f x≠0 := by
    by_contra! hz
    change 0 < ∫ x, f x ∂(μ : Measure X) at pos
    simp [hz] at pos
  obtain ⟨x,hx⟩ := ex
  have ct := obs_freeze_cont K h
  exact integral_pos_of_integrable_nonneg_nonzero ct (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fn hx

lemma pair_af {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (h : Fin n → Law X) (μ σ : Law X) :
    pairLaw K h μ μ*pairLaw K h σ σ ≤ (pairLaw K h μ σ)^2 := by
  let η : Fin 3 → Law X := ![σ,μ,μ]
  have r := hk.reverse h η ![1,0,0] ![0,1,0] (by intro i;fin_cases i <;> norm_num)
  simpa [form,Fin.sum_univ_three,η] using r

theorem null_from_max {n : ℕ} {K : PiKernel (n+2) X} (hk : Certified K) (μ σ : Law X)
    [Measure.IsOpenPosMeasure (σ : Measure X)] (flat : Q K σ μ σ=Q K σ σ σ)
    (equal : obs K (fun _ => μ)=obs K (fun _ => σ)) : NullAt K μ σ := by
  refine ⟨flat,?_⟩
  by_cases hp : 0 < Q K σ σ σ
  · let f := fun j => obs K (bucket (n+2) j μ σ)
    let B := Q K σ σ σ
    have bz (m) : bucket m 0 μ σ=(fun _ => σ) := funext fun i => by simp [bucket]
    have bh (m) : bucket m m μ σ=(fun _ => μ) := funext fun i => by simp [bucket,i.isLt]
    have at0 : f 0=B := by simpa only [f,bz,B,obs_const_pair]
    have at1 : f 1=B := by
      change obs K (bucket (n+2) 1 μ σ)=Q K σ σ σ
      rw [←flat]
      apply congrArg (obs K);funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have atN : f (n+2)=B := by
      simpa only [f,bh,B,obs_const_pair] using equal
    have single (j : ℕ) (hj : j ≤ n+1) :
        f (j+1)=obs K (Fin.cons μ (bucket (n+1) j μ σ)) ∧ f j=obs K (Fin.cons σ (bucket (n+1) j μ σ)) := by
      have h : n+2-j=(n+1-j)+1 := by omega
      constructor
      · apply obs_perm_list hk.symm
        simp [List.ofFn_succ,ofFn_bucket,List.replicate_succ,bucket]
      · apply obs_perm_list hk.symm
        rw [ofFn_bucket _ _ _ _ (by omega),List.ofFn_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,ofFn_bucket _ _ _ _ hj,h,List.replicate_succ]
        exact List.perm_middle
    have down (l : ℕ) : ∀ j, j+l=n+2 → 0 < f j := by
      induction l with
      | zero =>
        intro j hj
        have eq : j=n+2 := by omega
        rw [eq,atN];exact hp
      | succ l ih =>
        intro j hj
        have s := single j (by omega)
        rw [s.2];apply swap_law_positive hk.nonneg μ σ
        rw [←s.1];exact ih (j+1) (by omega)
    have pos (j) (hj : j≤n+2) : 0 < f j := down (n+2-j) j (by omega)
    have three (j : ℕ) (hj : j ≤ n) :
        f (j+2)=pairLaw K (bucket n j μ σ) μ μ ∧ f (j+1)=pairLaw K (bucket n j μ σ) μ σ ∧
        f j=pairLaw K (bucket n j μ σ) σ σ := by
      have hl (u v : Law X) : List.ofFn (slots u v (bucket n j μ σ))=u::v::(List.replicate j μ++List.replicate (n-j) σ) := by
        simp only [slots,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,ofFn_bucket _ _ _ _ hj]
      constructor
      · apply obs_perm_list hk.symm
        rw [ofFn_bucket _ _ _ _ (by omega),hl]
        simp [List.replicate_succ]
      constructor
      · apply obs_perm_list hk.symm
        rw [ofFn_bucket _ _ _ _ (by omega),hl,show n+2-(j+1)=(n-j)+1 by omega]
        simp only [List.replicate_succ,List.cons_append]
        exact List.perm_middle.cons μ
      · apply obs_perm_list hk.symm
        rw [ofFn_bucket _ _ _ _ (by omega),hl,show n+2-j=(n-j)+2 by omega]
        simp only [List.replicate_succ]
        exact List.perm_middle.trans (List.perm_middle.cons σ)
    have lc (j : ℕ) (hj : j ≤ n) : f (j+2)*f j ≤ f (j+1)^2 := by
      obtain ⟨a,b,c⟩ := three j hj;rw [a,b,c];exact pair_af hk _ μ σ
    have top := supporting_scalar n (fun j => f (j+1)) (fun j hj => pos (j+1) (by omega)) (fun j hj => lc (j+1) (by omega))
    change f (n+2)*f 1^n ≤ f 2^(n+1) at top
    rw [atN,at1,←pow_succ'] at top
    have le : B ≤ f 2 := by
      by_contra! lt
      exact (not_lt_of_ge top) (pow_lt_pow_left₀ lt (pos 2 (by omega)).le (by omega))
    have lower := (three 0 (by omega)).1
    rw [bz] at lower
    rw [lower] at le
    exact le_antisymm (null_pair_le hk μ σ flat) le
  · have h := eq_zero_of_pure hk.nonneg σ hp
    simp [Q,pairLaw,obs,h]

end VolumeSlots
end


section
open MeasureTheory Matrix Filter Topology
namespace VolumeSlots
open SpherePowers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma frame_perm {k : ℕ} (a : ℝ) (p : Fin k → E) (e : Equiv.Perm (Fin k)) :
    frameEnergy a (p ∘ e)=frameEnergy a p := by
  simpa [frameEnergy,regularGram] using congrArg (fun z : ℝ => z^a) (regular_perm 0 e p)

lemma simplex_perm {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (p : Fin (n+1) → E) (e : Equiv.Perm (Fin (n+1))) :
    simplexEnergy a (p ∘ e)=simplexEnergy a p := by
  apply tendsto_nhds_unique (affine_tendsto ha (p ∘ e))
  apply (affine_tendsto ha p).congr;intro t
  exact congrArg ((t^2)^a * ·) (frame_perm a (liftVec t⁻¹ ∘ p) e).symm

variable {d n : ℕ} [NeZero d]
noncomputable def surfaceLaw (d : ℕ) [NeZero d] : Law (S d) := ⟨surface d,inferInstance⟩
instance open_surfaceLaw : Measure.IsOpenPosMeasure (surfaceLaw d : Measure (S d)) := surface_open

lemma frame_cert {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : Certified (frameMap (k:=n+2) ha.le (inclusion d)) :=
  lift_cert (fun e z => frame_perm a (Subtype.val ∘ z) e) (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _)
    (fun p => frame_mixed ha h1 (Subtype.val ∘ p))

lemma simplex_cert {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : Certified (simplexMap (n:=n+1) ha.le (inclusion d)) :=
  lift_cert (fun e z => simplex_perm ha.le (Subtype.val ∘ z) e) (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _)
    (fun p => simplex_mixed ha h1 (Subtype.val ∘ p))

lemma sphere_first {K : PiKernel (n+2) (S d)}
    (inv : ∀ (e : V d ≃ₗᵢ[ℝ] V d) (z : Fin (n+2) → S d), K ((rot e) ∘ z)=K z)
    (μ : Law (S d)) : Q K (surfaceLaw d) μ (surfaceLaw d)=Q K (surfaceLaw d) (surfaceLaw d) (surfaceLaw d) := by
  let σ := surfaceLaw d
  let l := fun _ : Fin n => σ
  let ν := Measure.pi (fun _ : Fin (n+1) => (σ : Measure (S d)))
  let P := fun x : S d => ∫ z, K (Fin.cons (α:=fun _ => S d) x z) ∂ν
  have flat (x y : S d) : P x=P y := by
    let e : V d ≃ₗᵢ[ℝ] V d := (ℝ ∙ ((x:V d)-(y:V d)))ᗮ.reflection
    have he : rot e x=y := Subtype.ext (Submodule.reflection_sub ((unit x).trans (unit y).symm))
    let R := Homeomorph.piCongrRight (fun _ : Fin (n+1) => rot e)
    have mp : MeasurePreserving R ν ν := measurePreserving_pi _ _ (fun _ => rot_invariant e)
    dsimp only [P]
    rw [←mp.integral_comp R.measurableEmbedding (fun z => K (Fin.cons (α:=fun _ => S d) y z))]
    apply integral_congr_ae (ae_of_all _ _);intro z
    have eq : Fin.cons (α:=fun _ => S d) y (R z)=(rot e) ∘ (Fin.cons (α:=fun _ => S d) x z) :=
      funext (fun i => Fin.cases he.symm (fun _ => rfl) i)
    rw [eq,inv]
  have pure : Fin.cons σ l=(fun _ : Fin (n+1) => σ) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  change obs K (Fin.cons μ (Fin.cons σ l))=obs K (Fin.cons σ (Fin.cons σ l))
  rw [obs_split,obs_split,pure]
  change (∫ x, P x ∂(μ : Measure (S d)))=∫ x, P x ∂(σ : Measure (S d))
  simp_rw [flat _ (Classical.arbitrary (S d))];simp

lemma simplex_inv {a : ℝ} (ha : 0 ≤ a) (e : V d ≃ₗᵢ[ℝ] V d) (z : Fin (n+2) → S d) :
    simplexMap (n:=n+1) ha (inclusion d) (rot e ∘ z)=simplexMap ha (inclusion d) z := by
  change frameEnergy a (fun j => e (z j.succ)-e (z 0))=_
  simp only [←map_sub]
  exact energy_iso _ a e

theorem simplex_pinned {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (μ : Law (S d))
    (eq : obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => μ)=obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => surfaceLaw d))
    (b : Fin (n+1) → S d) :
    (∫ x, simplexEnergy a (Subtype.val ∘ Fin.cons (α:=fun _ => S d) x b) ∂(μ : Measure (S d)))=
      ∫ x, simplexEnergy a (Subtype.val ∘ Fin.cons (α:=fun _ => S d) x b) ∂surface d :=
  pinned_potentials (simplex_cert ha h1) μ (surfaceLaw d) (null_from_max (simplex_cert ha h1) μ (surfaceLaw d)
    (sphere_first (simplex_inv ha.le) μ) eq) b

theorem frame_pinned {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (μ : Law (S d))
    (eq : obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => μ)=obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => surfaceLaw d))
    (b : Fin (n+1) → S d) :
    (∫ x, frameEnergy a (Subtype.val ∘ Fin.cons (α:=fun _ => S d) x b) ∂(μ : Measure (S d)))=
      ∫ x, frameEnergy a (Subtype.val ∘ Fin.cons (α:=fun _ => S d) x b) ∂surface d :=
  pinned_potentials (frame_cert ha h1) μ (surfaceLaw d) (null_from_max (frame_cert ha h1) μ (surfaceLaw d)
    (sphere_first (fun e z => energy_iso (Subtype.val ∘ z) a e) μ) eq) b

end VolumeSlots
end


section
open Matrix Filter Topology
namespace SpherePowers
variable {ι : Type*} [Fintype ι]

lemma coef_pos {a : ℝ} (ha : 0 < a) (h1 : a < 1) (n : ℕ) : 0 < coef a n := by
  induction n with
  | zero => simpa [coef] using ha
  | succ n ih =>
    have eq : (n+2:ℝ)*coef a (n+1)=(n+1-a)*coef a n := by
      have h := choose_rec a (n+1)
      push_cast at h
      unfold coef
      rw [pow_succ (-1:ℝ) (n+1)]
      linear_combination (-1:ℝ)^(n+1)*h
    have p := mul_pos (show 0 < (n+1:ℝ)-a by linarith [Nat.cast_nonneg (α:=ℝ) n]) ih
    rw [←eq] at p
    exact pos_of_mul_pos_right p (by positivity)

lemma power_remainder_inside {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) {G : Matrix ι ι ℝ}
    (hg : G.PosSemidef) (bd : ∀ i j, 0 ≤ G i j ∧ G i j < 1) :
    (Matrix.of fun i j => 1-(1-G i j)^a-coef a k * G i j^(k+1)).PosSemidef := by
  let c := fun n => if n=k then 0 else coef a n
  have cn (n) : 0 ≤ c n := by dsimp [c];split <;> simp [coef_nonnegative ha h1]
  let Q := fun (n : ℕ) => Matrix.of (fun i j => G i j^(n+1))
  have ps (n : ℕ) : (Q n).PosSemidef := by
    induction n with
    | zero => rw [show Q 0=G by ext i j;simp [Q]];exact hg
    | succ n ih =>
      rw [show Q (n+1)=(Q n).hadamard G by ext i j;simp [Q,pow_succ,Matrix.hadamard_apply]]
      exact ih.hadamard hg
  let A := fun N => ∑ n ∈ Finset.range N, c n • Q n
  apply psd_limit (A:=A) (fun N => Matrix.posSemidef_sum _ (fun n _ => (ps n).smul (cn n)))
  intro i j
  let s := G i j
  have eq (n : ℕ) : c n*s^(n+1)=coef a n*s^(n+1)-(if n=k then coef a k*s^(k+1) else 0) := by
    by_cases h : n=k <;> simp [c,h]
  have h := (power_hasSum (bd i j).1 (bd i j).2 a).sub (hasSum_ite_eq k (coef a k*s^(k+1)))
  simpa only [A,Q,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,eq,s,Pi.sub_apply] using h.tendsto_sum_nat

theorem power_remainder {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (k : ℕ) {G : Matrix ι ι ℝ}
    (hg : G.PosSemidef) (bounds : ∀ i j, 0 ≤ G i j ∧ G i j ≤ 1) :
    (Matrix.of fun i j => 1-(1-G i j)^a-coef a k*G i j^(k+1)).PosSemidef := by
  let t := fun n : ℕ => 1-1/((n:ℝ)+1)
  have bt (n : ℕ) : 0 ≤ t n ∧ t n < 1 := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    dsimp [t];constructor
    · have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ) ≤ n+1)
      linarith
    · have : 0<1/((n:ℝ)+1) := by positivity
      linarith
  have lt : Tendsto t atTop (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have ins (n : ℕ) := power_remainder_inside ha.le h1 k (hg.smul (bt n).1)
    (fun i j => show 0 ≤ t n*G i j ∧ t n*G i j<1 from
      ⟨mul_nonneg (bt n).1 (bounds i j).1,lt_of_le_of_lt (mul_le_of_le_one_right (bt n).1 (bounds i j).2) (bt n).2⟩)
  apply psd_limit ins;intro i j
  have lc := lt.mul_const (G i j)
  have diff := (tendsto_const_nhds (x:=(1:ℝ))).sub lc
  have powlim := (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp diff
  simpa [Function.comp_def] using ((tendsto_const_nhds (x:=(1:ℝ))).sub powlim).sub ((lc.pow (k+1)).const_mul (coef a k))
end SpherePowers
end


section
open MeasureTheory Matrix Filter Topology
namespace FractionalEnergy
open VolumeSlots SpherePowers TriangleArea CompactMixed
variable {X : Type}
abbrev Kernel (X : Type) := X → X → ℝ
structure PositiveKernel (K : Kernel X) : Prop where
  gram : ∀ {ι : Type} [Fintype ι] (u : ι → X),
    (Matrix.of fun i j => K (u i) (u j)).PosSemidef
noncomputable def rankKernel (f : X → ℝ) : Kernel X := fun x y => f x*f y
noncomputable def scaleK (a : ℝ) (K : Kernel X) : Kernel X := fun x y => a*K x y

lemma positive_rank (f : X → ℝ) : PositiveKernel (rankKernel f) := by
  constructor
  intro ι _ u
  simpa only [star_trivial,vecMulVec,rankKernel,Function.comp_def] using Matrix.posSemidef_vecMulVec_self_star (f ∘ u)

lemma PositiveKernel.plus {A B : Kernel X} (a : PositiveKernel A) (b : PositiveKernel B) :
    PositiveKernel (A+B) := ⟨fun u => (a.gram u).add (b.gram u)⟩

lemma PositiveKernel.times {A B : Kernel X} (a : PositiveKernel A) (b : PositiveKernel B) :
    PositiveKernel (A*B) := ⟨fun u => (a.gram u).hadamard (b.gram u)⟩

lemma PositiveKernel.scale {A : Kernel X} (a : PositiveKernel A) {c : ℝ} (hc : 0≤c) :
    PositiveKernel (scaleK c A) := ⟨fun u => (a.gram u).smul hc⟩

lemma positive_one : PositiveKernel (X:=X) 1 := by
  convert positive_rank (fun _ => 1) using 1
  funext x y;change (1:ℝ)=1*1;ring

lemma PositiveKernel.powers {A : Kernel X} (a : PositiveKernel A) (n : ℕ) : PositiveKernel (A^n) := by
  induction n with
  | zero => simpa using positive_one
  | succ n ih => rw [pow_succ];exact ih.times a

lemma positive_trans {A B C : Kernel X} (a : PositiveKernel (A-B)) (b : PositiveKernel (B-C)) :
    PositiveKernel (A-C) := by simpa only [sub_add_sub_cancel] using a.plus b

lemma positive_product_diff {A B C D : Kernel X} (ab : PositiveKernel (A-B))
    (cd : PositiveKernel (C-D)) (c : PositiveKernel C) (b : PositiveKernel B) :
    PositiveKernel (A*C-B*D) := by
  convert (ab.times c).plus (b.times cd) using 1
  ring


variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
def Joint (K : Kernel X) := Continuous (Function.uncurry K)

noncomputable def pair (K : Kernel X) (μ ν : (Measure X)) := ∫ p : X × X, K p.1 p.2 ∂(μ.prod ν)
noncomputable def energy (K : Kernel X) (μ ν : (Measure X)) := pair K μ μ-pair K μ ν-pair K ν μ+pair K ν ν
noncomputable def pull (q : X → X) (K : Kernel X) : Kernel X := fun x y => K (q x) (q y)

lemma pull_integrable {K : Kernel X} (h : Joint K) {q : X → X} (hq : Measurable q)
    (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (pull q K)) (μ.prod ν) := by
  let f : C(X × X,ℝ) := ⟨_,h⟩
  have g : Measurable (fun p : X × X => (q p.1,q p.2)) := by fun_prop
  exact Integrable.of_bound (h.measurable.comp g).aestronglyMeasurable ‖f‖ (ae_of_all _ fun p => f.norm_coe_le_norm (q p.1,q p.2))

lemma pair_iter {K : Kernel X} (h : Joint K) {q : X → X} (hq : Measurable q)
    (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (pull q K) μ ν = ∫ x, ∫ y, K (q x) (q y) ∂ν ∂μ :=
  integral_prod _ (pull_integrable h hq μ ν)

lemma pair_quant {K : Kernel X} (h : Joint K) (q : SimpleFunc X X) (μ ν : (Measure X))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (pull q K) μ ν = form (Matrix.of fun i j : q.range => K i.val j.val) (wgt q μ) (wgt q ν) := by
  rw [pair_iter h q.measurable,integral_quant q μ (fun x => ∫ y, K x (q y) ∂ν)]
  unfold form
  apply Finset.sum_congr rfl;intro i _
  rw [integral_quant q ν (K i.val),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  simp only [Matrix.of_apply];ring

lemma pair_tendsto {K : Kernel X} (h : Joint K) (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun n => pair (pull (quantize n) K) μ ν) atTop (𝓝 (pair K μ ν)) := by
  let f : C(X × X,ℝ) := ⟨_,h⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n;exact (pull_integrable h (quantize n).measurable μ ν).aestronglyMeasurable
  · exact integrable_const _
  · intro n;exact ae_of_all _ (fun p => f.norm_coe_le_norm (quantize n p.1,quantize n p.2))
  · apply ae_of_all;intro p
    exact (h.tendsto p).comp ((quantize_tendsto p.1).prodMk_nhds (quantize_tendsto p.2))

theorem energy_positive {K : Kernel X} (h : Joint K) (hk : PositiveKernel K)
    (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : 0 ≤ energy K μ ν := by
  have t := (((pair_tendsto h μ μ).sub (pair_tendsto h μ ν)).sub (pair_tendsto h ν μ)).add (pair_tendsto h ν ν)
  apply ge_of_tendsto t
  apply Eventually.of_forall;intro n
  simp only [Pi.add_apply,Pi.sub_apply,pair_quant h]
  let q : SimpleFunc X X := quantize n
  let A := Matrix.of fun i j : q.range => K i.val j.val
  have pos := form_nonneg (hk.gram (fun i : q.range => i.val)) (wgt q μ-(1:ℝ) • wgt q ν)
  rw [form_sub_linear _ _ _ (1:ℝ)] at pos
  dsimp [q] at pos
  linarith

lemma pair_sub {A B : Kernel X} (ha : Joint A) (hb : Joint B)
    (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (A-B) μ ν = pair A μ ν-pair B μ ν :=
  integral_sub (pull_integrable ha measurable_id μ ν) (pull_integrable hb measurable_id μ ν)

lemma pair_scale (a : ℝ) (K : Kernel X) (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (scaleK a K) μ ν = a*pair K μ ν := integral_const_mul ..

lemma energy_sub {A B : Kernel X} (ha : Joint A) (hb : Joint B) (μ ν : (Measure X))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : energy (A-B) μ ν = energy A μ ν-energy B μ ν := by
  simp only [energy,pair_sub ha hb];ring

lemma energy_scale (a : ℝ) (K : Kernel X) (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    energy (scaleK a K) μ ν = a*energy K μ ν := by simp only [energy,pair_scale];ring

lemma rank_joint {f : X → ℝ} (hf : Continuous f) : Joint (rankKernel f) :=
  (hf.comp continuous_fst).mul (hf.comp continuous_snd)

lemma pair_rank {f : X → ℝ} (hf : Continuous f) (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    pair (rankKernel f) μ ν = (∫ x, f x ∂μ)*(∫ y, f y ∂ν) := by
  rw [show pair (rankKernel f) μ ν = _ from pair_iter (q:=id) (rank_joint hf) measurable_id μ ν]
  simp only [rankKernel,id_eq,integral_const_mul,integral_mul_const]

lemma energy_rank {f : X → ℝ} (hf : Continuous f) (μ ν : (Measure X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    energy (rankKernel f) μ ν = ((∫ x, f x ∂μ)-(∫ y, f y ∂ν))^2 := by
  simp only [energy,pair_rank hf];ring


end FractionalEnergy
end


section
open Matrix MeasureTheory Filter Topology
namespace FractionalEnergy
open SpherePowers
variable {I X : Type} [Fintype I]
noncomputable def gramF (f : I → X → ℝ) : Kernel X := ∑ j, rankKernel (f j)
noncomputable def fword (f : I → X → ℝ) : List I → X → ℝ
  | [], _ => 1
  | i::l, x => f i x*fword f l x

lemma sum_positive (f : I → Kernel X) (s : Finset I) (hp : ∀ i, PositiveKernel (f i)) :
    PositiveKernel (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show PositiveKernel (X:=X) 0 from ⟨fun _ => Matrix.PosSemidef.zero⟩)
  | insert i s hi ih => rw [Finset.sum_insert hi];exact (hp i).plus ih

lemma gramF_pos (f : I → X → ℝ) : PositiveKernel (gramF f) :=
  sum_positive _ _ (fun j => positive_rank (f j))
lemma gramF_single (f : I → X → ℝ) (i : I) : PositiveKernel (gramF f-rankKernel (f i)) := by
  classical
  have p := sum_positive (fun j => rankKernel (f j)) (Finset.univ.erase i) (fun j => positive_rank _)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at p
  exact p

lemma extract_word (f : I → X → ℝ) (l : List I) : PositiveKernel ((gramF f)^l.length-rankKernel (fword f l)) := by
  induction l with
  | nil =>
    have z : PositiveKernel (X:=X) 0 := ⟨fun _ => Matrix.PosSemidef.zero⟩
    convert z using 1;funext x y;simp [fword,rankKernel]
  | cons i l ih =>
    have p := positive_product_diff (gramF_single f i) ih ((gramF_pos f).powers _) (positive_rank (f i))
    convert p using 1
    funext x y;simp only [List.length_cons,pow_succ,Pi.sub_apply,Pi.mul_apply,rankKernel,fword];ring

noncomputable def kernelPower (a : ℝ) (G : Kernel X) : Kernel X := fun x y => (1-G x y)^a

lemma extract_fractional {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (f : I → X → ℝ)
    (bd : ∀ x y, 0 ≤ gramF f x y ∧ gramF f x y ≤ 1) (i : I) (l : List I) :
    PositiveKernel (1-kernelPower a (gramF f)-scaleK (coef a l.length) (rankKernel (fword f (i::l)))) := by
  let c := coef a l.length
  let G := gramF f
  have A : PositiveKernel (1-kernelPower a G-scaleK c (G^(l.length+1))) :=
    ⟨fun v => power_remainder ha h1 l.length ((gramF_pos f).gram v) (fun i j => bd _ _)⟩
  have B := (extract_word f (i::l)).scale (coef_nonnegative ha.le h1 l.length)
  apply positive_trans A
  convert B using 1;funext x y;simp only [Pi.sub_apply,List.length_cons,scaleK,c,G];ring

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
lemma joint_gramF (f : I → X → ℝ) (ct : ∀ i, Continuous (f i)) : Joint (gramF f) := by
  change Continuous (fun z : X × X => (∑ j, rankKernel (f j)) z.1 z.2)
  simp only [Finset.sum_apply,rankKernel]
  exact continuous_finsetSum _ fun j _ => ((ct j).comp continuous_fst).mul ((ct j).comp continuous_snd)
lemma ct_word (f : I → X → ℝ) (ct : ∀ i, Continuous (f i)) (l : List I) : Continuous (fword f l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (ct i).mul ih

lemma energy_of_pot {K : Kernel X} (ct : Joint K) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (pot : ∀ x, (∫ y, K x y ∂μ)=∫ y, K x y ∂ν) : energy K μ ν=0 := by
  have flat (τ : Measure X) [IsFiniteMeasure τ] : pair K τ μ=pair K τ ν := by
    have p := pair_iter ct measurable_id τ μ
    have q := pair_iter ct measurable_id τ ν
    change pair K τ μ=(∫ x, ∫ y, K x y ∂μ ∂τ) at p
    change pair K τ ν=(∫ x, ∫ y, K x y ∂ν ∂τ) at q
    rw [p,q];simp_rw [pot]
  unfold energy;rw [flat μ,flat ν];ring

/-- Matching fractional potentials forces equality of every feature monomial moment. -/
lemma fractional_moments {a : ℝ} (ha : 0 < a) (h1 : a < 1) (f : I → X → ℝ) (ct : ∀ i, Continuous (f i))
    (bd : ∀ x y, 0 ≤ gramF f x y ∧ gramF f x y ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (pot : ∀ x, (∫ y, kernelPower a (gramF f) x y ∂μ)=∫ y, kernelPower a (gramF f) x y ∂ν) (l : List I) :
    (∫ x, fword f l x ∂μ)=∫ x, fword f l x ∂ν := by
  cases l with
  | nil => simp [fword]
  | cons i l =>
    let K := kernelPower a (gramF f)
    have cK : Joint K := (Real.continuous_rpow_const ha.le).comp (continuous_const.sub (joint_gramF f ct))
    have c1 : Joint (1:Kernel X) := continuous_const
    have cD : Joint (1-K) := c1.sub cK
    let c := coef a l.length
    let g := fword f (i::l)
    have cg := ct_word f ct (i::l)
    have cs : Joint (scaleK c (rankKernel g)) := continuous_const.mul (rank_joint cg)
    have pos := energy_positive (show Joint (1-K-scaleK c (rankKernel g)) from cD.sub cs)
      (extract_fractional ha h1.le f bd i l) μ ν
    have one : energy (1:Kernel X) μ ν=0 := energy_of_pot c1 _ _ (by intro x;simp)
    rw [energy_sub cD cs,energy_sub c1 cK,energy_of_pot cK μ ν pot,one,energy_scale,energy_rank cg] at pos
    have cp : 0 < c := coef_pos ha h1 _
    by_contra ne
    have neg := mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    change 0 < c*((∫ x, g x ∂μ)-(∫ x, g x ∂ν))^2 at neg
    linarith

end FractionalEnergy
end


section
open MeasureTheory Real Set Matrix
open scoped RealInnerProductSpace
namespace FractionalEnergy
open SpherePowers VolumeSlots
variable {I X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

lemma compact_ig (f : C(X,ℝ)) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma int_distance (μ : Measure X) [IsProbabilityMeasure μ] (f g : C(X,ℝ)) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ ‖f-g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => f x-g x)
    (ae_of_all _ (fun x => (f-g).norm_coe_le_norm x))
  simpa [Real.norm_eq_abs,integral_sub (compact_ig f μ) (compact_ig g μ)] using h

lemma int_continuous (μ : Measure X) [IsProbabilityMeasure μ] : Continuous (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K:=1)
  intro f g
  rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg,Real.dist_eq,dist_eq_norm]
  exact int_distance μ f g

lemma compact_param {Y : Type} [TopologicalSpace Y] (F : C(Y × X,ℝ)) (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun y => ∫ x, F (y,x) ∂μ) := (int_continuous μ).comp F.curry.continuous

theorem law_of_features (f : I → C(X,ℝ)) (sep : ∀ x y : X, x≠y → ∃ i, f i x≠f i y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ l : List I, (∫ x, fword (fun i => (f i : X → ℝ)) l x ∂μ)=∫ x, fword (fun i => (f i : X → ℝ)) l x ∂ν) :
    μ=ν := by
  let S := Algebra.adjoin ℝ (Set.range f)
  have separates : S.SeparatesPoints := by
    intro x y h;obtain ⟨i,hi⟩ := sep x y h
    exact ⟨_,⟨f i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,hi⟩
  have mon {g : C(X,ℝ)} (hg : g ∈ Submonoid.closure (Set.range f)) :
      ∃ l : List I, ∀ x, g x=fword (fun i => (f i : X → ℝ)) l x := by
    induction hg using Submonoid.closure_induction_left with
    | one => exact ⟨[],fun _ => rfl⟩
    | mul_left a ha b _ ih =>
      obtain ⟨i,rfl⟩ := ha;obtain ⟨l,hl⟩ := ih
      exact ⟨i::l,fun x => congrArg (f i x * ·) (hl x)⟩
  have polys {g : C(X,ℝ)} (hg : g∈S) : (∫ x, g x ∂μ)=∫ x, g x ∂ν := by
    change g∈(Algebra.adjoin ℝ (Set.range f)).toSubmodule at hg
    rw [Algebra.adjoin_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem g h => obtain ⟨l,hl⟩ := mon h;simp_rw [hl];exact hm l
    | zero => simp
    | add a b _ _ ha hb => simp [integral_add (compact_ig a _) (compact_ig b _),ha,hb]
    | smul a g _ hg => simp [integral_const_mul,hg,smul_eq_mul]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let g := F.toContinuousMap
  change (∫ x, g x ∂μ)=(∫ x, g x ∂ν)
  by_contra ne
  let d := |(∫ x, g x ∂μ)-(∫ x, g x ∂ν)|
  have dp : 0<d := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨h,near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints S separates g (d/3) (by linarith)
  have e := polys h.prop
  have a := abs_le.mp (int_distance μ h.val g)
  have b := abs_le.mp (int_distance ν h.val g)
  rcases abs_cases ((∫ x, g x ∂μ)-(∫ x, g x ∂ν)) with pos|neg
  · change |(∫ x, g x ∂μ)-(∫ x, g x ∂ν)|/3 > _ at near
    rw [pos.1] at near;linarith [a.1,b.2]
  · change |(∫ x, g x ∂μ)-(∫ x, g x ∂ν)|/3 > _ at near
    rw [neg.1] at near;linarith [b.1,a.2]

variable {d : ℕ} [NeZero d]
noncomputable def chordFeature (d : ℕ) : Fin (d+1) → C(S d,ℝ) := Fin.cons (ContinuousMap.const _ (Real.sqrt 2)⁻¹)
  (fun j => ⟨fun x => (x:V d) j /(Real.sqrt 2),((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).div_const _⟩)

lemma chord_feature_eq (x y : S d) : gramF (fun i => (chordFeature d i : S d → ℝ)) x y=(1+⟪(x:V d),(y:V d)⟫)/2 := by
  simp only [gramF,Finset.sum_apply,Fin.sum_univ_succ,rankKernel,chordFeature,Fin.cons_zero,Fin.cons_succ,
    ContinuousMap.coe_const,Function.const_apply,ContinuousMap.coe_mk]
  simp only [div_mul_div_comm,←sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),←Finset.sum_div,←inv_pow]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm];ring

lemma chord_bound (x y : S d) : 0 ≤ (1+⟪(x:V d),(y:V d)⟫)/2 ∧ (1+⟪(x:V d),(y:V d)⟫)/2 ≤ 1 := by
  have b := abs_real_inner_le_norm (x:V d) (y:V d)
  rw [SpherePowers.unit,SpherePowers.unit,one_mul,abs_le] at b
  constructor <;> linarith [b.1,b.2]

theorem chord_unique {a : ℝ} (ha : 0 < a) (h1 : a < 1) (μ ν : Measure (S d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (pot : ∀ x : S d, (∫ y : S d, (‖(x:V d)-y‖^2)^a ∂μ)=∫ y : S d, (‖(x:V d)-y‖^2)^a ∂ν) : μ=ν := by
  let f := fun i => (chordFeature d i : S d → ℝ)
  have sep (x y : S d) (ne : x≠y) : ∃ i, chordFeature d i x≠chordFeature d i y := by
    by_contra! e;apply ne;apply Subtype.ext;apply PiLp.ext;intro j
    have h := e j.succ
    change (x:V d) j / Real.sqrt 2=(y:V d) j / Real.sqrt 2 at h
    exact (div_left_inj' (by positivity : Real.sqrt 2≠0)).mp h
  apply law_of_features (chordFeature d) sep
  apply fractional_moments ha h1 f (fun i => (chordFeature d i).continuous) (fun x y => by rw [chord_feature_eq];exact chord_bound ..)
  intro x
  have eq (y : S d) : (‖(x:V d)-y‖^2)^a=(4:ℝ)^a*kernelPower a (gramF f) x y := by
    have h : ‖(x:V d)-y‖^2=4*(1-gramF f x y) := by rw [norm_sub_sq_real,chord_feature_eq,SpherePowers.unit,SpherePowers.unit];ring
    rw [h,Real.mul_rpow (by norm_num) (sub_nonneg.mpr (by rw [chord_feature_eq];exact (chord_bound x y).2))]
    rfl
  have t := pot x
  simp_rw [eq,integral_const_mul] at t
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) a).ne') t

end FractionalEnergy
end


section
open MeasureTheory Matrix Filter Topology
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma frame_scale_all {k : ℕ} (a : ℝ) (p : Fin k → E) (c : Fin k → ℝ) :
    frameEnergy a (fun j => c j • p j)=((∏ j, c j)^2)^a*frameEnergy a p := by
  classical
  let D := Matrix.diagonal c
  have eq : Matrix.gram ℝ (fun j => c j • p j)=D*Matrix.gram ℝ p*D := by
    ext i j;simp [D,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right];ring
  have det : (Matrix.gram ℝ (fun j => c j • p j)).det=(∏ j,c j)^2*(Matrix.gram ℝ p).det := by
    rw [eq,Matrix.det_mul,Matrix.det_mul];simp [D,Matrix.det_diagonal];ring
  rw [frameEnergy,det,Real.mul_rpow (sq_nonneg _) (Matrix.posSemidef_gram ℝ p).det_nonneg];rfl

lemma frame_scale_head {n : ℕ} (a t : ℝ) (x : E) (p : Fin n → E) :
    frameEnergy a (Fin.cons (t • x) p)=(t^2)^a*frameEnergy a (Fin.cons x p) := by
  let c : Fin (n+1) → ℝ := Fin.cons t fun _ => 1
  have eq : Fin.cons (t • x) p=fun j => c j • Fin.cons (α:=fun _ => E) x p j :=
    funext fun i => Fin.cases rfl (fun j => (one_smul ℝ (p j)).symm) i
  rw [eq,frame_scale_all]
  simp [c,Fin.prod_univ_succ]

lemma continuous_consF {T F : Type} [TopologicalSpace T] [TopologicalSpace F] {n : ℕ}
    {x : T → F} {p : T → Fin n → F} (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun t => Fin.cons (α:=fun _ => F) (x t) (p t)) :=
  continuous_pi fun i => Fin.cases hx (fun j => (continuous_apply j).comp hp) i

variable {d n : ℕ} [NeZero d]
noncomputable def iid (d k : ℕ) := Measure.pi (fun _ : Fin k => surface d)
instance iid_prob {k : ℕ} : IsProbabilityMeasure (iid d k) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
instance iid_open {k : ℕ} : Measure.IsOpenPosMeasure (iid d k) := Measure.pi.isOpenPosMeasure _
noncomputable def meanOne (n : ℕ) (a : ℝ) (v : V d) :=
  ∫ u : Fin n → S d, frameEnergy a (Fin.cons v (Subtype.val ∘ u)) ∂iid d n

lemma rot_mean {m : ℕ} (e : V d ≃ₗᵢ[ℝ] V d) (f : (Fin m → S d) → ℝ) :
    (∫ u, f ((rot e) ∘ u) ∂iid d m)=∫ u, f u ∂iid d m := by
  let R := Homeomorph.piCongrRight (fun _ : Fin m => rot e)
  have mp : MeasurePreserving R (iid d m) (iid d m) := measurePreserving_pi _ _ (fun _ => rot_invariant e)
  exact mp.integral_comp R.measurableEmbedding f

lemma meanOne_inv (a : ℝ) (e : V d ≃ₗᵢ[ℝ] V d) (x : V d) : meanOne n a (e x)=meanOne n a x := by
  unfold meanOne
  rw [←rot_mean e (fun u : Fin n → S d => frameEnergy a (Fin.cons (e x) (Subtype.val ∘ u)))]
  apply integral_congr_ae (ae_of_all _ _);intro u
  have eq : Fin.cons (e x) (Subtype.val ∘ (rot e) ∘ u)= e ∘ Fin.cons x (Subtype.val ∘ u) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [eq,energy_iso]

noncomputable def basisTuple {k : ℕ} (h : k≤d) (i : Fin k) : S d :=
  ⟨EuclideanSpace.single (Fin.castLE h i) 1,by simp⟩
lemma basis_energy {k : ℕ} (h : k ≤ d) (a : ℝ) : frameEnergy a (Subtype.val ∘ basisTuple h)=1 := by
  have on : Orthonormal ℝ (Subtype.val ∘ basisTuple h) :=
    EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective h)
  rw [frameEnergy,Matrix.gram_eq_one_iff_orthonormal.mpr on,Matrix.det_one,Real.one_rpow]

lemma meanOne_factor (hd : n+1 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : V d, meanOne n a v=(‖v‖^2)^a*C := by
  let p := basisTuple hd
  let y := (p 0 : V d)
  let C := meanOne n a y
  have scale (t : ℝ) (v : V d) : meanOne n a (t • v)=(t^2)^a*meanOne n a v := by
    unfold meanOne;simp_rw [frame_scale_head,integral_const_mul]
  have pos : 0 < C := by
    let f := fun u : Fin n → S d => frameEnergy a (Fin.cons y (Subtype.val ∘ u))
    have ct : Continuous f := (frame_continuous ha.le).comp (continuous_consF continuous_const
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)))
    have eq : Fin.cons y (Subtype.val ∘ (fun j : Fin n => p j.succ))=(Subtype.val ∘ p) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have one : f (fun j => p j.succ)=1 := (congrArg (frameEnergy a) eq).trans (basis_energy hd a)
    exact integral_pos_of_integrable_nonneg_nonzero ct (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) (x:=fun j => p j.succ) (one.trans_ne one_ne_zero)
  refine ⟨C,pos,fun v => ?_⟩
  by_cases hv : v=0
  · subst v;simpa [Real.zero_rpow ha.ne'] using scale 0 y
  · let b := NormedSpace.normalize v
    have norm : ‖y‖=‖b‖ := (unit (p 0)).trans (NormedSpace.norm_normalize hv).symm
    let e : V d ≃ₗᵢ[ℝ] V d := (ℝ ∙ (y-b))ᗮ.reflection
    have eb : e y=b := Submodule.reflection_sub norm
    have h := meanOne_inv (n:=n) a e y
    rw [eb] at h
    calc
      _ = meanOne n a (‖v‖ • b) := congrArg _ (NormedSpace.norm_smul_normalize v).symm
      _ = _ := by rw [scale,h]

end VolumeSlots
end


section
open MeasureTheory Matrix Filter Topology
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers FractionalEnergy
variable {d n : ℕ} [NeZero d]
noncomputable def mirrorScale (y : S d) (u : V d) := -2*⟪(y:V d),u⟫/‖u‖^2
noncomputable def mirrored (y : S d) (u : V d) : S d := ⟨(y:V d)+mirrorScale y u • u,by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  by_cases hu : u=0
  · simp [hu,unit]
  · rw [norm_add_sq_real,unit,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
    unfold mirrorScale;field_simp [norm_ne_zero_iff.mpr hu] <;> ring⟩

lemma comp_consF {A B : Type} (f : A → B) (x : A) (p : Fin n → A) :
    f ∘ (Fin.cons (α:=fun _ => A) x p)=Fin.cons (f x) (f ∘ p) := funext fun i => Fin.cases rfl (fun _ => rfl) i
lemma swap_slotsF {A : Type} (x y : A) (p : Fin n → A) :
    slots x y p ∘ Equiv.swap (0:Fin (n+2)) 1=slots y x p := by
  funext i;refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i
  · simp [slots,Function.comp_apply]
  · simp [slots,Function.comp_apply]
  · simp [slots,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b.succ) (Fin.succ_succ_ne_one b)]

lemma mirrored_energy {a : ℝ} (ha : 0 ≤ a) (x y : S d) (u : Fin n → V d) :
    simplexEnergy a (Subtype.val ∘ slots x y (mirrored y ∘ u))=
      ((∏ j, mirrorScale y (u j))^2)^a * frameEnergy a (Fin.cons ((x:V d)-y) u) := by
  let z := mirrored y ∘ u
  have eq : simplexEnergy a (Subtype.val ∘ slots x y z)=simplexEnergy a (Subtype.val ∘ slots y x z) := by
    have h := simplex_perm ha (Subtype.val ∘ slots x y z) (Equiv.swap (0:Fin (n+2)) 1)
    rw [Function.comp_assoc,swap_slotsF] at h;exact h.symm
  rw [eq]
  let c : Fin (n+1) → ℝ := Fin.cons 1 (fun j => mirrorScale y (u j))
  let v : Fin (n+1) → V d := Fin.cons ((x:V d)-y) u
  have edge : (fun j : Fin (n+1) => ((slots y x z j.succ : S d):V d)-((slots y x z 0 : S d):V d))=fun j => c j • v j := by
    funext j;refine Fin.cases ?_ (fun i => ?_) j
    · change (x:V d)-y=1 • ((x:V d)-y);simp
    · change (y:V d)+mirrorScale y (u i) • u i-y=_;abel
  change frameEnergy a (fun j : Fin (n+1) => ((slots y x z j.succ : S d):V d)-((slots y x z 0 : S d):V d))=_
  rw [edge,frame_scale_all]
  simp [c,v,Fin.prod_univ_succ]

lemma reflected_potentials {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (μ : Law (S d))
    (eq : obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => μ)=obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => surfaceLaw d))
    (y : S d) (u : Fin n → V d) :
    (∫ x : S d, frameEnergy a (Fin.cons ((x:V d)-y) u) ∂(μ : Measure (S d)))=
      ∫ x : S d, frameEnergy a (Fin.cons ((x:V d)-y) u) ∂surface d := by
  let F := fun (v : Fin n → V d) (x : S d) => frameEnergy a (Fin.cons ((x:V d)-y) v)
  have generic (v : Fin n → V d) (good : ∀ j, ⟪(y:V d),v j⟫≠0) :
      (∫ x, F v x ∂(μ : Measure (S d)))=∫ x, F v x ∂surface d := by
    have nz (j) : v j≠0 := fun h => good j (by rw [h,inner_zero_right])
    have c (j) : mirrorScale y (v j)≠0 := div_ne_zero (mul_ne_zero (by norm_num) (good j)) (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz j)))
    have pos : 0 < ((∏ j,mirrorScale y (v j))^2)^a := Real.rpow_pos_of_pos (sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => c j))) a
    have p := simplex_pinned ha h1 μ eq (Fin.cons y (mirrored y ∘ v))
    change (∫ x, simplexEnergy a (Subtype.val ∘ slots x y (mirrored y ∘ v)) ∂(μ : Measure (S d)))=
      ∫ x, simplexEnergy a (Subtype.val ∘ slots x y (mirrored y ∘ v)) ∂surface d at p
    simp_rw [mirrored_energy ha.le,integral_const_mul] at p
    exact mul_left_cancel₀ pos.ne' p
  let b := fun (t : ℝ) j => u j+t • (y:V d)
  have innerB (t j) : ⟪(y:V d),b t j⟫=⟪(y:V d),u j⟫+t := by
    simp [b,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
  have nonzero : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, ⟪(y:V d),b t j⟫≠0 := by
    apply Filter.eventually_all.mpr;intro j
    simp_rw [innerB]
    by_cases z : ⟪(y:V d),u j⟫=0
    · filter_upwards [self_mem_nhdsWithin] with t ht;simpa [z] using (ne_of_gt ht : t≠0)
    · have h : (⟪(y:V d),u j⟫+0)≠0 := by simpa using z
      exact (continuous_const.add continuous_id).continuousAt.continuousWithinAt.tendsto.eventually_ne h
  let M : C(ℝ × S d,ℝ) := ⟨fun p => F (b p.1) p.2,(frame_continuous ha.le).comp
    (continuous_consF ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
      (continuous_pi fun j => continuous_const.add (continuous_fst.smul continuous_const)))⟩
  have lim (τ : Measure (S d)) [IsProbabilityMeasure τ] :
      Tendsto (fun t => ∫ x, F (b t) x ∂τ) (𝓝[>] 0) (𝓝 (∫ x, F u x ∂τ)) := by
    have bz : b 0=u := by funext j;simp [b]
    rw [←bz]
    exact (compact_param M τ).continuousWithinAt
  apply tendsto_nhds_unique (lim (μ : Measure (S d)))
  apply (lim (surface d)).congr'
  filter_upwards [nonzero] with t ht
  exact (generic (b t) ht).symm

theorem simplex_only_uniform {a : ℝ} (ha : 0 < a) (h1 : a < 1) (hd : n+1 ≤ d) (μ : Law (S d))
    (eq : obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => μ)=obs (simplexMap (n:=n+1) ha.le (inclusion d)) (fun _ => surfaceLaw d)) :
    (μ : Measure (S d))=surface d := by
  obtain ⟨C,cp,hC⟩ := meanOne_factor hd ha
  apply chord_unique ha h1;intro y
  let F := fun (u : Fin n → S d) (x : S d) => frameEnergy a (Fin.cons ((x:V d)-y) (Subtype.val ∘ u))
  have all (u) : (∫ x, F u x ∂(μ : Measure (S d)))=∫ x, F u x ∂surface d :=
    reflected_potentials ha h1.le μ eq y (Subtype.val ∘ u)
  have c : Continuous (Function.uncurry F) := (frame_continuous ha.le).comp
    (continuous_consF ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
      (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)))
  have swap (τ : Measure (S d)) [IsProbabilityMeasure τ] : (∫ u, ∫ x, F u x ∂τ ∂iid d n)=
      (∫ x : S d, (‖(y:V d)-x‖^2)^a*C ∂τ) := by
    rw [integral_integral_swap (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae (ae_of_all _ _);intro x
    rw [norm_sub_rev]
    exact hC ((x:V d)-y)
  have h := congrArg (fun g : (Fin n → S d) → ℝ => ∫ u, g u ∂iid d n) (funext all)
  change (∫ u, ∫ x, F u x ∂(μ : Measure (S d)) ∂iid d n)=(∫ u, ∫ x, F u x ∂surface d ∂iid d n) at h
  rw [swap,swap,integral_mul_const,integral_mul_const] at h
  exact mul_right_cancel₀ cp.ne' h

end VolumeSlots
end


section
open MeasureTheory Matrix Filter Topology
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

noncomputable def shear (c : ℝ) (p : Fin (n+2) → E) : Fin (n+2) → E :=
  Fin.cons (p 0+c • p 1) (fun j => p j.succ)
lemma cross_shear (c : ℝ) (p q : Fin (n+2) → E) : (crossGram (shear c p) q).det=(crossGram p q).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons c fun _ => 0) 1 rfl
  intro i j;refine Fin.cases ?_ (fun l => ?_) i
  · simp [crossGram,shear,inner_add_left,real_inner_smul_left]
  · simp [crossGram,shear]

lemma energy_shear (a c : ℝ) (p : Fin (n+2) → E) : frameEnergy a (shear c p)=frameEnergy a p := by
  have tr (v w : Fin (n+2) → E) : (crossGram v w)ᵀ=crossGram w v := by ext i j;exact real_inner_comm _ _
  apply congrArg (fun v : ℝ => v^a)
  change (crossGram (shear c p) (shear c p)).det=(crossGram p p).det
  rw [cross_shear,←Matrix.det_transpose (crossGram p (shear c p)),tr,cross_shear]

variable {d : ℕ} [NeZero d]
noncomputable def meanTwo (n : ℕ) (a : ℝ) (x y : V d) :=
  ∫ u : Fin n → S d, frameEnergy a (slots x y (Subtype.val ∘ u)) ∂iid d n

lemma meanTwo_inv (a : ℝ) (e : V d ≃ₗᵢ[ℝ] V d) (x y : V d) : meanTwo n a (e x) (e y)=meanTwo n a x y := by
  unfold meanTwo
  rw [←rot_mean e (fun u : Fin n → S d => frameEnergy a (slots (e x) (e y) (Subtype.val ∘ u)))]
  apply integral_congr_ae (ae_of_all _ _);intro u
  have eq : slots (e x) (e y) (Subtype.val ∘ (rot e) ∘ u)=e ∘ slots x y (Subtype.val ∘ u) :=
    funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [eq,energy_iso]

lemma meanTwo_head (a t : ℝ) (x y : V d) : meanTwo n a (t • x) y=(t^2)^a*meanTwo n a x y := by
  unfold meanTwo slots;simp_rw [frame_scale_head,integral_const_mul]

set_option maxHeartbeats 1000000 in
lemma meanTwo_factor (hd : n+2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : S d, meanTwo n a (x:V d) (y:V d)=(1-⟪(y:V d),(x:V d)⟫^2)^a*C := by
  let p := basisTuple hd
  let A := (p 0 : V d)
  let B := (p 1 : V d)
  let C := meanTwo n a A B
  have on : Orthonormal ℝ (Subtype.val ∘ p) := EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective hd)
  have orth : ⟪A,B⟫=0 := on.inner_eq_zero (by exact Fin.zero_ne_one : (0:Fin (n+2))≠1)
  have cp : 0 < C := by
    let f := fun u : Fin n → S d => frameEnergy a (slots A B (Subtype.val ∘ u))
    have ct : Continuous f := (frame_continuous ha.le).comp (continuous_consF continuous_const (continuous_consF continuous_const
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))))
    have eq : slots A B (Subtype.val ∘ (fun j : Fin n => p j.succ.succ))=(Subtype.val ∘ p) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have one : f (fun j => p j.succ.succ)=1 := (congrArg (frameEnergy a) eq).trans (basis_energy hd a)
    exact integral_pos_of_integrable_nonneg_nonzero ct (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) (x:=fun j => p j.succ.succ) (one.trans_ne one_ne_zero)
  have normal (x y : V d) (hx : ‖x‖=1) (hy : ‖y‖=1) (xy : ⟪x,y⟫=0) : meanTwo n a x y=C := by
    let e := (ℝ ∙ (y-B))ᗮ.reflection
    have ey : e y=B := Submodule.reflection_sub (hy.trans (unit (p 1)).symm)
    have xB := e.inner_map_map x y
    rw [ey,xy] at xB
    let g := (ℝ ∙ (e x-A))ᗮ.reflection
    have gx : g (e x)=A := Submodule.reflection_sub ((e.norm_map x).trans (hx.trans (unit (p 0)).symm))
    have gB : g B=B := by
      apply Submodule.reflection_mem_subspace_eq_self
      apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      rw [inner_sub_left,xB,orth,sub_self]
    have h := meanTwo_inv (n:=n) a e x y
    have j := meanTwo_inv (n:=n) a g (e x) B
    rw [ey] at h;rw [gx,gB] at j
    exact h.symm.trans j.symm
  refine ⟨C,cp,fun x y => ?_⟩
  let u := orthPart (y:V d) (x:V d)
  have yn : (y:V d)≠0 := fun h => by have z := unit y;rw [h,norm_zero] at z;norm_num at z
  have ns : ‖u‖^2=1-⟪(y:V d),(x:V d)⟫^2 := by simpa [u,unit] using norm_orth yn (x:V d)
  have sh : meanTwo n a u (y:V d)=meanTwo n a (x:V d) (y:V d) := by
    apply integral_congr_ae (ae_of_all _ _);intro z
    let c := -(⟪(y:V d),(x:V d)⟫/‖(y:V d)‖^2)
    have eq : shear c (slots (x:V d) y (Subtype.val ∘ z))=slots u y (Subtype.val ∘ z) :=
      funext fun i => Fin.cases (by change (x:V d)+(-(⟪(y:V d),(x:V d)⟫/‖(y:V d)‖^2)) • y=orthPart _ _;simp [orthPart,sub_eq_add_neg]) (fun _ => rfl) i
    rw [←eq,energy_shear]
  rw [←sh,←ns]
  by_cases uz : u=0
  · rw [uz];simpa [Real.zero_rpow ha.ne'] using meanTwo_head (n:=n) a 0 A y
  · have uy : ⟪u,(y:V d)⟫=0 := by
      simp [u,orthPart,inner_sub_left,real_inner_smul_left,unit,real_inner_comm (x:V d) (y:V d)]
    have by' : ⟪NormedSpace.normalize u,(y:V d)⟫=0 := by simp [NormedSpace.normalize,real_inner_smul_left,uy]
    calc
      _ = meanTwo n a (‖u‖ • NormedSpace.normalize u) (y:V d) := congrArg (fun w : V d => meanTwo n a w (y:V d)) (NormedSpace.norm_smul_normalize u).symm
      _ = _ := by rw [meanTwo_head,normal _ _ (NormedSpace.norm_normalize uz) (unit y) by']

theorem angular_potentials {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hd : n+2 ≤ d) (μ : Law (S d))
    (eq : obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => μ)=obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => surfaceLaw d)) (y : S d) :
    (∫ x : S d, (1-⟪(y:V d),(x:V d)⟫^2)^a ∂(μ : Measure (S d)))=
      ∫ x : S d, (1-⟪(y:V d),(x:V d)⟫^2)^a ∂surface d := by
  obtain ⟨C,cp,hC⟩ := meanTwo_factor hd ha
  let F := fun (u : Fin n → S d) (x : S d) => frameEnergy a (slots (x:V d) y (Subtype.val ∘ u))
  have all (u) : (∫ x, F u x ∂(μ : Measure (S d)))=∫ x, F u x ∂surface d := by
    have h := frame_pinned ha h1 μ eq (Fin.cons y u)
    simpa only [comp_consF,slots,F] using h
  have c : Continuous (Function.uncurry F) := (frame_continuous ha.le).comp
    (continuous_consF (continuous_subtype_val.comp continuous_snd) (continuous_consF continuous_const
      (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst))))
  have swap (τ : Measure (S d)) [IsProbabilityMeasure τ] : (∫ u, ∫ x, F u x ∂τ ∂iid d n)=
      ∫ x : S d, (1-⟪(y:V d),(x:V d)⟫^2)^a*C ∂τ := by
    rw [integral_integral_swap (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (ae_of_all _ fun x => hC x y)
  have h := congrArg (fun g : (Fin n → S d) → ℝ => ∫ u, g u ∂iid d n) (funext all)
  change (∫ u, ∫ x, F u x ∂(μ : Measure (S d)) ∂iid d n)=(∫ u, ∫ x, F u x ∂surface d ∂iid d n) at h
  rw [swap,swap,integral_mul_const,integral_mul_const] at h
  exact mul_right_cancel₀ cp.ne' h

end VolumeSlots
end


section
open MeasureTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace VolumeSlots
open SpherePowers FractionalEnergy
variable {d n : ℕ} [NeZero d]
noncomputable def antipode (d : ℕ) : S d ≃ₜ S d := rot (LinearIsometryEquiv.neg ℝ)
lemma antipode_val (x : S d) : (antipode d x : V d)=-(x:V d) := rfl
noncomputable def symMeasure (μ : Measure (S d)) :=
  (2:ℝ≥0∞)⁻¹ • μ + (2:ℝ≥0∞)⁻¹ • μ.map (antipode d)
instance sym_prob (μ : Measure (S d)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (symMeasure μ) where
  measure_univ := by
    simp [symMeasure,Measure.add_apply,Measure.smul_apply,Measure.map_apply (antipode d).measurable,ENNReal.inv_two_add_inv_two]

lemma sym_integral (μ : Measure (S d)) [IsProbabilityMeasure μ] (f : C(S d,ℝ)) :
    (∫ x, f x ∂symMeasure μ)=((∫ x, f x ∂μ)+(∫ x, f (antipode d x) ∂μ))/2 := by
  unfold symMeasure
  rw [integral_add_measure ((compact_ig f μ).smul_measure (by norm_num)) ((compact_ig f (μ.map (antipode d))).smul_measure (by norm_num)),integral_smul_measure,integral_smul_measure,
    integral_map (antipode d).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  simp [ENNReal.toReal_inv];ring

lemma surface_anti (f : S d → ℝ) : (∫ x, f (antipode d x) ∂surface d)=∫ x, f x ∂surface d :=
  (rot_invariant (LinearIsometryEquiv.neg ℝ)).integral_comp (antipode d).measurableEmbedding f

noncomputable def axis (i : Fin d) : C(S d,ℝ) :=
  ⟨fun x => (x:V d) i,(PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩
noncomputable def pairAxis (i : Fin d × Fin d) : C(S d,ℝ) := axis i.1 * axis i.2

lemma projective_gram (x y : S d) : gramF (fun i => (pairAxis i : S d → ℝ)) x y=⟪(x:V d),(y:V d)⟫^2 := by
  simp only [gramF,Finset.sum_apply,Fintype.sum_prod_type,rankKernel,pairAxis,ContinuousMap.coe_mul,Pi.mul_apply,
    axis,ContinuousMap.coe_mk,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

lemma word_parity (l : List (Fin d)) :
    (∃ r : List (Fin d × Fin d), ∀ x, fword (fun i => (axis i : S d → ℝ)) l x=fword (fun i => (pairAxis i : S d → ℝ)) r x) ∨
    (∀ x, fword (fun i => (axis i : S d → ℝ)) l (antipode d x) = -fword (fun i => (axis i : S d → ℝ)) l x) := by
  match l with
  | [] => exact Or.inl ⟨[],fun _ => rfl⟩
  | [i] => right;intro x;simp [fword,axis,antipode_val]
  | i::j::r =>
    rcases word_parity r with ⟨s,hs⟩|hr
    · left;refine ⟨(i,j)::s,fun x => ?_⟩
      simp only [fword,hs,pairAxis,ContinuousMap.coe_mul,Pi.mul_apply];ring
    · right;intro x
      simp only [fword,hr x,show axis i (antipode d x) = -axis i x from rfl, show axis j (antipode d x) = -axis j x from rfl];ring
termination_by l.length

lemma pairWord_even (l : List (Fin d × Fin d)) (x : S d) :
    fword (fun i => (pairAxis i : S d → ℝ)) l (antipode d x)=fword (fun i => (pairAxis i : S d → ℝ)) l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [fword,ih]
    apply congrArg (· * _);simp [pairAxis,axis,antipode_val]

theorem frame_only_projective_uniform {a : ℝ} (ha : 0 < a) (h1 : a < 1) (hd : n+2 ≤ d) (μ : Law (S d))
    (eq : obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => μ)=obs (frameMap (k:=n+2) ha.le (inclusion d)) (fun _ => surfaceLaw d)) :
    symMeasure (μ : Measure (S d))=surface d := by
  let f := fun i => (pairAxis i : S d → ℝ)
  have bd (x y : S d) : 0 ≤ gramF f x y ∧ gramF f x y ≤ 1 := by
    rw [projective_gram]
    have h := abs_real_inner_le_norm (x:V d) (y:V d)
    rw [unit,unit,one_mul,abs_le] at h
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤⟪(x:V d),(y:V d)⟫+1 by linarith [h.1])]⟩
  have pm (r) : (∫ x, fword f r x ∂(μ : Measure (S d)))=∫ x, fword f r x ∂surface d := by
    apply fractional_moments ha h1 f (fun i => (pairAxis i).continuous) bd
    intro y
    simpa only [kernelPower,f,projective_gram] using angular_potentials ha h1.le hd μ eq y
  have sep (x y : S d) (ne : x≠y) : ∃ i, axis i x≠axis i y := by
    by_contra! h;exact ne (Subtype.ext (PiLp.ext fun i => h i))
  apply law_of_features axis sep
  intro l
  let g : C(S d,ℝ) := ⟨_,ct_word (fun i => (axis i : S d → ℝ)) (fun i => (axis i).continuous) l⟩
  change (∫ x, g x ∂symMeasure (μ : Measure (S d)))=∫ x, g x ∂surface d
  rw [sym_integral]
  rcases word_parity l with ⟨r,hr⟩|hr
  · have h (x) : g x=fword f r x := hr x
    have e (x) : fword f r (antipode d x)=fword f r x := pairWord_even r x
    simp_rw [h,e,pm r];ring
  · have h (x) : g (antipode d x) = -g x := hr x
    have z := surface_anti g
    simp_rw [h,integral_neg] at z ⊢;linarith

end VolumeSlots
end


section
open MeasureTheory Filter Topology
namespace VolumeSlots
open SpherePowers FractionalEnergy
variable {d n : ℕ} [NeZero d]

def SignInvariant {k : ℕ} (K : PiKernel k (S d)) := ∀ z z' : Fin k → S d,
    (∀ i, z' i=z i ∨ z' i=antipode d (z i)) → K z'=K z

lemma frame_sign {k : ℕ} {a : ℝ} (ha : 0 ≤ a) : SignInvariant (frameMap (k:=k) ha (inclusion d)) := by
  classical
  intro z z' hz
  let c := fun i => if z' i=z i then (1:ℝ) else -1
  have eq : Subtype.val ∘ z'=fun i => c i • (z i : V d) := by
    funext i;rcases hz i with h|h
    · simp [c,h]
    · by_cases s : z' i=z i
      · simp [c,s]
      · simp only [c,if_neg s,neg_one_smul,Function.comp_apply,h,antipode_val]
  have one (i) : c i^2=1 := by dsimp [c];split <;> norm_num
  change frameEnergy a (Subtype.val ∘ z')=frameEnergy a (Subtype.val ∘ z)
  rw [eq,frame_scale_all,←Finset.prod_pow]
  simp [one,Function.comp_def]

theorem obs_of_even {k : ℕ} (K : PiKernel k (S d)) (ev : SignInvariant K) (μ ν : Law (S d))
    (eq : ∀ f : C(S d,ℝ), (∀ x, f (antipode d x)=f x) → (∫ x, f x ∂(μ : Measure (S d)))=∫ x, f x ∂(ν : Measure (S d))) :
    obs K (fun _ => μ)=obs K (fun _ => ν) := by
  induction k with
  | zero =>
    let p : Fin 0 → S d := Fin.elim0
    have c (z : Fin 0 → S d) : K z=K p := congrArg K (Subsingleton.elim _ _)
    unfold obs;simp_rw [c];simp
  | succ k ih =>
    have pure (τ : Law (S d)) : (fun _ : Fin (k+1) => τ)=Fin.cons τ (fun _ => τ) := funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [pure μ,pure ν,obs_split,obs_split]
    have rest (x : S d) : SignInvariant (freeze K x) := by
      intro z z' hz
      apply ev
      exact fun i => Fin.cases (Or.inl rfl) hz i
    have e (x) := ih (freeze K x) (rest x)
    simp_rw [e]
    let f : C(S d,ℝ) := ⟨fun x => obs (freeze K x) (fun _ => ν),obs_freeze_cont _ _⟩
    apply eq f;intro x
    have same : freeze K (antipode d x)=freeze K x := by
      ext z
      exact ev _ _ (fun i => Fin.cases (Or.inr rfl) (fun _ => Or.inl rfl) i)
    change obs (freeze K (antipode d x)) _=obs (freeze K x) _;rw [same]

lemma frame_eq_of_sym {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (μ : Law (S d)) (sym : symMeasure (μ : Measure (S d))=surface d) :
    obs (frameMap (k:=k) ha (inclusion d)) (fun _ => μ)=obs (frameMap (k:=k) ha (inclusion d)) (fun _ => surfaceLaw d) := by
  apply obs_of_even _ (frame_sign ha)
  intro f ef
  have h := sym_integral (μ : Measure (S d)) f
  rw [sym] at h
  simp_rw [ef] at h
  change (∫ x, f x ∂(μ : Measure (S d)))=∫ x, f x ∂surface d
  linarith

/-- In the full simplex range 2 ≤ k ≤ d+1, the uniform probability is the
unique maximizer of every fractional moment 0 < q < 2. Here k=n+2. -/
theorem simplex_equality (q : ℝ) (hq : 0 < q) (h2 : q < 2) (hd : n+1 ≤ d) (μ : Measure (S d)) [IsProbabilityMeasure μ] :
    ((∫ z : Fin (n+2) → S d, (simplexVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => μ))=
      ∫ z : Fin (n+2) → S d, (simplexVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => surface d)) ↔ μ=surface d := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  let a := q/2
  have ha : 0 < a := by dsimp [a];linarith
  have h1 : a < 1 := by dsimp [a];linarith
  let K := simplexMap (n:=n+1) ha.le (inclusion d)
  have eq (z : Fin (n+2) → S d) : (simplexVolume (Subtype.val ∘ z))^q=K z/((n+1).factorial:ℝ)^q := by
    unfold simplexVolume
    rw [Real.div_rpow (show 0 ≤ parallelepipedVolume _ by exact Real.sqrt_nonneg _) (by positivity),volume_rpow];rfl
  simp_rw [eq] at h
  rw [integral_div,integral_div] at h
  have ne : ((n+1).factorial:ℝ)^q ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact simplex_only_uniform ha h1 hd ⟨μ,inferInstance⟩ ((div_left_inj' ne).mp h)

/-- For 2 ≤ k ≤ d and 0 < q < 2 a frame law is maximizing exactly when its
antipodal symmetrization is uniform. Unoriented lines are therefore uniquely distributed. -/
theorem frame_equality (q : ℝ) (hq : 0 < q) (h2 : q < 2) (hd : n+2 ≤ d) (μ : Measure (S d)) [IsProbabilityMeasure μ] :
    ((∫ z : Fin (n+2) → S d, (parallelepipedVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => μ))=
      ∫ z : Fin (n+2) → S d, (parallelepipedVolume (Subtype.val ∘ z))^q ∂Measure.pi (fun _ => surface d)) ↔ symMeasure μ=surface d := by
  let a := q/2
  have ha : 0 < a := by dsimp [a];linarith
  have h1 : a < 1 := by dsimp [a];linarith
  simp_rw [volume_rpow]
  let u : Law (S d) := ⟨μ,inferInstance⟩
  exact ⟨frame_only_projective_uniform ha h1 hd u,frame_eq_of_sym ha.le u⟩

end VolumeSlots
end

#print axioms VolumeSlots.pinned_potentials
#print axioms VolumeSlots.simplex_equality
#print axioms VolumeSlots.frame_equality
