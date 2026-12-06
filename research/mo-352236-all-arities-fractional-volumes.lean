import Mathlib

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

#print axioms VolumeSlots.regular_AF
#print axioms VolumeSlots.finite_supporting
#print axioms VolumeSlots.measure_support
#print axioms VolumeSlots.parallelepiped_max
#print axioms VolumeSlots.simplex_max
