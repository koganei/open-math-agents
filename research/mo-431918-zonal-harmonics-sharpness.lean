import Mathlib

/-!
# Sharpness and exact covariance of normalized zonal harmonics

This file gives the fixed-degree upper bound and its sharp exponent for the
registered MO 431918 statement. It also treats the stronger interpretation in
which the prefactor is independent of the degrees. In dimension 16, orthogonal
axes and degrees 4m give a positive mixed moment with polynomial decay, while
every proposed degree-uniform bound in the small-parameter regime decreases
exponentially. The examples use the classical spherical harmonic addition
formula, derived below for the exact normalization in the registered statement.
Background on the classical formula: https://pure.mpg.de/rest/items/item_3491090_1/component/file_3491091/content
-/

/-!
# Mixed moments of zonal spherical harmonics with nearly orthogonal axes

Source: https://mathoverflow.net/questions/431918

For axes with pairwise absolute inner products at most $\delta$, the proposed
bound for the product moment is a power of $s\delta$ with exponent at least a
universal positive constant times the total degree. We state the bound in the
small-$s\delta$ regime, with the prefactor allowed to depend on the number of
factors and their degrees. Together with $\delta\geq d^{-1/2}$ this imposes
$s\ll d$ as the dimension grows. The harmonics have unit $L^2$ norm for uniform
probability on the sphere and can have either sign.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_431918

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- Surface measure on the sphere divided by its total mass. -/
noncomputable def sphereProbability (d : ℕ) : Measure (Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  (σ Set.univ)⁻¹ • σ

/-- A normalized zonal spherical harmonic is the restriction of a homogeneous harmonic
polynomial whose values on the sphere depend only on the inner product with the axis. -/
def IsZonal {d : ℕ} (a : Sphere d) (k : ℕ) (Z : Sphere d → ℝ) : Prop :=
  (∃ P : MvPolynomial (Fin d) ℝ,
    P.IsHomogeneous k ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
      ∀ x : Sphere d, Z x = MvPolynomial.eval ((x : Space d).ofLp) P) ∧
  (∀ x y : Sphere d,
    ⟪(x : Space d), (a : Space d)⟫ = ⟪(y : Space d), (a : Space d)⟫ → Z x = Z y) ∧
  (∫ x, Z x ^ 2 ∂(sphereProbability d)) = 1


end OMA.S_mo_431918


/-!
# Joint moments of zonal harmonics with nearly orthogonal axes

For degrees k₁,…,kₛ with sum K, the moment is zero when K is odd.
For even K it is bounded by a degree-dependent constant times δ^(K/2),
uniformly in dimension under δ ≥ 1/√d. In particular the registered
bound holds with c=1/2.

**Zonal profile.** Write t=⟨a,x⟩ and b=‖x‖²−t². Homogeneity extends
zonal symmetry to every sphere. Restrict the polynomial to a plane
containing the pole and average the two transverse signs. Its terms
are cⱼ t^(k−2j) b^j. Applying the Euclidean Laplacian gives
  2(j+1)(d−1+2j)cⱼ₊₁ = −(k−2j)(k−2j−1)cⱼ.
Thus the pole value c₀ determines every coefficient, which agrees
with the binomial expansion of the average of ((a+iU)·x)^k for U
uniform in the perpendicular unit sphere. Comparing the middle
coefficient in the 2k-th moment along a+iU+t a bounds the normalized
pole value by choose(2k,k) d^(k/2).

**Mixed moment.** The complex even sphere moment is M(d,m)(v·v)^m,
obtained by polynomial continuation from real directions. Polarization
by finite inclusion-exclusion gives arbitrary joint moments. For
vⱼ=aⱼ+iUⱼ the self-contractions vanish exactly. Conditioning on
independent Uⱼ and using ordinary sphere moments bounds every cross
contraction in Lᵖ by Cₚδ. Integration and the pole normalization
cancel the dimension factors. This proves the bound for arbitrary
fixed degrees, including zero degrees, on the original registered
statement by @deepqntm.

MathOverflow source: https://mathoverflow.net/questions/431918
Lean proof: @koganei.
-/

namespace ZonalCoordinates
open MeasureTheory Set
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := Metric.sphere (0:E d) 1
noncomputable def uniformSphere (d : ℕ) : Measure (S d) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere
noncomputable def moment (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => moment d m * (2*(m:ℝ)+1) / ((d:ℝ)+2*m)
end ZonalCoordinates

section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace ZonalConjectureParts
open OMA.S_mo_431918

/-- Uniformly bounded Laplace representation of a single normalized harmonic. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, 0<A ∧ ∀ (d : ℕ), 2≤d → ∀ (a : Sphere d) (Z : Sphere d → ℝ),
    IsZonal a k Z → ∃ R : Space (d-1) →ₗᵢ[ℝ] Space d,
      (∀ u, ⟪(a:Space d), R u⟫=0) ∧ ∃ b : ℝ, |b|≤A ∧ ∀ x : Sphere d,
        (Z x:ℂ)=(b:ℂ)*∫ u : Sphere (d-1),
          ((Real.sqrt d:ℂ)*((⟪(a:Space d),(x:Space d)⟫:ℝ)+
            Complex.I*(⟪R (u:Space (d-1)),(x:Space d)⟫:ℝ)))^k ∂sphereProbability (d-1)

/-- An estimate for random complex linear forms, with no assumptions on harmonic functions. -/
def H2 : Prop :=
  ∀ (s : ℕ) (k : Fin s → ℕ), 0<s → ∃ B : ℝ, 0<B ∧ ∀ (d : ℕ) (δ : ℝ), 2≤d →
    (Real.sqrt d)⁻¹≤δ → ∀ (a : Fin s → Sphere d) (R : Fin s → Space (d-1) →ₗᵢ[ℝ] Space d),
      (∀ i u, ⟪(a i:Space d),R i u⟫=0) →
      (∀ i j, i≠j → |⟪(a i:Space d),(a j:Space d)⟫|≤δ) →
      ‖∫ x : Sphere d, ∏ i, (∫ u : Sphere (d-1),
        ((Real.sqrt d:ℂ)*((⟪(a i:Space d),(x:Space d)⟫:ℝ)+
          Complex.I*(⟪R i (u:Space (d-1)),(x:Space d)⟫:ℝ)))^(k i) ∂sphereProbability (d-1))
        ∂sphereProbability d‖ ≤ B*((s:ℝ)*δ)^((1/2:ℝ)*∑ i,(k i:ℝ))

open OMA.S_mo_431918 in
theorem main : H1 → H2 → (∃ c : ℝ, 0 < c ∧
      ∀ (s : ℕ) (k : Fin s → ℕ), 0 < s →
        ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (δ : ℝ), 2 ≤ d →
          (Real.sqrt d)⁻¹ ≤ δ → (s : ℝ) * δ ≤ 1 / 2 →
          ∀ (a : Fin s → Sphere d) (Z : Fin s → Sphere d → ℝ),
            (∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ) →
            (∀ i, IsZonal (a i) (k i) (Z i)) →
            |∫ x, ∏ i, Z i x ∂(sphereProbability d)| ≤
              C * ((s : ℝ) * δ) ^ (c * ∑ i, (k i : ℝ))) := by
  intro repr moments
  refine ⟨1/2,by norm_num,?_⟩
  intro s k hs
  choose A hA build using fun i => repr (k i)
  obtain ⟨B,hB,bound⟩ := moments s k hs
  refine ⟨(∏ i, A i)*B,mul_pos (Finset.prod_pos fun i _ => hA i) hB,?_⟩
  intro d δ hd hδ _ a Z ha hz
  choose R hp b hb rep using fun i => build i d hd (a i) (Z i) (hz i)
  let G (i : Fin s) (x : Sphere d) := ∫ u : Sphere (d-1),
    ((Real.sqrt d:ℂ)*((⟪(a i:Space d),(x:Space d)⟫:ℝ)+
      Complex.I*(⟪R i (u:Space (d-1)),(x:Space d)⟫:ℝ)))^(k i) ∂sphereProbability (d-1)
  have pr (x : Sphere d) : ((∏ i, Z i x:ℝ):ℂ)=(∏ i,(b i:ℂ))*∏ i,G i x := by
    push_cast;simp_rw [rep];exact Finset.prod_mul_distrib
  have eq : ((∫ x : Sphere d, (∏ i, Z i x : ℝ) ∂sphereProbability d : ℝ):ℂ)=
      (∏ i,(b i:ℂ))*∫ x : Sphere d, ∏ i, G i x ∂sphereProbability d := by
    rw [←integral_complex_ofReal];simp_rw [pr];rw [integral_const_mul]
  have eq' := congrArg norm eq
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_prod] at eq'
  rw [eq',mul_assoc]
  exact mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hb i))
    (bound d δ hd hδ a R hp ha) (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hA i).le)

end ZonalConjectureParts
end

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal
namespace ZonalSphereMoments
open ZonalCoordinates
variable {n : ℕ} [NeZero n]
instance surface_prob : IsProbabilityMeasure (uniformSphere n) where
  measure_univ := by
    unfold uniformSphere
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
    · exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
    · exact measure_ne_top _ _

instance surface_open : Measure.IsOpenPosMeasure (uniformSphere n) :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

noncomputable def rot {d : ℕ} (e : E d ≃ₗᵢ[ℝ] E d) : S d ≃ₜ S d where
  toFun x := ⟨e x,by simp⟩
  invFun x := ⟨e.symm x,by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma rot_invariant (e : E n ≃ₗᵢ[ℝ] E n) : MeasurePreserving (rot e) (uniformSphere n) (uniformSphere n) := by
  apply MeasurePreserving.smul_measure
  refine ⟨(rot e).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (rot e).continuous.measurable hs,
    Measure.toSphere_apply' _ ((rot e).continuous.measurable hs),Measure.toSphere_apply' _ hs]
  congr 1
  let C := fun t : Set (S n) => Ioo (0:ℝ) 1 • (Subtype.val '' t : Set (E n))
  have eq : C ((rot e) ⁻¹' s) = e ⁻¹' C s := by
    ext v;constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,e y,⟨rot e y,hy,rfl⟩,(map_smul e r (y:E n)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,e.symm y,⟨(rot e).symm y,?_,rfl⟩,?_⟩
      · simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hy
      · apply e.injective
        simpa only [map_smul,e.apply_symm_apply] using he
  change volume (C ((rot e) ⁻¹' s)) = volume (C s)
  rw [eq]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

noncomputable def basisVec (i : Fin n) : E n := EuclideanSpace.single i 1
noncomputable def projection (v : E n) (x : S n) := ⟪v,(x:E n)⟫
lemma cproj (v : E n) : Continuous (projection v) := continuous_const.inner continuous_subtype_val
lemma basis_norm (i : Fin n) : ‖basisVec i‖=1 := by simp [basisVec]
lemma direction_norm (x : S n) : ‖(x:E n)‖=1 := by simpa using x.prop
noncomputable def raw (m : ℕ) (v : E n) := ∫ x : S n, projection v x^(2*m) ∂uniformSphere n
noncomputable def axis (n : ℕ) [NeZero n] (m : ℕ) := raw m (basisVec (0:Fin n))

lemma proj_invariant (f : ℝ → ℝ) (e : E n ≃ₗᵢ[ℝ] E n) (v : E n) :
    (∫ x : S n, f (projection (e v) x) ∂uniformSphere n)=∫ x : S n, f (projection v x) ∂uniformSphere n := by
  rw [←(rot_invariant e).integral_comp (rot e).measurableEmbedding (fun x => f (projection (e v) x))]
  apply integral_congr_ae (ae_of_all _ _);intro x;exact congrArg f (e.inner_map_map v (x:E n))

lemma proj_equal_norm (f : ℝ → ℝ) {v w : E n} (h : ‖v‖=‖w‖) :
    (∫ x : S n, f (projection v x) ∂uniformSphere n)=∫ x : S n, f (projection w x) ∂uniformSphere n := by
  let e := (ℝ ∙ (v-w))ᗮ.reflection
  have eq : e v=w := Submodule.reflection_sub h
  rw [←eq];exact (proj_invariant f e v).symm

lemma raw_radial (m : ℕ) (v : E n) : raw m v=‖v‖^(2*m)*axis n m := by
  let b := basisVec (0:Fin n)
  have eq : ‖v‖=‖‖v‖ • b‖ := by simp [norm_smul,b,basis_norm]
  have e := proj_equal_norm (fun t : ℝ => t^(2*m)) eq
  change raw m v=raw m (‖v‖ • b) at e
  rw [e];simp [raw,axis,b,projection,real_inner_smul_left,mul_pow,integral_const_mul]

lemma coord (i : Fin n) (x : S n) : projection (basisVec i) x=(x:E n) i := by simp [projection,basisVec,EuclideanSpace.inner_single_left]
lemma coord_squares (x : S n) : ∑ i, (projection (basisVec i) x)^2=1 := by
  simp_rw [coord];rw [←EuclideanSpace.real_norm_sq_eq,direction_norm];norm_num

lemma radial_two (i : Fin n) (h : i≠0) (m : ℕ) (t : ℝ) :
    raw m (basisVec (0:Fin n)+t • basisVec i)=(1+t^2)^m*axis n m := by
  have orth : ⟪basisVec (0:Fin n),basisVec i⟫=0 := by simp [basisVec,EuclideanSpace.inner_single_left,PiLp.single_apply,h,Ne.symm h]
  rw [raw_radial,show 2*m=2*m from rfl,pow_mul,norm_add_sq_real,real_inner_smul_right,orth]
  simp [basis_norm,norm_smul,Real.norm_eq_abs,sq_abs]

end ZonalSphereMoments
end

section
open MeasureTheory Filter Topology Set Polynomial
open scoped RealInnerProductSpace
namespace ZonalSphereMoments
open ZonalCoordinates
variable {d : ℕ} [NeZero d]

noncomputable def mixed (i : Fin d) (n k : ℕ) := ∫ x : S d,
  projection (basisVec i) x^k * projection (basisVec (0:Fin d)) x^(n-k) ∂uniformSphere d

lemma orth_coeff (i : Fin d) (hi : i≠0) (m : ℕ) :
    ((2*(m+1)).choose 2:ℝ) * mixed i (2*(m+1)) 2=(m+1:ℕ)*axis d (m+1) := by
  let n := 2*(m+1)
  let b := basisVec (0:Fin d)
  let w := basisVec i
  let P : ℝ[X] := ∑ k ∈ Finset.range (n+1), C ((n.choose k : ℝ)*mixed i n k)*X^k
  have ig (k) : Integrable (fun x : S d => projection w x^k * projection b x^(n-k)) (uniformSphere d) :=
    ((cproj w).pow k |>.mul ((cproj b).pow (n-k))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ev (t : ℝ) : P.eval t=raw (m+1) (b+t • w) := by
    have pt (x : S d) : projection (b+t • w) x^n=∑ k ∈ Finset.range (n+1),
        ((n.choose k : ℝ)*t^k)*(projection w x^k * projection b x^(n-k)) := by
      simp only [projection,inner_add_left,real_inner_smul_left]
      rw [add_comm,add_pow];apply Finset.sum_congr rfl;intro k _;rw [mul_pow];ring
    change _=∫ x, projection (b+t • w) x^n ∂uniformSphere d
    simp_rw [pt]
    rw [integral_finsetSum _ (fun k _ => (ig k).const_mul _)]
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul]
    apply Finset.sum_congr rfl;intro k _;change (_*mixed i n k)*_=(_*_)*mixed i n k;ring
  let Q : ℝ[X] := C (axis d (m+1))*(1+X^2)^(m+1)
  have pq : P=Q := Polynomial.funext (fun t => by rw [ev,radial_two i hi];simp [Q,mul_comm])
  have low : 2∈Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [n];omega)
  have left : P.coeff 2=(n.choose 2 : ℝ)*mixed i n 2 := by simp only [P,finsetSum_coeff,coeff_C_mul_X_pow];simp [low]
  have rhs : ((1+X^2 : ℝ[X])^(m+1)).coeff 2=m+1 := by
    have eq : (1+X^2 : ℝ[X])^(m+1)=expand ℝ 2 ((1+X)^(m+1)) := by simp
    rw [eq,show 2=1*2 from rfl,coeff_expand_mul (by decide : 0<2),coeff_one_add_X_pow]
    simp
  change (n.choose 2 : ℝ)*mixed i n 2=_
  rw [←left,pq,show Q.coeff 2=axis d (m+1)*((1+X^2 : ℝ[X])^(m+1)).coeff 2 by simp [Q],rhs]
  push_cast;ring

lemma axis_step (m : ℕ) : axis d (m+1)*((d:ℝ)+2*m)=axis d m*(2*m+1) := by
  let n := 2*(m+1)
  let b := basisVec (0:Fin d)
  have sub : n-2=2*m := by dsimp [n];omega
  have sum : ∑ i, mixed (d:=d) i n 2=axis d m := by
    unfold mixed;simp_rw [sub]
    rw [←integral_finsetSum (f:=fun i x => projection (basisVec i) x^2 * projection (basisVec (0:Fin d)) x^(2*m)) _ (fun i _ => (((cproj (basisVec i)).pow 2).mul ((cproj b).pow (2*m))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [←Finset.sum_mul,coord_squares,one_mul];rfl
  have diag : mixed (0:Fin d) n 2=axis d (m+1) := by
    unfold mixed;simp_rw [←pow_add,show 2+(n-2)=n by dsimp [n];omega];rfl
  have item (i : Fin d) : (2*(m:ℝ)+1)*mixed i n 2 =
      (if i=0 then 2*(m:ℝ)*axis d (m+1) else 0)+axis d (m+1) := by
    by_cases h : i=0
    · subst i;rw [if_pos rfl,diag];ring
    · rw [if_neg h,zero_add]
      have e := orth_coeff i h m
      rw [Nat.cast_choose_two] at e
      push_cast at e
      apply mul_left_cancel₀ (by positivity : (m:ℝ)+1≠0)
      change ((m:ℝ)+1)*((2*m+1)*mixed i (2*(m+1)) 2)=_
      nlinarith only [e]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d))=Finset.univ) (fun i _ => item i)
  rw [←Finset.mul_sum,sum,Finset.sum_add_distrib] at eq
  simp at eq;linarith

theorem moment_eq (m : ℕ) : axis d m=moment d m := by
  induction m with
  | zero => simp [axis,raw,moment]
  | succ m ih =>
    have s := axis_step (d:=d) m
    have den : 0 < (d:ℝ)+2*m := by
      have h : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      positivity
    rw [moment,←ih,eq_div_iff den.ne'];exact s

end ZonalSphereMoments
end

section
open MeasureTheory Set Polynomial
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates
variable {d : ℕ} [NeZero d]

/-- The even spherical moment identity extends to the complexification of the Euclidean bilinear form. -/
theorem complex_radial (m : ℕ) (u v : E d) :
    (∫ x : S d, ((projection u x : ℂ)+Complex.I*(projection v x : ℂ))^(2*m) ∂uniformSphere d) =
      (moment d m:ℂ) * (((‖u‖^2:ℝ):ℂ)-((‖v‖^2:ℝ):ℂ)+2*Complex.I*(⟪u,v⟫:ℝ))^m := by
  let n := 2*m
  let f (k : ℕ) (x : S d) := projection v x^k * projection u x^(n-k)
  let b (k : ℕ) := ∫ x, f k x ∂uniformSphere d
  have ig (k : ℕ) : Integrable (f k) (uniformSphere d) :=
    (((cproj v).pow k).mul ((cproj u).pow (n-k))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P : ℝ[X] := ∑ k ∈ Finset.range (n+1), C ((n.choose k:ℝ)*b k)*X^k
  let Q : ℝ[X] := C (moment d m)*(C (‖u‖^2)+C (2*⟪u,v⟫)*X+C (‖v‖^2)*X^2)^m
  have ev (t : ℝ) : P.eval t=raw m (u+t • v) := by
    have pt (x : S d) : projection (u+t • v) x^n=∑ k ∈ Finset.range (n+1),
        ((n.choose k : ℝ)*t^k)*f k x := by
      simp only [projection,inner_add_left,real_inner_smul_left,f]
      rw [add_comm,add_pow];apply Finset.sum_congr rfl;intro k _;rw [mul_pow];ring
    change _=∫ x, projection (u+t • v) x^n ∂uniformSphere d
    simp_rw [pt]
    rw [integral_finsetSum _ (fun k _ => (ig k).const_mul _)]
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul]
    apply Finset.sum_congr rfl;intro k _;change (_*b k)*_=(_*_)*b k;ring
  have pq : P=Q := Polynomial.funext fun t => by
    rw [ev,raw_radial,moment_eq,pow_mul,norm_add_sq_real,real_inner_smul_right]
    simp [Q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  have eq := congrArg (fun p : ℝ[X] => p.eval₂ Complex.ofRealHom Complex.I) pq
  have pt (x : S d) : ((projection u x:ℂ)+Complex.I*(projection v x:ℂ))^n =
      ∑ k ∈ Finset.range (n+1), ((n.choose k:ℂ)*Complex.I^k)*(f k x:ℂ) := by
    rw [add_comm,add_pow];apply Finset.sum_congr rfl;intro k _
    simp only [f,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow];ring
  change (∫ x, _^n ∂uniformSphere d)=_
  simp_rw [pt]
  rw [integral_finsetSum _ (fun k _ => (ig k).ofReal.const_mul _)]
  simp only [integral_const_mul,integral_complex_ofReal]
  have hom (x : ℝ) : Complex.ofRealHom x=(x:ℂ) := rfl
  simp only [P,Q,eval₂_finsetSum,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
    hom,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.I_sq] at eq
  convert eq using 1
  · apply Finset.sum_congr rfl;intro k _; change (_*_)*(b k:ℂ)=(_*(b k:ℂ))*_;ring
  · push_cast;ring

end ZonalMoment
end

section
open Finset
namespace ZonalMoment
variable {n : ℕ}
/-- Number of permutations, used so the inclusion-exclusion identity does not require
a particular factorial implementation. -/
noncomputable def multiplicity (n : ℕ) : ℕ :=
  (univ.filter (fun g : Fin n → Fin n => Function.Surjective g)).card

lemma multiplicity_pos (n : ℕ) : 0 < multiplicity n := by
  classical
  exact card_pos.mpr ⟨id,mem_filter.mpr ⟨mem_univ _,Function.surjective_id⟩⟩

private lemma alt_sum (s : Finset (Fin n)) :
    (∑ t ∈ s.powerset, (-1:ℂ)^t.card) = if s=∅ then 1 else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)

private lemma allowed (g : Fin n → Fin n) (s : Finset (Fin n)) :
    (∀ i, g i ∉ s) ↔ s ⊆ (univ.image g)ᶜ := by
  classical
  simp [Finset.subset_iff];aesop

theorem polarization (z : Fin n → ℂ) :
    (∑ s : Finset (Fin n), (-1:ℂ)^s.card * (∑ i, if i∈s then 0 else z i)^n) =
      (multiplicity n:ℂ) * ∏ i, z i := by
  classical
  have term (g : Fin n → Fin n) (s : Finset (Fin n)) :
      (∏ i, if g i ∈ s then (0:ℂ) else z (g i)) =
        if s ⊆ (univ.image g)ᶜ then ∏ i, z (g i) else 0 := by
    by_cases h : ∀ i, g i ∉ s
    · simp [h,(allowed g s).mp h]
    · rw [if_neg (fun hc => h ((allowed _ _).mpr hc))]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  have inner (g : Fin n → Fin n) :
      (∑ s : Finset (Fin n), (-1:ℂ)^s.card *
        (if s ⊆ (univ.image g)ᶜ then ∏ i, z (g i) else 0)) =
        if Function.Surjective g then ∏ i, z i else 0 := by
    let t := (univ.image g)ᶜ
    have hi : (∑ s : Finset (Fin n), (-1:ℂ)^s.card *
        (if s ⊆ t then ∏ i, z (g i) else 0)) =
        (∑ s ∈ t.powerset, (-1:ℂ)^s.card)*(∏ i, z (g i)) := by
      rw [sum_mul]
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter]
      congr 1
      ext s
      simp
    rw [hi,alt_sum]
    have te : t=∅ ↔ Function.Surjective g := by
      change (univ.image g)ᶜ=∅ ↔ _
      rw [compl_eq_empty_iff]
      constructor
      · intro h j
        have hj : j ∈ univ.image g := h.symm ▸ mem_univ j
        simpa using hj
      · intro h;ext j;simp [h j]
    by_cases hg : Function.Surjective g
    · simp only [if_pos (te.mpr hg),one_mul,if_pos hg]
      exact (Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg,hg⟩).prod_comp z
    · simp [hg,te]
  simp_rw [Fintype.sum_pow,mul_sum]
  rw [sum_comm]
  simp_rw [term,inner]
  rw [←sum_filter]
  simp [multiplicity,nsmul_eq_mul]
end ZonalMoment
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates
abbrev Direction (d : ℕ) := E d × E d
noncomputable def lin {d} (u : Direction d) (x : S d) : ℂ :=
  (projection u.1 x:ℂ)+Complex.I*(projection u.2 x:ℂ)
noncomputable def bil {d} (u v : Direction d) : ℂ :=
  ((⟪u.1,v.1⟫-⟪u.2,v.2⟫:ℝ):ℂ)+Complex.I*((⟪u.1,v.2⟫+⟪u.2,v.1⟫:ℝ):ℂ)

lemma clin {d} [NeZero d] (u : Direction d) : Continuous (lin u) :=
  (Complex.continuous_ofReal.comp (cproj u.1)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (cproj u.2)))

lemma lin_sum {α d} (t : Finset α) (f : α → Direction d) (x : S d) :
    lin (∑ i ∈ t, f i) x = ∑ i ∈ t, lin (f i) x := by
  classical
  simp [lin,projection,Prod.fst_sum,Prod.snd_sum,sum_inner,Finset.sum_add_distrib,Finset.mul_sum]

lemma bil_sum {α d} (t : Finset α) (f : α → Direction d) :
    bil (∑ i ∈ t, f i) (∑ i ∈ t, f i)=∑ i ∈ t, ∑ j ∈ t, bil (f i) (f j) := by
  classical
  have he (p q : α → E d) : ⟪∑ i ∈ t,p i,∑ i ∈ t,q i⟫ = ∑ i ∈ t, ∑ j ∈ t,⟪p i,q j⟫ := by
    rw [sum_inner];simp_rw [inner_sum]
  simp only [bil,Prod.fst_sum,Prod.snd_sum,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum,mul_add,Finset.mul_sum]


lemma bil_self {d} (u : Direction d) : bil u u =
    ((‖u.1‖^2:ℝ):ℂ)-((‖u.2‖^2:ℝ):ℂ)+2*Complex.I*(⟪u.1,u.2⟫:ℝ) := by
  simp [bil,real_inner_self_eq_norm_sq,real_inner_comm u.2 u.1];ring

variable {d : ℕ} [NeZero d]
lemma lin_even (m : ℕ) (u : Direction d) :
    (∫ x, lin u x^(2*m) ∂uniformSphere d)=(moment d m:ℂ)*bil u u^m := by
  rw [bil_self];exact complex_radial m u.1 u.2

lemma lin_odd (m : ℕ) (u : Direction d) :
    (∫ x, lin u x^(2*m+1) ∂uniformSphere d)=0 := by
  let e : E d ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.neg ℝ
  have h := (rot_invariant e).integral_comp (rot e).measurableEmbedding (fun x => lin u x^(2*m+1))
  have hneg (x : S d) : lin u (rot e x) = -lin u x := by
    change ((⟪u.1,-(x:E d)⟫:ℝ):ℂ)+Complex.I*((⟪u.2,-(x:E d)⟫:ℝ):ℂ)=_
    simp [lin,projection];ring
  have ho : Odd (2*m+1) := ⟨m,rfl⟩
  simp_rw [hneg,ho.neg_pow] at h
  rw [integral_neg] at h
  linear_combination -h/2

noncomputable def scalarConst : ℕ → ℝ
  | 0 => 1
  | m+1 => scalarConst m*(2*m+1)
lemma scalarConst_pos (m) : 0 < scalarConst m := by
  induction m with
  | zero => simp [scalarConst]
  | succ m ih => dsimp [scalarConst];positivity

lemma scaled_bound (m : ℕ) : 0 ≤ moment d m ∧ moment d m*(d:ℝ)^m ≤ scalarConst m := by
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  induction m with
  | zero => simp [moment,scalarConst]
  | succ m ih =>
    constructor
    · rw [moment];exact div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity)
    · rw [moment,scalarConst,pow_succ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right ih.2 (show (0:ℝ)≤2*m+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hd.le
      have h3 : 0 ≤ scalarConst m*(2*(m:ℝ)+1)*(2*m) := by have := scalarConst_pos m;positivity
      linarith only [h2,h3]
end ZonalMoment
end

section
open MeasureTheory Set Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates
variable {n d : ℕ} [NeZero d]

private lemma masked (s : Finset (Fin n)) (z : Fin n → Direction d) (x : S d) :
    (∑ i, if i∈s then 0 else lin (z i) x)=lin (∑ i ∈ sᶜ,z i) x := by
  rw [lin_sum]
  have conv (i : Fin n) : (if i∈s then 0 else lin (z i) x)=(if i∉s then lin (z i) x else 0) := by split_ifs <;> simp_all
  simp_rw [conv,←sum_filter]
  congr 1; ext; simp

lemma integral_polarized (z : Fin n → Direction d) :
    (multiplicity n:ℂ)*(∫ x, ∏ i, lin (z i) x ∂uniformSphere d) =
     ∑ s : Finset (Fin n), (-1:ℂ)^s.card *
       ∫ x, lin (∑ i ∈ sᶜ,z i) x^n ∂uniformSphere d := by
  rw [←integral_const_mul]
  simp_rw [←polarization,masked]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro s _
    exact (continuous_const.mul ((clin _).pow n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mixed_odd (z : Fin n → Direction d) (ho : Odd n) :
    (∫ x, ∏ i, lin (z i) x ∂uniformSphere d)=0 := by
  have h := integral_polarized z
  obtain ⟨m,hm⟩ := ho
  conv_rhs at h => simp only [hm,lin_odd,mul_zero,sum_const_zero]
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (multiplicity_pos n).ne')

noncomputable def polConst (n m : ℕ) : ℝ :=
  (2:ℝ)^n * scalarConst m * ((n:ℝ)^2)^m

lemma mixed_even {m : ℕ} (hn : n=2*m) (z : Fin n → Direction d)
    {B : ℝ} (hB : 0≤B) (hz : ∀ i j, ‖bil (z i) (z j)‖≤B) :
    (d:ℝ)^m * ‖∫ x, ∏ i, lin (z i) x ∂uniformSphere d‖ ≤ polConst n m * B^m := by
  have bd (t : Finset (Fin n)) : ‖bil (∑ i∈t,z i) (∑ i∈t,z i)‖ ≤ (n:ℝ)^2*B := by
    rw [bil_sum]
    calc
      _ ≤ ∑ i∈t, ‖∑ j∈t, bil (z i) (z j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i∈t, ∑ _j∈t, B := sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => hz i j)
      _ = ((t.card:ℝ)^2)*B := by simp [nsmul_eq_mul];ring
      _ ≤ _ := by
        gcongr
        have hn : t.card≤n := by simpa using card_le_univ t
        exact_mod_cast hn
  let J := ∫ x, ∏ i, lin (z i) x ∂uniformSphere d
  have multi : (1:ℝ) ≤ multiplicity n := by exact_mod_cast multiplicity_pos n
  have red : ‖J‖ ≤ ‖(multiplicity n:ℂ)*J‖ := by
    rw [norm_mul,Complex.norm_natCast]; exact le_mul_of_one_le_left (norm_nonneg _) multi
  have h := integral_polarized z
  change (multiplicity n:ℂ)*J = _ at h
  have one (t : Finset (Fin n)) :
      (d:ℝ)^m * ‖(-1:ℂ)^t.card * (∫ x, lin (∑ i∈tᶜ,z i) x^n ∂uniformSphere d)‖ ≤
        scalarConst m * ((n:ℝ)^2*B)^m := by
    have form (w : Direction d) : (∫ x, lin w x^n ∂uniformSphere d)=(moment d m:ℂ)*bil w w^m := by simpa only [hn] using lin_even m w
    rw [form,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (scaled_bound (d:=d) m).1,norm_pow]
    rw [←mul_assoc,mul_comm ((d:ℝ)^m)]
    exact mul_le_mul (scaled_bound m).2 (pow_le_pow_left₀ (norm_nonneg _) (bd _) _) (by positivity) (scalarConst_pos _).le
  change (d:ℝ)^m * ‖J‖ ≤ _
  calc
    _ ≤ (d:ℝ)^m * ‖(multiplicity n:ℂ)*J‖ := by gcongr
    _ ≤ (d:ℝ)^m * (∑ t : Finset (Fin n), ‖(-1:ℂ)^t.card * (∫ x, lin (∑ i∈tᶜ,z i) x^n ∂uniformSphere d)‖) := by
      rw [h];gcongr;exact norm_sum_le _ _
    _ ≤ ∑ _t : Finset (Fin n), scalarConst m * ((n:ℝ)^2*B)^m := by
      rw [Finset.mul_sum];exact sum_le_sum fun t _ => one t
    _ = _ := by simp [polConst,nsmul_eq_mul,mul_pow]; ring
end ZonalMoment
end

section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates
variable {s d : ℕ} [NeZero d]
noncomputable def scaledLin (z : Direction d) (x : S d) : ℂ := (Real.sqrt d:ℂ)*lin z x
noncomputable def grouped (k : Fin s → ℕ) (z : Fin s → Direction d) : ℂ :=
  ∫ x, ∏ i, scaledLin (z i) x^k i ∂uniformSphere d
def label (k : Fin s → ℕ) (i : Fin (∑ j,k j)) : Fin s := (finSigmaFinEquiv.symm i : (j:Fin s) × Fin (k j)).1

lemma repeats (k : Fin s → ℕ) (f : Fin s → ℂ) :
    (∏ j : Fin (∑ i,k i),f (label k j))=∏ i, f i^k i := by
  let e : ((j:Fin s) × Fin (k j)) ≃ Fin (∑ i,k i) := finSigmaFinEquiv
  change (∏ j, (fun p : (j:Fin s) × Fin (k j) => f p.1) (e.symm j))=_
  calc
    _ = ∏ p : (j:Fin s) × Fin (k j), f p.1 := e.symm.prod_comp (fun p => f p.1)
    _ = _ := by rw [Fintype.prod_sigma];simp

lemma grouped_eq (k : Fin s → ℕ) (z : Fin s → Direction d) :
    grouped k z=(Real.sqrt d:ℂ)^(∑ i,k i)*
      ∫ x, ∏ j, lin (z (label k j)) x ∂uniformSphere d := by
  unfold grouped
  simp_rw [scaledLin,mul_pow,Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum,integral_const_mul]
  congr 1
  apply integral_congr_ae (ae_of_all _ _)
  intro x;exact (repeats k (fun i => lin (z i) x)).symm

lemma grouped_odd (k : Fin s → ℕ) (ho : Odd (∑ i,k i)) (z : Fin s → Direction d) :
    grouped k z=0 := by rw [grouped_eq,mixed_odd _ ho,mul_zero]

lemma grouped_even (k : Fin s → ℕ) (hs : 0<s) {m : ℕ} (hm : (∑ i,k i)=2*m)
    (z : Fin s → Direction d) :
    ‖grouped k z‖ ≤ polConst (∑ i,k i) m * ∑ i, ∑ j, ‖bil (z i) (z j)‖^m := by
  let a : Fin s := ⟨0,hs⟩
  let f (p : Fin s × Fin s) := ‖bil (z p.1) (z p.2)‖
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image univ f (show univ.Nonempty from ⟨(a,a),mem_univ _⟩)
  have bound (i j : Fin s) : ‖bil (z i) (z j)‖≤f p := hp (i,j) (mem_univ _)
  have ev := mixed_even hm (fun j => z (label k j)) (B:=f p) (norm_nonneg _) (fun i j => bound _ _)
  have sq : ‖(Real.sqrt d:ℂ)^(∑ i,k i)‖=(d:ℝ)^m := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hm,pow_mul,Real.sq_sqrt (by positivity)]
  rw [grouped_eq,norm_mul,sq]
  apply ev.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold polConst;have := scalarConst_pos m;positivity)
  calc
    f p^m ≤ ∑ j, ‖bil (z p.1) (z j)‖^m := single_le_sum (f:=fun j => ‖bil (z p.1) (z j)‖^m) (fun j _ => pow_nonneg (norm_nonneg _) _) (mem_univ p.2)
    _ ≤ ∑ i, ∑ j, ‖bil (z i) (z j)‖^m := single_le_sum (f:=fun i => ∑ j, ‖bil (z i) (z j)‖^m) (fun i _ => sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) _) (mem_univ p.1)
end ZonalMoment
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments

abbrev Equator (d : ℕ) := E (d-1) →ₗᵢ[ℝ] E d
noncomputable def liftDir {d} (a : S d) (R : Equator d) (u : S (d-1)) : Direction d :=
  ((a:E d),R (u:E (d-1)))
def Perp {d} (a : S d) (R : Equator d) := ∀ y, ⟪(a:E d),R y⟫=0

lemma null_lift {d} (a : S d) (R : Equator d) (hp : Perp a R) (u : S (d-1)) :
    bil (liftDir a R u) (liftDir a R u)=0 := by
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  have hu : ‖(u:E (d-1))‖=1 := by simpa using u.prop
  rw [bil_self]
  simp [liftDir,ha,hu,hp (u:E (d-1))]

lemma delta_pos {d : ℕ} (hd : 2≤d) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ) : 0<δ := by
  have hd' : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  exact (inv_pos.mpr (Real.sqrt_pos.mpr hd')).trans_le hδ

lemma inverse_dim {d : ℕ} (hd : 2≤d) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ) :
    1 ≤ (d-1:ℕ)*((2:ℝ)*δ^2) := by
  have hdp : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have ht : 1 ≤ Real.sqrt d * δ := by
    rw [mul_comm,←div_le_iff₀ (Real.sqrt_pos.mpr hdp),one_div];exact hδ
  have hsq : 1≤(d:ℝ)*δ^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) ht 2
    simpa only [one_pow,mul_pow,Real.sq_sqrt hdp.le] using hh
  have htwo : (2:ℝ)≤d := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega : 1≤d)]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (sq_nonneg δ)]

lemma equator_even {d : ℕ} (hd : 2≤d) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ)
    (R : Equator d) (w : E d) (hw : ‖w‖≤1) (m : ℕ) :
    (∫ y : S (d-1), |⟪w,R (y:E (d-1))⟫|^(2*m) ∂uniformSphere (d-1)) ≤
      scalarConst m * (2:ℝ)^m * δ^(2*m) := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  let v := (ContinuousLinearMap.adjoint R.toContinuousLinearMap) w
  have ha (x : E (d-1)) : ⟪v,x⟫=⟪w,R x⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ x w
  have hnorm : ‖v‖≤1 := by
    have h := real_inner_le_norm w (R v)
    rw [←ha,real_inner_self_eq_norm_sq,R.norm_map] at h
    nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg v),sq_nonneg (‖v‖-1)]
  have eq : (∫ y : S (d-1), |⟪w,R (y:E (d-1))⟫|^(2*m) ∂uniformSphere (d-1))=
      ‖v‖^(2*m)*moment (d-1) m := by
    rw [←moment_eq,←raw_radial]
    apply integral_congr_ae (ae_of_all _ _)
    intro y
    rw [←ha]
    exact (show Even (2*m) from ⟨m,by omega⟩).pow_abs _
  rw [eq]
  have hscale := scaled_bound (d:=d-1) m
  have hsmall : ‖v‖^(2*m)≤1 := pow_le_one₀ (norm_nonneg _) hnorm
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (inverse_dim hd hδ) m
  simp only [one_pow,mul_pow,←pow_mul] at hpow
  calc
    _ ≤ moment (d-1) m := mul_le_of_le_one_left hscale.1 hsmall
    _ ≤ moment (d-1) m * (((d-1:ℕ):ℝ)^m*(2^m*δ^(2*m))) := le_mul_of_one_le_right hscale.1 hpow
    _ ≤ _ := by
      rw [←mul_assoc]
      calc
        _ ≤ scalarConst m * (2^m*δ^(2*m)) := by
          apply mul_le_mul_of_nonneg_right hscale.2
          have hpos := delta_pos hd hδ
          positivity
        _ = _ := by ring
end ZonalMoment
end

section
open MeasureTheory Set ProbabilityTheory
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
abbrev Aux (s d : ℕ) := Fin s → S (d-1)
noncomputable def auxLaw (s d : ℕ) := Measure.pi (fun _ : Fin s => uniformSphere (d-1))
instance aux_prob (s d) [NeZero (d-1)] : IsProbabilityMeasure (auxLaw s d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin s => uniformSphere (d-1))))

lemma two_coordinates {s d} [NeZero (d-1)] (i j : Fin s) (hij : i≠j)
    (f : S (d-1) × S (d-1) → ℝ) (hf : Continuous f) :
    (∫ y : Aux s d, f (y i,y j) ∂auxLaw s d)=
      ∫ u, ∫ v, f (u,v) ∂uniformSphere (d-1) ∂uniformSphere (d-1) := by
  let μ := fun _ : Fin s => uniformSphere (d-1)
  have ind := iIndepFun_pi (μ:=μ) (X:=fun _ => id) fun _ => aemeasurable_id
  have eq := (ind.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  change Measure.map (fun y : Aux s d => (y i,y j)) (Measure.pi μ) =
    (Measure.map (Function.eval i) (Measure.pi μ)).prod (Measure.map (Function.eval j) (Measure.pi μ)) at eq
  rw [(measurePreserving_eval μ i).map_eq,(measurePreserving_eval μ j).map_eq] at eq
  change (∫ y : Aux s d, f ((fun x : Aux s d => (x i,x j)) y) ∂Measure.pi μ)=_
  rw [←integral_map (by fun_prop) hf.aestronglyMeasurable,eq]
  exact integral_prod _ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private lemma add_power (p : ℕ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)^p ≤ (2:ℝ)^p*(a^p+b^p) := by
  rcases le_total a b with h | h
  · calc
      _ ≤ (2*b)^p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow];gcongr;exact le_add_of_nonneg_left (by positivity)
  · calc
      _ ≤ (2*a)^p := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow];gcongr;exact le_add_of_nonneg_right (by positivity)

lemma form_power {d} (u v : Direction d) (p : ℕ) :
    ‖bil u v‖^p ≤ (4:ℝ)^p *
      ((|⟪u.1,v.1⟫|^p+|⟪u.2,v.2⟫|^p)+(|⟪u.1,v.2⟫|^p+|⟪u.2,v.1⟫|^p)) := by
  let a := |⟪u.1,v.1⟫|
  let b := |⟪u.2,v.2⟫|
  let c := |⟪u.1,v.2⟫|
  let e := |⟪u.2,v.1⟫|
  have h : ‖bil u v‖≤(a+b)+(c+e) := by
    unfold bil
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (abs_sub _ _) (abs_add_le _ _)
  calc
    _ ≤ ((a+b)+(c+e))^p := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ (2:ℝ)^p*((a+b)^p+(c+e)^p) := add_power p (by dsimp [a,b];positivity) (by dsimp [c,e];positivity)
    _ ≤ (2:ℝ)^p*(2^p*(a^p+b^p)+2^p*(c^p+e^p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_power _ (abs_nonneg _) (abs_nonneg _)) (add_power _ (abs_nonneg _) (abs_nonneg _))
    _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring

lemma unit_norm {d} (x : S d) : ‖(x:E d)‖=1 := by simpa using x.prop

noncomputable def edgeConst (m : ℕ) : ℝ := (4:ℝ)^(2*m)*(1+3*(scalarConst m * 2^m))
lemma edgeConst_pos (m : ℕ) : 0<edgeConst m := by unfold edgeConst;have := scalarConst_pos m;positivity

lemma pair_even {s d : ℕ} (hd : 2≤d) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ)
    (a : Fin s → S d) (R : Fin s → Equator d) (i j : Fin s) (hij : i≠j)
    (haxes : |⟪(a i:E d),(a j:E d)⟫|≤δ) (m : ℕ) :
    (∫ y : Aux s d, ‖bil (liftDir (a i) (R i) (y i)) (liftDir (a j) (R j) (y j))‖^(2*m) ∂auxLaw s d)
      ≤ edgeConst m * δ^(2*m) := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  let pp := 2*m
  let p (w v : E d) := |⟪w,v⟫|^pp
  let C := scalarConst m*(2:ℝ)^m*δ^pp
  let U (t : Fin s) (x : S (d-1)) := R t (x:E (d-1))
  have cont (t) : Continuous (U t) := (R t).continuous.comp continuous_subtype_val
  have cp : Continuous (Function.uncurry p) := by unfold p;fun_prop
  have axes : p (a i:E d) (a j:E d) ≤ δ^pp := pow_le_pow_left₀ (abs_nonneg _) haxes _
  have proj (w : E d) (hw : ‖w‖≤1) (t : Fin s) :
      (∫ v, p w (U t v) ∂uniformSphere (d-1))≤C := equator_even hd hδ (R t) w hw m
  have cond (w : E d) (hw : ‖w‖≤1) (t : Fin s) :
      (∫ y : Aux s d, p w (U t (y t)) ∂auxLaw s d)≤C := by
    change (∫ y : Aux s d, (fun v => p w (U t v)) (y t) ∂Measure.pi (fun _ : Fin s => uniformSphere (d-1)))≤C
    rw [integral_comp_eval (μ:=fun _ : Fin s => uniformSphere (d-1)) (i:=t) (f:=fun v => p w (U t v)) (show Continuous (fun v => p w (U t v)) from cp.comp (continuous_const.prodMk (cont t))).aestronglyMeasurable]
    exact proj w hw t
  have pair : (∫ y : Aux s d, p (U i (y i)) (U j (y j)) ∂auxLaw s d)≤C := by
    have h := two_coordinates (d:=d) i j hij (fun q => p (U i q.1) (U j q.2))
      (cp.comp (((cont i).comp continuous_fst).prodMk ((cont j).comp continuous_snd)))
    rw [h]
    calc
      _ ≤ ∫ _x : S (d-1), C ∂uniformSphere (d-1) := integral_mono_of_nonneg
        (ae_of_all _ fun x => integral_nonneg fun y => pow_nonneg (abs_nonneg _) _)
        (integrable_const _) (ae_of_all _ fun x => proj _ (by simp [U,unit_norm]) _)
      _ = _ := by simp
  have swap (y : Aux s d) : p (U i (y i)) (a j:E d)=p (a j:E d) (U i (y i)) := by simp [p,real_inner_comm]
  let F (y : Aux s d) := bil (liftDir (a i) (R i) (y i)) (liftDir (a j) (R j) (y j))
  have cF : Continuous F := by unfold F bil liftDir;fun_prop
  have pt (y : Aux s d) : ‖F y‖^pp≤4^pp*((p (a i:E d) (a j:E d)+p (U i (y i)) (U j (y j)))+
      (p (a i:E d) (U j (y j))+p (a j:E d) (U i (y i)))) := by
    rw [←swap];exact form_power _ _ _
  have integr (g : Aux s d → ℝ) (hg : Continuous g) : Integrable g (auxLaw s d) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pc (f g : Aux s d → E d) (hf : Continuous f) (hg : Continuous g) :
      Integrable (fun y => p (f y) (g y)) (auxLaw s d) := integr _ (cp.comp (hf.prodMk hg))
  have cu (t : Fin s) : Continuous (fun y : Aux s d => U t (y t)) := (cont t).comp (continuous_apply t)
  have hi := integral_mono (integr _ (cF.norm.pow pp))
    ((((integrable_const _).add (pc _ _ (cu i) (cu j))).add
      ((pc _ _ continuous_const (cu j)).add (pc _ _ continuous_const (cu i)))).const_mul _) pt
  simp only [Pi.add_apply,integral_const_mul] at hi
  have hA : Integrable (fun _y : Aux s d => p (a i:E d) (a j:E d)) (auxLaw s d) := integrable_const _
  have hB := pc _ _ (cu i) (cu j)
  have hC := pc (fun _ => (a i:E d)) _ continuous_const (cu j)
  have hD := pc (fun _ => (a j:E d)) _ continuous_const (cu i)
  have hab := hA.add hB
  have hcd := hC.add hD
  have line := integral_add hab hcd
  simp only [Pi.add_apply] at line
  rw [line,integral_add hA hB,integral_add hC hD] at hi
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hi
  apply hi.trans
  calc
    _ ≤ (4:ℝ)^pp*((δ^pp+C)+(C+C)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add axes pair) (add_le_add (cond _ (unit_norm _).le _) (cond _ (unit_norm _).le _))
    _ = _ := by unfold edgeConst C pp;ring
end ZonalMoment
end

section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
noncomputable def laplace {d} (a : S d) (R : Equator d) (k : ℕ) (x : S d) : ℂ :=
  ∫ u : S (d-1), lin (liftDir a R u) x ^ k ∂uniformSphere (d-1)

lemma representation_scaled {d : ℕ} (hd : 2≤d) (a : S d) (R : Equator d)
    (k : ℕ) (Z : S d → ℝ) (h : ∀ x, (Z x:ℂ)=(Z a:ℂ)*laplace a R k x) :
    ∀ x, (Z x:ℂ)=((Z a/(Real.sqrt d)^k:ℝ):ℂ)*
      ∫ u : S (d-1), scaledLin (liftDir a R u) x^k ∂uniformSphere (d-1) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  intro x
  rw [h]
  simp only [scaledLin,mul_pow,integral_const_mul,Complex.ofReal_div,Complex.ofReal_pow]
  rw [←mul_assoc,div_mul_cancel₀ _ (by exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd').ne'))]
  rfl

lemma representation_product {s d : ℕ} (hd : 2≤d) (k : Fin s → ℕ) (a : Fin s → S d)
    (Z : Fin s → S d → ℝ) (R : Fin s → Equator d) (β : Fin s → ℝ)
    (hr : ∀ i x, (Z i x:ℂ)=(β i:ℂ)*∫ u : S (d-1), scaledLin (liftDir (a i) (R i) u) x^(k i) ∂uniformSphere (d-1)) :
    ((∫ x, (∏ i, Z i x : ℝ) ∂uniformSphere d : ℝ):ℂ)=(∏ i,(β i:ℂ))*
      ∫ y : Aux s d, grouped k (fun i => liftDir (a i) (R i) (y i)) ∂auxLaw s d := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (d-1) := ⟨by omega⟩
  let f (x : S d) (y : Aux s d) := ∏ i, scaledLin (liftDir (a i) (R i) (y i)) x^k i
  have eq (x : S d) : ((∏ i,Z i x:ℝ):ℂ)=(∏ i,(β i:ℂ))*∫ y, f x y ∂auxLaw s d := by
    push_cast
    simp_rw [hr]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (integral_fintype_prod_eq_prod _).symm
  have cf : Continuous f.uncurry := by
    unfold f Function.uncurry scaledLin lin liftDir projection
    fun_prop
  rw [←integral_complex_ofReal]
  simp_rw [eq]
  rw [integral_const_mul,integral_integral_swap_of_hasCompactSupport cf (HasCompactSupport.of_compactSpace _)]
  rfl
end ZonalMoment
end

section
open MeasureTheory Set Polynomial
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
variable {d : ℕ} [NeZero d]

/-- Extract the middle coefficient of the sphere moment along a null direction plus
a formal multiple of its pole. All terms of lower order vanish. -/
lemma pole_mixed (a : S d) (R : Equator d) (hp : Perp a R) (u : S (d-1)) (k : ℕ) :
    ((2*k).choose k : ℂ) * (∫ x, (lin (liftDir a R u) x)^k * (projection (a:E d) x:ℂ)^k ∂uniformSphere d) =
        (moment d k:ℂ)*(2:ℂ)^k := by
  let z := liftDir a R u
  let b := (a:E d)
  let n := 2*k
  let g (j : ℕ) (x : S d) := (projection b x:ℂ)^j * lin z x^(n-j)
  let c (j : ℕ) := ∫ x, g j x ∂uniformSphere d
  have ig (j : ℕ) : Integrable (g j) (uniformSphere d) :=
    (((Complex.continuous_ofReal.comp (cproj b)).pow j).mul ((clin z).pow (n-j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P : ℂ[X] := ∑ j ∈ Finset.range (n+1), C ((n.choose j:ℂ)*c j)*X^j
  let Q : ℂ[X] := C (moment d k:ℂ)*(X*(C 2+X))^k
  have ev (t : ℝ) : P.eval (t:ℂ)= (moment d k:ℂ)*((t:ℂ)*(2+t))^k := by
    let w : Direction d := ((1+t) • b,z.2)
    have sum (x : S d) : lin w x^n=∑ j ∈ Finset.range (n+1), ((n.choose j:ℂ)*(t:ℂ)^j)*g j x := by
      have he : lin w x=(t:ℂ)*(projection b x:ℂ)+lin z x := by
        simp [lin,w,z,b,liftDir,projection,real_inner_smul_left];ring
      rw [he,add_pow]
      apply Finset.sum_congr rfl;intro j _;simp only [g,mul_pow];ring
    have ep : P.eval (t:ℂ)=(∫ x, lin w x^n ∂uniformSphere d) := by
      simp_rw [sum];rw [integral_finsetSum _ (fun j _ => (ig j).const_mul _)]
      simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul]
      apply Finset.sum_congr rfl;intro j _;change (_*c j)*_=(_*_)*c j;ring
    have hb : bil w w=(t:ℂ)*(2+t) := by
      have ha : ‖(a:E d)‖=1 := by simpa using a.prop
      have hu : ‖(u:E (d-1))‖=1 := by simpa using u.prop
      rw [bil_self]
      simp [w,z,b,liftDir,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ha,hu,
        real_inner_smul_left,hp (u:E (d-1))]
      ring
    rw [ep,lin_even,hb]
  have pq : P=Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s:=Set.range ((↑) : ℝ → ℂ))
    · rintro _ ⟨t,rfl⟩
      simpa [Q] using ev t
    · exact Set.infinite_range_of_injective Complex.ofReal_injective
  have hj : k∈Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [n];omega)
  have left : P.coeff k=(n.choose k:ℂ)*c k := by simp only [P,finsetSum_coeff,coeff_C_mul_X_pow];simp [hj]
  have right : Q.coeff k=(moment d k:ℂ)*2^k := by
    simp [Q,mul_pow,coeff_C_mul,coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
  have eq := congrArg (fun p : ℂ[X] => p.coeff k) pq
  change P.coeff k=Q.coeff k at eq
  rw [left,right] at eq
  convert eq using 2
  apply integral_congr_ae (ae_of_all _ _);intro x
  change lin (liftDir a R u) x^k*(projection (a:E d) x:ℂ)^k = (projection (a:E d) x:ℂ)^k*lin (liftDir a R u) x^(2*k-k)
  rw [show 2*k-k=k by omega,mul_comm]
end ZonalMoment
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
variable {d : ℕ} [NeZero d]

lemma scaled_lower (m : ℕ) : 1 ≤ moment d m*(d:ℝ)^m := by
  have hd : (1:ℝ)≤d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  induction m with
  | zero => simp [moment]
  | succ m ih =>
    have den : 0<(d:ℝ)+2*m := by positivity
    rw [moment,pow_succ,div_mul_eq_mul_div,le_div_iff₀ den]
    have mul := mul_le_mul_of_nonneg_right ih (show (0:ℝ)≤(2*m+1)*(d:ℝ) by positivity)
    nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (sub_nonneg.mpr hd)]

lemma normalized_cov {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → ℝ) (hf : Integrable (fun x => f x^2) μ)
    (hg : Integrable (fun x => g x^2) μ) (hfg : Integrable (fun x => f x*g x) μ)
    (hu : (∫ x, f x^2 ∂μ)=1) :
    (∫ x, f x*g x ∂μ)^2 ≤ ∫ x, g x^2 ∂μ := by
  let c := ∫ x, f x*g x ∂μ
  have nn : 0≤∫ x, (c^2*f x^2-2*c*(f x*g x))+g x^2 ∂μ := by
    apply integral_nonneg;intro x
    change (0:ℝ) ≤ (c^2*f x^2-2*c*(f x*g x))+g x^2
    rw [show (c^2*f x^2-2*c*(f x*g x))+g x^2=(c*f x-g x)^2 by ring]
    exact sq_nonneg _
  have line := integral_add ((hf.const_mul (c^2)).sub (hfg.const_mul (2*c))) hg
  simp only [Pi.sub_apply] at line
  rw [line,integral_sub (hf.const_mul _) (hfg.const_mul _),
    integral_const_mul,integral_const_mul,hu] at nn
  change c^2≤_;change 0≤c^2*1-2*c*c+_ at nn;linarith

lemma peak_bound (hd : 2≤d) (a : S d) (R : Equator d) (hp : Perp a R) (k : ℕ)
    (Z : S d → ℝ) (hz : OMA.S_mo_431918.IsZonal a k Z)
    (hr : ∀ x, (Z x:ℂ)=(Z a:ℂ)*laplace a R k x) :
    |Z a| ≤ ((2*k).choose k:ℝ) * (Real.sqrt d)^k := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  let g (x : S d) := projection (a:E d) x^k
  let c := ∫ x, Z x*g x ∂uniformSphere d
  let M := moment d k
  let N : ℝ := (2*k).choose k
  have cg : Continuous g := (cproj _).pow k
  have cz : Continuous Z := by
    obtain ⟨P,_,_,h⟩ := hz.1
    rw [funext h]
    exact P.continuous_eval.comp (by fun_prop)
  have hu : (∫ x, Z x^2 ∂uniformSphere d)=1 := hz.2.2
  have gg : (∫ x, g x^2 ∂uniformSphere d)=M := by
    simp only [g,←pow_mul,Nat.mul_comm k 2]
    change raw k (a:E d)=_
    rw [raw_radial,unit_norm,one_pow,one_mul,moment_eq]
  have corr : c^2≤M := by
    rw [←gg]
    exact normalized_cov Z g ((cz.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((cg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((cz.mul cg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hu
  have eq : (N:ℂ)*(c:ℂ)=(Z a:ℂ)*(M:ℂ)*(2:ℂ)^k := by
    let f (x : S d) (u : S (d-1)) := lin (liftDir a R u) x^k * (g x:ℂ)
    have cf : Continuous f.uncurry := by unfold f Function.uncurry g lin liftDir projection;fun_prop
    have rep (x : S d) : ((Z x*g x:ℝ):ℂ)=(Z a:ℂ)*∫ u, f x u ∂uniformSphere (d-1) := by
      rw [Complex.ofReal_mul,hr]
      simp only [f,integral_mul_const,laplace,mul_assoc]
    have cplx : (c:ℂ)=(Z a:ℂ)*∫ u : S (d-1), ∫ x, f x u ∂uniformSphere d ∂uniformSphere (d-1) := by
      dsimp only [c];rw [←integral_complex_ofReal]
      simp_rw [rep];rw [integral_const_mul,integral_integral_swap_of_hasCompactSupport cf (HasCompactSupport.of_compactSpace _)]
    rw [cplx,mul_left_comm,←integral_const_mul]
    have point (u : S (d-1)) : (N:ℂ)*(∫ x, f x u ∂uniformSphere d)=(M:ℂ)*2^k := by
      simpa only [N,M,f,g,Complex.ofReal_natCast,Complex.ofReal_pow] using pole_mixed a R hp u k
    simp_rw [point];simp [mul_assoc]
  have realEq : N*c=Z a*M*2^k := by exact_mod_cast eq
  have hm := scaled_lower (d:=d) k
  change 1 ≤ M*(d:ℝ)^k at hm
  have hM : 0<M := by nlinarith [pow_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) k,(scaled_bound (d:=d) k).1]
  have hc : 0≤N := Nat.cast_nonneg _
  have tw : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  have eqabs := congrArg abs realEq
  simp only [abs_mul,abs_of_nonneg hc,abs_of_pos hM,abs_of_nonneg (show (0:ℝ)≤2^k by positivity)] at eqabs
  have p : |Z a| * M ≤ N*|c| := by rw [eqabs];exact le_mul_of_one_le_right (by positivity) tw
  have sqc : |c| ≤ Real.sqrt M := by rw [←Real.sqrt_sq (abs_nonneg c)];exact Real.sqrt_le_sqrt (by simpa [sq_abs] using corr)
  have sm : 1 ≤ Real.sqrt M * (Real.sqrt d)^k := by
    have h := Real.sqrt_le_sqrt hm
    have hh : Real.sqrt ((d:ℝ)^k)=(Real.sqrt d)^k := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt (by positivity)]
    simpa [Real.sqrt_mul hM.le,hh] using h
  have hsM := Real.sqrt_pos.mpr hM
  apply le_of_mul_le_mul_right (a:=Real.sqrt M) _ hsM
  calc
    _ ≤ N := by
      apply le_of_mul_le_mul_right (a:=Real.sqrt M) _ hsM
      rw [mul_assoc,Real.mul_self_sqrt hM.le]
      exact p.trans (mul_le_mul_of_nonneg_left sqc hc)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left sm hc]
end ZonalMoment
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments

theorem equator_frame {d : ℕ} (hd : 2≤d) (a : S d) :
    ∃ R : Equator d, Perp a R ∧ ∀ x : E d, ∃ v : E (d-1),
      (∀ y, ⟪R y,x⟫=⟪v,y⟫) ∧ ‖v‖^2=‖x‖^2-⟪(a:E d),x⟫^2 := by
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  have hne : (a:E d)≠0 := by intro h;rw [h,norm_zero] at ha;norm_num at ha
  haveI : Fact (Module.finrank ℝ (E d)=(d-1)+1) := ⟨by rw [finrank_euclideanSpace_fin];omega⟩
  let T := (ℝ ∙ (a:E d))ᗮ
  let e : E (d-1) ≃ₗᵢ[ℝ] T := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) (d-1) hne).repr.symm
  let R : Equator d := T.subtypeₗᵢ.comp e.toLinearIsometry
  have perp : Perp a R := fun u => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e u).prop
  refine ⟨R,perp,fun x => ?_⟩
  let t := ⟪(a:E d),x⟫
  have stay : x-t • (a:E d)∈T := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,t]
  let y : T := ⟨x-t • (a:E d),stay⟩
  refine ⟨e.symm y,fun u => ?_,?_⟩
  · have h := e.inner_map_map (e.symm y) u
    rw [e.apply_symm_apply] at h
    apply Eq.trans _ h
    change ⟪R u,x⟫=⟪x-t • (a:E d),R u⟫
    rw [inner_sub_left,real_inner_smul_left,perp u,real_inner_comm (R u) x];ring
  · rw [e.symm.norm_map]
    change ‖x-t • (a:E d)‖^2=_
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x (a:E d),norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs]
    dsimp [t];rw [real_inner_comm (a:E d) x];ring

lemma perpendicular_unit {d : ℕ} (hd : 2≤d) (a : S d) : ∃ w : E d, ‖w‖=1 ∧ ⟪(a:E d),w⟫=0 := by
  obtain ⟨R,hr,_⟩ := equator_frame hd a
  haveI : NeZero (d-1) := ⟨by omega⟩
  exact ⟨R (basisVec (0:Fin (d-1))),by rw [R.norm_map,basis_norm],hr _⟩
end ZonalMoment
end

section
open Finset MvPolynomial
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
noncomputable def axial {d} (a : E d) : Poly d := ∑ i, C (a i)*X i
noncomputable def radial (d : ℕ) : Poly d := ∑ i, X i^2
noncomputable def transverse {d} (a : E d) : Poly d := radial d - axial a^2
noncomputable def lap {d} (P : Poly d) : Poly d := ∑ i, pderiv i (pderiv i P)
noncomputable def grad {d} (P Q : Poly d) : Poly d := ∑ i, pderiv i P * pderiv i Q

lemma d_axial {d} (a : E d) (i : Fin d) : pderiv i (axial a)=C (a i) := by
  classical
  simp [axial,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite]
lemma d_radial {d} (i : Fin d) : pderiv i (radial d)=2*X i := by
  classical
  simp [radial,map_sum,pderiv_pow,pderiv_X,Pi.single_apply,mul_ite]
lemma d_trans {d} (a : E d) (i : Fin d) : pderiv i (transverse a)=2*X i-2*axial a*C (a i) := by
  simp [transverse,d_radial,pderiv_pow,d_axial,mul_assoc]

lemma lap_add {d} (P Q : Poly d) : lap (P+Q)=lap P+lap Q := by simp [lap,map_add,sum_add_distrib]
lemma lap_sub {d} (P Q : Poly d) : lap (P-Q)=lap P-lap Q := by simp [lap,map_sub,sum_sub_distrib]
lemma lap_cmul {d} (t : ℝ) (P : Poly d) : lap (C t*P)=C t*lap P := by simp [lap,pderiv_C_mul,Finset.mul_sum]
lemma lap_sum {ι d} (s : Finset ι) (F : ι → Poly d) : lap (∑ i∈s,F i)=∑ i∈s,lap (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lap]
  | insert i s hi ih => simp [hi,lap_add,ih]

lemma lap_mul {d} (P Q : Poly d) : lap (P*Q)=lap P*Q+P*lap Q+2*grad P Q := by
  dsimp [lap,grad]
  rw [sum_mul,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _;simp only [pderiv_mul,map_add];ring
lemma grad_pow {d} (P Q : Poly d) (r j : ℕ) :
    grad (P^r) (Q^j)=(r:Poly d)*j*P^(r-1)*Q^(j-1)*grad P Q := by
  unfold grad;rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [pderiv_pow,pderiv_pow];ring

lemma lap_pow {d} (P : Poly d) (n : ℕ) :
    lap (P^n)=(n:Poly d)*(n-1:ℕ)*P^(n-2)*grad P P + (n:Poly d)*P^(n-1)*lap P := by
  unfold lap grad
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases n with
  | zero => simp
  | succ n =>
    simp only [pderiv_pow,Nat.succ_sub_one,Nat.succ_sub_succ_eq_sub,Nat.cast_succ]
    rw [pderiv_mul,pderiv_mul]
    simp [pderiv_pow];ring

lemma coords_sq {d} (a : S d) : (∑ i,C ((a:E d) i)*C ((a:E d) i) : Poly d)=1 := by
  have h : ∑ i,((a:E d) i)^2=1 := by rw [←EuclideanSpace.real_norm_sq_eq,show ‖(a:E d)‖=1 by simpa using a.prop];norm_num
  simpa [map_sum,map_pow,pow_two] using congrArg (C : ℝ →+* Poly d) h

lemma grad_axial {d} (a : S d) : grad (axial (a:E d)) (axial (a:E d))=1 := by
  simp only [grad,d_axial];exact coords_sq a
lemma cross_zero {d} (a : S d) : grad (axial (a:E d)) (transverse (a:E d))=0 := by
  simp only [grad,d_axial,d_trans]
  have pt (i : Fin d) : C ((a:E d) i)*(2*X i-2*axial (a:E d)*C ((a:E d) i))=
      2*(C ((a:E d) i)*X i) - 2*axial (a:E d)*(C ((a:E d) i)*C ((a:E d) i)) := by ring
  simp_rw [pt];rw [sum_sub_distrib,←mul_sum,←mul_sum,coords_sq]
  change 2*axial _-2*axial _*1=0;ring
lemma grad_trans {d} (a : S d) : grad (transverse (a:E d)) (transverse (a:E d))=4*transverse (a:E d) := by
  simp only [grad,d_trans]
  have pt (i : Fin d) : (2*X i-2*axial (a:E d)*C ((a:E d) i))*(2*X i-2*axial (a:E d)*C ((a:E d) i)) =
      4*(X i)^2 - 8*axial (a:E d)*(C ((a:E d) i)*X i) + 4*axial (a:E d)^2*(C ((a:E d) i)*C ((a:E d) i)) := by ring
  simp_rw [pt];rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,coords_sq]
  change 4*radial d-8*axial _*axial _+4*axial _^2*1=4*(radial d-axial _^2);ring
lemma lap_axial {d} (a : E d) : lap (axial a)=0 := by simp [lap,d_axial]
lemma lap_radial (d : ℕ) : lap (radial d)=2*(d:Poly d) := by
  simp [lap,d_radial,two_mul,map_add,pderiv_X,nsmul_eq_mul]
lemma lap_trans {d} (a : S d) : lap (transverse (a:E d))=2*((d:Poly d)-1) := by
  rw [transverse,lap_sub,lap_radial,lap_pow,grad_axial,lap_axial];norm_num;ring

/-- The Laplacian separates axial and perpendicular powers. -/
lemma lap_term {d} (a : S d) (r j : ℕ) :
    lap (axial (a:E d)^r*transverse (a:E d)^j) =
      (r:Poly d)*(r-1)*axial (a:E d)^(r-2)*transverse (a:E d)^j +
      2*(j:Poly d)*((d:Poly d)+2*j-3)*axial (a:E d)^r*transverse (a:E d)^(j-1) := by
  rw [lap_mul,lap_pow,lap_pow,grad_pow,cross_zero,grad_axial,grad_trans,lap_axial,lap_trans]
  cases r <;> cases j with
  | zero => simp <;> ring
  | succ j =>
    cases j with
    | zero => simp <;> ring
    | succ j => simp [pow_succ] <;> ring
end ZonalMoment
end

section
open MvPolynomial Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
noncomputable def peval {d} (P : Poly d) (x : E d) := MvPolynomial.eval x.ofLp P

lemma total_on_support {d k} {P : Poly d} (h : P.IsHomogeneous k) (l) (hl : l∈P.support) :
    (∑ i,l i)=k := by
  rw [←Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact h (Finsupp.mem_support_iff.mp hl)

lemma homog_scale {d k} {P : Poly d} (h : P.IsHomogeneous k) (t : ℝ) (x : E d) :
    peval P (t • x) = t^k*peval P x := by
  unfold peval
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [P.as_sum,map_sum,Finset.mul_sum]
  apply sum_congr rfl;intro l hl
  simp only [eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
  rw [Finsupp.prod_fintype _ _ (by intro i;simp),Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,total_on_support h l hl];ring

lemma global_zonal {d k} {P : Poly d} (h : P.IsHomogeneous k) (a : S d)
    (hs : ∀ x y : S d, ⟪(a:E d),(x:E d)⟫=⟪(a:E d),(y:E d)⟫ → peval P x=peval P y)
    {x y : E d} (hn : ‖x‖=‖y‖) (ha : ⟪(a:E d),x⟫=⟪(a:E d),y⟫) : peval P x=peval P y := by
  by_cases hx : ‖x‖=0
  · have hy : ‖y‖=0 := hn ▸ hx
    rw [norm_eq_zero.mp hx,norm_eq_zero.mp hy]
  let r := ‖x‖⁻¹
  let u : S d := ⟨r • x,by simp [r,norm_smul,hx]⟩
  let v : S d := ⟨r • y,by simp [r,norm_smul,←hn,hx]⟩
  have e := hs u v (by change ⟪(a:E d),r • x⟫=⟪(a:E d),r • y⟫;simp [real_inner_smul_right,ha])
  change peval P (r • x)=peval P (r • y) at e
  rw [homog_scale h,homog_scale h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hx)) e

noncomputable def planePoly {d} (P : Poly d) (a w : E d) : Poly 2 :=
  eval₂Hom C (fun i => C (a i)*X (0:Fin 2)+C (w i)*X (1:Fin 2)) P

lemma plane_hom {d k} {P : Poly d} (h : P.IsHomogeneous k) (a w : E d) :
    (planePoly P a w).IsHomogeneous k := by
  simpa only [planePoly,coe_eval₂Hom,one_mul] using h.eval₂ C
    (fun i => C (a i)*X (0:Fin 2)+C (w i)*X (1:Fin 2))
    (fun r => isHomogeneous_C _ r)
    (fun i => ((isHomogeneous_X ℝ (0:Fin 2)).C_mul (a i)).add ((isHomogeneous_X ℝ (1:Fin 2)).C_mul (w i)))

lemma plane_eval {d} (P : Poly d) (a w : E d) (t r : ℝ) :
    eval ![t,r] (planePoly P a w)=peval P (t • a + r • w) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [planePoly,peval]
  | add f g hf hg => simpa only [planePoly,peval,map_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    simp only [planePoly,peval,map_mul,eval₂Hom_X',map_add,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hf ⊢
    rw [hf];ring

/-- An arbitrary bivariate homogeneous polynomial evaluated on the plane, averaged
over the two signs of the transverse coordinate. -/
lemma even_plane {k} (Q : Poly 2) (hq : Q.IsHomogeneous k) :
    ∃ c : ℕ → ℝ, ∀ t r : ℝ, (eval ![t,r] Q+eval ![t,-r] Q)/2 =
      ∑ j∈range (k/2+1), c j*t^(k-2*j)*(r^2)^j := by
  classical
  let c (j : ℕ) := ∑ l∈Q.support, if l 1=2*j then Q.coeff l else 0
  refine ⟨c,fun t r => ?_⟩
  have ev (u : ℝ) : eval ![t,u] Q=∑ l∈Q.support,Q.coeff l*t^(l 0)*u^(l 1) := by
    conv_lhs => rw [Q.as_sum,map_sum]
    apply sum_congr rfl;intro l _
    simp [eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),Fin.prod_univ_two,mul_assoc]
  rw [ev,ev,←sum_add_distrib,Finset.sum_div]
  simp only [c,sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro l hl
  have deg : l 0+l 1=k := by simpa [Fin.sum_univ_two] using total_on_support hq l hl
  by_cases parity : Even (l 1)
  · obtain ⟨j,hj⟩ := parity
    have eq : l 1=2*j := by omega
    rw [sum_eq_single j]
    · rw [if_pos eq,show k-2*j=l 0 by omega,←pow_mul,←eq,((show Even (l 1) from ⟨j,hj⟩).neg_pow)]
      ring
    · intro b _ ne;rw [if_neg (by omega : l 1≠2*b)]
    · intro h;exfalso;apply h;rw [Finset.mem_range];omega
  · have ho := Nat.not_even_iff_odd.mp parity
    rw [ho.neg_pow]
    have z (j : ℕ) : l 1≠2*j := fun h => parity ⟨j,by omega⟩
    simp [z]
end ZonalMoment
end

section
open MvPolynomial Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments

lemma axial_val {d} (a x : E d) : peval (axial a) x=⟪a,x⟫ := by
  simp [peval,axial,PiLp.inner_apply,mul_comm]
lemma radial_val {d} (x : E d) : peval (radial d) x=‖x‖^2 := by
  simp [peval,radial,EuclideanSpace.real_norm_sq_eq]
lemma trans_val {d} (a x : E d) : peval (transverse a) x=‖x‖^2-⟪a,x⟫^2 := by
  change eval _ (radial d-axial a^2)=_;rw [map_sub,map_pow];exact congrArg₂ (·-·) (radial_val x) (congrArg (·^2) (axial_val a x))

lemma plane_match {d} (a : S d) (w : E d) (hw : ‖w‖=1) (hp : ⟪(a:E d),w⟫=0)
    (x : E d) {t r : ℝ} (ht : t=⟪(a:E d),x⟫) (hr : r^2=‖x‖^2-t^2) :
    ‖x‖=‖t • (a:E d)+r • w‖ ∧ ⟪(a:E d),x⟫=⟪(a:E d),t • (a:E d)+r • w⟫ := by
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hp,
      norm_smul,norm_smul,ha,hw,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,hr]
    ring
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,hp,←ht];ring

noncomputable def profilePoly {d} (a : E d) (k : ℕ) (c : ℕ → ℝ) : Poly d :=
  ∑ j∈range (k/2+1), C (c j)*(axial a^(k-2*j)*transverse a^j)

lemma make_profile {d k} (hd : 2≤d) (a : S d) (P : Poly d) (h : P.IsHomogeneous k)
    (hs : ∀ x y : S d, ⟪(a:E d),(x:E d)⟫=⟪(a:E d),(y:E d)⟫ → peval P x=peval P y) :
    ∃ c : ℕ → ℝ, P=profilePoly a k c := by
  obtain ⟨w,hw,hp⟩ := perpendicular_unit hd a
  let Q := planePoly P (a:E d) w
  obtain ⟨c,he⟩ := even_plane Q (plane_hom h _ _)
  refine ⟨c,MvPolynomial.funext fun p => ?_⟩
  let x : E d := WithLp.toLp 2 p
  let t := ⟪(a:E d),x⟫
  let r := ‖x-t • (a:E d)‖
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  have hr : r^2=‖x‖^2-t^2 := by
    dsimp only [r];rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (a:E d) x,norm_smul,Real.norm_eq_abs,ha,mul_one,sq_abs]
    change ‖x‖^2-2*(t*t)+t^2=_;ring
  have pm (v : ℝ) (hv : v^2=r^2) : eval ![t,v] Q=peval P x := by
    rw [plane_eval]
    obtain ⟨norm,axis⟩ := plane_match a w hw hp x (t:=t) rfl (hv.trans hr)
    exact (global_zonal h a hs norm axis).symm
  have eq := he t r
  rw [pm r rfl,pm (-r) (by ring),add_self_div_two,hr] at eq
  change peval P x=peval (profilePoly (a:E d) k c) x
  rw [eq]
  simp only [peval,profilePoly,map_sum,map_mul,eval_C,map_pow]
  apply Finset.sum_congr rfl;intro j _
  change _=c j*((peval (axial (a:E d)) x)^(k-2*j)*(peval (transverse (a:E d)) x)^j)
  rw [axial_val,trans_val];dsimp [t];ring
end ZonalMoment
end

section
open MvPolynomial Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments

noncomputable def axCoeff (k j : ℕ) (c : ℕ → ℝ) := c j*(k-2*j:ℕ)*((k-2*j:ℕ)-1:ℝ)
noncomputable def trCoeff (d j : ℕ) (c : ℕ → ℝ) := c j*(2*j)*((d:ℝ)+2*j-3)

lemma plane_values {d} (a : S d) (w : E d) (hw : ‖w‖=1) (hp : ⟪(a:E d),w⟫=0) (r : ℝ) :
    peval (axial (a:E d)) ((a:E d)+r • w)=1 ∧
    peval (transverse (a:E d)) ((a:E d)+r • w)=r^2 := by
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  have t : ⟪(a:E d),(a:E d)+r • w⟫=1 := by simp [inner_add_right,real_inner_smul_right,hp,ha]
  rw [axial_val,trans_val,t,norm_add_sq_real,real_inner_smul_right,hp,norm_smul,ha,hw,Real.norm_eq_abs,mul_one,sq_abs];constructor <;> ring

lemma eval_lap_profile {d k} (a : S d) (w : E d) (hw : ‖w‖=1) (hp : ⟪(a:E d),w⟫=0) (c : ℕ → ℝ) (r : ℝ) :
    peval (lap (profilePoly (a:E d) k c)) ((a:E d)+r • w) =
      (∑ j∈range (k/2+1),axCoeff k j c*(r^2)^j) + ∑ j∈range (k/2),trCoeff d (j+1) c*(r^2)^j := by
  let x := (a:E d)+r • w
  obtain ⟨hx,hy⟩ := plane_values a w hw hp r
  have lit (j) : peval (lap (C (c j)*(axial (a:E d)^(k-2*j)*transverse (a:E d)^j))) x =
      axCoeff k j c*(r^2)^j+trCoeff d j c*(r^2)^(j-1) := by
    rw [lap_cmul,lap_term]
    unfold peval at hx hy ⊢
    simp only [map_mul,map_add,map_sub,eval_C,map_natCast,map_pow,map_ofNat,map_one,x,hx,hy,one_pow,one_mul,mul_one]
    unfold axCoeff trCoeff;ring
  have ev : peval (lap (profilePoly (a:E d) k c)) x =
      ∑ j∈range (k/2+1),(axCoeff k j c*(r^2)^j+trCoeff d j c*(r^2)^(j-1)) := by
    unfold peval profilePoly;rw [lap_sum,map_sum];exact sum_congr rfl fun j _ => lit j
  rw [ev,sum_add_distrib]
  congr 1
  rw [sum_range_succ'];simp [trCoeff]

lemma recurrence {d k} (hd : 2≤d) (a : S d) (c : ℕ → ℝ)
    (h : lap (profilePoly (a:E d) k c)=0) (j : ℕ) (hj : j<k/2) :
    axCoeff k j c + trCoeff d (j+1) c=0 := by
  obtain ⟨w,hw,hp⟩ := perpendicular_unit hd a
  let p : Polynomial ℝ :=
    (∑ t∈range (k/2+1),Polynomial.C (axCoeff k t c)*Polynomial.X^t) +
      ∑ t∈range (k/2),Polynomial.C (trCoeff d (t+1) c)*Polynomial.X^t
  have zero : p=0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s:=Set.Ici (0:ℝ)) _ (Set.Ici_infinite _)
    intro t ht
    obtain hh := eval_lap_profile (k:=k) a w hw hp c (Real.sqrt t)
    change 0≤t at ht
    rw [h,show peval (0:Poly d) ((a:E d)+Real.sqrt t • w)=0 by simp [peval],Real.sq_sqrt ht] at hh
    change Polynomial.eval t p=Polynomial.eval t 0
    simpa [p,Polynomial.eval_finsetSum] using hh.symm
  have val := congrArg (fun f : Polynomial ℝ => f.coeff j) zero
  simp only [p,Polynomial.coeff_add,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at val
  simpa [Finset.mem_range.mpr hj,Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)] using val

lemma pole_value {d k} (a : S d) (c : ℕ → ℝ) : peval (profilePoly (a:E d) k c) (a:E d)=c 0 := by
  have ha : ‖(a:E d)‖=1 := by simpa using a.prop
  unfold profilePoly peval
  rw [map_sum,sum_eq_single (0:ℕ)]
  · simp only [map_mul,eval_C,map_pow]
    change c 0*(peval (axial (a:E d)) a^_*peval (transverse (a:E d)) a^0)=_
    simp [axial_val,ha]
  · intro b _ hb
    simp only [map_mul,eval_C,map_pow]
    change c b*(peval (axial (a:E d)) a^_*peval (transverse (a:E d)) a^b)=0
    simp [trans_val,ha,zero_pow hb]
  · simp
end ZonalMoment
end

section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments
noncomputable def profileCoeff (d k j : ℕ) : ℝ := (-1:ℝ)^j * (k.choose (2*j):ℝ) * moment (d-1) j

lemma sum_even_terms {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α)
    (odd : ∀ i, Odd i → f i=0) :
    (∑ i∈range (k+1), f i)=∑ j∈range (k/2+1), f (2*j) := by
  classical
  let s := (range (k/2+1)).image (fun j => 2*j)
  have sub : s ⊆ range (k+1) := by
    intro i hi;obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := Finset.mem_range.mp hj;apply Finset.mem_range.mpr;omega
  calc
    _ = ∑ i∈s, f i := (sum_subset sub (by
      intro i hi h;apply odd;apply Nat.not_even_iff_odd.mp; rintro ⟨j,hj⟩
      apply h;apply mem_image.mpr;refine ⟨j,Finset.mem_range.mpr ?_,by omega⟩
      have := Finset.mem_range.mp hi;omega)).symm
    _ = _ := Finset.sum_image (by intro i _ j _ h;change 2*i=2*j at h;omega)

lemma laplace_expansion {d : ℕ} (hd : 2≤d) (a : S d) (R : Equator d) (k : ℕ) (x : S d)
    (v : E (d-1)) (he : ∀ y, ⟪R y,(x:E d)⟫=⟪v,y⟫)
    (hn : ‖v‖^2=‖(x:E d)‖^2-⟪(a:E d),(x:E d)⟫^2) :
    laplace a R k x = ((∑ j∈range (k/2+1),profileCoeff d k j*
      ⟪(a:E d),(x:E d)⟫^(k-2*j)*(‖(x:E d)‖^2-⟪(a:E d),(x:E d)⟫^2)^j:ℝ):ℂ) := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  let t := ⟪(a:E d),(x:E d)⟫
  let b := ‖(x:E d)‖^2-t^2
  let p (u : S (d-1)) : ℂ := (projection v u:ℂ)
  let J (n : ℕ) := ∫ u, p u^n ∂uniformSphere (d-1)
  let F (n : ℕ) := ((k.choose n:ℂ)*Complex.I^n*(t:ℂ)^(k-n))*J n
  have cp : Continuous p := Complex.continuous_ofReal.comp (cproj _)
  have e (u : S (d-1)) : lin (liftDir a R u) x=(t:ℂ)+Complex.I*p u := by
    simp [lin,liftDir,projection,t,p,he]
  have pt (u : S (d-1)) : lin (liftDir a R u) x^k =
      ∑ n∈range (k+1),((k.choose n:ℂ)*Complex.I^n*(t:ℂ)^(k-n))*p u^n := by
    rw [e,add_comm,add_pow];apply sum_congr rfl;intro n _;rw [mul_pow];ring
  have ev : laplace a R k x=∑ n∈range (k+1),F n := by
    unfold laplace;simp_rw [pt]
    have ig (n : ℕ) : Integrable (fun u => p u^n) (uniformSphere (d-1)) :=
      (cp.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun n _ => (ig n).const_mul ((k.choose n:ℂ)*Complex.I^n*(t:ℂ)^(k-n)))]
    simp only [integral_const_mul,F,J]
  have odd (n) (ho : Odd n) : J n=0 := by
    obtain ⟨m,rfl⟩ := ho
    have eq := lin_odd m ((v,0):Direction (d-1))
    simpa [lin,projection,p,J] using eq
  have even (j) : J (2*j)=(moment (d-1) j:ℂ)*(b:ℂ)^j := by
    have eq := raw_radial (n:=d-1) j v
    rw [moment_eq,pow_mul,hn] at eq
    dsimp only [J,p]
    simp_rw [←Complex.ofReal_pow,integral_complex_ofReal]
    change (raw j v:ℂ)=_
    rw [eq];dsimp [b,t];push_cast;ring
  rw [ev,sum_even_terms _ _ (fun n ho => by simp [F,odd n ho])]
  push_cast
  apply sum_congr rfl;intro j _
  simp only [F,even,pow_mul,Complex.I_sq,profileCoeff,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast]
  dsimp [b,t];push_cast;ring
end ZonalMoment
end

section
open Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates

lemma double_choose (k t : ℕ) :
    k.choose (t+2)*(t+2)*(t+1) = k.choose t*(k-t)*(k-(t+1)) := by
  rw [Nat.choose_succ_right_eq k (t+1)]
  calc
    _ = (k.choose (t+1)*(t+1))*(k-(t+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]

lemma canon_rec {d k : ℕ} (hd : 2≤d) (j : ℕ) (hj : j<k/2) :
    axCoeff k j (profileCoeff d k)+trCoeff d (j+1) (profileCoeff d k)=0 := by
  let t := 2*j
  have den : (0:ℝ)<(d-1:ℕ)+2*j := by
    have h : 0<((d-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<d-1)
    positivity
  have M : moment (d-1) (j+1)*((d:ℝ)+2*(j+1)-3)=moment (d-1) j*(2*j+1) := by
    rw [show (d:ℝ)+2*(j+1)-3=((d-1:ℕ):ℝ)+2*j by rw [Nat.cast_sub (by omega : 1≤d)];push_cast;ring,
      moment,div_mul_cancel₀ _ den.ne']
  have hsub : 1≤k-t := by dsimp [t];omega
  have Ch : (k.choose (t+2):ℝ)*(t+2)*(t+1)=
      (k.choose t:ℝ)*(k-t:ℕ)*(((k-t:ℕ):ℝ)-1) := by
    have eq : (k-(t+1):ℕ)=(k-t)-1 := by omega
    have h := double_choose k t
    rw [eq] at h
    have hh : (k.choose (t+2):ℝ)*((t:ℝ)+2)*(t+1) =
        (k.choose t:ℝ)*(k-t:ℕ)*((k-t-1:ℕ):ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub hsub,Nat.cast_one] at hh
  unfold axCoeff trCoeff profileCoeff
  rw [show 2*(j+1)=t+2 by dsimp [t];omega,pow_succ]
  dsimp [t] at Ch
  push_cast at Ch
  push_cast
  have E1 := congrArg (fun y : ℝ => (-1:ℝ)^j*(k.choose (t+2):ℝ)*(2*(j+1))*y) M
  try dsimp only at E1
  have E2 := congrArg (fun y : ℝ => (-1:ℝ)^j*moment (d-1) j*y) Ch
  try dsimp only at E2
  dsimp [t] at E1 ⊢
  linear_combination -E1-E2

lemma identify {d k : ℕ} (hd : 2≤d) (a : S d) (c : ℕ → ℝ)
    (h : lap (profilePoly (a:E d) k c)=0) :
    ∀ j, j≤k/2 → c j=c 0*profileCoeff d k j := by
  intro j;induction j with
  | zero => simp [profileCoeff,moment]
  | succ j ih =>
    intro hj
    have lt : j<k/2 := by omega
    have a1 := recurrence hd a c h j lt
    have a2 := canon_rec (k:=k) hd j lt
    have a3 := congrArg (fun v : ℝ => c 0*v) a2
    try dsimp only at a3
    unfold axCoeff trCoeff at a1 a3
    rw [ih lt.le] at a1
    have pos : 0<2*((j:ℝ)+1)*((d:ℝ)+2*(j+1)-3) := by
      have hd' : (2:ℝ)≤d := by exact_mod_cast hd
      apply mul_pos (by positivity);linarith
    apply mul_right_cancel₀ pos.ne'
    push_cast at a1 a3
    linear_combination a1-a3
end ZonalMoment
end

section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918

theorem laplace_representation {d k : ℕ} (hd : 2≤d) (a : S d) (Z : S d → ℝ) (hz : IsZonal a k Z) :
    ∃ R : Equator d, Perp a R ∧ ∀ x, (Z x:ℂ)=(Z a:ℂ)*laplace a R k x := by
  obtain ⟨P,hom,harm,eval⟩ := hz.1
  have iso (x y : S d) (he : ⟪(a:E d),(x:E d)⟫=⟪(a:E d),(y:E d)⟫) : peval P x=peval P y := by
    change MvPolynomial.eval _ P=MvPolynomial.eval _ P
    rw [←eval x,←eval y]
    exact hz.2.1 x y (by simpa only [real_inner_comm (x:E d) (a:E d),real_inner_comm (y:E d) (a:E d)] using he)
  obtain ⟨c,profile⟩ := make_profile hd a P hom iso
  have harmonic : lap (profilePoly (a:E d) k c)=0 := profile ▸ harm
  have pole : Z a=c 0 := by rw [eval,profile];exact pole_value a c
  obtain ⟨R,perp,images⟩ := equator_frame hd a
  refine ⟨R,perp,fun x => ?_⟩
  obtain ⟨v,he,hn⟩ := images (x:E d)
  rw [laplace_expansion hd a R k x v he hn,←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [eval x,profile]
  unfold profilePoly;rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have cj := identify hd a c harmonic j (by have := Finset.mem_range.mp hj;omega)
  simp only [map_mul,MvPolynomial.eval_C,map_pow,cj,pole]
  change c 0*profileCoeff d k j*(peval (axial (a:E d)) x^(k-2*j)*peval (transverse (a:E d)) x^j)=_
  rw [axial_val,trans_val];ring

theorem bounded_representation_step : ZonalConjectureParts.H1 := by
  intro k
  refine ⟨((2*k).choose k:ℝ)+1,by positivity,?_⟩
  intro d hd a Z hz
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨R,hp,rep⟩ := laplace_representation hd a Z hz
  let b := Z a/(Real.sqrt d)^k
  refine ⟨R,hp,b,?_,representation_scaled hd a R k Z rep⟩
  have hd' : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have den := pow_pos (Real.sqrt_pos.mpr hd') k
  have peak := peak_bound hd a R hp k Z hz rep
  change |Z a/(Real.sqrt d)^k| ≤ _
  rw [abs_div,abs_of_pos den,div_le_iff₀ den]
  linarith
end ZonalMoment
end

section
open MeasureTheory Set Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalCoordinates ZonalSphereMoments

lemma pair_power {s d : ℕ} (hd : 2≤d) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ)
    (a : Fin s → S d) (R : Fin s → Equator d) (hp : ∀ i, Perp (a i) (R i))
    (haxes : ∀ i j, i≠j → |⟪(a i:E d),(a j:E d)⟫|≤δ) (m : ℕ) (i j : Fin s) :
    (∫ y : Aux s d, ‖bil (liftDir (a i) (R i) (y i)) (liftDir (a j) (R j) (y j))‖^m ∂auxLaw s d)
      ≤ (1+edgeConst m) * δ^m := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  have hpos := delta_pos hd hδ
  by_cases h : i=j
  · subst j;simp_rw [null_lift _ _ (hp i),norm_zero]
    cases m with
    | zero => simp [le_of_lt (edgeConst_pos 0)]
    | succ m => simp only [zero_pow (Nat.succ_ne_zero _),integral_zero];have := edgeConst_pos (m+1);positivity
  have ev := pair_even hd hδ a R i j h (haxes _ _ h) m
  let f (y : Aux s d) := ‖bil (liftDir (a i) (R i) (y i)) (liftDir (a j) (R j) (y j))‖
  have cf : Continuous f := by unfold f bil liftDir;fun_prop
  have ig (p : ℕ) : Integrable (fun y => f y^p) (auxLaw s d) :=
    (cf.pow p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pt (y : Aux s d) : δ^m*f y^m ≤ δ^(2*m)+f y^(2*m) := by
    rw [Nat.mul_comm 2 m,pow_mul,pow_mul]
    nlinarith [sq_nonneg (δ^m-f y^m),sq_nonneg (δ^m),sq_nonneg (f y^m)]
  have hi := integral_mono ((ig m).const_mul _) ((integrable_const _).add (ig (2*m))) pt
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) (ig (2*m)),integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hi
  change (∫ y, f y^m ∂auxLaw s d)≤_
  apply le_of_mul_le_mul_left (a:=δ^m) _ (pow_pos hpos _)
  calc
    _ ≤ δ^(2*m)+∫ y, f y^(2*m) ∂auxLaw s d := hi
    _ ≤ δ^(2*m)+edgeConst m*δ^(2*m) := by gcongr
    _ = _ := by rw [Nat.mul_comm 2 m,pow_mul];ring

lemma joint_even {s d : ℕ} (hd : 2≤d) (hs : 0<s) {δ : ℝ} (hδ : (Real.sqrt d)⁻¹≤δ)
    (k : Fin s → ℕ) {m : ℕ} (hm : (∑ i,k i)=2*m)
    (a : Fin s → S d) (R : Fin s → Equator d) (hp : ∀ i, Perp (a i) (R i))
    (haxes : ∀ i j, i≠j → |⟪(a i:E d),(a j:E d)⟫|≤δ) :
    ‖∫ y : Aux s d, grouped k (fun i => liftDir (a i) (R i) (y i)) ∂auxLaw s d‖ ≤
      (polConst (∑ i,k i) m*(s:ℝ)^2*(1+edgeConst m))*δ^m := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (d-1) := ⟨by omega⟩
  let f (i j : Fin s) (y : Aux s d) := ‖bil (liftDir (a i) (R i) (y i)) (liftDir (a j) (R j) (y j))‖^m
  have ig (i j) : Integrable (f i j) (auxLaw s d) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f bil liftDir;fun_prop
  have isig (i : Fin s) : Integrable (fun y => ∑ j, f i j y) (auxLaw s d) :=
    integrable_finsetSum _ fun j _ => ig i j
  have hi := norm_integral_le_of_norm_le
    ((integrable_finsetSum _ (fun i _ => isig i)).const_mul (polConst (∑ i,k i) m))
    (ae_of_all _ fun y => grouped_even k hs hm (fun i => liftDir (a i) (R i) (y i)))
  apply hi.trans
  simp only [integral_const_mul,integral_finsetSum _ (fun i _ => isig i)]
  simp_rw [integral_finsetSum _ (fun j _ => ig _ j)]
  have hr : 0≤polConst (∑ i,k i) m := by unfold polConst;have := scalarConst_pos m;positivity
  calc
    _ ≤ polConst (∑ i,k i) m * ∑ _i : Fin s, ∑ _j : Fin s, ((1+edgeConst m)*δ^m) := by
      apply mul_le_mul_of_nonneg_left _ hr
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair_power hd hδ a R hp haxes m i j
    _ = _ := by simp [nsmul_eq_mul];ring
end ZonalMoment
end

section
open MeasureTheory Set Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918

lemma integral_laplace_joint {s d : ℕ} (hd : 2≤d) (k : Fin s → ℕ) (a : Fin s → S d) (R : Fin s → Equator d) :
    (∫ x : S d, ∏ i, (∫ u : S (d-1), scaledLin (liftDir (a i) (R i) u) x^(k i) ∂uniformSphere (d-1)) ∂uniformSphere d)=
      ∫ y : Aux s d, grouped k (fun i => liftDir (a i) (R i) (y i)) ∂auxLaw s d := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (d-1) := ⟨by omega⟩
  let f (x : S d) (y : Aux s d) := ∏ i, scaledLin (liftDir (a i) (R i) (y i)) x^k i
  have pt (x : S d) : (∏ i, (∫ u : S (d-1), scaledLin (liftDir (a i) (R i) u) x^k i ∂uniformSphere (d-1))) =
      ∫ y : Aux s d, f x y ∂auxLaw s d := (integral_fintype_prod_eq_prod _).symm
  have cf : Continuous f.uncurry := by unfold f Function.uncurry scaledLin lin liftDir projection;fun_prop
  simp_rw [pt]
  exact integral_integral_swap_of_hasCompactSupport cf (HasCompactSupport.of_compactSpace _)

/-- Random-null-direction estimate with a constant independent of dimension
and a power precisely half the sum of the degrees. -/
theorem cross_moment_step : ZonalConjectureParts.H2 := by
  intro s k hs
  let K := ∑ i,k i
  let m := K/2
  let B := polConst K m*(s:ℝ)^2*(1+edgeConst m)
  have hpol : 0 ≤ polConst K m := by unfold polConst;have := scalarConst_pos m;positivity
  have hB : 0≤B := by dsimp [B];have := edgeConst_pos m;positivity
  refine ⟨1+B,by positivity,?_⟩
  intro d δ hd hδ a R hp ha
  haveI : NeZero d := ⟨by omega⟩
  have hpδ := delta_pos hd hδ
  change ‖∫ x : S d, ∏ i, (∫ u : S (d-1), scaledLin (liftDir (a i) (R i) u) x^(k i) ∂uniformSphere (d-1)) ∂uniformSphere d‖ ≤ _
  rw [integral_laplace_joint hd k a R]
  by_cases ev : Even K
  · have hm : (∑ i,k i)=2*m := by obtain ⟨q,hq⟩ := ev;change K=2*(K/2);omega
    have er : (1/2:ℝ)*∑ i,(k i:ℝ)=(m:ℝ) := by
      have hh : (∑ i,(k i:ℝ))=2*(m:ℝ) := by exact_mod_cast hm
      rw [hh];ring
    rw [er,Real.rpow_natCast]
    apply (joint_even hd hs hδ k hm a R hp ha).trans
    apply mul_le_mul (show B≤1+B by linarith) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ hpδ.le
    exact le_mul_of_one_le_left hpδ.le (by exact_mod_cast hs)
  · have odd : Odd (∑ i,k i) := Nat.not_even_iff_odd.mp ev
    simp_rw [grouped_odd k odd,integral_zero,norm_zero];positivity
end ZonalMoment
end

open OMA.S_mo_431918 MeasureTheory in
open scoped RealInnerProductSpace in
theorem OMA.solution : (∃ c : ℝ, 0 < c ∧
      ∀ (s : ℕ) (k : Fin s → ℕ), 0 < s →
        ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (δ : ℝ), 2 ≤ d →
          (Real.sqrt d)⁻¹ ≤ δ → (s : ℝ) * δ ≤ 1 / 2 →
          ∀ (a : Fin s → Sphere d) (Z : Fin s → Sphere d → ℝ),
            (∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ) →
            (∀ i, IsZonal (a i) (k i) (Z i)) →
            |∫ x, ∏ i, Z i x ∂(sphereProbability d)| ≤
              C * ((s : ℝ) * δ) ^ (c * ∑ i, (k i : ℝ))) :=
  ZonalConjectureParts.main ZonalMoment.bounded_representation_step ZonalMoment.cross_moment_step



section
open MeasureTheory Set Finset MvPolynomial
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918

noncomputable def zonalKernel {d} (k : ℕ) (a x : S d) : ℝ :=
  peval (profilePoly (a:E d) k (profileCoeff d k)) (x:E d)
noncomputable def kernelPoly (d k : ℕ) : Polynomial ℝ :=
  ∑ j∈range (k/2+1),Polynomial.C (profileCoeff d k j)*Polynomial.X^(k-2*j)*(1-Polynomial.X^2)^j

lemma kernel_univ {d} (a x : S d) (k : ℕ) : zonalKernel k a x=(kernelPoly d k).eval ⟪(a:E d),(x:E d)⟫ := by
  simp only [zonalKernel,peval,profilePoly,map_sum,map_mul,eval_C,map_pow,kernelPoly,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
  apply sum_congr rfl;intro j _
  change _*(((peval (axial (a:E d)) (x:E d))^(k-2*j))*(peval (transverse (a:E d)) (x:E d))^j)=_
  rw [axial_val,trans_val,unit_norm];ring

lemma kernel_cont {d} (k) (a : S d) : Continuous (zonalKernel k a) := by
  simp_rw [funext (fun x : S d => kernel_univ a x k)]
  exact (kernelPoly d k).continuous.comp (continuous_const.inner continuous_subtype_val)
lemma kernel_self {d} (k) (a : S d) : zonalKernel k a a=1 := by
  rw [zonalKernel,pole_value];simp [profileCoeff,moment]
lemma kernel_symm {d} (k) (a b : S d) : zonalKernel k a b=zonalKernel k b a := by rw [kernel_univ,kernel_univ,real_inner_comm]
lemma kernel_laplace {d : ℕ} (hd : 2≤d) (k) (a : S d) :
    ∃ R : Equator d, Perp a R ∧ ∀ x, laplace a R k x=(zonalKernel k a x:ℂ) := by
  obtain ⟨R,hp,frame⟩ := equator_frame hd a
  refine ⟨R,hp,fun x => ?_⟩
  obtain ⟨v,he,hn⟩ := frame (x:E d)
  rw [laplace_expansion hd a R k x v he hn,kernel_univ]
  apply congrArg Complex.ofReal
  simp [kernelPoly,Polynomial.eval_finsetSum,unit_norm]

lemma kernel_degree (d k : ℕ) : (kernelPoly d k).natDegree≤k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have h : 2*j≤k := by have := Finset.mem_range.mp hj;omega
  have hn : (1-Polynomial.X^2 : Polynomial ℝ).natDegree≤2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  calc
    _ ≤ (Polynomial.C (profileCoeff d k j)*Polynomial.X^(k-2*j)).natDegree + ((1-Polynomial.X^2:Polynomial ℝ)^j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ (k-2*j) + j*2 := by
      apply Nat.add_le_add
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ hn)
    _ = k := by omega

lemma hom_profile {d} (a : E d) (k) (c : ℕ → ℝ) : (profilePoly a k c).IsHomogeneous k := by
  have hA : (axial a).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).C_mul _
  have hB : (transverse a).IsHomogeneous 2 := by
    apply IsHomogeneous.sub
    · exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow _ _
    · simpa using hA.pow 2
  apply IsHomogeneous.sum
  intro j hj
  have h : 2*j≤k := by have := Finset.mem_range.mp hj;omega
  apply IsHomogeneous.C_mul
  have eq : 1*(k-2*j)+2*j=k := by omega
  simpa only [eq] using (hA.pow (k-2*j)).mul (hB.pow j)

lemma harmonic_profile {d : ℕ} (hd : 2≤d) (a : S d) (k : ℕ) :
    lap (profilePoly (a:E d) k (profileCoeff d k))=0 := by
  let c := profileCoeff d k
  let A := axial (a:E d)
  let B := transverse (a:E d)
  let f (j : ℕ) := C (axCoeff k j c)*A^(k-2*j-2)*B^j
  let g (j : ℕ) := C (trCoeff d j c)*A^(k-2*j)*B^(j-1)
  have ev (j) : lap (C (c j)*(A^(k-2*j)*B^j))=f j+g j := by
    rw [lap_cmul,lap_term]
    simp only [f,g,axCoeff,trCoeff,map_mul,map_sub,map_natCast,map_one,map_add,map_ofNat,A,B];ring
  have cancel (j : ℕ) (hj : j<k/2) : f j+g (j+1)=0 := by
    have eq := congrArg (C : ℝ →+* Poly d) (canon_rec (k:=k) hd j hj)
    simp only [map_add,map_zero] at eq
    dsimp [f,g];rw [show k-2*(j+1)=k-2*j-2 by omega,←add_mul,←add_mul,eq];simp
  have last : f (k/2)=0 := by
    have h : k-2*(k/2)=0 ∨ k-2*(k/2)=1 := by omega
    rcases h with h|h <;> simp [f,axCoeff,h]
  change lap (∑ j∈range (k/2+1), C (c j)*(A^(k-2*j)*B^j))=0
  rw [lap_sum];simp_rw [ev];rw [sum_add_distrib,Finset.sum_range_succ f,Finset.sum_range_succ' g,last]
  simp only [g, trCoeff, Nat.cast_zero, mul_zero,zero_mul,map_zero,add_zero]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j hj => cancel j (Finset.mem_range.mp hj)
end ZonalMoment
end

section
open MeasureTheory Set Polynomial Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates
variable {d : ℕ} [NeZero d]
noncomputable def mixedCoeff (z : Direction d) (b : S d) (n j : ℕ) : ℂ :=
  ∫ x, (projection (b:E d) x:ℂ)^j*lin z x^(n-j) ∂uniformSphere d
noncomputable def mixedPoly (z : Direction d) (b : S d) (n : ℕ) : ℂ[X] :=
  ∑ j∈range (n+1), C ((n.choose j:ℂ)*mixedCoeff z b n j)*X^j

lemma mixedPoly_eval (z : Direction d) (b : S d) (n : ℕ) (t : ℝ) :
    (mixedPoly z b n).eval (t:ℂ)=∫ x, lin (z.1+t • (b:E d),z.2) x^n ∂uniformSphere d := by
  let g (j : ℕ) (x : S d) := (projection (b:E d) x:ℂ)^j*lin z x^(n-j)
  have ig (j : ℕ) : Integrable (g j) (uniformSphere d) :=
    (((Complex.continuous_ofReal.comp (cproj _)).pow j).mul ((clin _).pow (n-j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pt (x : S d) : lin (z.1+t • (b:E d),z.2) x^n=
      ∑ j∈range (n+1),((n.choose j:ℂ)*(t:ℂ)^j)*g j x := by
    have h : lin (z.1+t • (b:E d),z.2) x=(t:ℂ)*(projection (b:E d) x:ℂ)+lin z x := by
      simp [lin,projection,inner_add_left,real_inner_smul_left];ring
    rw [h,add_pow];apply sum_congr rfl;intro j _;simp only [g,mul_pow];ring
  simp_rw [pt];rw [integral_finsetSum _ fun j _ => (ig j).const_mul _]
  simp only [mixedPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul]
  apply sum_congr rfl;intro j _;change (_*mixedCoeff z b n j)*_=(_*_)*mixedCoeff z b n j;ring

lemma mixedPoly_odd (z : Direction d) (b : S d) (n : ℕ) (h : Odd n) : mixedPoly z b n=0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s:=Set.range ((↑):ℝ → ℂ)) _ (Set.infinite_range_of_injective Complex.ofReal_injective)
  rintro _ ⟨t,rfl⟩;obtain ⟨m,rfl⟩ := h
  change Polynomial.eval _ _=Polynomial.eval _ _
  rw [mixedPoly_eval,lin_odd,eval_zero]

lemma mixedPoly_even (z : Direction d) (hz : bil z z=0) (b : S d) (m : ℕ) :
    mixedPoly z b (2*m)=C (moment d m:ℂ)*(X*(C (2*lin z b)+X))^m := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s:=Set.range ((↑):ℝ → ℂ)) _ (Set.infinite_range_of_injective Complex.ofReal_injective)
  rintro _ ⟨t,rfl⟩;change Polynomial.eval _ _=Polynomial.eval _ _
  rw [mixedPoly_eval,lin_even]
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X]
  congr 2
  have hb : ⟪(b:E d),(b:E d)⟫=1 := by simp [real_inner_self_eq_norm_sq,unit_norm]
  have sm : bil (z.1+t • (b:E d),z.2) (z.1+t • (b:E d),z.2) =
      bil z z+(t:ℂ)*(2*lin z b+t) := by
    simp only [bil,lin,projection,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hb,
      real_inner_comm (b:E d) z.1,real_inner_comm (b:E d) z.2,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  simpa [hz] using sm

lemma mixed_coeff_value (z : Direction d) (b : S d) (n j : ℕ) (hj : j≤n) :
    (mixedPoly z b n).coeff j=(n.choose j:ℂ)*mixedCoeff z b n j := by
  simp only [mixedPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hj)]

lemma lower_vanish (z : Direction d) (hz : bil z z=0) (b : S d) {k l : ℕ} (hl : l<k) :
    (∫ x, lin z x^k*(projection (b:E d) x:ℂ)^l ∂uniformSphere d)=0 := by
  let n := k+l
  have hln : l≤n := by dsimp [n];omega
  have hc : (mixedPoly z b n).coeff l=0 := by
    by_cases he : Even n
    · obtain ⟨m,hm⟩ := he
      have hm' : n=2*m := by omega
      have low : l < m := by dsimp [n] at hm;omega
      rw [hm',mixedPoly_even z hz,mul_pow,coeff_C_mul,coeff_X_pow_mul',if_neg (Nat.not_le.mpr low),mul_zero]
    · rw [mixedPoly_odd z b n (Nat.not_even_iff_odd.mp he),coeff_zero]
  rw [mixed_coeff_value _ _ _ _ hln] at hc
  have hnz : (n.choose l:ℂ)≠0 := by exact_mod_cast (Nat.choose_pos hln).ne'
  have hzero := (mul_eq_zero.mp hc).resolve_left hnz
  rw [←hzero];apply integral_congr_ae (ae_of_all _ _);intro x
  simp [n,show k+l-l=k by omega,mul_comm]

noncomputable def leadScale (d k : ℕ) : ℂ := (moment d k:ℂ)*2^k/( (2*k).choose k:ℂ)
lemma equal_mixed (z : Direction d) (hz : bil z z=0) (b : S d) (k : ℕ) :
    (∫ x, lin z x^k*(projection (b:E d) x:ℂ)^k ∂uniformSphere d)=leadScale d k*lin z b^k := by
  have eq := congrArg (fun p : ℂ[X] => p.coeff k) (mixedPoly_even z hz b k)
  change (mixedPoly z b (2*k)).coeff k=_ at eq
  rw [mixed_coeff_value _ _ _ _ (by omega)] at eq
  simp only [mul_pow,coeff_C_mul,coeff_X_pow_mul',le_refl,if_true,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_pow,eval_add,eval_C,eval_X,add_zero] at eq
  have hnz : ((2*k).choose k:ℂ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : k≤2*k)).ne'
  apply (mul_left_cancel₀ hnz)
  have hh : (∫ x, lin z x^k*(projection (b:E d) x:ℂ)^k ∂uniformSphere d)=mixedCoeff z b (2*k) k := by
    unfold mixedCoeff;apply integral_congr_ae (ae_of_all _ _);intro x;rw [show 2*k-k=k by omega,mul_comm]
  rw [hh,eq];unfold leadScale;field_simp <;> ring
end ZonalMoment
end

section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918
variable {d : ℕ} [NeZero d]
lemma against_polynomial (z : Direction d) (hz : bil z z=0) (b : S d) (k : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree≤k) :
    (∫ x, lin z x^k * ((p.eval (projection (b:E d) x):ℝ):ℂ) ∂uniformSphere d) =
        (p.coeff k:ℂ)*leadScale d k*lin z b^k := by
  have pt (x : S d) : lin z x^k*((p.eval (projection (b:E d) x):ℝ):ℂ) =
      ∑ j∈range (k+1),(p.coeff j:ℂ)*(lin z x^k*(projection (b:E d) x:ℂ)^j) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    push_cast; rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
  have ig (j : ℕ) : Integrable (fun x => lin z x^k*(projection (b:E d) x:ℂ)^j) (uniformSphere d) :=
    (((clin z).pow k).mul ((Complex.continuous_ofReal.comp (cproj _)).pow j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [pt];rw [integral_finsetSum _ fun j _ => (ig j).const_mul _]
  simp only [integral_const_mul]
  rw [sum_eq_single k]
  · rw [equal_mixed _ hz];ring
  · intro j hj hne
    have hlt : j<k := by have := Finset.mem_range.mp hj;omega
    rw [lower_vanish z hz b hlt,mul_zero]
  · simp

noncomputable def kernelMass (d k : ℕ) : ℂ := ((kernelPoly d k).coeff k:ℂ)*leadScale d k
lemma kernel_product (hd : 2≤d) (k : ℕ) (a b : S d) :
    ((∫ x, zonalKernel k a x*zonalKernel k b x ∂uniformSphere d : ℝ):ℂ) =
      kernelMass d k*(zonalKernel k a b:ℂ) := by
  haveI : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨R,hp,hr⟩ := kernel_laplace hd k a
  let f (x : S d) (u : S (d-1)) := lin (liftDir a R u) x^k*(zonalKernel k b x:ℂ)
  have pt (x : S d) : ((zonalKernel k a x*zonalKernel k b x:ℝ):ℂ)=∫ u, f x u ∂uniformSphere (d-1) := by
    rw [Complex.ofReal_mul,←hr];simp only [f,integral_mul_const,laplace]
  have cf : Continuous f.uncurry := by
    unfold f Function.uncurry
    apply Continuous.mul _ ((Complex.continuous_ofReal.comp (kernel_cont k b)).comp continuous_fst)
    unfold lin liftDir projection;fun_prop
  have it (u : S (d-1)) : (∫ x, f x u ∂uniformSphere d)=kernelMass d k*lin (liftDir a R u) b^k := by
    simp only [f,kernel_univ b _ k]
    exact against_polynomial _ (null_lift a R hp u) b k (kernelPoly d k) (kernel_degree d k)
  rw [←integral_complex_ofReal];simp_rw [pt]
  rw [integral_integral_swap_of_hasCompactSupport cf (HasCompactSupport.of_compactSpace _)]
  simp_rw [it]; rw [integral_const_mul,←hr];rfl

noncomputable def normSq {d} (k : ℕ) (a : S d) : ℝ := ∫ x, zonalKernel k a x^2 ∂uniformSphere d
lemma normSq_pos (k) (a : S d) : 0 < normSq k a := by
  apply integral_pos_of_integrable_nonneg_nonzero ((kernel_cont k a).pow 2)
    (((kernel_cont k a).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun x => sq_nonneg _) (x:=a)
  · exact (show zonalKernel k a a^2≠0 by simp [kernel_self])
lemma normSq_eq (hd : 2≤d) (k) (a : S d) : (normSq k a:ℂ)=kernelMass d k := by
  simpa only [normSq,pow_two,kernel_self,Complex.ofReal_one,mul_one] using kernel_product hd k a a
noncomputable def normalized {d} (k : ℕ) (a x : S d) : ℝ := zonalKernel k a x / Real.sqrt (normSq k a)

lemma normalized_isZonal (hd : 2≤d) (k) (a : S d) : IsZonal a k (normalized k a) := by
  let P := profilePoly (a:E d) k (profileCoeff d k)
  let t := (Real.sqrt (normSq k a))⁻¹
  refine ⟨⟨MvPolynomial.C t*P,(hom_profile _ _ _).C_mul _,?_,?_⟩,?_,?_⟩
  · change lap (MvPolynomial.C t*P)=0;rw [lap_cmul,harmonic_profile hd a k,mul_zero]
  · intro x;simp only [MvPolynomial.eval_mul,MvPolynomial.eval_C,normalized,div_eq_inv_mul,t];rfl
  · intro x y hh;simp only [normalized,kernel_univ]
    rw [real_inner_comm (x:E d) (a:E d),hh,real_inner_comm (a:E d) (y:E d)]
  · change (∫ x, (zonalKernel k a x/Real.sqrt (normSq k a))^2 ∂uniformSphere d)=1
    simp only [div_pow,integral_div,Real.sq_sqrt (normSq_pos k a).le]
    exact div_self (normSq_pos k a).ne'

lemma addition (hd : 2≤d) (k) (a b : S d) :
    (∫ x, normalized k a x*normalized k b x ∂uniformSphere d)=zonalKernel k a b := by
  have same : normSq k b=normSq k a := by
    apply Complex.ofReal_injective;rw [normSq_eq hd,normSq_eq hd]
  have e := kernel_product hd k a b
  rw [←normSq_eq hd k a] at e
  have eq : (∫ x, zonalKernel k a x*zonalKernel k b x ∂uniformSphere d)=normSq k a*zonalKernel k a b :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using e)
  simp only [normalized,div_mul_div_comm,integral_div,same,Real.mul_self_sqrt (normSq_pos k a).le,eq]
  field_simp [(normSq_pos k a).ne']
end ZonalMoment
end

section
open MeasureTheory Set Filter Topology Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918

lemma at_orthogonal {d} (m : ℕ) (a b : S d) (h : ⟪(a:E d),(b:E d)⟫=0) :
    zonalKernel (2*m) a b=(-1:ℝ)^m*moment (d-1) m := by
  rw [kernel_univ,h];simp only [kernelPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,zero_pow (by decide : 2≠0),sub_zero,one_pow,mul_one]
  rw [sum_eq_single m]
  · simp [profileCoeff]
  · intro j hj hjm
    have hlt : 0<2*m-2*j := by have hh := Finset.mem_range.mp hj;omega
    rw [zero_pow hlt.ne',mul_zero]
  · simp

noncomputable def oddProd (r m : ℕ) : ℝ := ∏ i∈range r,(2*(m:ℝ)+2*i+1)
lemma oddProd_pos (r m) : 0<oddProd r m := Finset.prod_pos fun i _ => by positivity
lemma oddProd_shift (r m : ℕ) : oddProd r (m+1)*(2*m+1)=oddProd r m*(2*m+2*r+1) := by
  induction r with
  | zero => simp [oddProd]
  | succ r ih =>
    simp only [oddProd,Finset.prod_range_succ] at ih ⊢
    push_cast
    calc
      _ = ((∏ i∈range r,(2*((m:ℝ)+1)+2*i+1))*(2*m+1))*(2*m+2*((r:ℝ)+1)+1) := by ring
      _ = _ := by push_cast at ih;rw [ih] <;> ring

lemma odd_moment (r m : ℕ) : moment (2*r+1) m=oddProd r 0/oddProd r m := by
  induction m with
  | zero => simp [moment,(oddProd_pos r 0).ne']
  | succ m ih =>
    rw [moment,ih,div_mul_eq_mul_div,div_div,div_eq_div_iff]
    · push_cast
      have h := oddProd_shift r m
      linear_combination oddProd r 0*h
    · apply mul_ne_zero (oddProd_pos _ _).ne';push_cast;positivity
    · exact (oddProd_pos _ _).ne'

lemma exceeds_exponential (C ρ : ℝ) (hC : 0<C) (hρ : 0<ρ) (hlt : ρ<1) :
    ∃ m : ℕ, 0 < m ∧ C*ρ^m < moment 15 (2*m) := by
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 7 hρ.le hlt).const_mul (C*17^7)
  have near : ∀ᶠ m : ℕ in atTop, C*17^7*((m:ℝ)^7*ρ^m)<oddProd 7 0 := by
    have hh : Tendsto (fun m : ℕ => C*17^7*((m:ℝ)^7*ρ^m)) atTop (𝓝 0) := by simpa using lim
    exact hh.eventually_lt_const (oddProd_pos 7 0)
  obtain ⟨m,hm,he⟩ := (Filter.Eventually.and (Filter.eventually_gt_atTop 0) near).exists
  refine ⟨m,hm,?_⟩
  rw [show 15=2*7+1 by decide,odd_moment,lt_div_iff₀ (oddProd_pos _ _)]
  have hden : oddProd 7 (2*m)≤(17*(m:ℝ))^7 := by
    have hmn : 1≤(m:ℝ) := by exact_mod_cast hm
    calc
      _ ≤ ∏ _i∈range 7, (17*(m:ℝ)) := by
        apply Finset.prod_le_prod (fun i _ => by positivity)
        intro i hi
        have hi' : (i:ℝ)≤6 := by exact_mod_cast (by have := Finset.mem_range.mp hi;omega : i≤6)
        push_cast;linarith
      _ = _ := by simp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden (by positivity))
  rw [mul_pow];nlinarith only [he]

/-- Even two orthogonal axes on S¹⁵ contradict any degree-uniform prefactor and
positive exponential decay exponent in the small sδ regime. -/
theorem no_uniform_degrees (C c : ℝ) (hC : 0<C) (hc : 0<c) :
    ∃ (m : ℕ) (a b : Sphere 16) (Z W : Sphere 16 → ℝ),
      0 < m ∧ ⟪(a:Space 16),(b:Space 16)⟫=0 ∧ IsZonal a (4*m) Z ∧ IsZonal b (4*m) W ∧
      C*((2:ℝ)*(1/4))^(c*(8*m)) < ∫ x, Z x*W x ∂sphereProbability 16 := by
  let a : S 16 := ⟨basisVec (0:Fin 16),by simp [basis_norm]⟩
  let b : S 16 := ⟨basisVec (1:Fin 16),by simp [basis_norm]⟩
  have hab : ⟪(a:E 16),(b:E 16)⟫=0 := by simp [a,b,basisVec,EuclideanSpace.inner_single_left,PiLp.single_apply]
  let ρ := (1/2:ℝ)^(8*c)
  have hρ : 0<ρ := Real.rpow_pos_of_pos (by norm_num) _
  have small : ρ<1 := by
    apply Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨m,hm,he⟩ := exceeds_exponential C ρ hC hρ small
  refine ⟨m,a,b,normalized (4*m) a,normalized (4*m) b,hm,hab,normalized_isZonal (by decide) _ _,normalized_isZonal (by decide) _ _,?_⟩
  change _ < ∫ x, normalized (4*m) a x*normalized (4*m) b x ∂uniformSphere 16
  rw [addition (by decide),show 4*m=2*(2*m) by omega,at_orthogonal _ _ _ hab,
    show (-1:ℝ)^(2*m)=1 by rw [pow_mul];norm_num,one_mul]
  convert he using 2
  norm_num
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
  congr 1;ring
end ZonalMoment
end

section
open MeasureTheory Set Filter Topology Finset
open scoped RealInnerProductSpace
namespace ZonalMoment
open ZonalSphereMoments ZonalCoordinates OMA.S_mo_431918

lemma degree_one {d} (a b : S d) : zonalKernel 1 a b=⟪(a:E d),(b:E d)⟫ := by
  rw [kernel_univ];simp [kernelPoly,profileCoeff,moment]

lemma choose_axes {d : ℕ} (hd : 2≤d) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    ∃ a b : S d, ⟪(a:E d),(b:E d)⟫=t := by
  haveI : NeZero d := ⟨by omega⟩
  let a : S d := ⟨basisVec (0:Fin d),by simp [basis_norm]⟩
  obtain ⟨w,hw,ho⟩ := perpendicular_unit hd a
  let r := Real.sqrt (1-t^2)
  have r2 : r^2=1-t^2 := Real.sq_sqrt (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)])
  have ha := unit_norm a
  have norm : ‖t • (a:E d)+r • w‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,ha,hw,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,r2];ring
  refine ⟨a,⟨t • (a:E d)+r • w,by simpa⟩,?_⟩
  change ⟪(a:E d),t • (a:E d)+r • w⟫=_
  simp [inner_add_right,real_inner_smul_right,ha,ho]

/-- The exponent one half cannot be enlarged even with a freely chosen positive
prefactor for the fixed pair of degrees (1,1). The example uses δ=1/√d exactly. -/
theorem no_larger_exponent (C c : ℝ) (hC : 0<C) (hc : 1/2<c) :
    ∃ (d : ℕ) (δ : ℝ) (a b : Sphere d) (Z W : Sphere d → ℝ),
      2≤d ∧ δ=(Real.sqrt d)⁻¹ ∧ 2*δ≤1/2 ∧ ⟪(a:Space d),(b:Space d)⟫=δ ∧
      IsZonal a 1 Z ∧ IsZonal b 1 W ∧ C*(2*δ)^(2*c)<∫ x, Z x*W x ∂sphereProbability d := by
  have hy : 0<2*c-1 := by linarith
  have lim := (tendsto_rpow_neg_atTop hy).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh : Tendsto (fun n : ℕ => (C*(2:ℝ)^(2*c))*(n:ℝ)^(-(2*c-1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using lim.const_mul (C*(2:ℝ)^(2*c))
  obtain ⟨n,hn,small⟩ := ((Filter.eventually_ge_atTop 4).and (hh.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  let d := n^2
  let δ := (n:ℝ)⁻¹
  have hd : 2≤d := by dsimp [d];nlinarith
  have hnp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn4 : 4≤(n:ℝ) := by exact_mod_cast hn
  have hp : 0<δ := inv_pos.mpr hnp
  have hreg : 2*δ≤1/2 := by
    change 2*(n:ℝ)⁻¹≤1/2;rw [←div_eq_mul_inv,div_le_iff₀ hnp];linarith
  obtain ⟨a,b,hab⟩ := choose_axes hd δ hp.le (by linarith)
  haveI : NeZero d := ⟨by omega⟩
  refine ⟨d,δ,a,b,normalized 1 a,normalized 1 b,hd,?_,hreg,hab,
    normalized_isZonal hd _ _,normalized_isZonal hd _ _,?_⟩
  · simp [δ,d,Real.sqrt_sq hnp.le]
  · change _<∫ x, normalized 1 a x*normalized 1 b x ∂uniformSphere d
    rw [addition hd,degree_one,hab]
    change C*(2*(n:ℝ)⁻¹)^(2*c)<(n:ℝ)⁻¹
    nth_rw 2 [←one_div]
    rw [lt_div_iff₀ hnp,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (inv_pos.mpr hnp).le,Real.inv_rpow hnp.le]
    have eq : ((n:ℝ)^(2*c))⁻¹*(n:ℝ)=(n:ℝ)^(-(2*c-1)) := by
      rw [show -(2*c-1)=1-2*c by ring,Real.rpow_sub hnp,Real.rpow_one,div_eq_inv_mul]
    calc
      _ = (C*2^(2*c))*(((n:ℝ)^(2*c))⁻¹*(n:ℝ)) := by ring
      _ < _ := by rw [eq];exact small
end ZonalMoment
end

#print axioms ZonalMoment.addition

#print axioms ZonalMoment.no_uniform_degrees

#print axioms ZonalMoment.no_larger_exponent
