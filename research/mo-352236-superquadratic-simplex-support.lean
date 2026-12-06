import Mathlib

/-!
# Finite support of every superquadratic simplex-volume maximizer

In §2.5 and at the end of §7 of *Optimal Measures for Multivariate Geometric
Potentials*, Bilyk, Ferizović, Glazyrin, Matzke, Park and Vlasiuk conjecture
that for q>2 all maximizing distributions of the k-point simplex-volume
moment on the unit sphere in ℝᵈ are discrete for 3≤k≤d+1.
https://arxiv.org/abs/2303.14258

The final theorem `SuperVolume.sphere_simplex_finite` proves finite support
for every maximizing Borel probability measure, for all 2≤k≤d+1 (k=m+2).
The input energy is the product-measure integral of Euclidean simplex
volume to the power q, with the conventional factorial divisor. The proof
also applies on every compact subset of a finite-dimensional real inner
product space on which the maximum is positive (`compact_simplex_finite`).
For k=d+1 the regular simplex is a known result of the cited paper.

## Proof

Let μ be a maximizer, S its support and J the conditional two-point kernel:
freeze two vertices and average over the other k−2 independent vertices.
For bounded continuous f of μ-mean zero, the perturbed law (1+t f)μ is a
probability for sufficiently small |t|. Its energy is a polynomial in t.
The quadratic coefficient is nonpositive, by adding the inequalities at
t and −t and passing to the limit after dividing by t². Symmetry makes
that coefficient a positive multiple of ∬ J(x,y)f(x)f(y) dμ(x)dμ(y).

For every x in S, positive continuous bumps supported within distance
1/(n+1) of x can be normalized against μ. The resulting probabilities
converge weakly to the unit mass at x. Taking finite linear combinations
of equal total mass on the two sides gives conditional negative
semidefiniteness of J on S. Since J(x,x)=0, applying the quadratic
discriminant to three points yields
  J(x,z)−J(y,z) ≤ 2 √J(x,z) √J(x,y).

Omit the constant factorial divisor. Write J(x,z)=H(z,x−z), where H(z,w)
averages the q-th power of the norm of w∧(Y₁−z)∧⋯∧(Yₖ₋₂−z). As a
function of w it is even, convex and q-homogeneous. Positive energy gives
k affinely independent support points. For any w≠0 one can therefore
extend w by k−2 vectors of the form Y−z to an independent family.
Continuity and the support property imply H(z,w)>0.

If S is infinite, compactness gives distinct points xⱼ=x+rⱼuⱼ with
rⱼ→0, |uⱼ|=1 and uⱼ→u after passage to a subsequence. Fix j. For rₗ≤rⱼ,
let θ=rₗ/rⱼ and a=xⱼ. Convexity at (1−θ)uⱼ+θ(uⱼ−uₗ), evenness,
homogeneity and the preceding three-point bound give
  rⱼ^(q−1)[H(a,uⱼ)−H(a,uⱼ−uₗ)]
  ≤ 2 √J(x,a) rₗ^(q/2−1) √H(x,uₗ).
First let l tend to infinity, then j. Since q>2, the first limit gives
H(xⱼ,uⱼ)≤H(xⱼ,uⱼ−u); the second gives H(x,u)≤H(x,0)=0,
contradicting positivity in the unit direction u.

For related support arguments for radial two-point interaction kernels
see Carrillo–Figalli–Patacchini https://arxiv.org/abs/1607.08660 and
Vlasiuk https://arxiv.org/abs/2003.01597. Bilyk et al. develop the
multivariate potential-theoretic framework in https://arxiv.org/abs/2104.03410.
-/

section
open Set MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace
namespace SpherePowers
variable {E : Type} [NormedAddCommGroup E]
abbrev U (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

lemma unit (x : U E) : ‖(x:E)‖=1 := by simpa using x.prop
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
end SpherePowers
end


section
open Filter Topology Matrix MeasureTheory
open scoped RealInnerProductSpace
namespace VolumeSlots
open SpherePowers
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
abbrev PiKernel (k : ℕ) (X : Type) [TopologicalSpace X] := C(Fin k → X,ℝ)
noncomputable def frameEnergy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (a : ℝ) (p : Fin k → E) := (Matrix.gram ℝ p).det ^ a
lemma frame_continuous {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) : Continuous (frameEnergy (E:=E) (k:=k) a) := by
  unfold frameEnergy
  apply (Real.continuous_rpow_const ha).comp
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => by simp only [Matrix.gram_apply];fun_prop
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
noncomputable def parallelepipedVolume {k : ℕ} (p : Fin k → E) := Real.sqrt (Matrix.gram ℝ p).det
noncomputable def simplexVolume {n : ℕ} (p : Fin (n+1) → E) :=
  parallelepipedVolume (fun j : Fin n => p j.succ-p 0) / n.factorial

lemma volume_rpow {k : ℕ} (p : Fin k → E) (q : ℝ) : (parallelepipedVolume p)^q=frameEnergy (q/2) p := by
  unfold parallelepipedVolume frameEnergy
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Matrix.posSemidef_gram ℝ p).det_nonneg]
  congr 1;ring
noncomputable def inclusion (d : ℕ) : C(S d,V d) := ⟨Subtype.val,continuous_subtype_val⟩
def slots {α : Type} {n : ℕ} (v w : α) (h : Fin n → α) : Fin (n+2) → α :=
  Fin.cons v (Fin.cons w h)
lemma frame_perm {k : ℕ} (a : ℝ) (p : Fin k → E) (e : Equiv.Perm (Fin k)) :
    frameEnergy a (p ∘ e)=frameEnergy a p := by
  unfold frameEnergy
  rw [←Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ p)]
  rfl
lemma simplex_perm {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (p : Fin (n+1) → E) (e : Equiv.Perm (Fin (n+1))) :
    simplexEnergy a (p ∘ e)=simplexEnergy a p := by
  apply tendsto_nhds_unique (affine_tendsto ha (p ∘ e))
  apply (affine_tendsto ha p).congr;intro t
  exact congrArg ((t^2)^a * ·) (frame_perm a (liftVec t⁻¹ ∘ p) e).symm
lemma continuous_consF {T F : Type} [TopologicalSpace T] [TopologicalSpace F] {n : ℕ}
    {x : T → F} {p : T → Fin n → F} (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun t => Fin.cons (α:=fun _ => F) (x t) (p t)) :=
  continuous_pi fun i => Fin.cases hx (fun j => (continuous_apply j).comp hp) i
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
noncomputable def simplexMap {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (p : C(X,E)) : PiKernel (n+1) X :=
  ⟨fun z => simplexEnergy a (p ∘ z),(frame_continuous ha).comp <| continuous_pi fun j =>
    (p.continuous.comp (continuous_apply j.succ)).sub (p.continuous.comp (continuous_apply 0))⟩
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
variable {d : ℕ} [NeZero d]
noncomputable def surfaceLaw (d : ℕ) [NeZero d] : Law (S d) := ⟨surface d,inferInstance⟩
instance open_surfaceLaw : Measure.IsOpenPosMeasure (surfaceLaw d : Measure (S d)) := surface_open
end VolumeSlots
end


section
open MeasureTheory
namespace FractionalEnergy
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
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
end FractionalEnergy
end


section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SuperVolume
open VolumeSlots SpherePowers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure RadialKernel (s : Set E) (q : ℝ) (H : E → E → ℝ) : Prop where
  cont : Continuous (Function.uncurry H)
  nonneg : ∀ z v, 0 ≤ H z v
  even : ∀ z v, H z (-v)=H z v
  scale : ∀ z v (t : ℝ), 0 ≤ t → H z (t • v)=t^q*H z v
  convex : ∀ z, ConvexOn ℝ Set.univ (H z)
  positive : ∀ z ∈ s, ∀ v≠0, 0 < H z v

lemma ray_compare {s : Set E} {q : ℝ} {H : E → E → ℝ} (hk : RadialKernel s q H)
    (drop : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, H z (x-z)-H z (y-z) ≤ 2*Real.sqrt (H z (x-z))*Real.sqrt (H x (y-x)))
    {x y z u w : E} (hx : x∈s) (hy : y∈s) (hz : z∈s) {r t : ℝ} (ht : 0 < t) (tr : t ≤ r)
    (zu : z=x+r • u) (yw : y=x+t • w) :
    (r^q/r)*(H z u-H z (u-w)) ≤ (2*Real.sqrt (H z (x-z)))*t^(q/2-1)*Real.sqrt (H x w) := by
  have hr := ht.trans_le tr
  let b := t/r
  have bn : 0 ≤ b := div_nonneg ht.le hr.le
  have b1 : b ≤ 1 := (div_le_one hr).mpr tr
  let m := (1-b) • u+b • (u-w)
  have cv : H z m ≤ (1-b)*H z u+b*H z (u-w) := (hk.convex z).2 (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr b1) bn (by ring)
  have xm : x-z= -(r • u) := by rw [zu];abel
  have ym : y-z= -(r • m) := by
    have eq : m=u-b • w := by dsimp [m];module
    rw [eq,smul_sub,smul_smul,show r*b=t by dsimp [b];field_simp,yw,zu];abel
  have tiny : y-x=t • w := by rw [yw];abel
  have d := drop x hx y hy z hz
  have du : H z (x-z)=r^q*H z u := by rw [xm,hk.even,hk.scale _ _ _ hr.le]
  rw [ym,hk.even,hk.scale _ _ _ hr.le,tiny,hk.scale _ _ _ ht.le] at d
  have rt : Real.sqrt (t^q)=t*t^(q/2-1) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul ht.le, show q*(1/2) = 1+(q/2-1) by ring, Real.rpow_add ht,Real.rpow_one]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = r^q*H z u-r^q*((1-b)*H z u+b*H z (u-w)) := by dsimp [b];ring
    _ ≤ H z (x-z)-r^q*H z m := by rw [du];nlinarith only [mul_nonneg (Real.rpow_nonneg hr.le q) (sub_nonneg.mpr cv)]
    _ ≤ _ := d
    _ = _ := by rw [Real.sqrt_mul (Real.rpow_nonneg ht.le q),rt];ring

/-- A conditionally negative two-point kernel cannot have a compact infinite
support if its frozen homogeneous scores are convex and have degree above two. -/
theorem finite_of_drop {s : Set E} (cs : IsCompact s) {q : ℝ} (hq : 2 < q)
    {H : E → E → ℝ} (hk : RadialKernel s q H)
    (drop : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, H z (x-z)-H z (y-z) ≤ 2*Real.sqrt (H z (x-z))*Real.sqrt (H x (y-x))) :
    s.Finite := by
  by_contra infi
  obtain ⟨x,hx,acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact infi cs (Set.Subset.rfl)
  obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp acc))
  let t := fun i => ‖z i-x‖
  let w := fun i => NormedSpace.normalize (z i-x)
  have nonzero (i) : z i-x≠0 := sub_ne_zero.mpr (hz i).2
  have pos (i) : 0 < t i := norm_pos_iff.mpr (nonzero i)
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using (lim.sub_const x).norm
  have hu (i) : w i∈Metric.sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nonzero i))
  obtain ⟨v,hv,φ,mono,wlim⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hu
  have vne : v≠0 := fun h => by have g := mem_sphere_zero_iff_norm.mp hv;rw [h,norm_zero] at g;norm_num at g
  have tl := ht.comp mono.tendsto_atTop
  have zl := lim.comp mono.tendsto_atTop
  have repr (i) : z i=x+t i • w i := by rw [show t i • w i=z i-x from NormedSpace.norm_smul_normalize _];abel
  have cmp (j) : H (z (φ j)) (w (φ j)) ≤ H (z (φ j)) (w (φ j)-v) := by
    let a := z (φ j)
    let R := t (φ j)
    let U := w (φ j)
    have hr : 0 < R := pos _
    have left : Tendsto (fun l => (R^q/R)*(H a U-H a (U-w (φ l)))) atTop (𝓝 ((R^q/R)*(H a U-H a (U-v)))) :=
      (tendsto_const_nhds.sub ((hk.cont.tendsto (a,U-v)).comp (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub wlim)))).const_mul _
    have pw : Tendsto (fun l => t (φ l)^(q/2-1)) atTop (𝓝 0) := by
      have p : 0 < q/2-1 := by linarith
      simpa [Function.comp_def,Real.zero_rpow p.ne'] using (Real.continuous_rpow_const p.le).continuousAt.tendsto.comp tl
    have rh := ((pw.const_mul (2*Real.sqrt (H a (x-a)))).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((hk.cont.tendsto (x,v)).comp (tendsto_const_nhds.prodMk_nhds wlim))))
    have b := le_of_tendsto_of_tendsto left rh (by
      filter_upwards [tl.eventually_le_const hr] with l h
      exact ray_compare hk drop hx (hz (φ l)).1 (hz (φ j)).1 (pos _) h (repr _) (repr _))
    simp only [mul_zero,zero_mul] at b
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (div_pos (Real.rpow_pos_of_pos hr q) hr))
  have limit1 := (hk.cont.tendsto (x,v)).comp (zl.prodMk_nhds wlim)
  have limit2 := (hk.cont.tendsto (x,v-v)).comp (zl.prodMk_nhds (wlim.sub_const v))
  have bad := le_of_tendsto_of_tendsto limit1 limit2 (Eventually.of_forall cmp)
  have zero := hk.scale x v 0 le_rfl
  rw [zero_smul,Real.zero_rpow (by linarith : q≠0),zero_mul] at zero
  change H x v ≤ H x (v-v) at bad;rw [sub_self,zero] at bad
  exact (hk.positive x hx v vne).not_ge bad

end SuperVolume
end


section
open MeasureTheory Matrix Filter Topology Set
open scoped RealInnerProductSpace
namespace SuperVolume
open SpherePowers VolumeSlots
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

noncomputable def wedgeLine {n : ℕ} (p : Fin n → E) :=
  (exteriorPower.ιMulti ℝ (n+1) (M:=E)).toMultilinearMap.toLinearMap (Fin.cons (0:E) p) 0

lemma frame_line {n : ℕ} (p : Fin n → E) (v : E) (q : ℝ) :
    frameEnergy (q/2) (Fin.cons v p)=‖wedgeLine p v‖^q := by
  rw [←volume_rpow]
  congr 1
  have e : wedgeLine p v=exteriorPower.ιMulti ℝ (n+1) (Fin.cons v p) := by
    simp [wedgeLine,Fin.update_cons_zero]
  rw [e,parallelepipedVolume,←exteriorPower.inner_ιMulti_self,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

lemma frame_head_convex {n : ℕ} (p : Fin n → E) {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ univ (fun v => frameEnergy (q/2) (Fin.cons v p)) := by
  refine ⟨convex_univ,fun v _ w _ a b ha hb hab => ?_⟩
  simp only [frame_line,map_add,map_smul,smul_eq_mul]
  calc
    _ ≤ (‖a • (wedgeLine p) v‖+‖b • (wedgeLine p) w‖)^q :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)
    _ = (a*‖(wedgeLine p) v‖+b*‖(wedgeLine p) w‖)^q := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ _ := (convexOn_rpow hq).2 (norm_nonneg _) (norm_nonneg _) ha hb hab

noncomputable def score (n : ℕ) (F : C(X,E)) (μ : Measure X) [IsProbabilityMeasure μ] (q : ℝ) (z v : E) :=
  ∫ y : Fin n → X, frameEnergy (q/2) (Fin.cons v (fun i => F (y i)-z)) ∂Measure.pi (fun _ => μ)

lemma score_radial (n : ℕ) (F : C(X,E)) (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    {s : Set E} (hpos : ∀ z∈s, ∀ v≠0, 0 < score n F μ q z v) : RadialKernel s q (score n F μ q) := by
  have hq0 : 0 ≤ q/2 := by linarith
  let f := fun (p : (E×E)×(Fin n → X)) => frameEnergy (q/2) (Fin.cons p.1.2 (fun i => F (p.2 i)-p.1.1))
  have cf : Continuous f := (frame_continuous hq0).comp (continuous_consF (continuous_snd.comp continuous_fst)
    (continuous_pi fun i => (F.continuous.comp ((continuous_apply i).comp continuous_snd)).sub (continuous_fst.comp continuous_fst)))
  let M := Measure.pi (fun _ : Fin n => μ)
  have ig (z v : E) : Integrable (fun y => f ((z,v),y)) M :=
    (cf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨FractionalEnergy.compact_param ⟨f,cf⟩ M,fun z v => integral_nonneg (fun y =>
    Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _),?_,?_,?_,hpos⟩
  · intro z v;apply integral_congr_ae (ae_of_all _ _);intro y
    rw [frame_line,frame_line,map_neg,norm_neg]
  · intro z v t ht
    unfold score;rw [←integral_const_mul];apply integral_congr_ae (ae_of_all _ _);intro y
    rw [frame_line,frame_line,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,Real.mul_rpow ht (norm_nonneg _)]
  · intro z;refine ⟨convex_univ,fun v _ w _ a b ha hb hab => ?_⟩
    change (∫ y, f ((z,a • v+b • w),y) ∂M) ≤ a*(∫ y, f ((z,v),y) ∂M)+b*(∫ y, f ((z,w),y) ∂M)
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((ig z v).const_mul a) ((ig z w).const_mul b)]
    apply integral_mono (ig _ _) (((ig _ _).const_mul _).add ((ig _ _).const_mul _));intro y
    exact (frame_head_convex (fun i => F (y i)-z) hq).2 (Set.mem_univ v) (Set.mem_univ w) ha hb hab

end SuperVolume
end


section
open MeasureTheory Filter Topology Set
namespace SuperVolume
open SpherePowers VolumeSlots
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X]

noncomputable def densityLaw (μ : Law X) (b : C(X,ℝ)) (hb : ∀ x,0 ≤ b x) (mass : (∫ x, b x ∂(μ : Measure X))=1) : Law X :=
  ⟨(μ : Measure X).withDensity (fun x => ENNReal.ofReal (b x)),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal (FractionalEnergy.compact_ig b μ) (ae_of_all _ hb),mass,ENNReal.ofReal_one]⟩⟩

lemma densityLaw_int (μ : Law X) (b : C(X,ℝ)) (hb mass) (f : X → ℝ) :
    (∫ x, f x ∂(densityLaw μ b hb mass : Measure X))=∫ x, b x*f x ∂(μ : Measure X) := by
  change (∫ x, f x ∂(μ : Measure X).withDensity _)=_
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (hb _),smul_eq_mul]

noncomputable def weighted {k : ℕ} (K : PiKernel k X) (b : C(X,ℝ)) : PiKernel k X :=
  ⟨fun z => (∏ i, b (z i))*K z,(continuous_finsetProd _ (fun i _ => b.continuous.comp (continuous_apply i))).mul K.continuous⟩

lemma pure_cons {k : ℕ} (u : Law X) : Fin.cons u (fun _ : Fin k => u)=fun _ : Fin (k+1) => u :=
  funext (fun i => Fin.cases rfl (fun _ => rfl) i)

lemma densityLaw_pi {k : ℕ} (K : PiKernel k X) (μ : Law X) (b : C(X,ℝ)) (hb mass) :
    obs K (fun _ => densityLaw μ b hb mass)=obs (weighted K b) (fun _ => μ) := by
  induction k with
  | zero =>
    let z : Fin 0 → X := Fin.elim0
    have eq (y : Fin 0 → X) : y=z := Subsingleton.elim _ _
    unfold obs
    simp only [weighted,ContinuousMap.coe_mk,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    simp_rw [eq _];simp
  | succ k ih =>
    rw [←pure_cons (densityLaw μ b hb mass),←pure_cons μ,obs_split,obs_split,densityLaw_int]
    apply integral_congr_ae (ae_of_all _ _);intro x
    rw [ih]
    unfold obs;rw [←integral_const_mul]
    apply integral_congr_ae (ae_of_all _ _);intro y
    simp [freeze,weighted,Fin.prod_univ_succ,mul_assoc]

lemma tilt_le {k : ℕ} (K : PiKernel k X) (μ : Law X)
    (mx : ∀ ν : Law X, obs K (fun _ => ν) ≤ obs K (fun _ => μ))
    (f : C(X,ℝ)) (zero : (∫ x, f x ∂(μ : Measure X))=0) :
    ∀ᶠ t : ℝ in 𝓝 0, (∫ z : Fin k → X, (∏ i, (1+t*f (z i)))*K z ∂Measure.pi (fun _ => (μ : Measure X))) ≤ obs K (fun _ => μ) := by
  have lim : Tendsto (fun t : ℝ => |t| *‖f‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0:ℝ)).mul_const ‖f‖
  filter_upwards [lim.eventually_le_const (zero_lt_one : (0:ℝ)<1)] with t small
  let b : C(X,ℝ) := ⟨fun x => 1+t*f x,continuous_const.add (continuous_const.mul f.continuous)⟩
  have hb (x) : 0 ≤ b x := by
    have a : |t*f x| ≤ 1 := (abs_mul t (f x)) ▸ ((mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg t)).trans small)
    change 0 ≤ 1+t*f x;linarith [(abs_le.mp a).1]
  have mass : (∫ x, b x ∂(μ : Measure X))=1 := by
    simp [b,integral_add (integrable_const _) ((FractionalEnergy.compact_ig f μ).const_mul t),integral_const_mul,zero]
  change obs (weighted K b) (fun _ => μ) ≤ _
  rw [←densityLaw_pi K μ b hb mass];exact mx _

end SuperVolume
end


section
open MeasureTheory Topology Filter Set
namespace SuperVolume
open SpherePowers VolumeSlots
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X]

lemma second_at_max (n : ℕ) (c : ℕ → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∑ j ∈ Finset.range (n+3), t^j*c j ≤ c 0) : c 2 ≤ 0 := by
  let R := fun t : ℝ => ∑ i ∈ Finset.range n, t^i*c (i+3)
  have ex (t : ℝ) : ∑ j ∈ Finset.range (n+3), t^j*c j=c 0+t*c 1+t^2*c 2+t^3*R t := by
    rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [pow_zero,pow_one,one_mul]
    dsimp [R];rw [Finset.mul_sum]
    have e : ∀ i : ℕ, t^(i+1+1+1)*c (i+1+1+1)=t^3*(t^i*c (i+3)) := by intro i;rw [show i+1+1+1=i+3 by omega,pow_add];ring
    simp_rw [e];ring
  simp_rw [ex] at h
  have nh : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have cont : Continuous (fun t : ℝ => 2*c 2+t*(R t-R (-t))) := by dsimp [R];fun_prop
  have lim : Tendsto (fun t : ℝ => 2*c 2+t*(R t-R (-t))) (𝓝[>] 0) (𝓝 (2*c 2)) := by simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh := le_of_tendsto lim (b:=0) (by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,(nh.eventually h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t a b pos
    have aux : t^2*(2*c 2+t*(R t-R (-t))) ≤ 0 := by nlinarith only [a,b]
    exact nonpos_of_mul_nonpos_right aux (sq_pos_of_pos pos))
  linarith

noncomputable def masked {k : ℕ} (K : PiKernel k X) (f : C(X,ℝ)) (s : Finset (Fin k)) : PiKernel k X :=
  ⟨fun z => (∏ i ∈ s, f (z i))*K z,(continuous_finsetProd _ fun i _ => f.continuous.comp (continuous_apply i)).mul K.continuous⟩

noncomputable def coef {k : ℕ} (K : PiKernel k X) (μ : Law X) (f : C(X,ℝ)) (j : ℕ) :=
  ∑ s ∈ Finset.univ.powersetCard j, obs (masked K f s) (fun _ => μ)

lemma exp_int {k : ℕ} (K : PiKernel k X) (μ : Law X) (f : C(X,ℝ)) (t : ℝ) :
    (∫ z : Fin k → X, (∏ i,(1+t*f (z i)))*K z ∂Measure.pi (fun _ => (μ : Measure X)))
      = ∑ j ∈ Finset.range (k+1), t^j*coef K μ f j := by
  classical
  let M := Measure.pi (fun _ : Fin k => (μ : Measure X))
  have pt (z : Fin k → X) : (∏ i,(1+t*f (z i)))*K z=∑ s ∈ Finset.univ.powerset, t^s.card*(masked K f s) z := by
    rw [Finset.prod_one_add,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro s _
    simp [masked,Finset.prod_mul_distrib,mul_assoc]
  simp_rw [pt]
  rw [integral_finsetSum _ (fun s _ => (FractionalEnergy.compact_ig (masked K f s) M).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl;intro j _
  rw [coef,Finset.mul_sum];apply Finset.sum_congr rfl;intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2];rfl

lemma pair_perm {n : ℕ} (i j : Fin (n+2)) (hij : i≠j) :
    ∃ e : Equiv.Perm (Fin (n+2)), e 0=i ∧ e 1=j := by
  let a := Equiv.swap (0:Fin (n+2)) i
  let g := a.trans (Equiv.swap (a 1) j)
  have neq : a 1≠i := by simpa [a] using a.injective.ne (one_ne_zero : (1:Fin (n+2))≠0)
  refine ⟨g,?_,?_⟩
  · simp [g,a,Equiv.swap_apply_of_ne_of_ne neq.symm hij]
  · simp [g]

lemma masked_pair {n : ℕ} (K : PiKernel (n+2) X) (sy : SymK K) (μ : Law X) (f : C(X,ℝ)) (i j : Fin (n+2)) (hij : i≠j) :
    obs (masked K f {i,j}) (fun _ => μ)=obs (masked K f {0,1}) (fun _ => μ) := by
  obtain ⟨e,hi,hj⟩ := pair_perm i j hij
  let m := fun _ : Fin (n+2) => (μ : Measure X)
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+2) => X) e.symm
  have eq (z : Fin (n+2) → X) : T z=z ∘ e := by
    funext l;obtain ⟨a,rfl⟩ := e.symm.surjective l
    simpa [T] using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) e.symm z a
  have changeVar := (measurePreserving_piCongrLeft m e.symm).integral_comp' (fun z => masked K f {0,1} z)
  change (∫ z, masked K f {i,j} z ∂Measure.pi m)=∫ z, masked K f {0,1} z ∂Measure.pi m
  rw [←changeVar]
  apply integral_congr_ae (ae_of_all _ _);intro z
  change _=masked K f {0,1} (T z)
  simp [eq,masked,sy e z,hi,hj,hij,zero_ne_one,Function.comp_apply]

theorem hessian_nonpos {n : ℕ} (K : PiKernel (n+2) X) (sy : SymK K) (μ : Law X)
    (mx : ∀ ν : Law X, obs K (fun _ => ν) ≤ obs K (fun _ => μ))
    (f : C(X,ℝ)) (zero : (∫ x, f x ∂(μ : Measure X))=0) :
    obs (masked K f {0,1}) (fun _ => μ) ≤ 0 := by
  classical
  have zc : coef K μ f 0=obs K (fun _ => μ) := by simp [coef,masked,obs]
  have h := tilt_le K μ mx f zero
  simp_rw [exp_int] at h
  have two := second_at_max n (coef K μ f) (zc ▸ h)
  by_contra! bad
  apply two.not_gt
  apply Finset.sum_pos _ (Finset.powersetCard_nonempty.mpr (by simp))
  intro s hs
  obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
  rw [masked_pair K sy μ f i j ij];exact bad

end SuperVolume
end


section
open MeasureTheory Filter Topology Set
namespace SuperVolume
open VolumeSlots SpherePowers
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X]

lemma integral_pos_at (μ : Measure X) [IsFiniteMeasure μ] (f : C(X,ℝ)) (hf : ∀ x, 0 ≤ f x)
    {x : X} (hx : x∈μ.support) (hp : 0 < f x) : 0 < ∫ x, f x ∂μ := by
  by_contra! h
  have z := (integral_eq_zero_iff_of_nonneg hf (FractionalEnergy.compact_ig f μ)).mp (le_antisymm h (integral_nonneg hf))
  have sub := μ.support_subset_of_isClosed (isClosed_eq f.continuous (continuous_const (y:=(0:ℝ)))) z
  exact hp.ne' (sub hx)

lemma tuple_mem_support {k : ℕ} (μ : Law X) {z : Fin k → X} (hz : ∀ i,z i ∈ (μ : Measure X).support) :
    z∈(Measure.pi (fun _ : Fin k => (μ : Measure X))).support := by
  apply (Metric.nhds_basis_ball.mem_measureSupport).mpr;intro r hr
  rw [Measure.pi_ball _ _ hr]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ((Measure.mem_support_iff_forall _).mp (hz i) _ (Metric.ball_mem_nhds _ hr)).ne'))

structure Bump (μ : Law X) where
  weight : C(X,ℝ)
  nonneg : ∀ x, 0 ≤ weight x
  mass : (∫ x, weight x ∂(μ : Measure X))=1

noncomputable def Bump.law {μ : Law X} (b : Bump μ) := densityLaw μ b.weight b.nonneg b.mass

noncomputable def localBump (μ : Law X) (x : X) (hx : x∈(μ : Measure X).support) {r : ℝ} (hr : 0<r) : Bump μ := by
  let a : C(X,ℝ) := ⟨fun y => max 0 (r-dist y x),continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  let I := ∫ y, a y ∂(μ : Measure X)
  have pos : 0<I := integral_pos_at μ a (fun _ => le_max_left _ _) hx (by simpa [a,le_of_lt hr] using hr)
  refine ⟨⟨fun y => I⁻¹*a y,continuous_const.mul a.continuous⟩,fun y => mul_nonneg (inv_nonneg.mpr pos.le) (le_max_left _ _),?_⟩
  simp only [ContinuousMap.coe_mk,integral_const_mul];exact inv_mul_cancel₀ pos.ne'

lemma localBump_near (μ : Law X) (x : X) (hx : x∈(μ : Measure X).support) {r : ℝ} (hr : 0<r) :
    ∀ᵐ y ∂((localBump μ x hx hr).law : Measure X), dist y x < r := by
  change ∀ᵐ y ∂(μ : Measure X).withDensity (fun y => ENNReal.ofReal ((localBump μ x hx hr).weight y)), _
  rw [ae_withDensity_iff (by fun_prop)]
  apply ae_of_all;intro y hy;by_contra! far
  apply hy;simp [localBump,max_eq_left (sub_nonpos.mpr far)]

noncomputable def ballBump (μ : Law X) (x : X) (hx : x∈(μ : Measure X).support) (i : ℕ) :=
  localBump μ x hx (r:=1/((i:ℝ)+1)) (by positivity)

lemma bump_limit (μ : Law X) (x : X) (hx : x∈(μ : Measure X).support) :
    Tendsto (fun i => (ballBump μ x hx i).law) atTop (𝓝 (diracProba x)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr;intro f
  change Tendsto _ _ (𝓝 (∫ y, f y ∂Measure.dirac x))
  rw [integral_dirac];apply Metric.tendsto_atTop.mpr;intro ε he
  obtain ⟨δ,hd,hc⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x:=x)) (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd)
  refine ⟨N,fun i hi => ?_⟩
  let m := ((ballBump μ x hx i).law : Measure X)
  have bound : ∀ᵐ y ∂m, ‖f y-f x‖ ≤ ε/2 := by
    filter_upwards [localBump_near μ x hx (r:=1/((i:ℝ)+1)) (by positivity)] with y near
    exact (hc (near.trans (hN _ hi))).le
  have ig : Integrable f m := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_of_norm_le_const bound
  rw [integral_sub ig (integrable_const _),integral_const] at h
  simp only [probReal_univ,one_smul,mul_one] at h
  exact h.trans_lt (half_lt_self he)

lemma obs_cont_laws {k : ℕ} (K : PiKernel k X) : Continuous (fun l : Fin k → Law X => obs K l) :=
  (ProbabilityMeasure.continuous_integral_continuousMap K).comp ProbabilityMeasure.continuous_pi

end SuperVolume
end


section
open MeasureTheory Filter Topology Set
namespace SuperVolume
open VolumeSlots SpherePowers
variable {X I : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X] [Fintype I]

noncomputable def mask2 {n : ℕ} (K : PiKernel (n+2) X) (f g : C(X,ℝ)) : PiKernel (n+2) X :=
  ⟨fun z => f (z 0)*g (z 1)*K z,((f.continuous.comp (continuous_apply 0)).mul (g.continuous.comp (continuous_apply 1))).mul K.continuous⟩

lemma bump2_int {n : ℕ} (K : PiKernel (n+2) X) (μ : Law X) (b c : Bump μ) :
    obs K (slots b.law c.law (fun _ => μ))=obs (mask2 K b.weight c.weight) (fun _ => μ) := by
  let l := fun _ : Fin n => μ
  rw [slots,obs_split,←pure_cons μ,obs_split]
  change (∫ x, _ ∂(densityLaw μ b.weight b.nonneg b.mass : Measure X))=_
  rw [densityLaw_int]
  apply integral_congr_ae (ae_of_all _ _);intro x
  rw [obs_split,←pure_cons μ,obs_split,←integral_const_mul]
  change (∫ y, b.weight x * obs (freeze (freeze K x) y) l ∂(densityLaw μ c.weight c.nonneg c.mass : Measure X))=_
  rw [densityLaw_int]
  apply integral_congr_ae (ae_of_all _ _);intro y
  unfold obs;rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ _);intro z
  change c.weight y*(b.weight x*K (slots x y z))=b.weight x*c.weight y*K (slots x y z)
  ring

lemma bump_form {n : ℕ} (K : PiKernel (n+2) X) (sy : SymK K) (μ : Law X)
    (mx : ∀ ν : Law X, obs K (fun _ => ν) ≤ obs K (fun _ => μ))
    (c : I → ℝ) (hc : ∑ i, c i=0) (b : I → Bump μ) :
    ∑ i, ∑ j, c i*c j*obs K (slots (b i).law (b j).law (fun _ => μ)) ≤ 0 := by
  classical
  let f : C(X,ℝ) := ⟨fun x => ∑ i, c i*(b i).weight x,continuous_finsetSum _ (fun i _ => continuous_const.mul (b i).weight.continuous)⟩
  have zero : (∫ x, f x ∂(μ : Measure X))=0 := by
    change (∫ x, ∑ i, c i*(b i).weight x ∂(μ : Measure X))=_
    rw [integral_finsetSum _ (fun i _ => (FractionalEnergy.compact_ig (b i).weight μ).const_mul _)]
    simpa only [integral_const_mul,Bump.mass,mul_one] using hc
  have h := hessian_nonpos K sy μ mx f zero
  let M := Measure.pi (fun _ : Fin (n+2) => (μ : Measure X))
  let G := fun i j => mask2 K (b i).weight (b j).weight
  have ig (i j) := (FractionalEnergy.compact_ig (G i j) M).const_mul (c i*c j)
  have pt (z : Fin (n+2) → X) : (masked K f {0,1}) z=∑ i, ∑ j, (c i*c j)*G i j z := by
    simp [masked,f,G,mask2,Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  change (∫ z, (masked K f {0,1}) z ∂M) ≤ 0 at h
  simp_rw [pt] at h
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ig i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ => ig _ j),integral_const_mul] at h
  simp_rw [bump2_int];exact h

noncomputable def pinned {n : ℕ} (K : PiKernel (n+2) X) (μ : Law X) (x y : X) :=
  obs K (slots (diracProba x) (diracProba y) (fun _ => μ))

theorem support_negative {n : ℕ} (K : PiKernel (n+2) X) (sy : SymK K) (μ : Law X)
    (mx : ∀ ν : Law X, obs K (fun _ => ν) ≤ obs K (fun _ => μ))
    (c : I → ℝ) (hc : ∑ i, c i=0) (x : I → X) (hx : ∀ i, x i∈(μ : Measure X).support) :
    ∑ i, ∑ j, c i*c j*pinned K μ (x i) (x j) ≤ 0 := by
  let b := fun k i => ballBump μ (x i) (hx i) k
  have lim (i j) : Tendsto (fun k => obs K (slots (b k i).law (b k j).law (fun _ => μ))) atTop (𝓝 (pinned K μ (x i) (x j))) := by
    apply (obs_cont_laws K).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr;intro a
    exact Fin.cases (bump_limit μ _ _) (fun t => Fin.cases (bump_limit μ _ _) (fun _ => tendsto_const_nhds) t) a
  exact le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (lim i j).const_mul (c i*c j))
    (Eventually.of_forall (fun k => bump_form K sy μ mx c hc (b k)))

lemma drop_of_negative {s : Set X} (J : X → X → ℝ) (sym : ∀ x y, J x y=J y x)
    (diag : ∀ x, J x x=0) (nn : ∀ x y, 0 ≤ J x y)
    (ng : ∀ (c : Fin 3 → ℝ), ∑ i, c i=0 → ∀ p : Fin 3 → X, (∀ i,p i ∈ s) → ∑ i, ∑ j, c i*c j*J (p i) (p j) ≤ 0)
    {x y z : X} (hx : x∈s) (hy : y∈s) (hz : z∈s) :
    J x z-J y z ≤ 2*Real.sqrt (J x z)*Real.sqrt (J x y) := by
  let A := J x y
  let B := J x z
  let C := J y z
  have quad (t : ℝ) : 0 ≤ A*(t*t)+(A+B-C)*t+B := by
    have h := ng ![-(t+1),t,1] (by simp [Fin.sum_univ_three]) ![x,y,z] (by intro i;fin_cases i <;> assumption)
    simp [Fin.sum_univ_three,diag,sym y x,sym z x,sym z y] at h
    dsimp [A,B,C];nlinarith
  have d := discrim_le_zero quad
  unfold discrim at d
  have ra := Real.sq_sqrt (nn x y)
  have rb := Real.sq_sqrt (nn x z)
  have eq : (2*Real.sqrt B*Real.sqrt A)^2=4*A*B := by calc
    _ = 4*(Real.sqrt A)^2*(Real.sqrt B)^2 := by ring
    _ = _ := by rw [ra,rb]
  have bound : A+B-C ≤ 2*Real.sqrt B*Real.sqrt A := by
    have pos : 0 ≤ 2*Real.sqrt B*Real.sqrt A := by positivity
    nlinarith only [d,eq,pos,sq_nonneg (A+B-C-(2*Real.sqrt B*Real.sqrt A))]
  change B-C ≤ _
  linarith [nn x y]

end SuperVolume
end


section
open MeasureTheory Matrix Filter Topology Set
namespace SuperVolume
open SpherePowers VolumeSlots
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

def edgeSpan (F : X → E) (s : Set X) (z : E) := Submodule.span ℝ ((fun x => F x-z) '' s)

lemma extend_edges (F : X → E) (s : Set X) (z v : E) (hv : v ≠ 0) (m : ℕ)
    (rank : m+1 ≤ Module.finrank ℝ (edgeSpan F s z)) :
    ∃ p : Fin m → X, (∀ i, p i∈s) ∧ LinearIndependent ℝ (Fin.cons v (fun i => F (p i)-z)) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    letI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact LinearIndependent.of_subsingleton (v:=Fin.cons v fun i : Fin 0 => F (Fin.elim0 i)-z) 0 hv
  | succ m ih =>
    obtain ⟨p,hp,li⟩ := ih (by omega)
    let v0 : Fin (m+1) → E := Fin.cons v (fun i => F (p i)-z)
    let V := Submodule.span ℝ (Set.range v0)
    have dim : Module.finrank ℝ V=m+1 := by simpa [V,v0] using (finrank_span_eq_card li)
    have out : ∃ x∈s, F x-z∉V := by
      by_contra! h
      have incl : edgeSpan F s z ≤ V := Submodule.span_le.mpr (by rintro w ⟨y,hy,rfl⟩;exact h y hy)
      have bad := Submodule.finrank_mono incl;omega
    obtain ⟨x,hx,out⟩ := out
    refine ⟨Fin.snoc p x,fun i => Fin.lastCases (by simpa using hx) (fun j => by simpa using hp j) i,?_⟩
    have eq : (fun i => F (Fin.snoc (α:=fun _ => X) p x i)-z)=Fin.snoc (fun i => F (p i)-z) (F x-z) :=
      by funext i;induction i using Fin.lastCases <;> simp
    rw [eq,Fin.cons_snoc_eq_snoc_cons]
    exact linearIndependent_fin_snoc.mpr ⟨li,out⟩

lemma dimension_from_tuple {m : ℕ} (F : X → E) (s : Set X) (p : Fin (m+2) → X) (hp : ∀ i,p i∈s)
    (li : LinearIndependent ℝ (fun i : Fin (m+1) => F (p i.succ)-F (p 0))) (z : E) :
    m+1 ≤ Module.finrank ℝ (edgeSpan F s z) := by
  have mem (i) : F (p i)-z∈edgeSpan F s z := Submodule.subset_span ⟨p i,hp i,rfl⟩
  have sub : Submodule.span ℝ (Set.range (fun i : Fin (m+1) => F (p i.succ)-F (p 0))) ≤ edgeSpan F s z := by
    apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩
    change F (p i.succ)-F (p 0) ∈ edgeSpan F s z
    simpa only [sub_sub_sub_cancel_right] using (edgeSpan F s z).sub_mem (mem i.succ) (mem 0)
  simpa only [finrank_span_eq_card li,Fintype.card_fin] using Submodule.finrank_mono sub

lemma score_pos_of_rank (m : ℕ) (F : C(X,E)) (μ : Law X) (q : ℝ) (hq : 0<q) (z v : E) (hv : v ≠ 0)
    (rank : m+1 ≤ Module.finrank ℝ (edgeSpan F (μ : Measure X).support z)) : 0<score m F μ q z v := by
  obtain ⟨p,hp,li⟩ := extend_edges F _ z v hv m rank
  let f : PiKernel m X := ⟨fun y => frameEnergy (q/2) (Fin.cons v (fun i => F (y i)-z)),
    (frame_continuous (by linarith : 0 ≤ q/2)).comp (continuous_consF continuous_const
      (continuous_pi (fun i => (F.continuous.comp (continuous_apply i)).sub continuous_const)))⟩
  exact integral_pos_at _ f (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) (tuple_mem_support μ hp)
    (Real.rpow_pos_of_pos (Matrix.posDef_gram_of_linearIndependent li).det_pos _)

lemma support_witness {m : ℕ} (F : C(X,E)) (μ : Law X) {q : ℝ} (hq : 0<q)
    (pos : 0 < obs (simplexMap (n:=m+1) (by linarith : 0≤q/2) F) (fun _ => μ)) :
    ∃ p : Fin (m+2) → X, (∀ i,p i∈(μ : Measure X).support) ∧
      LinearIndependent ℝ (fun i : Fin (m+1) => F (p i.succ)-F (p 0)) := by
  by_contra! h
  let M := Measure.pi (fun _ : Fin (m+2) => (μ : Measure X))
  have good : ∀ᵐ z ∂M, ∀ i, z i∈(μ : Measure X).support := by
    rw [ae_all_iff];intro i
    exact (measurePreserving_eval (fun _ : Fin (m+2) => (μ : Measure X)) i).quasiMeasurePreserving.ae (Measure.support_mem_ae)
  have zero : (fun z => simplexEnergy (q/2) (F ∘ z)) =ᵐ[M] 0 := by
    filter_upwards [good] with z hz
    have det := mt Matrix.det_gram_ne_zero_iff_linearIndependent.mp (h z hz)
    change (Matrix.gram ℝ (fun i : Fin (m+1) => F (z i.succ)-F (z 0))).det^(q/2)=0
    rw [not_ne_iff.mp det,Real.zero_rpow (by linarith)]
  have eq := integral_congr_ae zero
  change 0 < ∫ z, simplexEnergy (q/2) (F ∘ z) ∂M at pos
  simp only [Pi.zero_apply,integral_zero] at eq;linarith

end SuperVolume
end


section
open MeasureTheory Matrix Filter Topology Set
namespace SuperVolume
open VolumeSlots SpherePowers
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

theorem compact_simplex_finite (m : ℕ) (F : C(X,E)) (μ : Law X) {q : ℝ} (hq : 2<q)
    (mx : ∀ ν : Law X, obs (simplexMap (n:=m+1) (by linarith : 0≤q/2) F) (fun _ => ν) ≤
      obs (simplexMap (n:=m+1) (by linarith : 0≤q/2) F) (fun _ => μ))
    (pos : 0 < obs (simplexMap (n:=m+1) (by linarith : 0≤q/2) F) (fun _ => μ)) :
    (F '' (μ : Measure X).support).Finite := by
  have ha : 0≤q/2 := by linarith
  let K := simplexMap (n:=m+1) ha F
  let H := score m F μ q
  let s := (μ : Measure X).support
  have sy : SymK K := fun e p => simplex_perm ha (F ∘ p) e
  obtain ⟨p,hp,li⟩ := support_witness F μ (by linarith : 0<q) pos
  have hk : RadialKernel (F '' s) q H := score_radial m F μ (by linarith) (fun z _ v hv =>
    score_pos_of_rank m F μ q (by linarith) z v hv (dimension_from_tuple F s p hp li z))
  let J := pinned K μ
  have sym (x y : X) : J x y=J y x := obs_swap sy _ _ _
  have pin (x y : X) : J x y=H (F y) (F x-F y) := by
    rw [sym]
    change obs K (Fin.cons (diracProba y) (Fin.cons (diracProba x) (fun _ => μ)))=_
    rw [obs_dirac,obs_dirac]
    apply integral_congr_ae (ae_of_all _ _);intro w
    change frameEnergy (q/2) (fun i : Fin (m+1) => F (slots y x w i.succ)-F y)=_
    apply congrArg (frameEnergy (q/2));funext i;exact Fin.cases rfl (fun _ => rfl) i
  have diag (x) : J x x=0 := by
    have e := hk.scale (F x) (0:E) 0 le_rfl
    simpa [pin,Real.zero_rpow (by linarith : q≠0)] using e
  have nn (x y) : 0 ≤ J x y := by rw [pin];exact hk.nonneg _ _
  have ng (c : Fin 3 → ℝ) (hc : ∑ i,c i=0) (p0 : Fin 3 → X) (hs : ∀ i,p0 i∈s) :=
    support_negative K sy μ mx c hc p0 hs
  apply finite_of_drop ((Measure.isClosed_support (μ:=(μ : Measure X))).isCompact.image F.continuous) hq hk
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  simpa only [←pin,sym y x] using drop_of_negative J sym diag nn ng hx hy hz

variable {d : ℕ} [NeZero d]

lemma sphere_spans (z : V d) : edgeSpan (inclusion d) Set.univ z=⊤ := by
  apply top_unique;intro w _
  by_cases hw : w=0
  · rw [hw];exact Submodule.zero_mem _
  let u := NormedSpace.normalize w
  have hu : ‖u‖=1 := NormedSpace.norm_normalize hw
  let a : S d := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let b : S d := ⟨-u,mem_sphere_zero_iff_norm.mpr (by simpa using hu)⟩
  have mem (x : S d) : (x:V d)-z∈edgeSpan (inclusion d) Set.univ z :=
    Submodule.subset_span ⟨x,Set.mem_univ _,rfl⟩
  have sc := (edgeSpan (inclusion d) Set.univ z).smul_mem (‖w‖/2) ((edgeSpan (inclusion d) Set.univ z).sub_mem (mem a) (mem b))
  have eq : (‖w‖/2) • ((u-z)-(-u-z))=w := by
    calc
      _ = ‖w‖ • u := by module
      _ = w := NormedSpace.norm_smul_normalize _
  rwa [show (a:V d)=u from rfl,show (b:V d)= -u from rfl,eq] at sc

lemma sphere_objective_pos (m : ℕ) (hd : m+1 ≤ d) {q : ℝ} (hq : 0<q) :
    0 < obs (simplexMap (n:=m+1) (by linarith : 0≤q/2) (inclusion d)) (fun _ => surfaceLaw d) := by
  let y : S d := Classical.arbitrary _
  let x : S d := ⟨-(y:V d),mem_sphere_zero_iff_norm.mpr (by simp [unit y])⟩
  have vne : (x:V d)-(y:V d)≠0 := by
    intro h
    have eq : -(y:V d)=(y:V d) := sub_eq_zero.mp h
    have tmp : (2:ℝ) • (y:V d)=0 := by rw [two_smul];calc
      _ = -(y:V d)+(y:V d) := congrArg (·+(y:V d)) eq.symm
      _ = 0 := neg_add_cancel _
    have yy : (y:V d)=0 := (smul_eq_zero.mp tmp).resolve_left (by norm_num)
    have u := unit y;rw [yy,norm_zero] at u;norm_num at u
  have rank : m+1 ≤ Module.finrank ℝ (edgeSpan (inclusion d) Set.univ (y:V d)) := by
    rw [sphere_spans,finrank_top];simpa [SpherePowers.V] using hd
  obtain ⟨p,_,li⟩ := extend_edges (inclusion d) Set.univ (y:V d) ((x:V d)-(y:V d)) vne m rank
  let t := slots y x p
  let K := simplexMap (n:=m+1) (by linarith : 0≤q/2) (inclusion d)
  have edge : (fun j : Fin (m+1) => (t j.succ:V d)-(t 0:V d))=Fin.cons ((x:V d)-(y:V d)) (fun i => (inclusion d) (p i)-(y:V d)) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have pos : 0 < K t := by
    change 0 < (Matrix.gram ℝ (fun j : Fin (m+1) => (t j.succ:V d)-(t 0:V d))).det^(q/2)
    rw [edge];exact Real.rpow_pos_of_pos (Matrix.posDef_gram_of_linearIndependent li).det_pos _
  apply integral_pos_at _ K (fun _ => Real.rpow_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg _) _ pos
  apply tuple_mem_support (surfaceLaw d);simp [Measure.support_eq_univ]

/-- For every real q>2 and every 2≤k≤d+1, every global maximizer of
the expected q-th power of simplex volume on the unit sphere has finite support.
Here k=m+2 and simplexVolume includes the usual factorial divisor. -/
theorem sphere_simplex_finite {m : ℕ} (hd : m+1 ≤ d) (q : ℝ) (hq : 2<q) (μ : Measure (S d)) [IsProbabilityMeasure μ]
    (mx : ∀ ν : Measure (S d), IsProbabilityMeasure ν →
      (∫ p : Fin (m+2) → S d, simplexVolume (Subtype.val ∘ p)^q ∂Measure.pi (fun _ => ν)) ≤
      ∫ p : Fin (m+2) → S d, simplexVolume (Subtype.val ∘ p)^q ∂Measure.pi (fun _ => μ)) :
    μ.support.Finite := by
  let μ0 : Law (S d) := ⟨μ,inferInstance⟩
  let K := simplexMap (n:=m+1) (by linarith : 0≤q/2) (inclusion d)
  let c : ℝ := ((m+1).factorial:ℝ)^q
  have cp : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos _) _
  have val (p : Fin (m+2) → S d) : simplexVolume (Subtype.val ∘ p)^q=K p/c := by
    unfold simplexVolume;rw [Real.div_rpow (by exact Real.sqrt_nonneg _) (by positivity),volume_rpow];rfl
  have max (ν : Law (S d)) : obs K (fun _ => ν) ≤ obs K (fun _ => μ0) := by
    have h := mx (ν : Measure (S d)) inferInstance
    simp_rw [val,integral_div] at h
    exact (div_le_div_iff_of_pos_right cp).mp h
  have finite := compact_simplex_finite m (inclusion d) μ0 hq max ((sphere_objective_pos m hd (by linarith : 0<q)).trans_le (max _))
  exact finite.of_finite_image Subtype.val_injective.injOn

end SuperVolume
end

#print axioms SuperVolume.support_negative
#print axioms SuperVolume.finite_of_drop
#print axioms SuperVolume.compact_simplex_finite
#print axioms SuperVolume.sphere_simplex_finite
