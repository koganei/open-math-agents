import OMAStatements.S_mo_263922

/-!
# Directional Luxemburg norm on the Euclidean unit sphere

Rotation invariance makes every unit projection have the same distribution.
For its even moment of order 2m write A_m. Compare the t² coefficient
in the 2m-th moment along e₀+t eⱼ with (1+t²)^m A_m for j≠0.
Summing in j and using ∑xⱼ²=1 gives (d+2m) A_{m+1}=(2m+1) A_m.
The exponential series can then be integrated term by term. Its transform
is continuous and increases at slope at least 1/d on the nonnegative
axis, which gives the unique threshold and the Luxemburg norm. Further
results here give 1/log(2) ≤ d ψ₂² ≤ 8/3 and √d ψ₂ → √(8/3). The latter
follows by termwise comparison with the squared standard Gaussian
transform, the binomial expansion (1−2z)^(-1/2), at z=3/8.
-/

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal
namespace SphereOrlicz
open OMA.S_mo_263922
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

end SphereOrlicz
end

section
open MeasureTheory Filter Topology Set Polynomial
open scoped RealInnerProductSpace
namespace SphereOrlicz
open OMA.S_mo_263922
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

end SphereOrlicz
end

section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SphereOrlicz
open OMA.S_mo_263922
variable {d : ℕ} [NeZero d]

lemma bound_proj (a x : S d) : |projection (a:E d) x| ≤ 1 := by
  simpa only [projection,direction_norm,one_mul] using abs_real_inner_le_norm (a:E d) (x:E d)

lemma proj_moment (a : S d) (m : ℕ) :
    (∫ x : S d, projection (a:E d) x^(2*m) ∂uniformSphere d)=moment d m := by
  change raw m _=_
  rw [raw_radial,direction_norm,one_pow,one_mul,moment_eq]

lemma exp_series (t : ℝ) : (∑' m : ℕ, t^m/m.factorial)=Real.exp t := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

lemma square_transform (a : S d) (z : ℝ) :
    (∫ x : S d, Real.exp (z*(projection (a:E d) x)^2) ∂uniformSphere d)=transform d z := by
  let f := fun (m : ℕ) (x : S d) => (z*projection (a:E d) x^2)^m/m.factorial
  have ig (m) : Integrable (f m) (uniformSphere d) :=
    ((((continuous_const.mul ((cproj (a:E d)).pow 2)).pow m).div_const _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have summ : Summable (fun m => ∫ x, ‖f m x‖ ∂uniformSphere d) := by
    apply (Real.summable_pow_div_factorial |z|).of_nonneg_of_le (fun m => integral_nonneg (fun x => norm_nonneg _))
    intro m
    have r : ∀ x, ‖f m x‖ ≤ |z|^m/m.factorial := by
      intro x
      have le : |projection (a:E d) x|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (bound_proj a x)
      simp only [f,Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m.factorial)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      simpa using mul_le_mul_of_nonneg_left le (abs_nonneg z)
    simpa using integral_mono_of_nonneg (μ:=uniformSphere d) (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const (|z|^m/m.factorial)) (ae_of_all _ r)
  have eq (m) : (∫ x, f m x ∂uniformSphere d)=moment d m*z^m/m.factorial := by
    have pt (x : S d) : f m x=(z^m/m.factorial)*(projection (a:E d) x)^(2*m) := by simp [f,mul_pow,pow_mul];ring
    simp_rw [pt,integral_const_mul,proj_moment];ring
  have h := integral_tsum_of_summable_integral_norm ig summ
  simp_rw [eq] at h
  simpa only [f,exp_series,transform] using h.symm

lemma continuous_transform (a : S d) : Continuous (transform d) := by
  have eq : transform d=fun t => ∫ x : S d, Real.exp (t*(projection (a:E d) x)^2) ∂uniformSphere d := funext fun t => (square_transform a t).symm
  rw [eq];apply continuous_iff_continuousAt.mpr;intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (|t|+1))
  · exact Eventually.of_forall (fun u => (Real.continuous_exp.comp (continuous_const.mul ((cproj (a:E d)).pow 2))).aestronglyMeasurable)
  · filter_upwards [(continuous_abs.tendsto t).eventually_le_const (show abs t < abs t+1 by linarith)] with u hu
    apply ae_of_all;intro x
    have bd : |projection (a:E d) x|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (bound_proj a x)
    rw [sq_abs] at bd
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    calc u*(projection (a:E d) x)^2 ≤ |u| *(projection (a:E d) x)^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
         _ ≤ |u| := by simpa using mul_le_mul_of_nonneg_left bd (abs_nonneg u)
         _ ≤ _ := hu
  · exact integrable_const _
  · apply ae_of_all;intro x;exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).tendsto t

lemma transform_zero (a : S d) : transform d 0=1 := by rw [←square_transform a];simp

lemma transform_slope (a : S d) {u v : ℝ} (hu : 0≤u) (h : u≤v) :
    (v-u)/(d:ℝ) ≤ transform d v-transform d u := by
  let b := fun x : S d => (projection (a:E d) x)^2
  have ct : Continuous b := (cproj (a:E d)).pow 2
  have ig (t : ℝ) : Integrable (fun x => Real.exp (t*b x)) (uniformSphere d) :=
    (Real.continuous_exp.comp (continuous_const.mul ct)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ib : Integrable b (uniformSphere d) := ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pt (x) : (v-u)*b x ≤ Real.exp (v*b x)-Real.exp (u*b x) := by
    have bn : 0 ≤ b x := sq_nonneg _
    have e : 1 ≤ Real.exp (u*b x) := Real.one_le_exp (mul_nonneg hu bn)
    have pos : 0 ≤ (v-u)*b x := mul_nonneg (sub_nonneg.mpr h) bn
    have lower := Real.add_one_le_exp ((v-u)*b x)
    rw [show v*b x=(u*b x)+(v-u)*b x by ring,Real.exp_add]
    nlinarith only [lower,pos,mul_nonneg (sub_nonneg.mpr e) pos,
      mul_nonneg (Real.exp_pos (u*b x)).le (sub_nonneg.mpr lower)]
  have one : (∫ x, b x ∂uniformSphere d)=1/(d:ℝ) := by simpa [b,moment] using proj_moment a 1
  have result := integral_mono (ib.const_mul (v-u)) ((ig v).sub (ig u)) pt
  simp only [Pi.sub_apply] at result
  rw [integral_sub (ig v) (ig u),integral_const_mul,one] at result
  simpa only [b,square_transform,mul_one_div] using result

end SphereOrlicz
end

section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SphereOrlicz
open OMA.S_mo_263922
variable {d : ℕ} [NeZero d]

lemma root_spec (a : S d) : ∃ z : ℝ, 0<z ∧ transform d z=2 ∧ StrictMonoOn (transform d) (Ici 0) := by
  have dp : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have base := transform_zero a
  have big := transform_slope a (u:=0) (v:=(d:ℝ)) le_rfl dp.le
  rw [sub_zero,div_self dp.ne',base] at big
  have target : (2:ℝ)∈Icc (transform d 0) (transform d (d:ℝ)) := ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,root⟩ := intermediate_value_Icc dp.le (continuous_transform a).continuousOn target
  have pos : 0<z := lt_of_le_of_ne hz.1 (by intro e;rw [←e,base] at root;norm_num at root)
  refine ⟨z,pos,root,?_⟩
  intro x hx y _ xy
  have slope := transform_slope a hx xy.le
  linarith [div_pos (sub_pos.mpr xy) dp]

lemma scale_formula (a : S d) (c : ℝ) :
    (∫ x : S d, Real.exp ((⟪(a:E d),(x:E d)⟫/c)^2) ∂uniformSphere d)=transform d (1/c^2) := by
  rw [←square_transform a]
  apply integral_congr_ae (ae_of_all _ _);intro x;congr 1;unfold projection;ring

theorem answer (d : ℕ) (hd : 0<d) : ∃ t : ℝ, 0<t ∧ directionalPsi d=t ∧
    ∀ c : ℝ, 0<c → (transform d (1/c^2)=2 ↔ c=t) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let a : S d := ⟨basisVec (0:Fin d),mem_sphere_zero_iff_norm.mpr (basis_norm _)⟩
  obtain ⟨z,hz,root,mono⟩ := root_spec a
  let t := (Real.sqrt z)⁻¹
  have ht : 0<t := inv_pos.mpr (Real.sqrt_pos.mpr hz)
  have inv : 1/t^2=z := by simp [t,Real.sq_sqrt hz.le]
  have comp (c : ℝ) (hc : 0<c) : transform d (1/c^2) ≤ 2 ↔ t ≤ c := by
    rw [←root,←inv,mono.le_iff_le (by positivity : 0≤1/c^2) (by positivity : 0≤1/t^2),
      one_div,one_div,inv_le_inv₀ (sq_pos_of_pos hc) (sq_pos_of_pos ht),sq_le_sq₀ ht.le hc.le]
  refine ⟨t,ht,?_,?_⟩
  · have sets : {c : ℝ | 0<c ∧ ∀ a : S d,
        (∫ x : S d, Real.exp ((⟪(a:E d),(x:E d)⟫/c)^2) ∂uniformSphere d) ≤ 2}=Ici t := by
      ext c
      constructor
      · rintro ⟨hc,h⟩
        exact (comp c hc).mp (scale_formula a c ▸ h a)
      · intro hc
        have pos := ht.trans_le hc
        exact ⟨pos,fun u => (scale_formula u c).trans_le ((comp c pos).mpr hc)⟩
    rw [directionalPsi,sets,csInf_Ici]
  · intro c hc
    rw [←root,←inv,mono.eq_iff_eq (by positivity : 0≤1/c^2) (by positivity : 0≤1/t^2)]
    constructor
    · intro e;have h : c^2=t^2 := by simpa using congrArg Inv.inv e
      nlinarith only [h,ht,hc,sq_nonneg (c-t)]
    · rintro rfl;rfl

end SphereOrlicz
end

section
open Filter Topology Set Polynomial
namespace SphereOrlicz
open OMA.S_mo_263922

noncomputable def scaled (d m : ℕ) := (d:ℝ)^m * moment d m / m.factorial
noncomputable def normalTerm (m : ℕ) := Ring.choose (-(1/2):ℝ) m * (-2:ℝ)^m

lemma choose_recur (a : ℝ) (n : ℕ) :
    (n+1:ℝ)*Ring.choose a (n+1)=(a-n)*Ring.choose a n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a (n+1)
  rw [descPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_sub,Polynomial.smeval_X,
    Ring.descPochhammer_eq_factorial_smul_choose] at h
  simp [nsmul_eq_mul,Nat.factorial_succ,Polynomial.smeval_natCast] at h
  have fac : (n.factorial:ℝ)≠0 := by positivity
  apply (mul_left_cancel₀ fac)
  linear_combination -h

lemma normal_succ (m : ℕ) : normalTerm (m+1)=normalTerm m*((2*m+1)/(m+1:ℝ)) := by
  have h := choose_recur (-(1/2):ℝ) m
  rw [←mul_div_assoc,eq_div_iff (by positivity : (m:ℝ)+1≠0)]
  unfold normalTerm;rw [pow_succ]
  linear_combination -2*(-2:ℝ)^m*h

lemma normal_pos (m : ℕ) : 0<normalTerm m := by
  induction m with
  | zero => simp [normalTerm]
  | succ m ih => rw [normal_succ];positivity

lemma scaled_succ (d m : ℕ) : scaled d (m+1)=scaled d m*((2*m+1)/(m+1:ℝ))*((d:ℝ)/(d+2*m)) := by
  simp only [scaled,moment,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev,Nat.cast_succ]
  ring

lemma scaled_bounds (d m : ℕ) : 0 ≤ scaled d m ∧ scaled d m≤normalTerm m := by
  induction m with
  | zero => simp [scaled,normalTerm,moment]
  | succ m ih =>
    rw [scaled_succ,normal_succ]
    have a : 0 ≤ (2*m+1)/(m+1:ℝ) := by positivity
    have ratio : (d:ℝ)/(d+2*m) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact ⟨mul_nonneg (mul_nonneg ih.1 a) (by positivity),(mul_le_of_le_one_right (mul_nonneg ih.1 a) ratio).trans (mul_le_mul_of_nonneg_right ih.2 a)⟩

lemma ratio_limit (m : ℕ) : Tendsto (fun d : ℕ => (d:ℝ)/(d+2*m)) atTop (𝓝 1) := by
  have infi : Tendsto (fun d : ℕ => (d:ℝ)+2*m) atTop atTop := tendsto_atTop_mono (fun d => le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*m)) tendsto_natCast_atTop_atTop
  have van := (tendsto_const_nhds (x:=2*(m:ℝ))).div_atTop infi
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub van
  apply (by simpa using lim : Tendsto (fun d : ℕ => 1-2*(m:ℝ)/((d:ℝ)+2*m)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h : 0<(d:ℝ)+2*m := by
    have : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    positivity
  field_simp [h.ne'];ring

lemma scaled_limit (m : ℕ) : Tendsto (fun d => scaled d m) atTop (𝓝 (normalTerm m)) := by
  induction m with
  | zero => simpa [scaled,normalTerm,moment] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
  | succ m ih => simpa only [scaled_succ,normal_succ,mul_one] using ((ih.mul_const ((2*m+1)/(m+1:ℝ))).mul (ratio_limit m))

lemma gaussian_sum {z : ℝ} (h : 0≤z) (h2 : 2*z<1) :
    HasSum (fun m : ℕ => normalTerm m*z^m) ((1-2*z)^(-(1/2):ℝ)) := by
  have p : 0≤2*z := by positivity
  have ball : -(2*z) ∈ Metric.eball (0:ℝ) 1 := by
    change edist (-(2*z)) 0 < 1
    rw [edist_dist,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg p,ENNReal.ofReal_lt_one];exact h2
  have ser := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=(-(1/2):ℝ)) |>.hasSum ball
  have eq (m : ℕ) : normalTerm m*z^m=Ring.choose (-(1/2):ℝ) m * (-(2*z))^m := by
    simp only [normalTerm,mul_assoc,←mul_pow,neg_mul]
  simpa only [eq,binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,zero_add,sub_eq_add_neg] using ser

lemma scaled_transform (d : ℕ) (z : ℝ) : transform d ((d:ℝ)*z)=∑' m : ℕ, scaled d m*z^m := by
  unfold transform;apply tsum_congr;intro m;simp only [scaled,mul_pow];ring

theorem limit_transform {z : ℝ} (h : 0≤z) (h2 : 2*z<1) :
    Tendsto (fun d : ℕ => transform d ((d:ℝ)*z)) atTop (𝓝 ((1-2*z)^(-(1/2):ℝ))) := by
  simp_rw [scaled_transform,←(gaussian_sum h h2).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (gaussian_sum h h2).summable (fun m => (scaled_limit m).mul_const _)
  exact Eventually.of_forall fun d m => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (scaled_bounds d m).1 (pow_nonneg h _))]
    exact mul_le_mul_of_nonneg_right (scaled_bounds d m).2 (pow_nonneg h _)

end SphereOrlicz
end

section
open MeasureTheory Filter Topology Set
namespace SphereOrlicz
open OMA.S_mo_263922

lemma normal_at_threshold : (1-2*(3/8:ℝ))^(-(1/2):ℝ)=2 := by
  rw [Real.rpow_neg (by norm_num),←Real.sqrt_eq_rpow];norm_num

lemma transform_upper (d : ℕ) {z : ℝ} (hz : 0≤z) (h2 : 2*z<1) :
    transform d ((d:ℝ)*z) ≤ (1-2*z)^(-(1/2):ℝ) := by
  have term (m) : scaled d m*z^m ≤ normalTerm m*z^m := mul_le_mul_of_nonneg_right (scaled_bounds d m).2 (pow_nonneg hz _)
  have sum := (gaussian_sum hz h2).summable.of_nonneg_of_le (fun m => mul_nonneg (scaled_bounds d m).1 (pow_nonneg hz _)) term
  rw [scaled_transform,←(gaussian_sum hz h2).tsum_eq]
  exact sum.tsum_le_tsum term (gaussian_sum hz h2).summable

noncomputable def rootScaled (d : ℕ) := 1/((d:ℝ)*(directionalPsi d)^2)

lemma finite_scale (d : ℕ) (hd : 0<d) :
    0<directionalPsi d ∧ transform d ((d:ℝ)*rootScaled d)=2 ∧
      3/8 ≤ rootScaled d ∧ rootScaled d-3/8 ≤ 2-transform d ((d:ℝ)*(3/8)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let a : S d := ⟨basisVec (0:Fin d),mem_sphere_zero_iff_norm.mpr (basis_norm _)⟩
  obtain ⟨t,ht,eq,rt⟩ := answer d hd
  have pos := eq.symm ▸ ht
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have zr : (d:ℝ)*rootScaled d=1/(directionalPsi d)^2 := by unfold rootScaled;field_simp
  have hit : transform d ((d:ℝ)*rootScaled d)=2 := by rw [zr,eq];exact (rt t ht).mpr rfl
  have upper := transform_upper d (z:=3/8) (by norm_num) (by norm_num)
  rw [normal_at_threshold,←hit] at upper
  obtain ⟨_,_,_,mono⟩ := root_spec a
  have non : 0 ≤ (d:ℝ)*rootScaled d := by rw [zr];positivity
  have le1 := (mono.le_iff_le (by positivity : (0:ℝ) ≤ (d:ℝ)*(3/8)) non).mp upper
  have ge := le_of_mul_le_mul_left le1 dp
  have sl := transform_slope a (by positivity : (0:ℝ) ≤ (d:ℝ)*(3/8)) le1
  rw [hit,←mul_sub, mul_div_cancel_left₀ _ dp.ne'] at sl
  exact ⟨pos,hit,ge,sl⟩

theorem scale_limit : Tendsto rootScaled atTop (𝓝 (3/8:ℝ)) := by
  have lim := limit_transform (z:=3/8) (by norm_num) (by norm_num)
  rw [normal_at_threshold] at lim
  have up := (tendsto_const_nhds (x:=(3/8:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).sub lim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using up)
  · filter_upwards [eventually_ge_atTop 1] with d hd;exact (finite_scale d hd).2.2.1
  · filter_upwards [eventually_ge_atTop 1] with d hd
    linarith [(finite_scale d hd).2.2.2]

/-- Sharp asymptotic for the directional Luxemburg norm, including its constant. -/
theorem psi_limit : Tendsto (fun d : ℕ => Real.sqrt d *directionalPsi d) atTop (𝓝 (Real.sqrt (8/3:ℝ))) := by
  have cv := (Real.continuous_sqrt.tendsto (1/(3/8:ℝ))).comp ((tendsto_const_nhds (x:=(1:ℝ))).div scale_limit (by norm_num))
  have hc : (1/(3/8:ℝ))=8/3 := by norm_num
  rw [hc] at cv;apply cv.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have pos := (finite_scale d hd).1
  change Real.sqrt (1/rootScaled d)=_
  simp [rootScaled,Real.sqrt_mul (Nat.cast_nonneg d),Real.sqrt_sq pos.le]

end SphereOrlicz
end

section
open Set MeasureTheory
namespace SphereOrlicz
open OMA.S_mo_263922
variable {d : ℕ} [NeZero d]

lemma jensen_transform (a : S d) (z : ℝ) : Real.exp (z/(d:ℝ)) ≤ transform d z := by
  let b := fun x : S d => (projection (a:E d) x)^2
  let t := z/(d:ℝ)
  have cb : Continuous b := (cproj (a:E d)).pow 2
  have ig {f : S d → ℝ} (c : Continuous f) : Integrable f (uniformSphere d) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pt (x : S d) : Real.exp t*(z*b x-t+1) ≤ Real.exp (z*b x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z*b x-t)) (Real.exp_pos t).le
    rwa [←Real.exp_add,add_sub_cancel] at h
  have h := integral_mono (f:=fun x => Real.exp t*(z*b x-t+1)) (g:=fun x => Real.exp (z*b x))
    (ig (continuous_const.mul (((continuous_const.mul cb).sub continuous_const).add continuous_const)))
    (ig (Real.continuous_exp.comp (continuous_const.mul cb))) pt
  have one : (∫ x, b x ∂uniformSphere d)=1/(d:ℝ) := by simpa [b,moment] using proj_moment a 1
  rw [integral_const_mul,integral_add (f:=fun x => z*b x-t) (g:=fun _ => (1:ℝ)) ((ig cb).const_mul z |>.sub (integrable_const _)) (integrable_const _),
    integral_sub ((ig cb).const_mul z) (integrable_const _),integral_const_mul,one] at h
  simpa [t,b,square_transform,div_eq_mul_inv] using h

/-- Dimension-dependent bounds on the squared directional Luxemburg norm. -/
theorem psi_bounds (d : ℕ) (hd : 0<d) :
    1/Real.log 2 ≤ (d:ℝ)*(directionalPsi d)^2 ∧ (d:ℝ)*(directionalPsi d)^2 ≤ 8/3 := by
  letI : NeZero d := ⟨hd.ne'⟩
  let a : S d := ⟨basisVec (0:Fin d),mem_sphere_zero_iff_norm.mpr (basis_norm _)⟩
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨pos,hit,lower,_⟩ := finite_scale d hd
  let v := (d:ℝ)*(directionalPsi d)^2
  have vp : 0<v := mul_pos dp (sq_pos_of_pos pos)
  have root : rootScaled d=1/v := rfl
  have h := jensen_transform a ((d:ℝ)*rootScaled d)
  rw [hit,mul_div_cancel_left₀ _ dp.ne',root] at h
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have bound := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr h
  rw [root] at lower
  change 1/Real.log 2 ≤ v ∧ v ≤ 8/3
  constructor
  · exact (div_le_iff₀ lp).mpr (by linarith [(div_le_iff₀ vp).mp bound])
  · have e := (le_div_iff₀ vp).mp lower;linarith

end SphereOrlicz
end

theorem OMA.solution : type_of% @OMA.S_mo_263922.main := SphereOrlicz.answer
