import Mathlib

/-!
# A dimension-uniform estimate for products of zonal spherical harmonics

This is the full proof of step H2 of MO 431918.R1. The uniform decay
exponent is exactly one half of the total degree. The argument applies
to products of averaged linear forms and requires no knowledge of the
individual harmonics.

Complexification of the rotationally invariant real sphere moment gives
E[(z·X)^{2m}]=M(d,m)(z·z)^m. Inclusion-exclusion polarizes this identity.
Its dimension factor is canceled by scaling each linear factor by √d.
For null vectors z_i=a_i+iU_i with U_i uniform on the equator, self
contractions vanish. The remaining inner products have p-th absolute
moments O_p(δ^p), by conditioning and the one-dimensional sphere moments.
Only finite sums of these cross moments are needed, with no independence
assumption between contraction terms.

Zero degrees and vanishing odd total moments are both included.

Credit: @koganei. The source statement is by @deepqntm.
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

namespace OMA.R_mo_431918_R1
open ZonalCoordinates MeasureTheory
open scoped RealInnerProductSpace
def H2 : Prop :=
  ∀ (s : ℕ) (k : Fin s → ℕ), 0<s → ∃ B : ℝ, 0<B ∧ ∀ (d : ℕ) (δ : ℝ), 2≤d →
    (Real.sqrt d)⁻¹≤δ → ∀ (a : Fin s → S d) (R : Fin s → E (d-1) →ₗᵢ[ℝ] E d),
      (∀ i u, ⟪(a i:E d),R i u⟫=0) →
      (∀ i j, i≠j → |⟪(a i:E d),(a j:E d)⟫|≤δ) →
      ‖∫ x : S d, ∏ i, (∫ u : S (d-1),
        ((Real.sqrt d:ℂ)*((⟪(a i:E d),(x:E d)⟫:ℝ)+
          Complex.I*(⟪R i (u:E (d-1)),(x:E d)⟫:ℝ)))^(k i) ∂uniformSphere (d-1))
        ∂uniformSphere d‖ ≤ B*((s:ℝ)*δ)^((1/2:ℝ)*∑ i,(k i:ℝ))


end OMA.R_mo_431918_R1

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
open ZonalSphereMoments ZonalCoordinates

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
theorem cross_moment_step : OMA.R_mo_431918_R1.H2 := by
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

#print axioms ZonalMoment.cross_moment_step
