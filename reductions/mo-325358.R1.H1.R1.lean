import OMAReductions.R_mo_325358_R1
import Mathlib

-- Reduction mo-325358.R1.H1.R1 of step mo-325358.R1.H1
-- Credit: @koganei

/-!
## Punctured covers of nonabelian p-groups

This addresses the p-group step in @UlteriorAI's reduction #146983 of
Zhi-Wei Sun's question https://mathoverflow.net/questions/325358.

* The character argument is adapted from G. Lettl and Z.-W. Sun,
  On covers of abelian groups by cosets, https://arxiv.org/abs/math/0411144.
  We use characters after a change of group law. Only local
  abelianizations have to be respected (see bound_of_chart).
* The change of law in classes two and three comes from the classical
  Baer and Lazard correspondences. For background see
  An effective version of the Lazard correspondence,
  https://www.sciencedirect.com/science/article/pii/S0021869311007009.
  We verify the truncated formulas directly. The resulting bounds
  bound_class_two and bound_class_three allow arbitrary subgroups D.
* A subgroup chain reduces to D = 1. In addition to restriction as
  in #146983, use central projection. If a central subgroup N of order p
  meets exactly p covering cosets, the N-coordinates of a fully covered
  fiber must multiply to 1. This compresses those p cosets into a single
  coset downstairs. See compress_fibers and project_cover.

The two hypotheses retain only the higher-class cases with no such
change of law, no cheap restriction and no cheap central projection.
-/

namespace OMA.R_mo_325358_R1_H1_R1
open Finset Function
open scoped Classical

/-- Supply the finite abelian duality API with a ring in which
character values are units and rational primes are nonunits. -/
lemma enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity (integralClosure ℤ ℂ) n := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  let w : integralClosure ℤ ℂ := ⟨z,hz.isIntegral (NeZero.pos n)⟩
  refine ⟨⟨w,?_⟩,rootsOfUnity.isCyclic _ _⟩
  exact IsPrimitiveRoot.of_map_of_injective
    (f := (integralClosure ℤ ℂ).val) (ζ := w) hz Subtype.val_injective

lemma prime_nonunit {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : integralClosure ℤ ℂ) := by
  intro unit
  obtain ⟨y,hy⟩ := unit.dvd (a := 1)
  have eq : (p : ℂ) * (y : ℂ) = 1 := by
    simpa using congrArg (integralClosure ℤ ℂ).val hy.symm
  have np : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have inv : algebraMap ℚ ℂ ((p : ℚ)⁻¹) = y := by
    apply mul_left_cancel₀ np
    rw [eq,map_inv₀,map_natCast,mul_inv_cancel₀ np]
  have integ : IsIntegral ℤ ((p : ℚ)⁻¹) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rw [inv]
    exact y.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp integ
  have mul : (p : ℤ) * a = 1 := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [map_mul,ha,map_natCast,map_one,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have u : IsUnit (p : ℤ) := isUnit_of_dvd_one ⟨a,mul.symm⟩
  have := Int.isUnit_iff_natAbs_eq.mp u
  exact hp.ne_one (by simpa using this)

/-- If z is a nontrivial p-power root of unity then (1-z)^(p-1)
divides p. Pass to a primitive p-th root and use the cyclotomic
product at 1. -/
lemma root_dvd_prime {p n : ℕ} (hp : p.Prime)
    {R : Type} [CommRing R] [IsDomain R] {z : R}
    (pow : z ^ (p ^ n) = 1) (ne : z ≠ 1) :
    (1 - z) ^ (p-1) ∣ (p : R) := by
  obtain ⟨k,_,ord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one pow)
  cases k with
  | zero => exact (ne (orderOf_eq_one_iff.mp (by simpa using ord))).elim
  | succ k =>
    have pr : IsPrimitiveRoot (z ^ (p ^ k)) p := by
      apply IsPrimitiveRoot.pow (pow_pos hp.pos (k+1)) (IsPrimitiveRoot.iff_orderOf.mpr ord)
      exact pow_succ _ _
    have e : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have pr' : IsPrimitiveRoot (z ^ (p ^ k)) (p - 1 + 1) := by rwa [e]
    have prod : ∏ j ∈ range (p-1), (1 - (z ^ (p ^ k)) ^ (j+1)) = (p : R) := by
      rw [pr'.prod_one_sub_pow_eq_order, ← Nat.cast_succ, Nat.succ_eq_add_one, e]
    rw [← prod]
    have h := Finset.prod_dvd_prod_of_dvd (s := range (p-1)) (fun _ => 1-z)
      (fun j => 1 - (z ^ (p ^ k)) ^ (j+1))
      (fun j _ => (one_sub_dvd_one_sub_pow z _).trans (one_sub_dvd_one_sub_pow _ _))
    simpa using h

/-- The arithmetic step in the p-group covering bound. -/
lemma character_count {p e n : ℕ} (hp : p.Prime)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] (nonunit : ¬ IsUnit (p : R))
    {I : Type} [Fintype I] (z : I → R) (pow : ∀ i, z i ^ (p ^ n) = 1)
    (ne : ∀ i, z i ≠ 1) (div : (p : R) ^ e ∣ ∏ i, (1 - z i)) :
    e * (p-1) ≤ Fintype.card I := by
  apply (pow_dvd_pow_iff (Nat.cast_ne_zero.mpr hp.ne_zero : (p : R) ≠ 0) nonunit).mp
  rw [pow_mul]
  apply (pow_dvd_pow_of_dvd div (p-1)).trans
  rw [← Finset.prod_pow]
  have h := Finset.prod_dvd_prod_of_dvd (s := (univ : Finset I))
    (fun i => (1-z i) ^ (p-1)) (fun _ => (p : R))
    (fun i _ => root_dvd_prime hp (pow i) (ne i))
  simpa using h

/-- Sum a character over a finite abelian group by translating by
a point at which the character is nontrivial. -/
lemma character_sum {A R : Type} [CommGroup A] [Fintype A]
    [CommRing R] [IsDomain R] (χ : A →* Rˣ) {a : A} (ha : χ a ≠ 1) :
    ∑ x : A, (χ x : R) = 0 := by
  have h : (χ a : R) * (∑ x : A, (χ x : R)) = ∑ x : A, (χ x : R) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => by simp
  have ne : (χ a : R) - 1 ≠ 0 := sub_ne_zero.mpr (fun e => ha (Units.ext e))
  apply (mul_eq_zero.mp _).resolve_left ne
  rw [sub_mul,one_mul,h,sub_self]

/-- Expanding one factor at a time suffices for the integral
Fourier divisibility of products of binomials in characters. -/
lemma binomial_sum {A R I : Type} [CommGroup A] [Fintype A]
    [CommRing R] [IsDomain R] (χ : I → A →* Rˣ) (z : I → R)
    (s : Finset I) (ψ : A →* Rˣ) :
    (Fintype.card A : R) ∣ ∑ x : A, (ψ x : R) * ∏ i ∈ s, ((χ i x : R) - z i) := by
  induction s using Finset.induction_on generalizing ψ with
  | empty =>
    by_cases h : ∀ a, ψ a = 1
    · simp [h]
    · push Not at h
      obtain ⟨a,ha⟩ := h
      simp [character_sum ψ ha]
  | @insert i s hi ih =>
    convert! dvd_sub (ih (ψ * χ i)) (dvd_mul_of_dvd_right (ih ψ) (z i)) using 1
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [prod_insert hi, MonoidHom.mul_apply, Units.val_mul]
    ring

/-- Average against all characters of D extended to A. On D, this
annihilates every point except the identity. Outside D, the assumed
vanishing is enough. This avoids dividing by any nonunit. -/
lemma support_divisibility {A R I : Type} [CommGroup A] [Finite A]
    [CommRing R] [IsDomain R] [CharZero R]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)]
    [Fintype I] (D : Subgroup A) (χ : I → A →* Rˣ) (z : I → R)
    (cover : ∀ x ∉ D, ∃ i, (χ i x : R) = z i) :
    (D.index : R) ∣ ∏ i, (1-z i) := by
  let := Fintype.ofFinite A
  have : HasEnoughRootsOfUnity R (Monoid.exponent D) :=
    HasEnoughRootsOfUnity.of_dvd R (Monoid.exponent_dvd_of_monoidHom D.subtype D.subtype_injective)
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity D R
  let := Fintype.ofEquiv D e.symm.toEquiv
  choose lift hl using MonoidHom.domRestrict_surjective R D
  let F (x : A) := ∏ i, ((χ i x : R) - z i)
  let T (x : A) := ∑ η : D →* Rˣ, (lift η x : R)
  have hT (x : A) (hx : x ≠ 1) : T x * F x = 0 := by
    by_cases h : x ∈ D
    · let d : D := ⟨x,h⟩
      have hd : d ≠ 1 := fun eq => hx (congrArg Subtype.val eq)
      obtain ⟨η,ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity D R hd
      let ev : (D →* Rˣ) →* Rˣ := {
        toFun := fun f => f d
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
      have eq : T x = ∑ f, (ev f : R) := by
        refine sum_congr rfl ?_
        intro f _
        exact congrArg (fun g : D →* Rˣ => (g d : R)) (hl f)
      rw [eq,character_sum ev (a := η) ne,zero_mul]
    · obtain ⟨i,hi⟩ := cover x h
      have zF : F x = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi)
      rw [zF,mul_zero]
  have div : (Fintype.card A : R) ∣ ∑ x, T x * F x := by
    unfold T
    simp_rw [sum_mul]
    rw [sum_comm]
    exact Finset.dvd_sum (fun f _ => binomial_sum χ z univ (lift f))
  rw [Finset.sum_eq_single_of_mem 1 (mem_univ _) (fun x _ hx => hT x hx)] at div
  have t1 : T 1 = (Nat.card D : R) := by
    simp [T,← Nat.card_eq_fintype_card,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  have f1 : F 1 = ∏ i, (1-z i) := by simp [F]
  rw [t1,f1,← Nat.card_eq_fintype_card,← D.card_mul_index,Nat.cast_mul] at div
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card D : R) ≠ 0)).mp div

open scoped commutatorElement

/-- Every coset aK missing the identity lives in L generated by a and K,
where K is contained in a normal subgroup M missing a with cyclic quotient.
The subgroups need only be normal inside L. -/
lemma cyclic_separator {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (pg : IsPGroup p G) (K : Subgroup G) (a : G) (ha : a ∉ K) :
    ∃ L M : Subgroup G, K ≤ M ∧ M ≤ L ∧ a ∈ L ∧ a ∉ M ∧ ⁅L,L⁆ ≤ M := by
  let L := Subgroup.closure (insert a (K : Set G))
  have aL : a ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
  have kL : K ≤ L := fun _ h => Subgroup.subset_closure (Set.mem_insert_of_mem _ h)
  have proper : K.subgroupOf L ≠ ⊤ :=
    fun eq => ha (Subgroup.subgroupOf_eq_top.mp eq aL)
  obtain ⟨B,maxB,leB⟩ := (eq_top_or_exists_le_coatom (K.subgroupOf L)).resolve_left proper
  have nil : Group.IsNilpotent L := (pg.to_subgroup L).isNilpotent
  have norm : B.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom B Group.normalizerCondition_of_isNilpotent maxB
  let M := B.map L.subtype
  have kM : K ≤ M := by
    intro x hx
    exact ⟨⟨x,kL hx⟩,leB (show (⟨x,kL hx⟩ : L) ∈ K.subgroupOf L from hx),rfl⟩
  have mem (x : L) : x.val ∈ M ↔ x ∈ B := by
    constructor
    · rintro ⟨z,hz,e⟩
      exact (L.subtype_injective e) ▸ hz
    · exact fun h => ⟨x,h,rfl⟩
  have miss : a ∉ M := by
    intro h
    have sub : L ≤ M := (Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr ⟨h,kM⟩)
    exact maxB.1 (top_unique fun x _ => (mem x).mp (sub x.property))
  refine ⟨L,M,kM,Subgroup.map_subtype_le B,aL,miss,?_⟩
  let π := QuotientGroup.mk' B
  let g : L := ⟨a,aL⟩
  let Z := (Subgroup.zpowers (π g)).comap π
  have bZ : B ≤ Z := by
    intro x hx
    change π x ∈ Subgroup.zpowers (π g)
    rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _
  have gZ : g ∈ Z := Subgroup.mem_zpowers _
  have eq : Z = ⊤ := maxB.2 Z (lt_of_le_of_ne bZ fun h => miss ((mem g).mpr (h.symm ▸ gZ)))
  have gen (x : L) : ∃ n : ℤ, π g ^ n = π x :=
    Subgroup.mem_zpowers_iff.mp (show x ∈ Z from by rw [eq]; trivial)
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  let u : L := ⟨x,hx⟩
  let v : L := ⟨y,hy⟩
  apply (mem ⁅u,v⁆).mpr
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅u,v⁆ = 1
  obtain ⟨m,em⟩ := gen u
  obtain ⟨n,en⟩ := gen v
  rw [map_commutatorElement,← em,← en]
  exact commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl _).zpow_zpow _ _).eq

/-- A bijection preserving local abelianization takes every subgroup
to a subgroup of the same index. -/
lemma image_subgroup {G A : Type} [Group G] [CommGroup A] [Finite G]
    (b : G ≃ A) (one : b 1 = 1)
    (localLaw : ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
      (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆)
    (H : Subgroup G) :
    ∃ S : Subgroup A, S.index = H.index ∧ ∀ x, b x ∈ S ↔ x ∈ H := by
  let T := b '' (H : Set G)
  have id : (1 : A) ∈ T := ⟨1,H.one_mem,one⟩
  have sub (a c : A) (ha : a ∈ T) (hc : c ∈ T) : a⁻¹ * c ∈ T := by
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hc
    have he := Subgroup.commutator_le_self H (localLaw H x hx y hy)
    have eq := (H.mul_mem_cancel_left (H.inv_mem (H.mul_mem (H.inv_mem hx) hy))).mp he
    exact ⟨_,eq,b.apply_symm_apply _⟩
  have inv {a : A} (ha : a ∈ T) : a⁻¹ ∈ T := by simpa using sub a 1 ha id
  let S : Subgroup A := {
    carrier := T
    one_mem' := id
    mul_mem' := fun ha hc => by simpa using sub _ _ (inv ha) hc
    inv_mem' := inv }
  refine ⟨S,?_,?_⟩
  · have card : Nat.card S = Nat.card H := (Nat.card_congr (b.image (H : Set G))).symm
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos : 0 < Nat.card H)
    rw [← card,S.card_mul_index,card,H.card_mul_index]
    exact (Nat.card_congr b).symm
  · intro x
    exact b.injective.mem_set_image

/-- The local abelianization condition suffices for Sun's bound.
For each aK the cyclic separator in L gives an additive subgroup b(M).
Characters separate b(a) from this subgroup. The chart may be nonlinear
and need not send aK itself onto a coset. -/
theorem bound_of_chart {G A : Type} [Group G] [CommGroup A] [Finite G]
    {p e : ℕ} (hp : p.Prime) (pg : IsPGroup p G)
    (b : G ≃ A) (one : b 1 = 1)
    (localLaw : ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
      (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆)
    (D : Subgroup G) (index : D.index = p ^ e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e * (p-1) ≤ Fintype.card I := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A := Finite.of_equiv G b
  let R := ↥(integralClosure ℤ ℂ)
  have : HasEnoughRootsOfUnity R (Monoid.exponent A) := enough _
  obtain ⟨n,card⟩ := pg.exists_card_eq
  have cardA : Nat.card A = p ^ n := (Nat.card_congr b).symm.trans card
  obtain ⟨T,ind,mem⟩ := image_subgroup b one localLaw D
  have sep (i : I) : ∃ χ : A →* Rˣ, χ (b (a i)) ≠ 1 ∧
      ∀ x, (a i)⁻¹ * x ∈ K i → χ (b x) = χ (b (a i)) := by
    have ha : a i ∉ K i := fun h => avoid i ((K i).inv_mem h)
    obtain ⟨L,M,kM,mL,al,miss,comm⟩ := cyclic_separator pg (K i) (a i) ha
    obtain ⟨S,_,mS⟩ := image_subgroup b one localLaw M
    have na : b (a i) ∉ S := fun h => miss ((mS _).mp h)
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff R] at na
    push Not at na
    obtain ⟨χ,hχ,ne⟩ := na
    refine ⟨χ,ne,?_⟩
    intro x hx
    have xl : x ∈ L := by simpa using L.mul_mem al (mL (kM hx))
    have mm := comm (localLaw L _ al _ xl)
    have h : b.symm ((b (a i))⁻¹ * b x) ∈ M :=
      (M.mul_mem_cancel_left (M.inv_mem (kM hx))).mp mm
    have hm := hχ _ ((mS _).mpr h)
    rw [b.apply_symm_apply,map_mul,map_inv,inv_mul_eq_one] at hm
    exact hm.symm
  choose χ ne same using sep
  let z (i : I) : R := χ i (b (a i))
  have cover (u : A) (hu : u ∉ T) : ∃ i, (χ i u : R) = z i := by
    obtain ⟨x,rfl⟩ := b.surjective u
    obtain ⟨i,hi⟩ := cov x fun h => hu ((mem x).mpr h)
    exact ⟨i,congrArg Units.val (same i x hi)⟩
  have div := support_divisibility T χ z cover
  rw [ind,index,Nat.cast_pow] at div
  apply character_count (n := n) hp (prime_nonunit hp) z _ _ div
  · intro i
    unfold z
    rw [← Units.val_pow_eq_pow_val,← map_pow,← cardA,pow_card_eq_one',map_one,Units.val_one]
  · exact fun i h => ne i (Units.ext h)


/-- The Baer operation on a group of odd order with central commutators.
The power k is minus one half on every cyclic subgroup. -/
lemma baer_law {G : Type} [Group G] [Finite G]
    (central : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G)
    (k : ℕ) (order : Nat.card G = 2*k+1) :
    ∃ op : G → G → G, (∀ x y, op x y = x*y*⁅x,y⁆ ^ k) ∧
      (∀ x, op 1 x = x) ∧ (∀ x, op x 1 = x) ∧ (∀ x, op x⁻¹ x = 1) ∧
      (∀ x y, op x y = op y x) ∧ ∀ x y z, op (op x y) z = op x (op y z) := by
  let h (x y : G) := ⁅x,y⁆ ^ k
  let op (x y : G) := x * y * h x y
  have com (x y z : G) : Commute ⁅x,y⁆ z :=
    (Subgroup.mem_center_iff.mp (central x y) z).symm
  have hc (x y z : G) : Commute (h x y) z := (com x y z).pow_left k
  have hl (x y z : G) : h (x*y) z = h y z * h x z := by
    unfold h
    rw [commutatorElement_mul_left_eq_conj_mul,← (com y z x).eq,mul_inv_cancel_right,
      (com y z _).mul_pow]
  have hr (x y z : G) : h x (y*z) = h x y * h x z := by
    unfold h
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ y,← (com x z y).eq,
      ← mul_assoc _ _ y,mul_inv_cancel_right,(com x y _).mul_pow]
  have inv (x y : G) : h x y * h x y = ⁅y,x⁆ := by
    unfold h
    rw [← pow_add,← two_mul,← commutatorElement_inv x y]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,← order]
    exact pow_card_eq_one'
  refine ⟨op,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro x
    simp [op,h]
  · intro x
    simp [op,h]
  · intro x
    simp [op,h,commutatorElement_inv_left]
  · intro x y
    apply mul_right_cancel (b := h x y)
    have rev : h y x = (h x y)⁻¹ := by unfold h; rw [← inv_pow,commutatorElement_inv]
    unfold op
    rw [mul_assoc,inv,rev,inv_mul_cancel_right]
    rw [← (com y x _).eq,commutatorElement_def]
    group
  · intro x y z
    have lhs : h (op x y) z = h y z * h x z := by
      rw [show op x y = x*y*h x y from rfl,hl,hl]
      have he : h (h x y) z = 1 := by
        unfold h
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hc x y z).eq,one_pow]
      rw [he,one_mul]
    have rhs : h x (op y z) = h x y * h x z := by
      rw [show op y z = y*z*h y z from rfl,hr,hr]
      have he : h x (h y z) = 1 := by
        unfold h
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hc y z x).eq.symm,one_pow]
      rw [he,mul_one]
    change op x y * z * h (op x y) z = x * op y z * h x (op y z)
    rw [lhs,rhs]
    unfold op
    rw [(hc x y z).right_comm]
    simp only [mul_assoc]
    rw [(hc x y (h y z)).left_comm]

lemma make_comm_group {A : Type} (f : A → A → A) (e : A) (r : A → A)
    (left : ∀ x, f e x = x) (right : ∀ x, f x e = x) (inv : ∀ x, f (r x) x = e)
    (comm : ∀ x y, f x y = f y x)
    (assoc : ∀ x y z, f (f x y) z = f x (f y z)) :
    ∃ law : CommGroup A, @One.one A law.toOne = e ∧
      (∀ x, @Inv.inv A law.toInv x = r x) ∧ ∀ x y, @Mul.mul A law.toMul x y = f x y := by
  let law : CommGroup A := {
    mul := f
    one := e
    inv := r
    mul_assoc := assoc
    one_mul := left
    mul_one := right
    inv_mul_cancel := inv
    mul_comm := comm }
  exact ⟨law,rfl,fun _ => rfl,fun _ _ => rfl⟩

lemma baer_chart {G : Type} [Group G] [Finite G]
    (odd : Odd (Nat.card G)) (central : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G) :
    ∃ (A : Type) (_ : CommGroup A) (b : G ≃ A),
      b 1 = 1 ∧ ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
        (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆ := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨op,formula,left,right,inv,comm,assoc⟩ := baer_law central k hk
  have ok (L : Subgroup G) (x : G) (hx : x ∈ L) (y : G) (hy : y ∈ L) :
      (x⁻¹*y)⁻¹ * op x⁻¹ y ∈ ⁅L,L⁆ := by
    rw [formula,inv_mul_cancel_left]
    exact (⁅L,L⁆ : Subgroup G).pow_mem
      (Subgroup.commutator_mem_commutator (L.inv_mem hx) hy) k
  obtain ⟨law,h1,h2,h3⟩ := make_comm_group op 1 Inv.inv left right inv comm assoc
  refine ⟨G,law,Equiv.refl _,h1.symm,?_⟩
  intro L x hx y hy
  simp only [Equiv.refl_symm,Equiv.refl_apply]
  change _ * (@Mul.mul G law.toMul (@Inv.inv G law.toInv x) y) ∈ _
  rw [h3,h2]
  exact ok L x hx y hy

/-- The associator calculation for the inverse class-three
Baker–Campbell–Hausdorff formula. Put X = [x,y], Y = [y,z], Z = [x,z],
and let u,v,w denote bracketing on the right by x,y,z. -/
lemma cubic_identity {A : Type} [AddCommGroup A] (k r : ℤ)
    (hk : ∀ a : A, k • a = -(6 : ℤ) • (r • a))
    (kk : ∀ a : A, k • k • a = (3 : ℤ) • (r • a))
    (X Y Z : A) (u v w : A →+ A) (jac : v Z = w X + u Y)
    (nilU : ∀ a, u (u a) = 0 ∧ v (u a) = 0 ∧ w (u a) = 0)
    (nilV : ∀ a, u (v a) = 0 ∧ v (v a) = 0 ∧ w (v a) = 0)
    (nilW : ∀ a, u (w a) = 0 ∧ v (w a) = 0 ∧ w (w a) = 0) :
    let F := fun (u v : A →+ A) (X : A) => k • X + r • (u X - v X)
    F (u+v) w (w (F u v X) + (Z + Y - u Y)) + F u v X =
      F u (v+w) (-u (F v w Y) + (X + Z - v Z)) +
        (F v w Y - u (F v w Y)) := by
  dsimp only
  simp only [AddMonoidHom.add_apply,map_zsmul,map_sub,map_add,map_neg,
    fun a => (nilU a).1,fun a => (nilU a).2.1,fun a => (nilU a).2.2,
    fun a => (nilV a).1,fun a => (nilV a).2.1,fun a => (nilV a).2.2,
    fun a => (nilW a).1,fun a => (nilW a).2.1,fun a => (nilW a).2.2,
    sub_zero,smul_zero,add_zero,zero_add,neg_zero,smul_sub,smul_add,smul_neg,kk]
  simp only [jac,hk,smul_add]
  abel

/-- Choose the two integral exponents k and r representing -1/2 and
1/12 on an abelian group killed by an integer prime to 12. -/
lemma cubic_coeff {A : Type} [AddCommGroup A] {n : ℕ}
    (cop : Nat.Coprime 12 n) (kill : ∀ a : A, (n : ℤ) • a = 0) :
    ∃ k r : ℤ, (∀ a : A, k • a = -(6 : ℤ) • (r • a)) ∧
      (∀ a : A, k • k • a = (3 : ℤ) • (r • a)) ∧
      ∀ a : A, k • a + k • a = -a := by
  let r := Nat.gcdA 12 n
  have eq : 1 = (12 : ℤ)*r + (n : ℤ)*Nat.gcdB 12 n := by
    simpa only [cop.gcd_eq_one,Nat.cast_one,Nat.cast_ofNat,r] using Nat.gcd_eq_gcd_ab 12 n
  have id (a : A) : (12 : ℤ) • (r • a) = a := by
    have h := congrArg (fun x : ℤ => x • a) eq
    rw [one_smul,add_smul,mul_smul, mul_comm (n : ℤ),mul_smul,kill,smul_zero,add_zero] at h
    exact h.symm
  refine ⟨-6*r,r,fun a => mul_smul _ _ _,?_,?_⟩
  · intro a
    rw [← mul_smul,show (-6*r)*(-6*r) = (3:ℤ)*(12*r)*r from by ring,
      mul_smul,mul_smul,mul_smul,id]
  · intro a
    rw [← add_smul,show (-6*r)+(-6*r) = -(12*r) from by ring,neg_smul,mul_smul,id]


/-- With third commutators central, bracketing a derived element
on the left gives a homomorphism into the center. In particular the
derived subgroup is abelian. -/
lemma derived_commutes {G : Type} [Group G]
    (central : ∀ a ∈ commutator G, ∀ x : G, ⁅a,x⁆ ∈ Subgroup.center G)
    {a b : G} (ha : a ∈ commutator G) (hb : b ∈ commutator G) : Commute a b := by
  let φ : G →* G := {
    toFun := fun x => ⁅a,x⁆
    map_one' := commutatorElement_one_right a
    map_mul' := by
      intro x y
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ x,
        Subgroup.mem_center_iff.mp (central a ha y) x, ← mul_assoc _ _ x, mul_inv_cancel_right] }
  have ker : commutator G ≤ φ.ker := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (central a ha y) _)
  exact commutatorElement_eq_one_iff_mul_comm.mp (MonoidHom.mem_ker.mp (ker hb))

/-- Write the derived subgroup additively. The map t x brackets on
the right by x. -/
lemma cubic_data {G : Type} [Group G]
    (central : ∀ a ∈ commutator G, ∀ x : G, ⁅a,x⁆ ∈ Subgroup.center G) :
    ∃ (A : Type) (_ : AddCommGroup A) (j : A → G) (c : G → G → A) (t : G → A →+ A),
      Injective j ∧ (∀ a b, j (a+b) = j a * j b) ∧
      (∀ x y, j (c x y) = ⁅x,y⁆) ∧
      (∀ x a, j (t x a) = ⁅j a,x⁆) ∧ ∀ x a, j (t x a) ∈ Subgroup.center G := by
  let N := commutator G
  let : CommGroup N := {
    (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (derived_commutes central x.property y.property).eq }
  let A := Additive ↥N
  let j (a : A) := (Additive.toMul a).val
  have inj : Injective j := fun _ _ h => Additive.toMul.injective (Subtype.ext h)
  have add (a b : A) : j (a+b) = j a * j b := rfl
  let c (x y : G) : A := Additive.ofMul
    (⟨⁅x,y⁆,Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : N)
  have hc (x y : G) : j (c x y) = ⁅x,y⁆ := rfl
  let t (x : G) : A →+ A := {
    toFun := fun a => c (j a) x
    map_zero' := by
      apply inj
      rw [hc,show j 0 = 1 from rfl,commutatorElement_one_left]
    map_add' := by
      intro a b
      apply inj
      rw [hc,add,commutatorElement_mul_left_eq_conj_mul,add,hc,hc,
        Subgroup.mem_center_iff.mp (central (j b) (Additive.toMul b).property x) (j a),
        mul_inv_cancel_right]
      exact Subgroup.mem_center_iff.mp (central (j a) (Additive.toMul a).property x) _ }
  exact ⟨A,inferInstance,j,c,t,inj,add,hc,fun _ _ => rfl,
    fun x a => central _ (Additive.toMul a).property x⟩

lemma commutator_inside {G : Type} [Group G] (L : Subgroup G)
    {a b : G} (ha : a ∈ ⁅L,L⁆) (hb : b ∈ L) : ⁅a,b⁆ ∈ ⁅L,L⁆ :=
  Subgroup.commutator_mem_commutator (Subgroup.commutator_le_self L ha) hb


lemma additive_lift {G A : Type} [Group G] [AddCommGroup A] (j : A → G)
    (add : ∀ a b, j (a+b) = j a * j b) :
    j 0 = 1 ∧ (∀ a, j (-a) = (j a)⁻¹) ∧
    (∀ a b, j (a-b) = j a * (j b)⁻¹) ∧
    ∀ (n : ℤ) a, j (n • a) = (j a) ^ n := by
  let f : Multiplicative A →* G := {
    toFun := fun a => j a.toAdd
    map_one' := by
      apply mul_right_cancel (b := j 0)
      rw [one_mul,show (1 : Multiplicative A).toAdd = 0 from rfl,← add,zero_add]
    map_mul' := fun x y => add _ _ }
  have inv (a : A) : j (-a) = (j a)⁻¹ := map_inv f (Multiplicative.ofAdd a)
  exact ⟨map_one f,inv,fun a b => by rw [sub_eq_add_neg,add,inv],
    fun n a => map_zpow f (Multiplicative.ofAdd a) n⟩

/-- Derived-subgroup identities, including the class-three Jacobi
identity obtained by expanding [xy,z] in its two orders. -/
lemma cubic_rules {G A : Type} [Group G] [AddCommGroup A]
    (j : A → G) (c : G → G → A) (t : G → A →+ A)
    (inj : Injective j) (add : ∀ a b, j (a+b) = j a * j b)
    (hc : ∀ x y, j (c x y) = ⁅x,y⁆) (ht : ∀ x a, j (t x a) = ⁅j a,x⁆)
    (cent : ∀ x a, j (t x a) ∈ Subgroup.center G) :
    (∀ a b : A, t (j a) b = 0) ∧ (∀ x y a, t x (t y a) = 0) ∧
    (∀ x y, t (x*y) = t x + t y) ∧ (∀ x y, c y x = -c x y) ∧
    (∀ a x, c (j a) x = t x a) ∧
    (∀ x y z, c (x*y) z = c x z + c y z - t x (c y z)) ∧
    (∀ x y z, c x (y*z) = c x y + c x z - t y (c x z)) ∧
    ∀ x y z, t y (c x z) = t z (c x y) + t x (c y z) := by
  obtain ⟨zero,inv,_,_⟩ := additive_lift j add
  have kill (a b : A) : t (j a) b = 0 := by
    apply inj
    rw [ht,zero]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    rw [← add,add_comm,add]
  have nil (x y : G) (a : A) : t x (t y a) = 0 := by
    apply inj
    rw [ht,zero]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (cent y a) x).symm
  have sum (x y : G) : t (x*y) = t x + t y := by
    ext a
    apply inj
    have cy := Subgroup.mem_center_iff.mp (cent y a) x
    rw [ht] at cy
    rw [AddMonoidHom.add_apply,add,ht,ht,ht,commutatorElement_mul_right_eq_mul_conj,
      mul_assoc _ x,cy,← mul_assoc _ _ x,mul_inv_cancel_right]
  have swap (x y : G) : c y x = -c x y := by
    apply inj
    rw [inv,hc,hc,commutatorElement_inv]
  have cj (a : A) (x : G) : c (j a) x = t x a := inj ((hc _ _).trans (ht _ _).symm)
  have left (x y z : G) : c (x*y) z = c x z + c y z - t x (c y z) := by
    have eq : c (x*y) z = -t x (c y z) + c y z + c x z := by
      apply inj
      rw [add,add,inv,ht,hc,hc,hc,commutatorElement_inv,
        commutatorElement_mul_left_eq_conj_mul]
      rw [commutatorElement_def x ⁅y,z⁆]
      group
    rw [eq]
    abel
  have right (x y z : G) : c x (y*z) = c x y + c x z - t y (c x z) := by
    rw [swap (y*z) x,left,swap x y,swap x z,map_neg]
    abel
  refine ⟨kill,nil,sum,swap,cj,left,right,?_⟩
  intro x y z
  have eq : j (c x y) * (y*x) = x*y := by
    rw [hc,commutatorElement_def]
    group
  have h := congrArg (fun g => c g z) eq
  rw [left,cj,kill,sub_zero,left,left] at h
  calc
    t y (c x z) =
        t z (c x y) + t x (c y z) + (c x z + c y z - t x (c y z)) -
          (t z (c x y) + (c y z + c x z - t y (c x z))) := by abel
    _ = _ := by rw [h]; abel


/-- In class at most three, put
x ⊕ y = ([x,y,x] [x,y,y]⁻¹)^(1/12) [x,y]^(-1/2) x y.
Commutators are left-normed. The two corrections lie in the derived
subgroup of every subgroup containing x and y. -/
lemma cubic_chart {G : Type} [Group G] [Finite G]
    (cop : Nat.Coprime 12 (Nat.card G))
    (central : ∀ a ∈ commutator G, ∀ x : G, ⁅a,x⁆ ∈ Subgroup.center G) :
    ∃ (A : Type) (_ : CommGroup A) (b : G ≃ A),
      b 1 = 1 ∧ ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
        (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆ := by
  obtain ⟨A,_,j,c,t,inj,add,hc,ht,cent⟩ := cubic_data central
  obtain ⟨zero,neg,sub,pow⟩ := additive_lift j add
  obtain ⟨kill,nil,sum,swap,cj,left,right,jac⟩ := cubic_rules j c t inj add hc ht cent
  have annihilate (a : A) : (Nat.card G : ℤ) • a = 0 := by
    apply inj
    rw [pow,zpow_natCast,pow_card_eq_one',zero]
  obtain ⟨k,r,hk,kk,half⟩ := cubic_coeff cop annihilate
  let B (x y : G) := k • c x y + r • (t x (c x y) - t y (c x y))
  let op (x y : G) := j (B x y) * (x*y)
  have unit (x y : G) (comm : x*y = y*x) : op x y = x*y := by
    have c0 : c x y = 0 := inj (by rw [hc,zero,commutatorElement_eq_one_iff_mul_comm.mpr comm])
    simp [op,B,c0,zero]
  have rev (x y : G) : B y x = B x y + c x y := by
    unfold B
    rw [swap x y,map_neg,map_neg,neg_sub_neg,smul_neg]
    have e : -(k • c x y) = k • c x y + c x y := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← add_assoc,half,neg_add_cancel]
    rw [e]
    abel
  have comm (x y : G) : op x y = op y x := by
    unfold op
    rw [rev x y,add (B x y) (c x y),hc,commutatorElement_def]
    group
  have act (x : G) (a : A) : x * j a = j (a - t x a) * x := by
    rw [sub_eq_neg_add,add,neg,ht,commutatorElement_def]
    group
  have top (x y : G) : t (op x y) = t x + t y := by
    have h : t (j (B x y)) = 0 := AddMonoidHom.ext (kill _)
    rw [show op x y = j (B x y) * (x*y) from rfl,sum,h,zero_add,sum]
  have assoc (x y z : G) : op (op x y) z = op x (op y z) := by
    have lhs : c (op x y) z = t z (B x y) + (c x z + c y z - t x (c y z)) := by
      rw [show op x y = j (B x y) * (x*y) from rfl,left,cj,kill,sub_zero,left]
    have rhs : c x (op y z) = -t x (B y z) + (c x y + c x z - t y (c x z)) := by
      rw [show op y z = j (B y z) * (y*z) from rfl,right,swap (j _) x,cj,kill,sub_zero,right]
    have nil' (u : G) (a : A) : t x (t u a) = 0 ∧ t y (t u a) = 0 ∧ t z (t u a) = 0 :=
      ⟨nil _ _ _,nil _ _ _,nil _ _ _⟩
    have eq : B (op x y) z + B x y = B x (op y z) + (B y z - t x (B y z)) := by
      unfold B
      rw [lhs,rhs,top,top]
      exact cubic_identity k r hk kk (c x y) (c y z) (c x z) (t x) (t y) (t z)
        (jac x y z) (nil' x) (nil' y) (nil' z)
    change j (B (op x y) z) * (j (B x y) * (x*y) * z) =
      j (B x (op y z)) * (x * (j (B y z) * (y*z)))
    rw [mul_assoc (j (B x y)),← mul_assoc,← add,eq,add,
      ← mul_assoc x (j (B y z)),act x (B y z)]
    simp only [mul_assoc]
  have localOp (L : Subgroup G) (x y : G) (hx : x ∈ L) (hy : y ∈ L) :
      (x*y)⁻¹ * op x y ∈ ⁅L,L⁆ := by
    have m : j (c x y) ∈ ⁅L,L⁆ := by
      rw [hc]
      exact Subgroup.commutator_mem_commutator hx hy
    have core : j (B x y) ∈ ⁅L,L⁆ := by
      unfold B
      rw [add,pow,pow,sub,ht,ht]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ m _)
        (Subgroup.zpow_mem _ (Subgroup.mul_mem _ (commutator_inside L m hx)
          (Subgroup.inv_mem _ (commutator_inside L m hy))) _)
    rw [show (x*y)⁻¹ * op x y = ⁅(x*y)⁻¹,j (B x y)⁆ * j (B x y) from by
      unfold op
      rw [commutatorElement_def]
      group]
    exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator
      (L.inv_mem (L.mul_mem hx hy)) (Subgroup.commutator_le_self L core)) core
  obtain ⟨law,h1,h2,h3⟩ := make_comm_group op 1 Inv.inv
    (fun x => by rw [unit _ _ (by simp),one_mul]) (fun x => by rw [unit _ _ (by simp),mul_one])
    (fun x => by rw [unit _ _ (by simp),inv_mul_cancel]) comm assoc
  refine ⟨G,law,Equiv.refl _,h1.symm,?_⟩
  intro L x hx y hy
  simp only [Equiv.refl_symm,Equiv.refl_apply]
  change _ * (@Mul.mul G law.toMul (@Inv.inv G law.toInv x) y) ∈ _
  rw [h3,h2]
  exact localOp L _ _ (L.inv_mem hx) hy


/-- Sun's punctured coset bound for every odd p-group of class at most two. -/
theorem bound_class_two {G : Type} [Group G] [Finite G]
    {p e : ℕ} (hp : p.Prime) (odd : 2 < p) (pg : IsPGroup p G)
    (central : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G)
    (D : Subgroup G) (index : D.index = p ^ e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e * (p-1) ≤ Fintype.card I := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := pg.exists_card_eq
  have ord : Odd (Nat.card G) := by
    rw [hn]
    exact (hp.odd_of_ne_two odd.ne').pow
  obtain ⟨_,_,b,hb,law⟩ := baer_chart ord central
  exact bound_of_chart hp pg b hb law D index a K avoid cov

/-- Sun's punctured coset bound for every p-group of class at most three
when p is at least five. No normality of the distinguished subgroup
or of the covering subgroups is needed. -/
theorem bound_class_three {G : Type} [Group G] [Finite G]
    {p e : ℕ} (hp : p.Prime) (large : 3 < p) (pg : IsPGroup p G)
    (central : ∀ a ∈ commutator G, ∀ x : G, ⁅a,x⁆ ∈ Subgroup.center G)
    (D : Subgroup G) (index : D.index = p ^ e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e * (p-1) ≤ Fintype.card I := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := pg.exists_card_eq
  have cop : Nat.Coprime 12 (Nat.card G) := by
    rw [hn]
    apply Nat.Coprime.pow_right
    have h2 : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    have h3 : Nat.Coprime 3 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)).symm
    exact (h2.mul_left h2).mul_left h3
  obtain ⟨_,_,b,hb,law⟩ := cubic_chart cop central
  exact bound_of_chart hp pg b hb law D index a K avoid cov

/-- Append a cover of the punctured subgroup to a cover of its
complement. Map the covering subgroups into the ambient group. -/
lemma append_inside {G : Type} [Group G] (D : Subgroup G)
    {I : Type} (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i)
    {J : Type} (b : J → D) (L : J → Subgroup D)
    (av : ∀ j, (b j)⁻¹ ∉ L j)
    (cv : ∀ x : D, x ≠ 1 → ∃ j, (b j)⁻¹ * x ∈ L j) :
    ∃ (c : I ⊕ J → G) (M : I ⊕ J → Subgroup G),
      (∀ i, (c i)⁻¹ ∉ M i) ∧ ∀ x : G, x ≠ 1 → ∃ i, (c i)⁻¹ * x ∈ M i := by
  refine ⟨Sum.elim a (fun j => (b j).val),Sum.elim K (fun j => (L j).map D.subtype),?_,?_⟩
  · rintro (i | j)
    · exact avoid i
    · rintro ⟨x,hx,eq⟩
      have h : x = (b j)⁻¹ := D.subtype_injective eq
      exact av j (h ▸ hx)
  · intro x hx
    by_cases hd : x ∈ D
    · obtain ⟨j,hj⟩ := cv ⟨x,hd⟩ (fun eq => hx (congrArg Subtype.val eq))
      exact ⟨.inr j,_,hj,rfl⟩
    · obtain ⟨i,hi⟩ := cov x hd
      exact ⟨.inl i,hi⟩

/-- A chain of subgroups of successive index p supplies exactly n(p-1)
cosets covering all elements except the identity. -/
lemma chain_cover {p n : ℕ} (hp : p.Prime) (G : Type) [Group G] [Finite G]
    (order : Nat.card G = p ^ n) :
    ∃ (I : Type) (_ : Fintype I) (a : I → G) (K : I → Subgroup G),
      Fintype.card I = n * (p-1) ∧ (∀ i, (a i)⁻¹ ∉ K i) ∧
      ∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i := by
  have : Fact p.Prime := ⟨hp⟩
  induction n generalizing G with
  | zero =>
    have small (x : G) : x = 1 := by simpa [order] using (pow_card_eq_one' (x := x))
    exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,(fun i => Empty.elim i),
      fun x hx => (hx (small x)).elim⟩
  | succ n ih =>
    obtain ⟨D,hd⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := n)
      (by rw [order,pow_succ]; exact dvd_mul_right _ _)
    have index : D.index = p := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := D))
      rw [D.card_mul_index,order,hd,pow_succ]
    obtain ⟨J,_,b,L,nj,av,cv⟩ := ih D hd
    let Q := G ⧸ D
    let := Fintype.ofFinite Q
    let π : G → Q := QuotientGroup.mk
    let I := {x : Q // x ≠ π 1}
    let := Fintype.ofFinite I
    let a (i : I) := i.val.out
    have act (i : I) : π (a i) = i.val := Quotient.out_eq i.val
    have avoid (i : I) : (a i)⁻¹ ∉ D := by
      intro h
      exact i.property ((act i).symm.trans (QuotientGroup.eq.mpr (by simpa using h)))
    have cov (x : G) (hx : x ∉ D) : ∃ i, (a i)⁻¹ * x ∈ D := by
      have ne : π x ≠ π 1 := fun eq => hx (by simpa using QuotientGroup.eq.mp eq.symm)
      exact ⟨⟨π x,ne⟩,QuotientGroup.eq.mp (act _)⟩
    obtain ⟨c,M,miss,all⟩ := append_inside D a (fun _ => D) avoid cov b L av cv
    refine ⟨I ⊕ J,inferInstance,c,M,?_,miss,all⟩
    have ni : Fintype.card I = p - 1 := by
      change Fintype.card {x : Q // x ≠ π 1} = _
      rw [Fintype.card_subtype_compl (fun x => x = π 1),← Nat.card_eq_fintype_card,
        ← D.index_eq_card,index]
      simp
    rw [Fintype.card_sum,ni,nj,Nat.succ_mul,add_comm]

/-- Restrict to an arbitrary subgroup, discarding precisely those
cosets which miss it. -/
lemma restrict_cover {G I : Type} [Group G] (H : Subgroup G)
    (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) :
    let J := {i : I // ∃ x : H, (a i)⁻¹ * x.val ∈ K i}
    ∃ (b : J → H) (L : J → Subgroup H),
      (∀ i, (b i)⁻¹ ∉ L i) ∧ ∀ x : H, x ≠ 1 → ∃ i, (b i)⁻¹ * x ∈ L i := by
  intro J
  choose b hb using fun i : J => i.property
  refine ⟨b,fun i => (K i).subgroupOf H,?_,?_⟩
  · intro i hi
    apply avoid i.val
    have h : (b i).val⁻¹ ∈ K i.val := hi
    simpa using (K i.val).mul_mem (hb i) h
  · intro x hx
    obtain ⟨i,hi⟩ := cov x.val (fun h => hx (Subtype.ext h))
    let j : J := ⟨i,x,hi⟩
    refine ⟨j,?_⟩
    change (b j).val⁻¹ * x.val ∈ K i
    simpa [j,mul_assoc] using (K i).mul_mem ((K i).inv_mem (hb j)) hi

/-- A list the size of the group containing every nonidentity element
but no identity has exactly one repeated value. Its product differs
from the product of the entire group by that value. -/
lemma product_missing_one {A I : Type} [CommGroup A] [Fintype A] [Fintype I]
    (size : Fintype.card I = Fintype.card A) (f : I → A)
    (avoid : ∀ i, f i ≠ 1) (all : ∀ a : A, a ≠ 1 → ∃ i, f i = a) :
    ∏ i, f i ≠ ∏ a : A, a := by
  have rep : ¬ Injective f := by
    intro h
    obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,size⟩).2 1
    exact avoid i hi
  unfold Injective at rep
  push Not at rep
  obtain ⟨i,j,eq,ne⟩ := rep
  let g (u : I) := if u = i then (1 : A) else f u
  have onto : Surjective g := by
    intro a
    by_cases ha : a = 1
    · exact ⟨i,by simp [g,ha]⟩
    obtain ⟨u,hu⟩ := all a ha
    by_cases h : u = i
    · subst u
      exact ⟨j,by simp [g,ne.symm,← eq,hu]⟩
    · exact ⟨u,by simp [g,h,hu]⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨onto,size⟩)
  have prod : ∏ u, g u = ∏ a : A, a := Fintype.prod_equiv e g id (fun _ => rfl)
  have rest : ∏ u ∈ univ.erase i, f u = ∏ u ∈ univ.erase i, g u := by
    apply prod_congr rfl
    intro u hu
    simp [g,(mem_erase.mp hu).1]
  intro same
  rw [← prod,← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ g (mem_univ i),rest] at same
  exact avoid i ((mul_right_cancel same).trans (by simp [g]))

/-- A coset missing the identity and meeting a prime-order subgroup
has at most one point on each translate of that subgroup. -/
lemma one_per_fiber {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (N : Subgroup G) (order : Nat.card N = p)
    (K : Subgroup G) (a : G) (avoid : a⁻¹ ∉ K)
    (hit : ∃ z : N, a⁻¹ * z.val ∈ K)
    (x : G) (u v : N)
    (hu : a⁻¹ * (x * u.val) ∈ K) (hv : a⁻¹ * (x * v.val) ∈ K) : u = v := by
  have proper : K.subgroupOf N ≠ ⊤ := by
    intro h
    obtain ⟨z,hz⟩ := hit
    exact avoid (by
      simpa using K.mul_mem hz (K.inv_mem (Subgroup.subgroupOf_eq_top.mp h z.property)))
  have dvd : Nat.card (K.subgroupOf N) ∣ p := by
    rw [← order]
    exact Subgroup.card_subgroup_dvd_card _
  have card := (Nat.dvd_prime hp).mp dvd
  have bot := (K.subgroupOf N).eq_bot_of_card_eq (card.resolve_right
    (fun eq => proper ((K.subgroupOf N).eq_top_of_card_eq (eq.trans order.symm))))
  have h : u⁻¹*v ∈ K.subgroupOf N := by
    change u.val⁻¹ * v.val ∈ K
    simpa [mul_assoc] using K.mul_mem (K.inv_mem hu) hv
  rw [bot,Subgroup.mem_bot,inv_mul_eq_one] at h
  exact h

/-- A ternary-closed set avoiding one is either empty or a coset
avoiding one. In a nontrivial group it can always be covered by
one such coset. -/
lemma cover_ternary {Q : Type} [Group Q] [Nontrivial Q] (W : Q → Prop)
    (miss : ¬W 1) (heap : ∀ x y z, W x → W y → W z → W (x * y⁻¹ * z)) :
    ∃ (b : Q) (L : Subgroup Q), b⁻¹ ∉ L ∧ ∀ x, W x → b⁻¹ * x ∈ L := by
  by_cases h : ∃ b, W b
  · obtain ⟨b,hb⟩ := h
    let L : Subgroup Q := {
      carrier := {x | W (b*x)}
      one_mem' := by simpa using hb
      mul_mem' := by
        intro x y hx hy
        change W (b*(x*y))
        simpa [mul_assoc] using heap (b*x) b (b*y) hx hb hy
      inv_mem' := by
        intro x hx
        change W (b*x⁻¹)
        simpa [mul_assoc] using heap b (b*x) b hb hx hb }
    refine ⟨b,L,?_,?_⟩
    · exact fun hm => miss (by simpa using (show W (b*b⁻¹) from hm))
    · intro x hx
      change W (b*(b⁻¹*x))
      simpa using hx
  · obtain ⟨b,hb⟩ := exists_ne (1 : Q)
    exact ⟨b,⊥,by simpa using hb,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- If exactly p competitors meet a central subgroup N of order p, then
all fibers covered by them alone project into a single coset missing one.

Choose a representative x of such a fiber. Its p coordinates in N have
the product of all elements of N. The same test at a representative of
the identity fiber fails by the repeated value lemma. Centrality makes
the product test closed under the ternary operation a b⁻¹ c. -/
lemma compress_fibers {G Q J : Type} [Group G] [Finite G] [Group Q] [Nontrivial Q]
    {p : ℕ} (hp : p.Prime) (N : Subgroup G) (order : Nat.card N = p)
    (central : N ≤ Subgroup.center G)
    (π : G →* Q) (ker : ∀ x, π x = 1 ↔ x ∈ N)
    [Fintype J] (size : Fintype.card J = p)
    (a : J → G) (K : J → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (hit : ∀ i, ∃ z : N, (a i)⁻¹ * z.val ∈ K i)
    (all : ∀ z : N, z ≠ 1 → ∃ i, (a i)⁻¹ * z.val ∈ K i) :
    ∃ (b : Q) (L : Subgroup Q), b⁻¹ ∉ L ∧
      ∀ x : G, (∀ z : N, ∃ i, (a i)⁻¹ * (x*z.val) ∈ K i) → b⁻¹ * π x ∈ L := by
  let := Fintype.ofFinite N
  have cm (z : N) (x : G) : Commute x z.val :=
    Subgroup.mem_center_iff.mp (central z.property) x
  let : CommGroup N := {
    (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (cm y x.val).eq }
  have card : Fintype.card J = Fintype.card N :=
    size.trans (order.symm.trans Nat.card_eq_fintype_card)
  let W (q : Q) := ∃ x : G, π x = q ∧ ∃ f : J → N,
    (∏ i, f i) = ∏ z : N, z ∧ ∀ i, (a i)⁻¹ * (x*(f i).val) ∈ K i
  have miss : ¬W 1 := by
    rintro ⟨x,hx,f,prod,inc⟩
    let u : N := ⟨x,(ker x).mp hx⟩
    let g (i : J) := u * f i
    have neq (i : J) : g i ≠ 1 := by
      intro h
      have eq : x * (f i).val = 1 := congrArg Subtype.val h
      exact avoid i (by simpa [eq] using inc i)
    have sur (z : N) (hz : z ≠ 1) : ∃ i, g i = z := by
      obtain ⟨i,hi⟩ := all z hz
      have own : (a i)⁻¹ * (g i).val ∈ K i := inc i
      exact ⟨i,one_per_fiber hp N order (K i) (a i) (avoid i) (hit i) 1 (g i) z
        (by simpa using own) (by simpa using hi)⟩
    apply product_missing_one card g neq sur
    unfold g
    rw [prod_mul_distrib,prod_const,card_univ,card,pow_card_eq_one,one_mul,prod]
  have heap : ∀ q r s, W q → W r → W s → W (q*r⁻¹*s) := by
    rintro q r s ⟨x,rfl,f,hf,ef⟩ ⟨y,rfl,g,hg,eg⟩ ⟨z,rfl,h,hh,eh⟩
    refine ⟨x*y⁻¹*z,by simp,fun i => f i * (g i)⁻¹ * h i,?_,?_⟩
    · rw [prod_mul_distrib,prod_mul_distrib,prod_inv_distrib,hf,hg,hh,mul_inv_cancel,one_mul]
    · intro i
      have eq :
          (a i)⁻¹ * ((x*y⁻¹*z)*(f i * (g i)⁻¹ * h i).val) =
            (a i)⁻¹ * (x*(f i).val) * ((a i)⁻¹ * (y*(g i).val))⁻¹ *
             ((a i)⁻¹ * (z*(h i).val)) := by
        simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
        rw [(cm (f i) z).left_comm,((cm (g i) z).inv_right).left_comm,
          (cm (f i) y⁻¹).left_comm,((cm (g i) y⁻¹).inv_right).left_comm]
      rw [eq]
      exact (K i).mul_mem ((K i).mul_mem (ef i) ((K i).inv_mem (eg i))) (eh i)
  obtain ⟨b,L,hb,cover⟩ := cover_ternary W miss heap
  refine ⟨b,L,hb,?_⟩
  intro x hx
  choose pick hpick using hx
  have inj : Injective pick := by
    intro z w eq
    apply one_per_fiber hp N order (K (pick z)) (a (pick z)) (avoid _) (hit _) x z w
      (hpick z)
    rw [eq]
    exact hpick w
  let e := Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,card.symm⟩)
  apply cover
  refine ⟨x,rfl,e.symm,Fintype.prod_equiv e.symm _ id (fun _ => rfl),?_⟩
  intro i
  obtain ⟨z,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact hpick z

/-- Projection to G/N when at most p cosets meet the central subgroup N
of order p. Either p-1 of them meet N, in which case all are discarded,
or p of them do, in which case they are replaced by a single coset. -/
theorem project_cover {G Q I : Type} [Group G] [Finite G] [Group Q] [Nontrivial Q]
    {p : ℕ} (hp : p.Prime) (N : Subgroup G) (order : Nat.card N = p)
    (central : N ≤ Subgroup.center G)
    (π : G →* Q) (onto : Surjective π) (ker : ∀ x, π x = 1 ↔ x ∈ N)
    [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i)
    (few : Nat.card {i : I // ∃ z : N, (a i)⁻¹ * z.val ∈ K i} ≤ p) :
    ∃ (J : Type) (_ : Fintype J) (b : J → Q) (L : J → Subgroup Q),
      Fintype.card J + (p-1) = Fintype.card I ∧ (∀ i, (b i)⁻¹ ∉ L i) ∧
      ∀ x : Q, x ≠ 1 → ∃ i, (b i)⁻¹ * x ∈ L i := by
  let hit (i : I) := ∃ z : N, (a i)⁻¹ * z.val ∈ K i
  let S := {i // hit i}
  let T := {i // ¬ hit i}
  let := Fintype.ofFinite N
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  have count : Fintype.card S + Fintype.card T = Fintype.card I := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl hit)
  have bound : Fintype.card S ≤ p := by rwa [← Nat.card_eq_fintype_card]
  have all (z : N) (hz : z ≠ 1) : ∃ i : S, (a i)⁻¹ * z.val ∈ K i := by
    obtain ⟨i,hi⟩ := cov z.val (fun e => hz (Subtype.ext e))
    exact ⟨⟨i,z,hi⟩,hi⟩
  have sep (i : S) := one_per_fiber hp N order (K i) (a i) (avoid i) i.property
  have low : p-1 ≤ Fintype.card S := by
    choose f hf using fun z : {z : N // z ≠ 1} => all z.val z.property
    have inj : Injective f := by
      intro z w eq
      apply Subtype.ext
      apply sep (f z) 1 z.val w.val
      · simpa using hf z
      · rw [eq]
        simpa using hf w
    have h := Fintype.card_le_of_injective f inj
    rw [Fintype.card_subtype_compl (fun z : N => z = 1),← Nat.card_eq_fintype_card,order] at h
    simpa using h
  let b (i : T) := π (a i)
  let L (i : T) := (K i).map π
  have av (i : T) : (b i)⁻¹ ∉ L i := by
    rintro ⟨y,hy,eq⟩
    have hn : a i*y ∈ N := (ker _).mp (by rw [map_mul,eq]; exact mul_inv_cancel _)
    exact i.property ⟨⟨_,hn⟩,by simpa using hy⟩
  have split (q : Q) (hq : q ≠ 1) :
      (∃ i : T, (b i)⁻¹ * q ∈ L i) ∨
      ∃ x : G, π x = q ∧ ∀ z : N, ∃ i : S, (a i)⁻¹ * (x*z.val) ∈ K i := by
    by_cases h : ∃ i : T, (b i)⁻¹ * q ∈ L i
    · exact Or.inl h
    obtain ⟨x,rfl⟩ := onto q
    refine Or.inr ⟨x,rfl,?_⟩
    intro z
    have e : π (x*z.val) = π x := by rw [map_mul,(ker _).mpr z.property,mul_one]
    obtain ⟨i,hi⟩ := cov (x*z.val) (fun eq => hq (e.symm.trans (by rw [eq,map_one])))
    by_cases ok : hit i
    · exact ⟨⟨i,ok⟩,hi⟩
    · exact (h ⟨⟨i,ok⟩,_,hi,by rw [map_mul,map_inv,e]⟩).elim
  rcases bound.eq_or_lt with full | small
  · obtain ⟨d,M,dm,fill⟩ := compress_fibers hp N order central π ker full
      (fun i : S => a i.val) (fun i : S => K i.val) (fun i => avoid i.val)
      (fun i => i.property) all
    refine ⟨Option T,inferInstance,fun i => i.elim d b,fun i => i.elim M L,?_,?_,?_⟩
    · have := hp.pos
      rw [Fintype.card_option]
      omega
    · rintro (_ | i)
      · exact dm
      · exact av i
    · intro q hq
      rcases split q hq with ⟨i,hi⟩ | ⟨x,rfl,hx⟩
      · exact ⟨some i,hi⟩
      · exact ⟨none,fill x hx⟩
  · refine ⟨T,inferInstance,b,L,by omega,av,?_⟩
    intro q hq
    rcases split q hq with h | ⟨x,rfl,hx⟩
    · exact h
    choose f hf using hx
    have inj : Injective f := by
      intro z w eq
      apply sep (f z) x z w (hf z)
      rw [eq]
      exact hf w
    have h := Fintype.card_le_of_injective f inj
    rw [← Nat.card_eq_fintype_card,order] at h
    exact (small.not_ge h).elim

/-- By simultaneous induction over group order we may assume that
every index-p subgroup misses fewer than p-1 cosets and every central
subgroup of order p meets strictly more than p cosets. -/
lemma punctured_reduction {p : ℕ} (hp : p.Prime)
    (hard : ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type) [Group G] [Finite G], Nat.card G = p ^ n →
      ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
      (∀ i, (a i)⁻¹ ∉ K i) → (∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) →
      (∀ H : Subgroup G, H.index = p →
        Nat.card {i : I // ¬ ∃ z : H, (a i)⁻¹ * z.val ∈ K i} < p-1) →
      (∀ N : Subgroup G, N ≤ Subgroup.center G → Nat.card N = p →
        p < Nat.card {i : I // ∃ z : N, (a i)⁻¹ * z.val ∈ K i}) →
      n * (p-1) ≤ Fintype.card I) :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = p ^ n →
      ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
      (∀ i, (a i)⁻¹ ∉ K i) → (∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) →
      n * (p-1) ≤ Fintype.card I := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro G _ _ order I _ a K avoid cov
    by_cases z : n = 0
    · subst n
      rw [pow_one] at order
      let N : Subgroup G := ⊤
      have hn : Nat.card N = p := by simpa [N] using order
      let := Fintype.ofFinite G
      choose f hf using fun x : {x : G // x ≠ 1} => cov x x.property
      have inj : Injective f := by
        intro x y he
        have hit : ∃ z : N, (a (f x))⁻¹ * z.val ∈ K (f x) :=
          ⟨⟨x.val,trivial⟩,hf x⟩
        have eq : (⟨x.val,trivial⟩ : N) = ⟨y.val,trivial⟩ := by
          apply one_per_fiber hp N hn _ _ (avoid (f x)) hit 1
          · simpa using hf x
          · rw [he]
            simpa using hf y
        exact Subtype.ext (congrArg (fun u : N => u.val) eq)
      have h := Fintype.card_le_of_injective f inj
      rw [Fintype.card_subtype_compl (fun x : G => x = 1),← Nat.card_eq_fintype_card,order] at h
      simpa using h
    by_cases h : ∀ H : Subgroup G, H.index = p →
        Nat.card {i : I // ¬ ∃ z : H, (a i)⁻¹ * z.val ∈ K i} < p-1
    · by_cases good : ∀ N : Subgroup G, N ≤ Subgroup.center G → Nat.card N = p →
          p < Nat.card {i : I // ∃ z : N, (a i)⁻¹ * z.val ∈ K i}
      · exact hard _ (by omega) G order I a K avoid cov h good
      push Not at good
      obtain ⟨N,central,size,few⟩ := good
      have norm : N.Normal := by
        refine ⟨?_⟩
        intro x hx y
        rw [Subgroup.mem_center_iff.mp (central hx) y,mul_inv_cancel_right]
        exact hx
      have small : Nat.card (G ⧸ N) = p ^ n := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        rw [← N.index_eq_card,← pow_succ,← order]
        exact size ▸ N.index_mul_card
      have nt : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp
        (small.symm ▸ Nat.one_lt_pow z hp.one_lt)
      obtain ⟨J,_,b,L,card,av,cv⟩ := project_cover hp N size central (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) (fun x => QuotientGroup.eq_one_iff x)
        a K avoid cov few
      have bound := ih (G ⧸ N) small J b L av cv
      rw [Nat.succ_mul,← card]
      exact Nat.add_le_add_right bound _
    · push Not at h
      obtain ⟨H,size,many⟩ := h
      have small : Nat.card H = p ^ n := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        rw [← pow_succ,← order]
        exact size ▸ H.card_mul_index
      let hit (i : I) := ∃ z : H, (a i)⁻¹ * z.val ∈ K i
      let J := {i // hit i}
      let T := {i // ¬hit i}
      let := Fintype.ofFinite J
      let := Fintype.ofFinite T
      obtain ⟨b,L,av,cv⟩ := restrict_cover H a K avoid cov
      have bound := ih H small J b L av cv
      have gt : p-1 ≤ Fintype.card T := by simpa [T, hit, Nat.card_eq_fintype_card] using many
      have card : Fintype.card J + Fintype.card T = Fintype.card I := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.sumCompl hit)
      rw [Nat.succ_mul,← card]
      exact Nat.add_le_add bound gt

/-- The remaining 3-groups have class at least three. They have neither
a chart preserving local abelianizations nor a cheap central projection. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (G : Type) [Group G] [Finite G],
  Nat.card G = 3 ^ n → (∃ x y : G, ⁅x,y⁆ ∉ Subgroup.center G) →
  (¬ ∃ (A : Type) (_ : CommGroup A) (b : G ≃ A), b 1 = 1 ∧
    ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
      (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆) →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) →
  (∀ H : Subgroup G, H.index = 3 →
    Nat.card {i : I // ¬ ∃ z : H, (a i)⁻¹ * z.val ∈ K i} < 2) →
  (∀ N : Subgroup G, N ≤ Subgroup.center G → Nat.card N = 3 →
    3 < Nat.card {i : I // ∃ z : N, (a i)⁻¹ * z.val ∈ K i}) →
  n * 2 ≤ Fintype.card I

/-- For larger odd primes, only groups of class at least four remain.
The same chart, restriction and projection constraints apply. -/
def H2 : Prop := ∀ p n : ℕ, p.Prime → 3 < p → 2 ≤ n →
  ∀ (G : Type) [Group G] [Finite G], Nat.card G = p ^ n →
  (∃ a ∈ commutator G, ∃ x : G, ⁅a,x⁆ ∉ Subgroup.center G) →
  (¬ ∃ (A : Type) (_ : CommGroup A) (b : G ≃ A), b 1 = 1 ∧
    ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L,
      (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆) →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) →
  (∀ H : Subgroup G, H.index = p →
    Nat.card {i : I // ¬ ∃ z : H, (a i)⁻¹ * z.val ∈ K i} < p-1) →
  (∀ N : Subgroup G, N ≤ Subgroup.center G → Nat.card N = p →
    p < Nat.card {i : I // ∃ z : N, (a i)⁻¹ * z.val ∈ K i}) →
  n * (p-1) ≤ Fintype.card I

lemma punctured_of_cases (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (odd : 2 < p) :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = p ^ n →
      ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
      (∀ i, (a i)⁻¹ ∉ K i) → (∀ x : G, x ≠ 1 → ∃ i, (a i)⁻¹ * x ∈ K i) →
      n * (p-1) ≤ Fintype.card I := by
  apply punctured_reduction hp
  intro n hn G _ _ order I _ a K avoid cov small large
  have : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p G := IsPGroup.of_card order
  have index : (⊥ : Subgroup G).index = p ^ n := by rw [Subgroup.index_bot, order]
  have cv : ∀ x ∉ (⊥ : Subgroup G), ∃ i, (a i)⁻¹ * x ∈ K i := fun x hx => cov x hx
  by_cases chart : ∃ (A : Type) (_ : CommGroup A) (b : G ≃ A), b 1 = 1 ∧
      ∀ L : Subgroup G, ∀ x ∈ L, ∀ y ∈ L, (x⁻¹*y)⁻¹ * b.symm ((b x)⁻¹ * b y) ∈ ⁅L,L⁆
  · obtain ⟨A,_,b,one,law⟩ := chart
    exact bound_of_chart hp pg b one law ⊥ index a K avoid cv
  by_cases eq : p = 3
  · subst p
    by_cases low : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G
    · exact bound_class_two hp odd pg low ⊥ index a K avoid cv
    push Not at low
    exact h₁ n hn G order low chart I a K avoid cov small large
  have high : 3 < p := by omega
  by_cases low : ∀ a ∈ commutator G, ∀ x : G, ⁅a,x⁆ ∈ Subgroup.center G
  · exact bound_class_three hp high pg low ⊥ index a K avoid cv
  push Not at low
  exact h₂ p n hp high hn G order low chart I a K avoid cov small large

/-- Restoring a general distinguished subgroup only costs the sharp
punctured bound inside that subgroup. This works for nonnormal D. -/
theorem sun_of_cases (h₁ : H1) (h₂ : H2) {p e : ℕ} (hp : p.Prime) (odd : 2 < p)
    {G : Type} [Group G] [Finite G] (pg : IsPGroup p G)
    (D : Subgroup G) (index : D.index = p ^ e)
    {I : Type} [Fintype I] (a : I → G) (K : I → Subgroup G)
    (avoid : ∀ i, (a i)⁻¹ ∉ K i)
    (cov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    e * (p-1) ≤ Fintype.card I := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd⟩ := (pg.to_subgroup D).exists_card_eq
  obtain ⟨J,_,b,L,nj,av,cv⟩ := chain_cover hp D hd
  obtain ⟨c,M,miss,all⟩ := append_inside D a K avoid cov b L av cv
  have order : Nat.card G = p ^ (e + d) := by
    rw [pow_add,← index,← hd,D.index_mul_card]
  have bound := punctured_of_cases h₁ h₂ hp odd (e+d) G order (I ⊕ J) c M miss all
  rw [add_mul,Fintype.card_sum,nj] at bound
  exact Nat.le_of_add_le_add_right bound

theorem main : H1 → H2 → OMA.R_mo_325358_R1.H1 := by
  intro h₁ h₂ p e hp odd _ G _ _ pg D _ index I _ a K avoid cov _
  exact sun_of_cases h₁ h₂ hp odd pg D index a K avoid cov

end OMA.R_mo_325358_R1_H1_R1
