import OMAStatements.S_mo_496157
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ULift

/-!
# A cyclic cubic norm form outside the proposed family

Let r satisfy X³ − X² − 2X + 1. The polynomial is irreducible modulo two and
splits over ℚ(r), so this is a cyclic cubic field. Its ring of integers admits
a basis beginning with one because x ↦ Tr(rx) is an integral linear functional
taking value one at one. The norm on −1, −r and −1−r takes values −1, 1 and 1.
Every proposed form is additive modulo three, so no integral change of
coordinates can give this norm form.

Source: https://mathoverflow.net/questions/496157
Credit: @koganei
-/

namespace OMA.P_mo_496157
open Polynomial
open scoped Polynomial

noncomputable def defining (R : Type*) [CommRing R] : R[X] :=
  C 1 * X^3 + C (-1) * X^2 + C (-2) * X + C 1

lemma defining_monic (R : Type*) [CommRing R] [Nontrivial R] : (defining R).Monic :=
  Polynomial.leadingCoeff_cubic one_ne_zero

lemma defining_degree (R : Type*) [CommRing R] [Nontrivial R] : (defining R).natDegree = 3 :=
  Polynomial.natDegree_cubic one_ne_zero

lemma defining_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (defining R).map φ = defining S := by simp [defining,map_ofNat]

lemma defining_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    aeval x (defining R) = x^3 - x^2 - 2*x + 1 := by simp [defining,map_ofNat]; ring

lemma defining_eval {R : Type*} [CommRing R] (x : R) :
    (defining R).eval x = x^3 - x^2 - 2*x + 1 := by simp [defining,map_ofNat]; ring

lemma irreducible_defining : Irreducible (defining ℚ) := by
  have h₂ : Irreducible (defining (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [defining_degree]; decide
    · intro x
      rw [Polynomial.IsRoot.def,defining_eval]
      fin_cases x <;> decide
  have hZ := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    (defining ℤ) (defining_monic ℤ) (by rw [defining_map]; exact h₂)
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (defining_monic ℤ).isPrimitive).mp hZ
  simpa [defining_map] using hQ

end OMA.P_mo_496157

namespace OMA.P_mo_496157
open Polynomial
open scoped Polynomial NumberField

instance : Fact (Irreducible (defining ℚ)) := ⟨irreducible_defining⟩
abbrev Field49 := AdjoinRoot (defining ℚ)
noncomputable abbrev generator : Field49 := AdjoinRoot.root (defining ℚ)
noncomputable abbrev powerBasis49 : PowerBasis ℚ Field49 :=
  AdjoinRoot.powerBasis (defining_monic ℚ).ne_zero

lemma degree49 : Module.finrank ℚ Field49 = 3 := by
  rw [PowerBasis.finrank powerBasis49]
  exact defining_degree ℚ

lemma generator_root : aeval generator (defining ℚ) = 0 := by
  exact (AdjoinRoot.aeval_eq (f := defining ℚ) (defining ℚ)).trans AdjoinRoot.mk_self

lemma generator_equation : generator^3 - generator^2 - 2*generator+1 = 0 := by
  rw [← defining_aeval (R := ℚ)]; exact generator_root

lemma factor_identity {R : Type*} [CommRing R] (r x : R) (h : r^3-r^2-2*r+1=0) :
    x^3-x^2-2*x+1 = (x-r)*(x-(2-r^2))*(x-(r^2-r-1)) := by
  linear_combination (r*x+1-r^2)*h

lemma field49_splits : ((defining ℚ).map (algebraMap ℚ Field49)).Splits := by
  let r := generator
  have hr := congrArg (C : Field49 → Field49[X]) generator_equation
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] at hr
  have hfac : defining Field49 =
      (X-C r)*(X-C (2-r^2))*(X-C (r^2-r-1)) := by
    simp only [defining,map_one,map_neg,map_ofNat,map_sub,map_pow,one_mul,neg_one_mul]
    convert factor_identity (C r) X hr using 1; ring
  rw [defining_map,hfac]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

instance field49_galois : IsGalois ℚ Field49 := by
  have hmem : generator ∈ (defining ℚ).rootSet Field49 :=
    Polynomial.mem_rootSet'.2 ⟨by rw [defining_map]; exact (defining_monic _).ne_zero, generator_root⟩
  have : (defining ℚ).IsSplittingField ℚ Field49 := by
    refine isSplittingField_iff_intermediateField.2 ⟨field49_splits,top_le_iff.mp ?_⟩
    exact (IntermediateField.adjoin_root_eq_top (defining ℚ)).ge.trans
      (IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr hmem))
  exact IsGalois.of_separable_splitting_field irreducible_defining.separable

noncomputable def integralGenerator : 𝓞 Field49 :=
  ⟨generator,⟨defining ℤ,defining_monic ℤ,by change aeval generator (defining ℤ) = 0; rw [defining_aeval]; exact generator_equation⟩⟩

end OMA.P_mo_496157

namespace OMA.P_mo_496157
open Module

/-- A vector admitting an integral linear functional of value one extends
to a basis in any free abelian group of rank three. -/
lemma basis_starting_with {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (hr : finrank R M = 3)
    (u : M) (f : M →ₗ[R] R) (h : f u = 1) :
    ∃ b : Basis (Fin 3) R M, b 0 = u := by
  classical
  let L : (R × LinearMap.ker f) →ₗ[R] M :=
    (LinearMap.id.smulRight u).coprod (LinearMap.ker f).subtype
  have hL (a : R) (k : LinearMap.ker f) : L (a,k) = a • u + (k:M) := rfl
  have hleft (a : R) (k : LinearMap.ker f) : f (L (a,k)) = a := by
    rw [hL,map_add,map_smul,h,LinearMap.mem_ker.mp k.property]
    simp
  have hinj : Function.Injective L := by
    rintro ⟨a,k⟩ ⟨b,l⟩ hab
    have h' := congrArg f hab
    rw [hleft,hleft] at h'
    subst b
    rw [hL,hL,add_right_inj] at hab
    exact Prod.ext rfl (Subtype.ext hab)
  have hsurj : Function.Surjective L := by
    intro x
    let k : LinearMap.ker f := ⟨x - (f x) • u, by simp [LinearMap.mem_ker,h]⟩
    exact ⟨(f x,k),by rw [hL]; change _ + (x - _) = x; abel⟩
  let e := LinearEquiv.ofBijective L ⟨hinj,hsurj⟩
  have hk : finrank R (LinearMap.ker f) = 2 := by
    have he := e.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self,hr] at he
    omega
  let b := (Basis.singleton (Fin 1) R).prod (Module.finBasisOfFinrankEq R (LinearMap.ker f) hk)
  refine ⟨(b.map e).reindex finSumFinEquiv,?_⟩
  have h0 : (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3).symm 0 = Sum.inl 0 := by decide
  rw [Basis.reindex_apply,h0,Basis.map_apply]
  change L (b (Sum.inl 0)) = u
  have hb : b (Sum.inl 0) = (1,0) := by
    apply Prod.ext
    · simp [b]
    · exact Basis.prod_apply_inl_snd _ _ _
  rw [hb,hL]; simp

end OMA.P_mo_496157

namespace OMA.P_mo_496157
open Polynomial Module
open scoped NumberField

lemma generator_minpoly : minpoly ℚ powerBasis49.gen = defining ℚ :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic (defining_monic ℚ)

lemma trace_generator : Algebra.trace ℚ Field49 generator = 1 := by
  change Algebra.trace ℚ Field49 powerBasis49.gen = _
  rw [powerBasis49.trace_gen_eq_nextCoeff_minpoly,generator_minpoly,
    Polynomial.nextCoeff_of_natDegree_pos (by rw [defining_degree]; decide),defining_degree]
  norm_num [defining,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

lemma norm_sub_generator (s : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ Field49 s - generator) = s^3-s^2-2*s+1 := by
  rw [Algebra.norm_eq_matrix_det powerBasis49.basis,map_sub,AlgHom.commutes]
  change (Matrix.scalar _ s - Algebra.leftMulMatrix powerBasis49.basis powerBasis49.gen).det = _
  rw [← Matrix.eval_charpoly,charpoly_leftMulMatrix,generator_minpoly,defining_eval]

lemma exists_integral_basis :
    ∃ b : Basis (Fin 3) ℤ (𝓞 Field49), b 0 = 1 := by
  let f := (Algebra.trace ℤ (𝓞 Field49)).comp (LinearMap.mulLeft ℤ integralGenerator)
  apply basis_starting_with ((NumberField.RingOfIntegers.rank Field49).trans degree49) 1 f
  change Algebra.trace ℤ (𝓞 Field49) (integralGenerator * 1) = 1
  rw [mul_one]
  have h : (Algebra.trace ℤ (𝓞 Field49) integralGenerator : ℚ) = 1 :=
    (Algebra.coe_trace_int integralGenerator).trans trace_generator
  exact_mod_cast h

end OMA.P_mo_496157

namespace OMA.P_mo_496157
open OMA.S_mo_496157
open scoped NumberField

lemma cubic_mod_three (a b : ℤ) (x y : Fin 3 → ℤ) :
    (cubic a b (x+y) : ZMod 3) = (cubic a b x : ZMod 3) + (cubic a b y : ZMod 3) := by
  have hthree : (3 : ZMod 3) = 0 := by decide
  have hc (w : ZMod 3) : w ^ 3 = w := ZMod.pow_card w
  unfold cubic
  push_cast
  simp only [Pi.add_apply,Int.cast_add,hthree,zero_mul,hc,sub_zero]
  ring

lemma incompatible_values (a c : ℤ) (F : 𝓞 Field49 →ₗ[ℤ] (Fin 3 → ℤ))
    (hvals : ∀ u : 𝓞 Field49, (cubic a c (F u) : ℚ) = Algebra.norm ℚ (u:Field49)) : False := by
  let x : 𝓞 Field49 := -1
  let y : 𝓞 Field49 := -integralGenerator
  have hcx : (x : Field49) = -1 := by
    change algebraMap (𝓞 Field49) Field49 (-1) = -1; simp
  have hcy : (y : Field49) = -generator := by
    change algebraMap (𝓞 Field49) Field49 (-integralGenerator) = -generator
    rw [map_neg]; rfl
  have hx : Algebra.norm ℚ (x:Field49) = -1 := by
    rw [hcx,← show algebraMap ℚ Field49 (-1) = -1 by simp,Algebra.norm_algebraMap,degree49]
    norm_num
  have hy : Algebra.norm ℚ (y:Field49) = 1 := by
    rw [hcy]; simpa using norm_sub_generator 0
  have hxy : Algebra.norm ℚ ((x+y:𝓞 Field49):Field49) = 1 := by
    change Algebra.norm ℚ (algebraMap (𝓞 Field49) Field49 (x+y)) = 1
    rw [map_add]; change Algebra.norm ℚ ((x:Field49)+(y:Field49)) = 1
    rw [hcx,hcy]
    have h1 := norm_sub_generator (-1)
    norm_num [sub_eq_add_neg] at h1
    exact h1
  have hix : cubic a c (F x) = -1 := by exact_mod_cast (hvals x).trans hx
  have hiy : cubic a c (F y) = 1 := by exact_mod_cast (hvals y).trans hy
  have hixy : cubic a c (F (x+y)) = 1 := by exact_mod_cast (hvals (x+y)).trans hxy
  have hm := cubic_mod_three a c (F x) (F y)
  rw [← map_add,hixy,hix,hiy] at hm
  exact absurd hm (by decide)

universe u

noncomputable abbrev copyEquiv : Field49 ≃ₐ[ℚ] ULift.{u} Field49 := ULift.algEquiv.symm

instance copyNumberField : NumberField (ULift.{u} Field49) :=
  NumberField.of_ringEquiv Field49 (ULift.{u} Field49) copyEquiv.toRingEquiv

instance copyGalois : IsGalois ℚ (ULift.{u} Field49) := copyEquiv.transfer_galois.mp field49_galois

lemma copy_degree : Module.finrank ℚ (ULift.{u} Field49) = 3 :=
  copyEquiv.toLinearEquiv.finrank_eq.symm.trans degree49

lemma violates_family (h : ∀ b : Module.Basis (Fin 3) ℤ (𝓞 (ULift.{u} Field49)), b 0 = 1 →
    ∃ a c : ℤ, ∃ T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ), ∀ x, normForm b x = (cubic a c (T x) : ℚ)) :
    False := by
  let e : Field49 ≃ₐ[ℚ] ULift.{u} Field49 := copyEquiv
  let d := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let l : 𝓞 Field49 ≃ₗ[ℤ] 𝓞 (ULift.{u} Field49) := d.toAddEquiv.toIntLinearEquiv
  obtain ⟨b,hb⟩ := exists_integral_basis
  let B := b.map l
  have hB : B 0 = 1 := by change l (b 0) = 1; rw [hb]; exact map_one d
  obtain ⟨a,c,T,heq⟩ := h B hB
  apply incompatible_values a c (T.toLinearMap.comp (B.equivFun.toLinearMap.comp l.toLinearMap))
  intro u
  change (cubic a c (T (B.equivFun (l u))) : ℚ) = _
  rw [← heq,normForm,LinearEquiv.symm_apply_apply]
  exact Algebra.norm_eq_of_algEquiv e (u:Field49)

end OMA.P_mo_496157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) := by
  intro h
  exact OMA.P_mo_496157.violates_family (h _ OMA.P_mo_496157.copy_degree)
