import OMAStatements.S_mo_316921
import Mathlib

-- Reduction mo-316921.R2 of A new combinatorial problem for finite groups
-- Credit: @koganei

/-!
# Sun's power ordering problem

Source: https://mathoverflow.net/questions/316921
The statement is due to Zhi-Wei Sun. Sudharsan Rajendiran supplied the
Lean statement. M. Farrokhi D. G. pointed out the role of cyclic classes
in the comments. See also Dingying Ma, https://arxiv.org/abs/2611.13582,
and the separate finite-test reduction by @jh005479-sudo in PR 155724.

## What remains

Both H1 and H2 ask for a matching of two lists in the units modulo one
integer m. In H1, the second list is 1,...,n. The smallest possible
modulus n+2 is handled explicitly in endpoint. In H2, the second list
is a subset of 1,...,n of size k with 27(n−1) < 256(k−1). It includes and
excludes specified small integers. In each case k ≥ 4 and neither list
is injective modulo the two-primary subgroup. These are sufficient
conditions for the reduction. Necessity of H2 is not asserted.

## Transfer of a published asymptotic theorem

The separate lemma asymptotic verifies a conditional deduction from
Theorem 1.4 of Müyesser and Pokrovskiy, A random Hall-Paige conjecture,
https://doi.org/10.1007/s00222-025-01328-x . Take N ≥ 4 above the
threshold in that theorem. Its large abelian subsquare conclusion gives
the matching hypothesis of asymptotic, since a coset is closed under
ab/c and a translate of an elementary abelian two-group has constant
squares. Explicit witnesses exclude both obstructions. Thus the
published theorem implies Sun's conclusion for 256(N−1) ≤ 27(n−1).
The external theorem is not proved here. The main reduction and the
unconditional cases below do not depend on it.

## Unconditional arguments

* four_cliques, switch_two, latin and sparse_order use a counting
  proof of the lopsided local lemma. Count only conflicting entries in
  different rows and columns. With largest cyclic generator class size b,
  the bound 256(b−1) ≤ 27(n−1) suffices. See Erdős and Spencer on Latin
  transversals, Lu and Székely https://people.math.sc.edu/lu/papers/randinj.pdf
  on random injections and the constant of Bissacot, Fernández, Procacci
  and Scoppola, Proposition 8 in https://arxiv.org/abs/0910.1824 .
* greedy and pivot leave at most two maximum classes to solve. If one
  class is uniquely largest, reserve rows 1 and 2 and use 4 elsewhere.
  In a tie reserve 1,3,6 for one class and 2,4 for another. The missing
  products are respectively 2²/1, 1·6/3 and 2²/4.
* one_sided and the connection to row allocation follow ideas in
  @yuka30240's desk notes 2458125 and 2458178. The proof here uses
  two_fields to find simultaneous nonsingular minors over fields of
  different characteristics. One family consists of complex characters,
  the other of reductions modulo two. See Feng, Sun and Xiang
  https://arxiv.org/abs/0808.2753 and Harcos, Károlyi and Kós,
  Remarks to Arsovski's proof of Snevily's conjecture,
  https://karolyigy.web.elte.hu/preprints/snevily6.pdf .
* An elementary rank proof of Edmonds' matroid intersection theorem
  supplies both the character argument and a direct Hall criterion for
  row allocation. See hall_order, balanced_order and large_order for
  additional unconditional families.
-/

namespace OMA.R_mo_316921_R2
open Finset Function
open scoped Classical

/-- Contracting a set in a matroid preserves the rank axioms. -/
lemma contract {E : Type} [DecidableEq E] (f : Finset E → ℕ) (S : Finset E)
    (hf : Monotone f ∧ (∀ u, f u ≤ u.card) ∧
      ∀ u v, f (u ∪ v) + f (u ∩ v) ≤ f u + f v) :
    let g := fun u => f (u ∪ S) - f S
    Monotone g ∧ (∀ u : Finset E, g u ≤ u.card) ∧
      ∀ u v, g (u ∪ v) + g (u ∩ v) ≤ g u + g v := by
  intro g
  have le (u : Finset E) := hf.1 (show S ≤ u ∪ S from subset_union_right)
  refine ⟨fun u v h => Nat.sub_le_sub_right (hf.1 (union_subset_union h (Subset.refl S))) _,?_,?_⟩
  · intro u
    unfold g
    have := hf.2.2 u S
    have := hf.2.1 u
    omega
  · intro u v
    unfold g
    have union : u ∪ S ∪ (v ∪ S) = u ∪ v ∪ S := by ext; simp; tauto
    have inter : (u ∪ S) ∩ (v ∪ S) = u ∩ v ∪ S := by ext; simp; tauto
    have h := hf.2.2 (u ∪ S) (v ∪ S)
    rw [union,inter] at h
    have := le u
    have := le v
    have := le (u ∩ v)
    have := le (u ∪ v)
    omega

lemma combine_ranks {E : Type} [DecidableEq E] (f : Finset E → ℕ)
    (hf : Monotone f ∧ (∀ u, f u ≤ u.card) ∧
      ∀ u v, f (u ∪ v) + f (u ∩ v) ≤ f u + f v)
    {S A B : Finset E} (sa : A ⊆ S) (ra : f A = A.card)
    (rb : f (B ∪ S) - f S = B.card) :
    f (A ∪ B) = (A ∪ B).card := by
  have h := hf.2.2 (A ∪ B) S
  rw [union_assoc,union_eq_right.mpr (sa.trans subset_union_right)] at h
  have := hf.1 (show A ≤ (A ∪ B) ∩ S from subset_inter subset_union_left sa)
  have := hf.1 (show S ≤ B ∪ S from subset_union_right)
  have := hf.2.1 (A ∪ B)
  have := card_union_le A B
  omega

set_option maxHeartbeats 500000 in
/-- Two-matroid intersection in rank form. Split at a proper tight set.
If every proper nontrivial cut has slack, contract one common nonloop. -/
lemma common_independent {E : Type} [DecidableEq E] (s : Finset E) (n : ℕ) (f g : Finset E → ℕ)
    (hf : Monotone f ∧ (∀ u, f u ≤ u.card) ∧
      ∀ u v, f (u ∪ v) + f (u ∩ v) ≤ f u + f v)
    (hg : Monotone g ∧ (∀ u, g u ≤ u.card) ∧
      ∀ u v, g (u ∪ v) + g (u ∩ v) ≤ g u + g v)
    (h : ∀ t ⊆ s, n ≤ f t + g (s \ t)) :
    ∃ t ⊆ s, t.card = n ∧ f t = t.card ∧ g t = t.card := by
  induction s using Finset.strongInductionOn generalizing n f g with
  | _ s ih =>
  have zf : f ∅ = 0 := Nat.eq_zero_of_le_zero (hf.2.1 ∅)
  have zg : g ∅ = 0 := Nat.eq_zero_of_le_zero (hg.2.1 ∅)
  by_cases z : n = 0
  · exact ⟨∅,empty_subset _,by simp [z],zf,zg⟩
  by_cases tight : ∃ u ⊂ s, u.Nonempty ∧ f u + g (s \ u) = n
  · obtain ⟨u,hu,nonempty,eq⟩ := tight
    let v := s \ u
    have hv : v ⊂ s := sdiff_ssubset hu.1 nonempty
    have left (t : Finset E) (ht : t ⊆ u) :
        f u ≤ f t + (g ((u \ t) ∪ v) - g v) := by
      have e : (u \ t) ∪ v = s \ t := by
        ext x
        simp [v]
        specialize @ht x
        have := @hu.1 x
        tauto
      rw [e]
      have := h t (ht.trans hu.1)
      unfold v
      omega
    have right (t : Finset E) (ht : t ⊆ v) :
        g v ≤ (f (t ∪ u) - f u) + g (v \ t) := by
      have e : v \ t = s \ (t ∪ u) := by ext; simp [v]; tauto
      rw [e]
      have := h (t ∪ u) (union_subset (ht.trans hv.1) hu.1)
      unfold v
      omega
    obtain ⟨a,sa,ha,fa,ga⟩ := ih u hu (f u) f _ hf (contract g v hg) left
    obtain ⟨b,sb,hb,fb,gb⟩ := ih v hv (g v) _ g (contract f u hf) hg right
    have d : Disjoint a b := disjoint_sdiff.mono sa sb
    refine ⟨a ∪ b,union_subset (sa.trans hu.1) (sb.trans hv.1),?_,combine_ranks f hf sa fa fb,?_⟩
    · rw [card_union_of_disjoint d,ha,hb]
      exact eq
    · rw [union_comm]
      exact combine_ranks g hg sb gb ga
  let U := s.filter fun e => f {e} = 0
  have nul (F : Finset E → ℕ) (rank : ∀ u v, F (u ∪ v) + F (u ∩ v) ≤ F u + F v)
      (zero : F ∅ = 0) (t : Finset E) (hz : ∀ e ∈ t, F {e} = 0) : F t = 0 := by
    induction t using Finset.induction_on with
    | empty => exact zero
    | @insert a t _ ih =>
      have ht := ih (fun e he => hz e (mem_insert_of_mem he))
      have ha := hz a (mem_insert_self _ _)
      have h' := rank {a} t
      rw [singleton_union] at h'
      omega
  have usable : ∃ e ∈ s, f {e} = 1 ∧ g {e} = 1 := by
    by_contra! bad
    have fu := nul f hf.2.2 zf U (fun e he => (mem_filter.mp he).2)
    have gv := nul g hg.2.2 zg (s \ U) (by
      intro e he
      obtain ⟨es,notin⟩ := mem_sdiff.mp he
      have fe : f {e} ≠ 0 := fun a => notin (mem_filter.mpr ⟨es,a⟩)
      have := hf.2.1 {e}
      have := hg.2.1 {e}
      have := card_singleton e
      specialize bad e es (by omega)
      omega)
    have := h U (filter_subset _ _)
    omega
  obtain ⟨e,he,fe,ge⟩ := usable
  have next (t : Finset E) (ht : t ⊆ s.erase e) :
      n-1 ≤ (f (t ∪ {e}) - f {e}) + (g ((s.erase e \ t) ∪ {e}) - g {e}) := by
    have et : e ∉ t := fun m => (mem_erase.mp (ht m)).1 rfl
    have sub : t ⊆ s := ht.trans (erase_subset _ _)
    have eq : (s.erase e \ t) ∪ {e} = s \ t := by ext x; by_cases q : x = e <;> simp [q,he,et]
    rw [eq]
    have := hf.1 (show t ≤ t ∪ {e} from subset_union_left)
    have := h t sub
    by_cases nonempty : t.Nonempty
    · have ne : f t + g (s \ t) ≠ n :=
        fun q => tight ⟨t,(ssubset_iff_of_subset sub).mpr ⟨e,he,et⟩,nonempty,q⟩
      omega
    · have empty := h ∅ (empty_subset s)
      rw [zf,sdiff_empty] at empty
      rw [not_nonempty_iff_eq_empty.mp nonempty,empty_union,sdiff_empty]
      omega
  obtain ⟨a,sa,ha,fa,ga⟩ := ih _ (erase_ssubset he) (n-1) _ _
    (contract f {e} hf) (contract g {e} hg) next
  have d : Disjoint ({e} : Finset E) a := disjoint_singleton_left.mpr
    (fun h' => (mem_erase.mp (sa h')).1 rfl)
  refine ⟨{e} ∪ a,union_subset (singleton_subset_iff.mpr he) (sa.trans (erase_subset _ _)),?_,
    combine_ranks f hf (Subset.refl _) (by simpa using fe) fa,combine_ranks g hg (Subset.refl _) (by simpa using ge) ga⟩
  rw [card_union_of_disjoint d,card_singleton,ha]
  omega

/-- A translation-invariant column rank is at least its proportional
share of the total rank. Average the diminishing-returns inequality over
all translates, adding one element at a time. -/
lemma spread {E : Type} [Group E] [Fintype E] (f : Finset E → ℕ)
    (hf : Monotone f ∧ (∀ u, f u ≤ u.card) ∧
      ∀ u v, f (u ∪ v) + f (u ∩ v) ≤ f u + f v)
    (s : Finset E) (le : ∀ a : E, f (s.image (a*·)) ≤ f s) :
    f univ * s.card ≤ Fintype.card E * f s := by
  let L (a : E) := s.image (a*·)
  have freq (x : E) (d : ℕ) : (∑ a : E, if x ∈ L a then d else 0) = d * s.card := by
    have mem (a : E) : x ∈ L a ↔ a⁻¹*x ∈ s := by
      simp only [L,mem_image]
      constructor
      · rintro ⟨y,h,rfl⟩
        simpa using h
      · exact fun h => ⟨_,h,mul_inv_cancel_left a x⟩
    rw [Fintype.sum_equiv ((Equiv.inv E).trans (Equiv.mulRight x)) _
      (fun a => if a ∈ s then d else 0) (fun a => by simp [mem])]
    rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm]
  have bound (t : Finset E) : f t * s.card ≤ ∑ a : E, f (t ∩ L a) := by
    induction t using Finset.induction_on with
    | empty =>
      have z : f ∅ = 0 := Nat.eq_zero_of_le_zero (hf.2.1 ∅)
      simp [z]
    | @insert x t hx ih =>
      let d := f (insert x t) - f t
      have plus : f (insert x t) = f t + d := by
        have := hf.1 (show t ≤ insert x t from subset_insert _ _)
        unfold d
        omega
      rw [plus,add_mul,← freq x d]
      apply (Nat.add_le_add_right ih _).trans
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro a _
      by_cases m : x ∈ L a
      · rw [if_pos m]
        have hu : t ∪ (insert x t ∩ L a) = insert x t := by ext y; by_cases q : y = x <;> simp [q,m]; tauto
        have hi : t ∩ (insert x t ∩ L a) = t ∩ L a := by ext; simp; tauto
        have h := hf.2.2 t (insert x t ∩ L a)
        rw [hu,hi] at h
        omega
      · rw [if_neg m,add_zero]
        exact hf.1 (inter_subset_inter (subset_insert _ _) (Subset.refl _))
  have upper := sum_le_sum (s := (univ : Finset E))
    (f := fun a => f (univ ∩ L a)) (g := fun _ => f s) fun a _ =>
      (hf.1 (show univ ∩ L a ≤ L a from inter_subset_right)).trans (le a)
  simpa using (bound univ).trans upper

open Module Submodule

lemma rank_axioms {E I F : Type} [Fintype I] [Field F] (v : E → I → F) :
    let r := fun s : Finset E => Set.finrank F (v '' (s : Set E))
    Monotone r ∧ (∀ u, r u ≤ u.card) ∧
      ∀ u v, r (u ∪ v) + r (u ∩ v) ≤ r u + r v := by
  intro r
  have mono : Monotone r := fun _ _ h =>
    Set.finrank_mono (Set.image_mono (Finset.coe_subset.mpr h))
  refine ⟨mono,?_,?_⟩
  · intro u
    have eq : v '' (u : Set E) = (u.image v : Finset _) := by simp
    unfold r Set.finrank
    rw [eq]
    have le := finrank_span_le_card (R := F) (↑(u.image v) : Set (I → F))
    exact le.trans (by simpa using (card_image_le (f := v) (s := u)))
  · intro s t
    let U := span F (v '' (s : Set E))
    let V := span F (v '' (t : Set E))
    have le : span F (v '' (↑(s ∩ t) : Set E)) ≤ U ⊓ V :=
      le_inf (span_mono (Set.image_mono (Finset.coe_subset.mpr inter_subset_left)))
        (span_mono (Set.image_mono (Finset.coe_subset.mpr inter_subset_right)))
    unfold r Set.finrank
    rw [coe_union,Set.image_union,span_union]
    exact (Nat.add_le_add_left (finrank_mono le) _).trans_eq (finrank_sup_add_finrank_inf_eq U V)

/-- For distinct characters of E the full evaluation matrix has independent
rows, and translating columns scales the rows. -/
lemma evaluation_rank {E I F : Type} [Group E] [Fintype E] [Fintype I] [Field F]
    (a : I → E →* F) (ha : Injective a) :
    let v := fun x i => a i x
    let r := fun s : Finset E => Set.finrank F (v '' (s : Set E))
    r univ = Fintype.card I ∧ ∀ (s : Finset E) (y : E), r (s.image (y*·)) ≤ r s := by
  intro v r
  constructor
  · let M : Matrix I E F := Matrix.of fun i x => a i x
    have rows : LinearIndependent F M.row := (linearIndependent_monoidHom E F).comp a ha
    have h := linearIndependent_iff_card_eq_finrank_span.mp rows
    unfold r Set.finrank
    rw [coe_univ,Set.image_univ]
    change finrank F (span F (Set.range M.col)) = _
    rw [← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row]
    exact h.symm
  · intro s y
    let L : (I → F) →ₗ[F] (I → F) :=
      { toFun := fun w i => a i y * w i
        map_add' := by intro u w; ext i; simp [mul_add]
        map_smul' := by intro c w; ext i; simp [mul_left_comm] }
    have eq : v '' (↑(s.image (y*·)) : Set E) = L '' (v '' (s : Set E)) := by
      rw [coe_image,Set.image_image,Set.image_image]
      congr 1
      ext x i
      exact map_mul (a i) y x
    unfold r Set.finrank
    rw [eq,span_image]
    exact Submodule.finrank_map_le _ _

lemma full_det {E I F : Type} [Fintype I] [Field F] (v : E → I → F)
    (s : Finset E) (e : I ≃ s)
    (rank : Set.finrank F (v '' (s : Set E)) = Fintype.card I) :
    (Matrix.of (fun i j => v (e j) i)).det ≠ 0 := by
  let M := Matrix.of (fun i j => v (e j) i)
  have eq : Set.range M.col = v '' (s : Set E) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,(e j).property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
      exact ⟨j,congrArg (fun u : s => v u.val) hj⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  rw [linearIndependent_iff_card_eq_finrank_span,eq,rank]

/-- Common nonsingular evaluation minor for two lists of distinct
characters, even over fields of different characteristics. -/
theorem two_fields {E I F K : Type} [Group E] [Fintype E] [Fintype I] [Field F] [Field K]
    (a : I → E →* F) (b : I → E →* K) (ha : Injective a) (hb : Injective b) :
    ∃ w : I → E, (Matrix.of (fun i j => a i (w j))).det ≠ 0 ∧
      (Matrix.of (fun i j => b i (w j))).det ≠ 0 := by
  let v := fun x i => a i x
  let z := fun x i => b i x
  let f := fun s : Finset E => Set.finrank F (v '' (s : Set E))
  let g := fun s : Finset E => Set.finrank K (z '' (s : Set E))
  obtain ⟨fa,hfa⟩ := evaluation_rank a ha
  obtain ⟨gb,hgb⟩ := evaluation_rank b hb
  have cut (s : Finset E) (_ : s ⊆ univ) : Fintype.card I ≤ f s + g (univ \ s) := by
    have left := spread f (rank_axioms v) s (hfa s)
    have right := spread g (rank_axioms z) (univ \ s) (hgb _)
    change f univ = Fintype.card I at fa
    change g univ = Fintype.card I at gb
    rw [fa] at left
    rw [gb] at right
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := E))
    have h := Nat.add_le_add left right
    rw [← mul_add,← mul_add,← card_union_of_disjoint disjoint_sdiff,union_sdiff_of_subset (subset_univ s),card_univ,mul_comm] at h
    exact h
  obtain ⟨s,_,card,r,s'⟩ := common_independent univ (Fintype.card I) f g
    (rank_axioms v) (rank_axioms z) cut
  let e : I ≃ s := Fintype.equivOfCardEq (by simp [card])
  exact ⟨fun i => (e i).val,full_det v s e (r.trans card),full_det z s e (s'.trans card)⟩

/-- Mixed determinant and permanent identity. Summing over all assignments
restores the same permanent in every term of the determinant expansion. -/
lemma mixed {I G R : Type} [Fintype I] [CommGroup G] [CommRing R]
    (x y : I → G) (w : I → G →* Rˣ) :
    (∑ τ : Equiv.Perm I, (Matrix.of fun i j => (w j (x i * y (τ i)) : R)).det) =
    (Matrix.of fun i j => (w j (x i) : R)).det *
      (∑ τ : Equiv.Perm I, ∏ j, (w j (y (τ j)) : R)) := by
  simp only [Matrix.det_apply, Matrix.of_apply, map_mul, Units.val_mul, Finset.prod_mul_distrib]
  rw [sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [show Equiv.mulRight σ τ = τ * σ from rfl,Equiv.Perm.mul_apply,Units.smul_def,zsmul_eq_mul,mul_assoc]

lemma unsigned_det {I K : Type} [Fintype I] [Field K] (two : (2 : K) = 0)
    (M : Matrix I I K) :
    M.det = ∑ σ : Equiv.Perm I, ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or σ.sign with h|h
  · rw [h,one_smul]
  · rw [h,Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,two,zero_mul])

/-- Distinctness of products follows from a common nonvanishing minor
in the original ring and in a characteristic-two residue field. -/
theorem mixed_assignment {I G R K : Type} [Fintype I] [CommGroup G] [CommRing R]
    [IsDomain R] [Field K] (π : R →+* K) (two : (2 : K) = 0)
    (x y : I → G) (w : I → G →* Rˣ)
    (dx : (Matrix.of fun i j => (w j (x i) : R)).det ≠ 0)
    (dy : (Matrix.of fun i j => π (w j (y i))).det ≠ 0) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i)) := by
  have per : (∑ τ : Equiv.Perm I, ∏ j, (w j (y (τ j)) : R)) ≠ 0 := by
    intro zero
    apply dy
    rw [unsigned_det two]
    simpa only [map_sum,map_prod,map_zero,Matrix.of_apply] using congrArg π zero
  by_contra! fail
  apply mul_ne_zero dx per
  rw [← mixed x y w]
  apply sum_eq_zero
  intro τ _
  have bad := fail τ
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,ne⟩ := bad
  apply Matrix.det_zero_of_row_eq ne
  funext l
  simp only [Matrix.of_apply,eq]

/-- A nontrivial odd-order root remains nontrivial in any residue
field of characteristic two, by the geometric sum identity. -/
lemma reduce_root {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (π : R →+* K) (two : (2 : K) = 0) {z : R} (ne : z ≠ 1)
    {m : ℕ} (odd : Odd m) (pow : z ^ m = 1) : π z ≠ 1 := by
  intro eq
  have vanish : ∑ i ∈ range m, z ^ i = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z m).trans (sub_eq_zero.mpr pow))).resolve_right
      (sub_ne_zero.mpr ne)
  have h : (m : K) = 0 := by simpa [map_sum,map_pow,eq] using congrArg π vanish
  obtain ⟨l,rfl⟩ := odd
  simp [two] at h

/-- Evaluating all integral characters at the listed group elements
gives distinct characters after reduction whenever every power-of-two
map remains injective on that list. -/
lemma reduce_evaluation {G R K I : Type} [CommGroup G] [Finite G]
    [CommRing R] [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent G)]
    [Field K] (π : R →+* K) (two : (2 : K) = 0) (y : I → G)
    (sep : ∀ k : ℕ, Function.Injective fun i => y i ^ (2 ^ k)) :
    ∀ i j, (∀ χ : G →* Rˣ, π (χ (y i)) = π (χ (y j))) → i = j := by
  intro i j eq
  let n := Nat.card G
  let q := 2 ^ n.factorization 2
  let m := n / q
  have factor : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have odd : Odd m := Nat.not_even_iff_odd.mp <| fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (Nat.card_pos (α := G)).ne'
      (even_iff_two_dvd.mp h)
  apply sep (n.factorization 2)
  change y i ^ q = y j ^ q
  by_contra h
  let u := y i ^ q / y j ^ q
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R
    (a := u) (div_ne_one_of_ne h)
  have pow : u ^ m = 1 := by
    rw [show u = (y i / y j) ^ q from (div_pow _ _ _).symm,← pow_mul,factor]
    exact pow_card_eq_one'
  have nz : (χ u : R) ≠ 1 := fun h => hχ (Units.ext h)
  have root : (χ u : R) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val,← map_pow,pow,map_one]; rfl
  apply reduce_root π two nz odd root
  have mul : u * y j ^ q = y i ^ q := div_mul_cancel _ _
  have e := congrArg (fun t => π (χ t)) mul
  simp only [map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val,eq χ] at e
  have unit : IsUnit (π (χ (y j))) := (χ (y j)).isUnit.map π
  exact mul_right_cancel₀ (pow_ne_zero q unit.ne_zero) (e.trans (one_mul _).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/802d856978bd71a4ce3722e1f030625073c215fe/reductions/mo-325358.R1.H1.R1.lean (our earlier integral-closure helpers).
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

/-- One-sided extension of Snevily's theorem. Only the second set must
remain distinct modulo the two-primary subgroup, while the first can be
an arbitrary set of the same size. The common basis argument works with
the original integral characters in two different characteristics. -/
theorem one_sided {I G : Type} [Fintype I] [CommGroup G] [Finite G] (x y : I → G)
    (hx : Function.Injective x) (hy : ∀ k : ℕ, Function.Injective fun i => y i ^ (2 ^ k)) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i)) := by
  let R := ↥(integralClosure ℤ ℂ)
  let f : R →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  have : HasEnoughRootsOfUnity R (Monoid.exponent G) := enough _
  have nonunit : ¬ IsUnit (2 : R) := by simpa using prime_nonunit Nat.prime_two
  obtain ⟨M,maxM,le⟩ := Ideal.exists_le_maximal (Ideal.span ({(2 : R)} : Set R))
    (fun h => nonunit (Ideal.span_singleton_eq_top.mp h))
  let K := R ⧸ M
  let := Ideal.Quotient.field M
  let π : R →+* K := Ideal.Quotient.mk M
  have two : (2 : K) = 0 := by
    rw [← map_ofNat π 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span (Set.mem_singleton _)))
  let E := G →* Rˣ
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G R
  let := Fintype.ofFinite G
  let := Fintype.ofEquiv G e.symm.toEquiv
  let ev {L : Type} [Field L] (p : R →+* L) (g : G) : E →* L :=
    { toFun := fun w => p (w g)
      map_one' := by change p 1 = 1; rw [map_one]
      map_mul' := by intro a b; exact map_mul p _ _ }
  have a : Function.Injective fun i => ev f (x i) := by
    intro i j h
    apply hx
    by_contra ne
    obtain ⟨w,hw⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R
      (div_ne_one_of_ne ne)
    have eq : f (w (x i)) = f (w (x j)) := DFunLike.congr_fun h w
    apply hw
    rw [map_div,div_eq_one]
    exact Units.ext (Subtype.ext eq)
  have b : Function.Injective fun i => ev π (y i) := by
    intro i j h
    exact reduce_evaluation π two y hy i j (fun w => DFunLike.congr_fun h w)
  obtain ⟨w,dx,dy⟩ := two_fields _ _ a b
  apply mixed_assignment π two x y w _ dy
  intro bad
  apply dx
  rw [← show f (Matrix.of (fun i j => (w j (x i) : R))).det =
      (Matrix.of (fun i j => ev f (x i) (w j))).det from f.map_det _,bad,map_zero]

/-- Image cardinality is a rank function. -/
lemma image_rank {D E : Type} [DecidableEq D] [DecidableEq E] (P : E → D) :
    let f := fun s : Finset E => (s.image P).card
    Monotone f ∧ (∀ u, f u ≤ u.card) ∧
      ∀ u v, f (u ∪ v) + f (u ∩ v) ≤ f u + f v := by
  intro f
  refine ⟨fun _ _ h => card_le_card (image_mono _ h),fun _ => card_image_le,?_⟩
  intro u v
  unfold f
  rw [image_union,← card_union_add_card_inter (u.image P) (v.image P)]
  exact Nat.add_le_add_left (card_le_card
    (subset_inter (image_mono P (show u ∩ v ⊆ u from inter_subset_left)) (image_mono P (show u ∩ v ⊆ v from inter_subset_right)))) _

lemma capped_rank {C R D : Type} [DecidableEq D] [Fintype C] (P : C → R → D) (b : C → ℕ) :
    let f := fun (s : Finset (C × R)) (i : C) =>
      ((s.filter (fun t => t.1 = i)).image (fun t => P i t.2)).card
    let g := fun s => ∑ i, min (b i) (f s i)
    Monotone g ∧ (∀ u, g u ≤ u.card) ∧
      ∀ u v, g (u ∪ v) + g (u ∩ v) ≤ g u + g v := by
  intro f g
  have mono {u v : Finset (C × R)} (h : u ⊆ v) (i : C) :
      f u i ≤ f v i := card_le_card (image_mono _ (filter_subset_filter _ h))
  refine ⟨fun _ _ h => sum_le_sum (fun i _ => min_le_min_left _ (mono h i)),?_,?_⟩
  · intro s
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := s) (t := univ)
      (fun _ _ => mem_univ _)]
    exact sum_le_sum fun _ _ => (min_le_right _ _).trans card_image_le
  · intro s t
    unfold g
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have sub : f (s ∪ t) i + f (s ∩ t) i ≤ f s i + f t i := by
      have h := (image_rank (fun x : C × R => P i x.2)).2.2
        (s.filter (fun t => t.1 = i)) (t.filter (fun t => t.1 = i))
      have eq : s.filter (fun t => t.1 = i) ∩ t.filter (fun t => t.1 = i) =
          (s ∩ t).filter (fun t => t.1 = i) := by ext; simp; tauto
      rw [← filter_union,eq] at h
      exact h
    have := mono (show s ∩ t ⊆ s from inter_subset_left) i
    have := mono (show s ∩ t ⊆ t from inter_subset_right) i
    omega

/-- Allocate rows to classes with capacities b, respecting a different
partition constraint in every class. Each class must receive distinct
values of its own projection P. -/
lemma allocate {C R D : Type} [DecidableEq D] [Fintype C] [Fintype R]
    (P : C → R → D) (b : C → ℕ) (total : ∑ i, b i = Fintype.card R)
    (hall : ∀ s : Finset R, s.card ≤ ∑ i, min (b i) (s.image (P i)).card) :
    ∃ t : C → Finset R, (∀ i, (t i).card = b i) ∧
      (∀ i, Set.InjOn (P i) ↑(t i)) ∧
      ∀ i j, ∀ r ∈ t i, r ∈ t j → i = j := by
  let rows (s : Finset (C × R)) (i : C) := s.filter (fun t => t.1 = i)
  let f (s : Finset (C × R)) := (s.image Prod.snd).card
  let val (s : Finset (C × R)) (i : C) := ((rows s i).image (fun t => P i t.2)).card
  let g (s : Finset (C × R)) := ∑ i, min (b i) (val s i)
  have cut (s : Finset (C × R)) (_ : s ⊆ univ) :
      Fintype.card R ≤ f s + g (univ \ s) := by
    let a := univ \ s.image Prod.snd
    have sub (i : C) : a.image (P i) ⊆ (rows (univ \ s) i).image (fun t => P i t.2) := by
      intro z hz
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨(i,r),mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,rfl⟩,rfl⟩
      exact fun h => (mem_sdiff.mp hr).2 (mem_image_of_mem _ h)
    have h : a.card ≤ g (univ \ s) := (hall a).trans
      (sum_le_sum fun i _ => min_le_min_left _ (card_le_card (sub i)))
    unfold a at h
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
    unfold f
    omega
  obtain ⟨s,_,size,fr,gr⟩ := common_independent univ (Fintype.card R) f g
    (image_rank Prod.snd) (capped_rank P b) cut
  have unique : Set.InjOn Prod.snd (s : Set (C × R)) := card_image_iff.mp fr
  have card (i : C) : min (b i) (val s i) = b i :=
    (sum_eq_sum_iff_of_le (s := univ) (fun i _ => min_le_left (b i) (val s i))).mp
      (gr.trans (size.trans total.symm)) i (mem_univ i)
  have count : s.card = ∑ i, (rows s i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)
  have exactSize (i : C) : min (b i) (val s i) = (rows s i).card :=
    (sum_eq_sum_iff_of_le (s := univ) (f := fun i => min (b i) (val s i))
      (g := fun i => (rows s i).card)
      (fun i _ => (min_le_right _ _).trans card_image_le)).mp
        (gr.trans count) i (mem_univ i)
  let t (i : C) := (rows s i).image Prod.snd
  have sizeT (i : C) : (t i).card = b i := by
    have h : Set.InjOn Prod.snd ((rows s i) : Set (C × R)) :=
      unique.mono (Finset.coe_subset.mpr (filter_subset _ _))
    exact (card_image_iff.mpr h).trans ((exactSize i).symm.trans (card i))
  refine ⟨t,sizeT,?_,?_⟩
  · intro i
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [sizeT]
    unfold t
    rw [image_image]
    exact (card i).symm.le.trans (min_le_right _ _)
  · intro i j r hi hj
    obtain ⟨x,hx,ex⟩ := mem_image.mp hi
    obtain ⟨y,hy,ey⟩ := mem_image.mp hj
    obtain ⟨mx,ix⟩ := mem_filter.mp hx
    obtain ⟨my,jy⟩ := mem_filter.mp hy
    exact ix.symm.trans ((congrArg Prod.fst (unique mx my (ex.trans ey.symm))).trans jy)

/-- Raising units modulo m to 2^m suffices to detect every collision
under a power of two. -/
lemma repeated_squares {m : ℕ} [NeZero m] {u v : (ZMod m)ˣ} {k : ℕ}
    (h : u ^ (2 ^ k) = v ^ (2 ^ k)) : u ^ (2 ^ m) = v ^ (2 ^ m) := by
  have pow : (u / v) ^ (2 ^ k) = 1 := by rw [div_pow,h,div_self']
  obtain ⟨s,_,ord⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one pow)
  have le : 2 ^ s ≤ m := by
    rw [← ord]
    apply orderOf_le_card_univ.trans
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_le m
  have sm : s ≤ m := Nat.lt_two_pow_self.le.trans le
  have h' : (u / v) ^ (2 ^ m) = 1 := by
    obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 2 sm
    rw [hd,← ord,pow_mul,pow_orderOf_eq_one,one_pow]
  rwa [div_pow,div_eq_one] at h'

lemma lift_inj {I : Type} {m : ℕ} (x : I → ℕ) (cop : ∀ i, (x i).Coprime m)
    (hx : Function.Injective fun i => x i % m) :
    Function.Injective (fun i => ZMod.unitOfCoprime (x i) (cop i)) := by
  intro i j he
  exact hx ((ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrArg Units.val he))

lemma lift_squares {I : Type} {m : ℕ} [NeZero m] (x : I → ℕ)
    (cop : ∀ i, (x i).Coprime m)
    (hx : Function.Injective fun i => x i ^ (2 ^ m) % m) (k : ℕ) :
    Function.Injective (fun i => ZMod.unitOfCoprime (x i) (cop i) ^ (2 ^ k)) := by
  intro i j he
  apply hx
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_pow,Nat.cast_pow]
  exact congrArg Units.val (repeated_squares he)

/-- A finite, purely modular matching test. Either list may provide
the one-sided separation. -/
theorem modular_match {I : Type} [Fintype I] {m : ℕ} [NeZero m] (x y : I → ℕ)
    (cx : ∀ i, (x i).Coprime m) (cy : ∀ i, (y i).Coprime m)
    (dx : Function.Injective fun i => x i % m)
    (dy : Function.Injective fun i => y i % m)
    (sep : (Function.Injective fun i => x i ^ (2 ^ m) % m) ∨
      (Function.Injective fun i => y i ^ (2 ^ m) % m)) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i) % m) := by
  let X := fun i => ZMod.unitOfCoprime (x i) (cx i)
  let Y := fun i => ZMod.unitOfCoprime (y i) (cy i)
  have h : ∃ τ : Equiv.Perm I, Function.Injective (fun i => X i * Y (τ i)) := by
    rcases sep with sx|sy
    · obtain ⟨τ,inj⟩ := one_sided Y X (lift_inj y cy dy) (lift_squares x cx sx)
      refine ⟨τ.symm,fun i j eq => τ.symm.injective (inj ?_)⟩
      simpa only [Equiv.apply_symm_apply,mul_comm] using eq
    · exact one_sided X Y (lift_inj x cx dx) (lift_squares y cy sy)
  obtain ⟨τ,inj⟩ := h
  refine ⟨τ,fun i j he => inj (Units.ext ?_)⟩
  have eq := (ZMod.natCast_eq_natCast_iff' (x i * y (τ i)) (x j * y (τ j)) m).mpr he
  rw [Nat.cast_mul,Nat.cast_mul] at eq
  exact eq

lemma gen_exp {G I : Type} [Group G] [Finite G] (x : G) (v : I → G)
    (same : ∀ i, Subgroup.zpowers (v i) = Subgroup.zpowers x) :
    ∃ a : I → ℕ, (∀ i, x ^ (a i) = v i) ∧ (∀ i, (a i).Coprime (orderOf x)) := by
  have h (i : I) : ∃ n : ℕ, x ^ n = v i ∧ n.Coprime (orderOf x) := by
    have mem : v i ∈ Subgroup.zpowers x := same i ▸ Subgroup.mem_zpowers (v i)
    obtain ⟨d,hd⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr mem)
    refine ⟨d,hd,mem_zpowers_pow_iff.mp ?_⟩
    rw [hd,same i]
    exact Subgroup.mem_zpowers _
  choose a ha ca using h
  exact ⟨a,ha,ca⟩

lemma preserve {G : Type} [Group G] [Fintype G] {n : ℕ}
    (small : n+1 < (Fintype.card G).minFac) (x : G) (i : Fin n) :
    Subgroup.zpowers (x^(i.val+1)) = Subgroup.zpowers x := by
  have cop := Nat.coprime_of_lt_minFac (Nat.succ_ne_zero i.val)
    (show i.val+1 < (Fintype.card G).minFac by omega)
  exact le_antisymm
    (Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _))
    (Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr
      ((cop.coprime_dvd_left (orderOf_dvd_card (x := x))).symm)))

lemma from_modular {G I : Type} [Group G] [Finite G] [Fintype I]
    (v : I → G) (x : G) (a r : I → ℕ) (gen : ∀ i, x ^ a i = v i)
    (matchable : ∃ τ : Equiv.Perm I,
      Function.Injective (fun i => a i * r (τ i) % orderOf x)) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => (v i) ^ r (τ i)) := by
  obtain ⟨τ,h⟩ := matchable
  refine ⟨τ,fun i j eq => h (pow_eq_pow_iff_modEq.mp ?_)⟩
  rw [pow_mul,pow_mul,gen i,gen j]
  exact eq

/-- One arbitrary cyclic generator class can use any assigned rows with
distinct odd projections. -/
lemma class_match {G I : Type} [Group G] [Fintype G] [Fintype I] {n : ℕ}
    (small : n+1 < (Fintype.card G).minFac) (v : I → G)
    (hv : Function.Injective v) (H : Subgroup G)
    (same : ∀ i, Subgroup.zpowers (v i) = H) (r : I → Fin n)
    (sep : Function.Injective fun i => (r i).val.succ ^ (2 ^ Nat.card H) % Nat.card H) :
    ∃ τ : Equiv.Perm I, Function.Injective fun i => v i ^ (r (τ i)).val.succ := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1,Function.injective_of_subsingleton _⟩
  | inr e =>
    let x := v e.some
    have h : Subgroup.zpowers x = H := same _
    have o : Nat.card H = orderOf x := by rw [← h,Nat.card_zpowers]
    have : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
    obtain ⟨a,gen,cop⟩ := gen_exp x v fun i => (same i).trans h.symm
    have dx : Function.Injective (fun i => a i % orderOf x) := by
      intro i j eq
      apply hv
      rw [← gen i,← gen j]
      exact pow_eq_pow_iff_modEq.mpr eq
    rw [o] at sep
    let y := fun i => (r i).val.succ
    have cy (i : I) : (y i).Coprime (orderOf x) :=
      ((Nat.coprime_of_lt_minFac (Nat.succ_ne_zero (r i).val)
        (show (r i).val.succ < (Fintype.card G).minFac by omega)).coprime_dvd_left
          (orderOf_dvd_card (x := x))).symm
    have dy : Function.Injective fun i => y i % orderOf x := by
      intro i j eq
      apply sep
      exact Nat.ModEq.pow _ (show y i ≡ y j [MOD orderOf x] from eq)
    exact from_modular v x a y gen (modular_match a y cop cy dx dy (.inr sep))

/-- Combine arbitrary per-class assignments. The output lists all
inputs in the order specified by the rows 1,...,n. -/
lemma assemble {G C : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (cls : G → C)
    (same : ∀ x y : G, Subgroup.zpowers x = Subgroup.zpowers y → cls x = cls y)
    (t : C → Finset (Fin A.card))
    (disj : ∀ i j, ∀ r ∈ t i, r ∈ t j → i = j)
    (assigned : ∀ c, ∃ a : (A.filter fun x => cls x = c) → t c,
      Function.Injective a ∧ Function.Injective fun x => x.val ^ (a x).val.val.succ) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  choose row inj act using assigned
  let b (x : A) (c : C) (hc : cls x.val = c) :=
    (row c ⟨x.val,mem_filter.mpr ⟨x.property,hc⟩⟩).val
  let f (x : A) := b x (cls x.val) rfl
  have use (x : A) : f x ∈ t (cls x.val) := Subtype.property _
  have ff : Function.Injective f := by
    intro x y eq
    have h := disj _ _ _ (use x) (eq.symm ▸ use y)
    have q : b x (cls y.val) h = f y := by
      change b x (cls x.val) rfl = b y (cls y.val) rfl at eq
      unfold f
      exact (show b x (cls y.val) h = b x (cls x.val) rfl from
        (by generalize cls y.val = c at h ⊢; cases h; rfl)).trans eq
    exact Subtype.ext (congrArg (fun z : (A.filter fun w => cls w = cls y.val) => z.val) (inj _ (Subtype.ext q)))
  have af : Function.Injective (fun x : A => x.val ^ (f x).val.succ) := by
    intro x y eq
    have h := same x y ((preserve small x.val (f x)).symm.trans
      ((congrArg Subgroup.zpowers eq).trans (preserve small y.val (f y))))
    have q : b x (cls y.val) h = f x := by generalize cls y.val = c at h ⊢; cases h; rfl
    have e : x.val ^ (b x (cls y.val) h).val.succ = y.val ^ (f y).val.succ :=
      (congrArg (fun k : Fin A.card => x.val ^ k.val.succ) q).trans eq
    exact Subtype.ext (congrArg (fun z : (A.filter fun w => cls w = cls y.val) => z.val) (act _ e))
  let e : A ≃ Fin A.card := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ff,by simp⟩)
  refine ⟨fun k => (e.symm k).val,Subtype.val_injective.comp e.symm.injective,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact Subtype.property _
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp⟩
  · intro i j h
    apply e.symm.injective
    apply af
    change (e.symm i).val ^ (e (e.symm i)).val.succ =
      (e.symm j).val ^ (e (e.symm j)).val.succ
    simpa only [Equiv.apply_symm_apply] using h

/-- A finite Hall criterion for Sun's ordering problem. In a class of
generators of H, the useful number of rows in S is the number of
distinct residues of r^(2^|H|) modulo |H|, up to the class size. -/
theorem hall_order {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (hall : ∀ s : Finset (Fin A.card), s.card ≤ ∑ H : Subgroup G,
      min (A.filter fun x => Subgroup.zpowers x = H).card
        (s.image fun r => r.val.succ ^ (2 ^ Nat.card H) % Nat.card H).card) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  let b (H : Subgroup G) := (A.filter fun x => Subgroup.zpowers x = H).card
  let P (H : Subgroup G) (r : Fin A.card) := r.val.succ ^ (2 ^ Nat.card H) % Nat.card H
  have total : ∑ i, b i = Fintype.card (Fin A.card) := by
    rw [Fintype.card_fin]
    exact (card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
      (s := A) (t := univ) (fun _ _ => mem_univ _)).symm
  obtain ⟨t,size,sep,disj⟩ := allocate P b total hall
  apply assemble A small Subgroup.zpowers (fun _ _ h => h) t disj
  intro H
  let X := A.filter fun x => Subgroup.zpowers x = H
  let e : X ≃ (t H) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,size])
  have hit : Function.Injective (fun i : X => P H (e i).val) := by
    intro i j eq
    exact e.injective (Subtype.ext (sep H (e i).property (e j).property eq))
  obtain ⟨τ,hτ⟩ := class_match small (fun i : X => i.val) Subtype.val_injective H
    (fun i => (mem_filter.mp i.property).2) (fun i => (e i).val) hit
  exact ⟨fun i => e (τ i),e.injective.comp τ.injective,hτ⟩

/-- If each class can distinguish at least its size in every row
subset that covers it proportionally, the Hall inequalities follow.
In particular loss by a factor of two is affordable with no majority. -/
lemma hall_two {C R D : Type} [DecidableEq D] [Fintype C] [Fintype R]
    (P : C → R → D) (b : C → ℕ) (total : ∑ i, b i = Fintype.card R)
    (half : ∀ i, 2 * b i ≤ Fintype.card R + 1 ∨ b i ≤ (univ.image (P i)).card)
    (spread : ∀ i, 1 < b i → ∀ s : Finset R, s.card ≤ 2 * (s.image (P i)).card)
    (s : Finset R) : s.card ≤ ∑ i, min (b i) (s.image (P i)).card := by
  let T := univ.filter fun i => (s.image (P i)).card < b i
  let cost (i : C) := min (b i) (s.image (P i)).card
  have small (i : C) (hi : i ∈ T) : s.card ≤ 2 * cost i := by
    have h : (s.image (P i)).card < b i := (mem_filter.mp hi).2
    unfold cost
    rw [min_eq_right h.le]
    by_cases z : s = ∅
    · simp [z]
    have ne := card_pos.mpr ((nonempty_iff_ne_empty.mpr z).image (P i))
    exact spread i (by omega) s
  by_cases h : T.Nonempty
  · obtain ⟨i,hi⟩ := h
    by_cases other : ∃ j ∈ T, j ≠ i
    · obtain ⟨j,hj,ne⟩ := other
      have bound := Finset.sum_le_sum_of_subset (show ({i,j} : Finset C) ⊆ univ from subset_univ _)
        (f := cost)
      rw [sum_pair ne.symm] at bound
      exact (show s.card ≤ cost i + cost j from by
        have := small i hi
        have := small j hj
        omega).trans bound
    · have eq : ∀ j ∈ univ.erase i, cost j = b j := by
        intro j hj
        apply min_eq_left
        by_contra! h'
        exact other ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩,(mem_erase.mp hj).1⟩
      change s.card ≤ ∑ j, cost j
      rw [← add_sum_erase univ cost (mem_univ i),sum_congr rfl eq]
      rw [← add_sum_erase univ b (mem_univ i)] at total
      have := small i hi
      have := card_le_univ s
      change s.card ≤ cost i + ∑ j ∈ univ.erase i, b j
      rcases half i with few|full
      · omega
      have many : (s.image (P i)).card < b i := (mem_filter.mp hi).2
      have c : cost i = (s.image (P i)).card := min_eq_right many.le
      have extra : (univ.image (P i)).card ≤ (s.image (P i)).card +
          (Fintype.card R - s.card) := by
        have h' := card_union_le (s.image (P i)) ((univ \ s).image (P i))
        rw [← image_union,union_sdiff_of_subset (subset_univ s)] at h'
        apply h'.trans
        apply Nat.add_le_add_left
        apply card_image_le.trans
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
  · have eq (i : C) (_ : i ∈ univ) : cost i = b i := min_eq_left
      (le_of_not_gt (fun u => h ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩))
    change s.card ≤ ∑ j, cost j
    rw [sum_congr rfl eq,total]
    exact card_le_univ s

/-- A prime congruent to three modulo four gives two-point fibers.
Among positive rows smaller than the prime, the only possible collision
between distinct rows is a pair adding up to the prime. -/
lemma pair_sum {n m q : ℕ} (hq : q.Prime) (mod4 : q % 4 = 3)
    (dvd : q ∣ m) (large : n < q) (r t : Fin n)
    (h : r.val.succ ^ (2 ^ m) % m = t.val.succ ^ (2 ^ m) % m) :
    r = t ∨ r.val.succ + t.val.succ = q := by
  have : Fact q.Prime := ⟨hq⟩
  let a : ZMod q := r.val.succ
  let b : ZMod q := t.val.succ
  have an : a ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
    (show r.val.succ < q by omega) ((ZMod.natCast_eq_zero_iff _ q).mp e)
  have bn : b ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
    (show t.val.succ < q by omega) ((ZMod.natCast_eq_zero_iff _ q).mp e)
  have hp : a ^ (2 ^ m) = b ^ (2 ^ m) := by
    unfold a b
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd dvd h)
  let u := (a / b)^2
  have kill : u ^ (2 ^ m) = 1 := by
    unfold u
    rw [pow_right_comm,div_pow,hp,div_self (pow_ne_zero _ bn),one_pow]
  have kill' : u ^ ((q-1)/2) = 1 := by
    unfold u
    rw [← pow_mul,show 2 * ((q-1)/2) = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (div_ne_zero an bn)
  have cop : (2 ^ m).Coprime (orderOf u) :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (show (q-1)/2 % 2 = 1 by omega))).pow_left m)
      |>.coprime_dvd_right (orderOf_dvd_of_pow_eq_one kill')
  obtain ⟨d,hd⟩ := exists_pow_eq_self_of_coprime cop
  rw [kill,one_pow] at hd
  have sq : a ^ 2 = b ^ 2 := (div_eq_one_iff_eq (pow_ne_zero _ bn)).mp
    (by rw [← div_pow]; exact hd.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
  · have same := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff r.val.succ t.val.succ q).mp eq)
      (by omega) (by omega)
    exact .inl (Fin.ext (Nat.succ.inj same))
  · have d : q ∣ r.val.succ + t.val.succ := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add]
      exact eq_neg_iff_add_eq_zero.mp eq
    have ge := Nat.le_of_dvd (by omega) d
    have rem := Nat.dvd_sub d (dvd_refl q)
    by_cases z : r.val.succ + t.val.succ - q = 0
    · exact .inr (by omega)
    have := Nat.le_of_dvd (by omega) rem
    omega

lemma two_fibers {n m q : ℕ} (hq : q.Prime) (mod4 : q % 4 = 3)
    (dvd : q ∣ m) (large : n < q) (s : Finset (Fin n)) :
    s.card ≤ 2 * (s.image fun r => r.val.succ ^ (2 ^ m) % m).card := by
  let P (r : Fin n) := r.val.succ ^ (2 ^ m) % m
  let Q (r : Fin n) := (decide (2 * r.val.succ ≤ q), P r)
  have inj : Function.Injective Q := by
    intro i j eq
    obtain ⟨e,h⟩ := Prod.mk.inj eq
    rcases pair_sum hq mod4 dvd large i j h with same|sum
    · exact same
    simp only [decide_eq_decide] at e
    exact Fin.ext (by omega)
  have sub : s.image Q ⊆ (univ : Finset Bool) ×ˢ s.image P := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hr⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_bool] at h
  exact h

/-- If each nonsingleton class has a prime divisor of its order congruent
to three modulo four, Sun's problem holds whenever no class exceeds
half the inputs rounded up. The prime may depend on the class. -/
theorem balanced_order {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (half : ∀ H : Subgroup G, 2 * (A.filter fun x => Subgroup.zpowers x = H).card ≤ A.card+1)
    (primes : ∀ H : Subgroup G, 1 < (A.filter fun x => Subgroup.zpowers x = H).card →
      ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ Nat.card H) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  let b (H : Subgroup G) := (A.filter fun x => Subgroup.zpowers x = H).card
  let P (H : Subgroup G) (r : Fin A.card) := r.val.succ ^ (2 ^ Nat.card H) % Nat.card H
  have total : ∑ i, b i = Fintype.card (Fin A.card) := by
    rw [Fintype.card_fin]
    exact (card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
      (s := A) (t := univ) (fun _ _ => mem_univ _)).symm
  apply hall_order A small
  apply hall_two P b total (fun i => Or.inl (by rw [Fintype.card_fin]; exact half i))
  intro H large
  obtain ⟨q,hq,q3,dvd⟩ := primes H large
  have div : q ∣ Fintype.card G := Nat.card_eq_fintype_card (α := G) ▸
    dvd.trans H.card_subgroup_dvd_card
  have lt := Nat.minFac_le_of_dvd hq.two_le div
  exact two_fibers hq q3 dvd (by omega)

/-- A second unconditional family with no restriction on class sizes. -/
theorem large_order {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (primes : ∀ H : Subgroup G, 1 < (A.filter fun x => Subgroup.zpowers x = H).card →
      ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ Nat.card H ∧ 2*A.card < q) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  let b (H : Subgroup G) := (A.filter fun x => Subgroup.zpowers x = H).card
  let P (H : Subgroup G) (r : Fin A.card) := r.val.succ ^ (2 ^ Nat.card H) % Nat.card H
  have total : ∑ i, b i = A.card :=
    (card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
      (s := A) (t := univ) (fun _ _ => mem_univ _)).symm
  apply hall_order A small
  intro s
  by_cases z : s = ∅
  · simp [z]
  have e (H : Subgroup G) : min (b H) s.card ≤ min (b H) (s.image (P H)).card := by
    by_cases d : 1 < b H
    · obtain ⟨q,hq,q3,dvd,gt⟩ := primes H d
      have inj : Function.Injective (P H) := by
        intro i j eq
        rcases pair_sum hq q3 dvd (show A.card < q by omega) i j eq with same|sum
        · exact same
        · omega
      rw [card_image_of_injective _ inj]
    · have := card_pos.mpr ((nonempty_iff_ne_empty.mpr z).image (P H))
      omega
  apply le_trans _ (sum_le_sum (fun H _ => e H))
  by_cases full : ∃ H, s.card ≤ b H
  · obtain ⟨H,h⟩ := full
    have bound := single_le_sum (f := fun H => min (b H) s.card)
      (fun _ _ => Nat.zero_le _) (mem_univ H)
    rwa [min_eq_right h] at bound
  push Not at full
  have eq : ∀ H ∈ univ, min (b H) s.card = b H := fun H _ => min_eq_left (full H).le
  rw [sum_congr rfl eq,total]
  simpa using card_le_univ s

/-- An exponent representative for each selected element with respect
to a single generator chosen per cyclic subgroup. -/
lemma encode {G : Type} [Group G] [Finite G] :
    ∃ (g : Subgroup G → G) (x : G → ℕ), ∀ i : G,
      let H := Subgroup.zpowers i
      orderOf (g H) = Nat.card H ∧ (g H) ^ x i = i ∧ (x i).Coprime (Nat.card H) := by
  have rep (H : Subgroup G) : ∃ y : G, ∀ i, Subgroup.zpowers i = H → Subgroup.zpowers y = H := by
    by_cases h : ∃ i, Subgroup.zpowers i = H
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨1,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose g hg using rep
  have entry (i : G) : ∃ a : ℕ, let H := Subgroup.zpowers i
      orderOf (g H) = Nat.card H ∧ (g H) ^ a = i ∧ a.Coprime (Nat.card H) := by
    let H := Subgroup.zpowers i
    have same : Subgroup.zpowers (g H) = H := hg _ i rfl
    have eq : Nat.card H = orderOf (g H) :=
      (congrArg (fun L : Subgroup G => Nat.card L) same.symm).trans (Nat.card_zpowers _)
    obtain ⟨a,act,cop⟩ := gen_exp (g H) (fun _ : Unit => i) (fun _ => same.symm)
    exact ⟨a (),eq.symm,act (),eq.symm ▸ cop ()⟩
  choose x h using entry
  exact ⟨g,x,h⟩
lemma modulus_gap {G : Type} [Group G] [Fintype G] {n : ℕ}
    (small : n+1 < (Fintype.card G).minFac) (H : Subgroup G) :
    Nat.card H = 1 ∨ (1 < Nat.card H ∧ n+1 < (Nat.card H).minFac) := by
  by_cases e : Nat.card H = 1
  · exact .inl e
  have q := (Nat.minFac_prime e).two_le
  have dvd : (Nat.card H).minFac ∣ Fintype.card G :=
    Nat.card_eq_fintype_card (α := G) ▸ (Nat.minFac_dvd _).trans H.card_subgroup_dvd_card
  have := Nat.card_pos (α := H)
  exact .inr ⟨by omega,small.trans_le (Nat.minFac_le_of_dvd q dvd)⟩

lemma code_inj {G : Type} [Group G] (g : Subgroup G → G) (x : G → ℕ)
    (code : ∀ i : G, let H := Subgroup.zpowers i
      orderOf (g H) = Nat.card H ∧ (g H) ^ x i = i ∧ (x i).Coprime (Nat.card H))
    (H : Subgroup G) {i j : G} (hi : Subgroup.zpowers i = H)
    (hj : Subgroup.zpowers j = H) (eq : x i % Nat.card H = x j % Nat.card H) :
    i = j := by
  have ci := code i
  have cj := code j
  dsimp only at ci cj
  rw [hi] at ci
  rw [hj] at cj
  rw [← ci.2.1,← cj.2.1]
  apply pow_eq_pow_iff_modEq.mpr
  rw [ci.1]
  exact eq


/-- At the first possible modulus p = n+2 the inputs are all nonzero
residues except one, say z. Assign x to the row z/x - 1. The resulting
products z-x are distinct. -/
lemma endpoint {I : Type} [Fintype I] {p : ℕ} (hp : p.Prime)
    (size : Fintype.card I + 2 = p) (x : I → ℕ)
    (cx : ∀ i, (x i).Coprime p)
    (inj : Function.Injective (fun i => x i % p)) :
    ∃ e : I ≃ Fin (Fintype.card I),
      Function.Injective (fun i => x i * (e i).val.succ % p) := by
  have : Fact p.Prime := ⟨hp⟩
  let X (i : I) : ZMod p := x i
  have nz (i : I) : X i ≠ 0 := by
    intro h
    exact hp.coprime_iff_not_dvd.mp (cx i).symm ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have dist : Function.Injective X := fun _ _ h =>
    inj ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)
  have lt : (insert 0 (univ.image X)).card < (univ : Finset (ZMod p)).card := by
    apply (card_insert_le _ _).trans_lt
    rw [card_image_of_injective _ dist,card_univ,card_univ,ZMod.card]
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card lt
  have zn : z ≠ 0 := fun eq => hz (mem_insert.mpr (.inl eq))
  have missing (i : I) : z ≠ X i := fun eq =>
    hz (mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)))
  let T (i : I) := z / X i
  have range (i : I) : 2 ≤ (T i).val ∧ (T i).val < p := by
    have n0 : (T i).val ≠ 0 := fun eq =>
      div_ne_zero zn (nz i) ((ZMod.val_eq_zero _).mp eq)
    have n1 : (T i).val ≠ 1 := fun eq =>
      missing i ((div_eq_one_iff_eq (nz i)).mp (by
        change T i = 1
        exact (ZMod.natCast_zmod_val _).symm.trans (by rw [eq,Nat.cast_one])))
    exact ⟨by omega,ZMod.val_lt _⟩
  let r (i : I) : Fin (Fintype.card I) :=
    ⟨(T i).val - 2,by have := range i; omega⟩
  have r_inj : Function.Injective r := by
    intro i j eq
    have hi := range i
    have hj := range j
    have e := congrArg Fin.val eq
    dsimp [r] at e
    have same : T i = T j := ZMod.val_injective _ (by omega)
    apply dist
    exact inv_injective (mul_left_cancel₀ zn (by rw [← div_eq_mul_inv,← div_eq_mul_inv]; exact same))
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨r_inj,by simp⟩)
  have product (i : I) : (↑(x i * (e i).val.succ) : ZMod p) = z - X i := by
    have hi := range i
    have k : (e i).val.succ.succ = (T i).val := by
      change ((T i).val - 2).succ.succ = _
      omega
    have cast : (↑(e i).val.succ : ZMod p) = T i - 1 := by
      rw [eq_sub_iff_add_eq,← Nat.cast_succ,k,ZMod.natCast_zmod_val]
    rw [Nat.cast_mul,cast,mul_sub,mul_one]
    congr 1
    exact mul_div_cancel₀ z (nz i)
  refine ⟨e,?_⟩
  intro i j eq
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr eq
  rw [product,product] at h
  exact dist (sub_right_inj.mp h)

set_option maxHeartbeats 800000 in
/-- Counting form of the lopsided local lemma for four incident cliques.
Removing one clique enlarges the avoiding family by at most 4/3. To
bound the loss on reinsertion, an event of this clique need only pay
for removing its three other cliques. This gives 27/256. -/
lemma four_cliques {E Ω K : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq K] [Fintype K]
    (S : Finset E) (cover : E → Finset K) (evt : E → Ω → Prop)
    (P : ℕ) (pos : 0 < P) (four : ∀ e ∈ S, (cover e).card = 4)
    (D : ℕ) (degree : ∀ k, (S.filter fun e => k ∈ cover e).card ≤ D)
    (cap : 256 * D ≤ 27 * P ∨ Fintype.card K * D < 4 * P)
    (neg : ∀ e ∈ S, ∀ T ⊆ S, (∀ b ∈ T, ∀ k ∈ cover e, k ∉ cover b) →
      let U := univ.filter fun w => ∀ b ∈ T, ¬ evt b w
      P * (U.filter (evt e)).card ≤ U.card) :
    ∃ w, ∀ e ∈ S, ¬ evt e w := by
  suffices h : 256 * D ≤ 27 * P → ∃ w, ∀ e ∈ S, ¬ evt e w by
    rcases cap with big|few
    · exact h big
    have inc : 4 * S.card ≤ Fintype.card K * D := by
      have sum := sum_le_sum (s := univ) (fun k _ => degree k)
      simp only [card_filter] at sum
      rw [sum_comm] at sum
      simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at sum
      rw [sum_congr rfl four,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at sum
      rwa [mul_comm 4]
    have low := Nat.lt_of_mul_lt_mul_left (inc.trans_lt few)
    let bad (e : E) := univ.filter (evt e)
    have bnd (e) (he : e ∈ S) : P * (bad e).card ≤ Fintype.card Ω := by
      have a := neg e he ∅ (empty_subset _) (by simp)
      simpa [bad] using a
    have upper : P * (S.biUnion bad).card ≤ S.card * Fintype.card Ω := by
      apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
      rw [mul_sum]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum bnd
    have less := Nat.lt_of_mul_lt_mul_left (upper.trans_lt
      (Nat.mul_lt_mul_of_pos_right low Fintype.card_pos))
    obtain ⟨w,_,missing⟩ := exists_mem_notMem_of_card_lt_card (less.trans_eq card_univ.symm)
    exact ⟨w,fun e he bad => missing (mem_biUnion.mpr
      ⟨e,he,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)⟩
  intro capD
  let good (T : Finset E) := univ.filter fun w => ∀ b ∈ T, ¬ evt b w
  let drop (T : Finset E) (k : K) := T.filter fun e => k ∉ cover e
  have shrink (T : Finset E) (k : K) : drop T k ⊆ T := filter_subset _ _
  have estimate (T : Finset E) (ht : T ⊆ S) (k : K) :
      3 * (good (drop T k)).card ≤ 4 * (good T).card := by
    induction T using Finset.strongInductionOn generalizing k with
    | _ T ih =>
    let U := drop T k
    let V := T.filter fun e => k ∈ cover e
    by_cases same : drop T k = T
    · rw [same]
      omega
    have lt : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨shrink _ _,same⟩
    have rem (C : Finset K) :
        3 ^ C.card * (good (U.filter fun b => ∀ x ∈ C, x ∉ cover b)).card ≤
        4 ^ C.card * (good U).card := by
      induction C using Finset.induction_on with
      | empty => simp
      | @insert x C hx rec =>
        let W := U.filter fun b => ∀ y ∈ C, y ∉ cover b
        have sub : W ⊆ U := filter_subset _ _
        have step := ih W (Finset.ssubset_of_subset_of_ssubset sub lt)
          (sub.trans (lt.subset.trans ht)) x
        have eq : (U.filter fun b => ∀ y ∈ insert x C, y ∉ cover b) = drop W x := by
          ext b
          simp only [W,drop,mem_filter,forall_mem_insert]
          tauto
        rw [eq,card_insert_of_notMem hx,pow_succ,pow_succ]
        change 3 ^ C.card * (good W).card ≤ _ at rec
        calc
          _ = 3 ^ C.card * (3 * (good (drop W x)).card) := by ring
          _ ≤ 3 ^ C.card * (4 * (good W).card) := Nat.mul_le_mul_left _ step
          _ = 4 * (3 ^ C.card * (good W).card) := by ring
          _ ≤ 4 * (4 ^ C.card * (good U).card) := Nat.mul_le_mul_left _ rec
          _ = _ := by ring
    let bad (e : E) := (good U).filter (evt e)
    have loss (e : E) (he : e ∈ V) :
        27 * P * (bad e).card ≤ 64 * (good U).card := by
      obtain ⟨te,ke⟩ := mem_filter.mp he
      let C := (cover e).erase k
      let W := U.filter fun b => ∀ x ∈ C, x ∉ cover b
      have sz : C.card = 3 := by unfold C; rw [card_erase_of_mem ke,four _ (ht te)]
      have sub : W ⊆ U := filter_subset _ _
      have sep (b) (hb : b ∈ W) (x) (hx : x ∈ cover e) : x ∉ cover b := by
        by_cases eq : x = k
        · subst x
          exact (mem_filter.mp (sub hb)).2
        exact (mem_filter.mp hb).2 _ (mem_erase.mpr ⟨eq,hx⟩)
      have h := neg _ (ht te) W (sub.trans (lt.subset.trans ht)) sep
      have incl : bad e ⊆ (good W).filter (evt e) := by
        intro w hw
        obtain ⟨g,ev⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun b hb =>
          (mem_filter.mp g).2 b (sub hb)⟩,ev⟩
      have bound := rem C
      rw [sz] at bound
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 27
        ((Nat.mul_le_mul_left P (card_le_card incl)).trans h)).trans bound
    have incl : good U ⊆ good T ∪ V.biUnion bad := by
      intro w hw
      by_cases a : ∀ e ∈ T, ¬ evt e w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
      push Not at a
      obtain ⟨e,he,ev⟩ := a
      have ke : k ∈ cover e := by
        by_contra h
        exact (mem_filter.mp hw).2 e (mem_filter.mpr ⟨he,h⟩) ev
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨e,mem_filter.mpr ⟨he,ke⟩,mem_filter.mpr ⟨hw,ev⟩⟩)
    have ub := (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    have vs : 256 * V.card ≤ 27 * P :=
      (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ ht))).trans ((Nat.mul_le_mul_left _ (degree k)).trans capD)
    have sum : 27 * P * (∑ e ∈ V, (bad e).card) ≤ V.card * (64 * (good U).card) := by
      rw [mul_sum]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum loss
    change 3 * (good U).card ≤ 4 * (good T).card
    apply Nat.le_of_mul_le_mul_left (c := 27 * P) _ (by omega)
    linarith only [Nat.mul_le_mul_left (27 * P) ub,sum,Nat.mul_le_mul_right (good U).card vs]
  have positive (T : Finset E) (ht : T ⊆ S) : 0 < (good T).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|⟨e,he⟩
    · simp [good,h,Fintype.card_pos]
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (cover e).card by rw [four _ (ht he)]; decide)
    have lt : drop T k ⊂ T := ⟨shrink _ _,fun rev => (mem_filter.mp (rev he)).2 hk⟩
    have low := ih _ lt (lt.subset.trans ht)
    have high := estimate T ht k
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (positive S Subset.rfl)
  exact ⟨w,(mem_filter.mp hw).2⟩

/-- Assign r,t to u,v and leave any other point fixed unless
its new position is r or t. -/
lemma route_two {J : Type} (r t u v : J) (ht : r ≠ t) (hv : u ≠ v) :
    ∃ φ : Equiv.Perm J, φ r = u ∧ φ t = v ∧
      ∀ w, w ≠ r → w ≠ t → φ w ≠ r → φ w ≠ t → φ w = w := by
  let a := Equiv.swap r u
  have ar : a r = u := Equiv.swap_apply_left _ _
  refine ⟨(Equiv.swap (a t) v) * a,?_,?_,?_⟩
  · have h : u ≠ a t := ar ▸ a.injective.ne ht
    simp only [Equiv.Perm.mul_apply,ar,Equiv.swap_apply_of_ne_of_ne h hv]
  · simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  intro w wr wt
  have ne := a.injective.ne wt
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_def,ne,if_false]
  unfold a
  simp only [Equiv.swap_apply_def]
  grind

/-- A two-cell event, conditioned on avoiding a family of events
in disjoint rows and columns. Switching gives the required inequality
without conditional probabilities or positivity hypotheses. -/
lemma switch_two {I J : Type} [Fintype I] [Fintype J] (i j : I) (r t : J)
    (hr : r ≠ t) (T : Finset (Finset (I × J)))
    (sep : ∀ b ∈ T, ∀ p ∈ b, p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ r ∧ p.2 ≠ t) :
    let evt := fun (e : Finset (I × J)) (σ : I ≃ J) => ∀ p ∈ e, σ p.1 = p.2
    let U := univ.filter fun (σ : I ≃ J) => ∀ b ∈ T, ¬ evt b σ
    Fintype.card J * (Fintype.card J - 1) *
      (U.filter (evt {(i,r),(j,t)})).card ≤ U.card := by
  intro evt U
  let V := U.filter (evt {(i,r),(j,t)})
  let D := (univ : Finset J).offDiag
  choose φ a b c using fun z : D => route_two r t z.val.1 z.val.2 hr
    (mem_offDiag.mp z.property).2.2
  have at_i (σ : V) : σ.val i = r := (mem_filter.mp σ.property).2 (i,r) (by simp)
  have at_j (σ : V) : σ.val j = t := (mem_filter.mp σ.property).2 (j,t) (by simp)
  have maps (z : D) (σ : V) : σ.val.trans (φ z) ∈ U := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro e he ho
    apply (mem_filter.mp (mem_filter.mp σ.property).1).2 e he
    intro p hp
    obtain ⟨x,y,u,v⟩ := sep e he p hp
    have x' : σ.val p.1 ≠ r := (at_i σ) ▸ σ.val.injective.ne x
    have y' : σ.val p.1 ≠ t := (at_j σ) ▸ σ.val.injective.ne y
    have eq : φ z (σ.val p.1) = p.2 := ho p hp
    exact (c z _ x' y' (eq ▸ u) (eq ▸ v)).symm.trans eq
  let f (x : D × V) : U := ⟨x.2.val.trans (φ x.1),maps _ _⟩
  have inj : Function.Injective f := by
    rintro ⟨z,σ⟩ ⟨w,τ⟩ eq
    have app (p : I) : φ z (σ.val p) = φ w (τ.val p) :=
      congrArg (fun s : U => s.val p) eq
    have same : z = w := by
      apply Subtype.ext
      apply Prod.ext
      · simpa only [at_i,a] using app i
      · simpa only [at_j,b] using app j
    subst w
    have id : σ = τ := Subtype.ext (Equiv.ext fun p => (φ z).injective (app p))
    rw [id]
  have cnt := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_coe,D,offDiag_card,card_univ] at cnt
  rw [Nat.mul_sub,Nat.mul_one]
  exact cnt

set_option maxHeartbeats 800000 in
/-- Latin transversals with a per-cell conflict bound. Entries in
the same row or column need not be counted as conflicts. The
constant is from Bissacot, Fernández, Procacci and Scoppola. -/
theorem latin {I J X : Type} [Fintype I] [Fintype J] (σ₀ : I ≃ J) (T : I → J → X)
    (m : ℕ) (size : 256 * m ≤ 27 * (Fintype.card J - 1) ∨
      m ≤ 1 ∧ 3 ≤ Fintype.card J)
    (count : ∀ i r, (univ.filter fun p : I × J =>
      i ≠ p.1 ∧ r ≠ p.2 ∧ T i r = T p.1 p.2).card ≤ m) :
    ∃ σ : I ≃ J, Function.Injective (fun i => T i (σ i)) := by
  by_cases small : Fintype.card J ≤ 1
  · have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp small
    exact ⟨σ₀,fun _ _ _ => σ₀.injective (Subsingleton.elim _ _)⟩
  let n := Fintype.card J
  let P := n * (n - 1)
  have pos : 0 < P := Nat.mul_pos (by unfold n; omega) (by unfold n; omega)
  let F (p : I × J) := univ.filter fun q : I × J =>
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ T p.1 p.2 = T q.1 q.2
  let pairs (p : I × J) := (F p).image fun q => ({p,q} : Finset (I × J))
  let S := univ.biUnion pairs
  let cov (e : Finset (I × J)) : Finset (I ⊕ J) :=
    e.image (fun p => Sum.inl p.1) ∪ e.image (fun p => Sum.inr p.2)
  let evt (e : Finset (I × J)) (σ : I ≃ J) := ∀ p ∈ e, σ p.1 = p.2
  have spec (e) (he : e ∈ S) : ∃ i j r t, i ≠ j ∧ r ≠ t ∧ T i r = T j t ∧
      e = {(i,r),(j,t)} := by
    obtain ⟨⟨i,r⟩,_,h⟩ := mem_biUnion.mp he
    obtain ⟨⟨j,t⟩,hq,eq⟩ := mem_image.mp h
    exact ⟨i,j,r,t,(mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2.1,
      (mem_filter.mp hq).2.2.2,eq.symm⟩
  have pair (i j : I) (r t : J) :
      cov {(i,r),(j,t)} = {Sum.inl i,Sum.inl j,Sum.inr r,Sum.inr t} := by
    ext k
    simp [cov]
    tauto
  have four (e) (he : e ∈ S) : (cov e).card = 4 := by
    obtain ⟨i,j,r,t,ne,diff,_,rfl⟩ := spec e he
    rw [pair,card_insert_of_notMem (by simp [ne]),card_insert_of_notMem (by simp),
      card_pair (by simp [diff])]
  let lane : (I ⊕ J) → Finset (I × J) :=
    Sum.elim (fun i => univ.image fun r => (i,r)) (fun r => univ.image fun i => (i,r))
  have card (k) : (lane k).card ≤ n := by
    cases k with
    | inl i => exact card_image_le.trans card_univ.le
    | inr r => exact card_image_le.trans (card_univ.trans (Fintype.card_congr σ₀)).le
  have mem (p : I × J) (k) : p ∈ lane k ↔ k = Sum.inl p.1 ∨ k = Sum.inr p.2 := by
    rcases p with ⟨i,r⟩
    cases k <;> simp [lane]
  have degree (k) : (S.filter fun e => k ∈ cov e).card ≤ n*m := by
    have sub : (S.filter fun e => k ∈ cov e) ⊆ (lane k).biUnion pairs := by
      intro e he
      obtain ⟨a,b⟩ := mem_filter.mp he
      obtain ⟨i,j,r,t,ne,diff,eq,rfl⟩ := spec _ a
      rw [pair] at b
      simp only [mem_insert,mem_singleton] at b
      have h : (i,r) ∈ lane k ∨ (j,t) ∈ lane k := by
        rw [mem,mem]
        tauto
      rcases h with h|h
      · exact mem_biUnion.mpr ⟨_,h,mem_image.mpr
          ⟨(j,t),mem_filter.mpr ⟨mem_univ _,ne,diff,eq⟩,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨(i,r),
          mem_filter.mpr ⟨mem_univ _,ne.symm,diff.symm,eq.symm⟩,by simp [pair_comm]⟩⟩
    have num (p : I × J) (_ : p ∈ lane k) : (pairs p).card ≤ m :=
      card_image_le.trans (count p.1 p.2)
    have a := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum num)
    rw [sum_const,smul_eq_mul] at a
    exact a.trans (Nat.mul_le_mul_right _ (card k))
  have cap : 256 * (n*m) ≤ 27 * P ∨ Fintype.card (I ⊕ J) * (n*m) < 4 * P := by
    rcases size with h|⟨h,three⟩
    · left
      unfold P
      linarith only [Nat.mul_le_mul_left n (show 256 * m ≤ 27 * (n-1) from h)]
    · right
      rw [Fintype.card_sum,Fintype.card_congr σ₀]
      change (n+n) * (n*m) < 4 * (n*(n-1))
      have l : (n+n)*m < 4*(n-1) := by
        have : 3 ≤ n := three
        have e := Nat.mul_le_mul_left (n+n) h
        omega
      linarith only [Nat.mul_lt_mul_of_pos_left l (show 0 < n by unfold n; omega)]
  have : Nonempty (I ≃ J) := ⟨σ₀⟩
  suffices h : ∃ σ, ∀ e ∈ S, ¬ evt e σ by
    obtain ⟨σ,good⟩ := h
    refine ⟨σ,fun i j eq => ?_⟩
    by_contra ne
    apply good {(i,σ i),(j,σ j)}
    · exact mem_biUnion.mpr ⟨(i,σ i),mem_univ _,mem_image.mpr
        ⟨(j,σ j),mem_filter.mpr ⟨mem_univ _,ne,σ.injective.ne ne,eq⟩,rfl⟩⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> rfl
  apply four_cliques S cov evt P pos four _ degree cap
  intro e he W _ sep
  obtain ⟨i,j,r,t,ne,diff,_,rfl⟩ := spec _ he
  have sep' : ∀ b ∈ W, ∀ p ∈ b, p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ r ∧ p.2 ≠ t := by
    intro b hb p hp
    have v := sep b hb
    rw [pair] at v
    have a : Sum.inl p.1 ∈ cov b := mem_union_left _ (mem_image_of_mem _ hp)
    have c : Sum.inr p.2 ∈ cov b := mem_union_right _ (mem_image_of_mem _ hp)
    exact ⟨fun h => v _ (by simp [h]) a,fun h => v _ (by simp [h]) a,
      fun h => v _ (by simp [h]) c,fun h => v _ (by simp [h]) c⟩
  convert switch_two i j r t diff W sep' using 1
  simp only [evt,P,n]

/-- Each power-table cell has at most b−1 conflicts, where b inputs
generate its cyclic subgroup. This works for arbitrary finite groups
and makes no congruence assumptions on prime divisors. -/
theorem sparse_order {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (m : ℕ) (size : 256 * m ≤ 27 * (A.card - 1) ∨ m ≤ 1 ∧ 3 ≤ A.card)
    (sparse : ∀ H : Subgroup G, (A.filter fun x => Subgroup.zpowers x = H).card - 1 ≤ m) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  let T (i : A) (r : Fin A.card) := i.val ^ (r.val + 1)
  have bound : 256 * m ≤ 27 * (Fintype.card (Fin A.card) - 1) ∨
      m ≤ 1 ∧ 3 ≤ Fintype.card (Fin A.card) := by simpa only [Fintype.card_fin] using size
  have count (i : A) (r : Fin A.card) : (univ.filter fun p : A × Fin A.card =>
      i ≠ p.1 ∧ r ≠ p.2 ∧ T i r = T p.1 p.2).card ≤ m := by
    let C := univ.filter fun p : A × Fin A.card =>
      i ≠ p.1 ∧ r ≠ p.2 ∧ T i r = T p.1 p.2
    let H := Subgroup.zpowers i.val
    let B := A.filter fun x => Subgroup.zpowers x = H
    have same (p) (hp : p ∈ C) : Subgroup.zpowers p.1.val = H :=
      (preserve small p.1.val p.2).symm.trans
        ((congrArg Subgroup.zpowers (mem_filter.mp hp).2.2.2.symm).trans
          (preserve small i.val r))
    have cnt : C.card ≤ (B.erase i.val).card := by
      apply card_le_card_of_injOn fun p : A × Fin A.card => p.1.val
      · intro p hp
        exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hp).2.1 (Subtype.ext eq.symm),
          mem_filter.mpr ⟨p.1.property,same p hp⟩⟩
      rintro ⟨x,u⟩ hx ⟨y,v⟩ hy eq
      have e : x = y := Subtype.ext eq
      subst y
      have nontriv : x.val ≠ 1 := by
        intro h
        have zero : H = ⊥ := (same _ hx).symm.trans (Subgroup.zpowers_eq_bot.mpr h)
        exact (mem_filter.mp hx).2.1 (Subtype.ext ((Subgroup.zpowers_eq_bot.mp zero).trans h.symm))
      have pos := orderOf_pos x.val
      have ne := mt orderOf_eq_one_iff.mp nontriv
      have le := Nat.minFac_le_of_dvd (show 2 ≤ orderOf x.val by omega)
        (orderOf_dvd_card (x := x.val))
      have pow : x.val ^ (u.val+1) = x.val ^ (v.val+1) :=
        (mem_filter.mp hx).2.2.2.symm.trans (mem_filter.mp hy).2.2.2
      have e := (pow_eq_pow_iff_modEq.mp pow).eq_of_lt_of_lt (by omega) (by omega)
      exact Prod.ext rfl (Fin.ext (Nat.succ.inj e))
    rw [card_erase_of_mem (show i.val ∈ B from mem_filter.mpr ⟨i.property,rfl⟩)] at cnt
    exact cnt.trans (sparse H)
  obtain ⟨σ,inj⟩ := latin A.equivFin T m bound (by
    intro i r
    convert count i r using 2
    ext p
    simp)
  refine ⟨fun k => (σ.symm k).val,Subtype.val_injective.comp σ.symm.injective,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact Subtype.property _
    · intro hx
      exact ⟨σ ⟨x,hx⟩,by simp⟩
  · intro i j eq
    apply σ.symm.injective
    apply inj
    simpa only [T,Equiv.apply_symm_apply] using eq

set_option maxHeartbeats 600000 in
/-- Assign rows greedily outside a reserve. When the set is nonempty,
the first assigned row can be prescribed. Each earlier input in the
same cyclic class can forbid at most one additional row. -/
lemma greedy {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (R : Finset (Fin A.card)) (z : Fin A.card) (hz : z ∉ R)
    (D : Finset G) (sub : D ⊆ A)
    (space : ∀ x ∈ D, D.card + R.card +
      (A.filter fun y => Subgroup.zpowers y = Subgroup.zpowers x).card ≤ A.card+1) :
    ∃ f : G → Fin A.card, Set.InjOn f ↑D ∧
      Set.InjOn (fun x => x ^ (f x).val.succ) ↑D ∧
      (∀ x ∈ D, f x ∉ R) ∧ (D.Nonempty → z ∈ D.image f) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => z,by simp⟩
  | @insert x D hx ih =>
    rcases D.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => z,by simp [hz]⟩
    have dsub := (insert_subset_iff.mp sub).2
    have s (y) (hy : y ∈ D) := space y (mem_insert_of_mem hy)
    simp only [card_insert_of_notMem hx] at s
    obtain ⟨f,inj,pow,free,hit⟩ := ih dsub fun y hy => by have := s y hy; omega
    let C := A.filter fun y => Subgroup.zpowers y = Subgroup.zpowers x
    let B := univ.filter fun r : Fin A.card => ∃ y ∈ D, x ^ r.val.succ = y ^ (f y).val.succ
    have get (r : B) : ∃ y ∈ D, x ^ r.val.val.succ = y ^ (f y).val.succ :=
      (mem_filter.mp r.property).2
    choose peer mem eq using get
    have cl (r : B) : Subgroup.zpowers (peer r) = Subgroup.zpowers x :=
      (preserve small (peer r) (f (peer r))).symm.trans
        ((congrArg Subgroup.zpowers (eq r).symm).trans (preserve small x r.val))
    let j (r : B) : (C.erase x) := ⟨peer r,mem_erase.mpr
      ⟨fun e => hx (e ▸ mem r),mem_filter.mpr ⟨dsub (mem r),cl r⟩⟩⟩
    have injj : Function.Injective j := by
      intro r t h
      have id : peer r = peer t := congrArg Subtype.val h
      have nz : x ≠ 1 := by
        intro h
        have o := Subgroup.zpowers_eq_bot.mp ((cl r).trans (Subgroup.zpowers_eq_bot.mpr h))
        exact hx ((o.trans h.symm) ▸ mem r)
      have pos := orderOf_pos x
      have ne := mt orderOf_eq_one_iff.mp nz
      have le := Nat.minFac_le_of_dvd (show 2 ≤ orderOf x by omega) (orderOf_dvd_card (x := x))
      have same : x ^ r.val.val.succ = x ^ t.val.val.succ := by rw [eq r,eq t,id]
      have e := (pow_eq_pow_iff_modEq.mp same).eq_of_lt_of_lt (by omega) (by omega)
      exact Subtype.ext (Fin.ext (Nat.succ.inj e))
    have upper := card_le_card_of_injective injj
    have xc : x ∈ C := mem_filter.mpr ⟨sub (mem_insert_self _ _),rfl⟩
    rw [card_erase_of_mem xc] at upper
    have avail : (R ∪ D.image f ∪ B).card < (univ : Finset (Fin A.card)).card := by
      have pc := card_pos.mpr (show C.Nonempty from ⟨x,xc⟩)
      have n := space x (mem_insert_self _ _)
      rw [card_insert_of_notMem hx] at n
      change D.card+1 + R.card + C.card ≤ A.card+1 at n
      have u := card_union_le R (D.image f)
      have v := card_union_le (R ∪ D.image f) B
      have w : (D.image f).card ≤ D.card := card_image_le
      rw [card_univ,Fintype.card_fin]
      omega
    obtain ⟨r,_,fresh⟩ := exists_mem_notMem_of_card_lt_card avail
    simp only [mem_union,not_or] at fresh
    let g (y : G) := if y = x then r else f y
    have keep {y} (hy : y ∈ D) : g y = f y := if_neg (show y ≠ x from fun e => hx (e ▸ hy))
    have gx : g x = r := if_pos rfl
    refine ⟨g,?_,?_,?_,?_⟩
    · rw [coe_insert,Set.injOn_insert (show x ∉ (D : Set G) from hx)]
      refine ⟨inj.congr (fun _ hy => (keep hy).symm),?_⟩
      rintro ⟨y,hy,h⟩
      rw [keep hy,gx] at h
      exact fresh.1.2 (mem_image.mpr ⟨y,hy,h⟩)
    · rw [coe_insert,Set.injOn_insert (show x ∉ (D : Set G) from hx)]
      refine ⟨pow.congr (fun y hy => by rw [keep hy]),?_⟩
      rintro ⟨y,hy,h⟩
      simp only [keep hy,gx] at h
      exact fresh.2 (mem_filter.mpr ⟨mem_univ _,y,hy,h.symm⟩)
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · rw [gx]
        exact fresh.1.1
      · rw [keep h]
        exact free _ h
    · intro _
      obtain ⟨y,hy,w⟩ := mem_image.mp (hit ne)
      exact mem_image.mpr ⟨y,mem_insert_of_mem hy,(keep hy).trans w⟩

/-- Insert a solved block in a partial assignment. -/
lemma splice {G : Type} [Group G] [Fintype G] (A B : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (block : ∀ x ∈ A, ∀ y ∈ B, Subgroup.zpowers x = Subgroup.zpowers y → x ∈ B)
    (D : Finset G) (da : D ⊆ A) (db : Disjoint D B)
    (f : G → Fin A.card) (inj : Set.InjOn f ↑D)
    (pow : Set.InjOn (fun x => x ^ (f x).val.succ) ↑D)
    (R : Finset (Fin A.card)) (free : Disjoint R (D.image f))
    (sol : ∃ e : B ≃ R, Function.Injective (fun i => i.val ^ (e i).val.val.succ)) :
    ∃ h : G → Fin A.card, Set.InjOn h ↑(D ∪ B) ∧
      Set.InjOn (fun x => x ^ (h x).val.succ) ↑(D ∪ B) ∧
      (D ∪ B).image h ⊆ D.image f ∪ R := by
  obtain ⟨e,p⟩ := sol
  let h (x : G) := if a : x ∈ B then (e ⟨x,a⟩).val else f x
  have left {x} (hx : x ∈ D) : h x = f x := dif_neg (Finset.disjoint_left.mp db hx)
  have right {y} (hy : y ∈ B) : h y = (e ⟨y,hy⟩).val := dif_pos hy
  have dj : Disjoint (D : Set G) (B : Set G) := by simpa
  refine ⟨h,?_,?_,?_⟩
  · rw [coe_union,Set.injOn_union dj]
    refine ⟨inj.congr (fun _ hx => (left hx).symm),?_,?_⟩
    · intro x hx y hy eq
      rw [right hx,right hy] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    intro x hx y hy eq
    rw [left hx,right hy] at eq
    exact Finset.disjoint_left.mp free (e ⟨y,hy⟩).property (mem_image.mpr ⟨x,hx,eq⟩)
  · rw [coe_union,Set.injOn_union dj]
    refine ⟨pow.congr (fun _ hx => by rw [left hx]),?_,?_⟩
    · intro x hx y hy eq
      simp only [right hx,right hy] at eq
      exact congrArg Subtype.val (p (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) eq)
    intro x hx y hy eq
    have same := (preserve small _ (h x)).symm.trans
      ((congrArg Subgroup.zpowers eq).trans (preserve small _ (h y)))
    exact Finset.disjoint_left.mp db hx (block x (da hx) y hy same)
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  rcases mem_union.mp hx with a|b
  · exact mem_union_left _ (mem_image.mpr ⟨x,a,(left a).symm⟩)
  · rw [right b]
    exact mem_union_right _ (Subtype.property _)

lemma conclude {G : Type} [Group G] (A : Finset G) (D : Finset G) (full : D = A)
    (f : G → Fin A.card) (inj : Set.InjOn f ↑D)
    (pow : Set.InjOn (fun x => x ^ (f x).val.succ) ↑D) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  subst D
  let e : A ≃ Fin A.card := Equiv.ofBijective (fun x => f x.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => Subtype.ext (inj x.property y.property h),by simp⟩)
  refine ⟨fun k => (e.symm k).val,Subtype.val_injective.comp e.symm.injective,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact Subtype.property _
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp⟩
  · intro i j eq
    apply e.symm.injective
    apply Subtype.ext
    apply pow (e.symm i).property (e.symm j).property
    change (e.symm i).val ^ (e (e.symm i)).val.succ =
      (e.symm j).val ^ (e (e.symm j)).val.succ
    simpa only [Equiv.apply_symm_apply] using eq

/-- Reserve one, three, six for one large class and two, four for
another. Their row sets cannot be multiplicative cosets, since
6/3 is missing from the first and 2²/4 from the second. -/
lemma reserve_two {n k : ℕ} (four : 4 ≤ k) (enough : k+k ≤ n) :
    ∃ R : Finset (Fin n), R.card ≤ 5 ∧ ∃ z : Fin n, z ∉ R ∧
    ∀ U : Finset (Fin n), R ⊆ U → U.card = k+k →
      ∃ P : Finset (Fin n), P ⊆ U ∧ P.card = k ∧
        let L := fun s => ∃ i ∈ P, i.val.succ = s
        let M := fun s => ∃ i ∈ U \ P, i.val.succ = s
        (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∧ (M 2 ∧ M 4 ∧ ¬ M 1) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let e : Fin n := ⟨4,by omega⟩
  let f : Fin n := ⟨5,by omega⟩
  let X : Finset (Fin n) := {a,c,f}
  let Y : Finset (Fin n) := {b,d}
  have xsize : X.card ≤ 3 := by
    unfold X
    rw [card_insert_of_notMem (by simp [a,c,f]),card_pair (by simp [c,f])]
  have ysize : Y.card = 2 := card_pair (by simp [b,d])
  have dis : Disjoint X Y := by simp [X,Y,a,b,c,d,f]
  refine ⟨X ∪ Y,(card_union_le _ _).trans (by omega),e,by simp [X,Y,a,b,c,d,e,f],?_⟩
  intro U sub sz
  obtain ⟨sx,sy⟩ := union_subset_iff.mp sub
  have sup : X ⊆ U \ Y := fun _ h => mem_sdiff.mpr ⟨sx h,Finset.disjoint_left.mp dis h⟩
  obtain ⟨P,sp,ps,card⟩ := exists_subsuperset_card_eq sup (show X.card ≤ k by omega)
    (by rw [card_sdiff_of_subset sy]; omega)
  have q : Y ⊆ U \ P := fun y hy => mem_sdiff.mpr
    ⟨sy hy,fun h => (mem_sdiff.mp (ps h)).2 hy⟩
  have ap : a ∈ P := sp (by simp [X])
  have bq : b ∈ U \ P := q (by simp [Y])
  refine ⟨P,ps.trans sdiff_subset,card,⟨⟨a,ap,rfl⟩,⟨c,sp (by simp [X]),rfl⟩,
    ⟨f,sp (by simp [X]),rfl⟩,?_⟩,⟨b,bq,rfl⟩,⟨d,q (by simp [Y]),rfl⟩,?_⟩
  · rintro ⟨r,hr,h⟩
    exact (mem_sdiff.mp bq).2 ((show r = b from Fin.ext (by simp [b]; omega)) ▸ hr)
  · rintro ⟨r,hr,h⟩
    exact (mem_sdiff.mp hr).2 ((show a = r from Fin.ext (by simp [a]; omega)) ▸ ap)

lemma reserve_tie {n k : ℕ} (three : 3 ≤ k) (enough : k+k ≤ n) :
    ∃ R : Finset (Fin n), R.card ≤ k+1 ∧ ∃ z : Fin n, z ∉ R ∧
    ∀ U : Finset (Fin n), R ⊆ U → U.card = k+k →
      ∃ P : Finset (Fin n), P ⊆ U ∧ P.card = k ∧
        (4 ≤ k →
        let L := fun s => ∃ i ∈ P, i.val.succ = s
        let M := fun s => ∃ i ∈ U \ P, i.val.succ = s
        (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∧ (M 2 ∧ M 4 ∧ ¬ M 1)) := by
  by_cases h : 4 ≤ k
  · obtain ⟨R,size,z,out,split⟩ := reserve_two h enough
    refine ⟨R,by omega,z,out,fun U sub sz => ?_⟩
    obtain ⟨P,s,t,u⟩ := split U sub sz
    exact ⟨P,s,t,fun _ => u⟩
  refine ⟨∅,by simp,⟨0,by omega⟩,by simp,fun U _ sz => ?_⟩
  obtain ⟨P,s,t⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  exact ⟨P,s,t,fun hk => (h hk).elim⟩

set_option maxHeartbeats 1200000 in
/-- Only maximum-size classes require a matching theorem. If unique,
leave this class the rows one and two, forcing four elsewhere. If
there is a tie, solve two largest classes with separate witnesses. -/
lemma pivot {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (solve : ∀ H : Subgroup G, ∀ R : Finset (Fin A.card),
      let B := A.filter fun x => Subgroup.zpowers x = H
      let k := B.card
      let L := fun s => ∃ i ∈ R, i.val.succ = s
      R.card = k → 2 ≤ k → 27 * (A.card - 1) < 256 * (k - 1) →
      (k = A.card ∨ (3 ≤ k ∧ k < A.card ∧ (4 ≤ k →
        (L 1 ∧ L 2 ∧ ¬ L 4) ∨ (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∨ (L 2 ∧ L 4 ∧ ¬ L 1)))) →
      ∃ e : B ≃ R, Function.Injective fun i => i.val ^ (e i).val.val.succ) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  let B (H : Subgroup G) := A.filter fun x => Subgroup.zpowers x = H
  have sub (H) : B H ⊆ A := filter_subset _ _
  have cls (H) (x) (hx : x ∈ B H) : Subgroup.zpowers x = H := (mem_filter.mp hx).2
  have block (H) (x) (hx : x ∈ A) (y) (hy : y ∈ B H)
      (eq : Subgroup.zpowers x = Subgroup.zpowers y) : x ∈ B H :=
    mem_filter.mpr ⟨hx,eq.trans (cls H y hy)⟩
  obtain ⟨H,_,max⟩ := exists_max_image univ (fun H => (B H).card) univ_nonempty
  let k := (B H).card
  have mx (K) : (B K).card ≤ k := max K (mem_univ _)
  have cap : k ≤ A.card := card_le_card (sub _)
  by_cases easy : 256 * (k-1) ≤ 27 * (A.card-1) ∨ k-1 ≤ 1 ∧ 3 ≤ A.card
  · exact sparse_order A small _ easy fun K => Nat.sub_le_sub_right (mx K) _
  have dense : 27 * (A.card-1) < 256 * (k-1) := by omega
  have two : 2 ≤ k := by omega
  by_cases full : k = A.card
  · have eq := eq_of_subset_of_card_le (sub H) full.ge
    have sol := solve H univ (by rw [card_univ,Fintype.card_fin]; exact full.symm)
      two dense (.inl full)
    let f : G → Fin A.card := fun _ => ⟨0,by omega⟩
    obtain ⟨h,inj,pow,_⟩ := splice A (B H) small (block H) ∅ (empty_subset _)
      (by simp) f (by simp) (by simp) univ (by simp) sol
    exact conclude A _ (by rw [empty_union,eq]) h inj pow
  have three : 3 ≤ k := by omega
  have lt : k < A.card := by omega
  by_cases tie : ∃ K, K ≠ H ∧ (B K).card = k
  · obtain ⟨K,ne,sz⟩ := tie
    have dis : Disjoint (B H) (B K) := Finset.disjoint_left.mpr
      (fun x a b => ne ((cls K x b).symm.trans (cls H x a)))
    let D := A \ (B H ∪ B K)
    have size : (B H ∪ B K).card = k+k := by rw [card_union_of_disjoint dis,sz]
    have sum : D.card + (k+k) = A.card := size ▸
      card_sdiff_add_card_eq_card (union_subset (sub H) (sub K))
    obtain ⟨R,rc,z,hz,split⟩ := reserve_tie three (show k+k ≤ A.card by omega)
    obtain ⟨f,inj,pow,free,_⟩ := greedy A small R z hz D sdiff_subset
      (fun x _ => by have h := mx (Subgroup.zpowers x); change _ + (B _).card ≤ _; omega)
    let U := univ \ D.image f
    have uc : U.card = k+k := by
      unfold U
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_iff.mpr inj]
      omega
    have sup : R ⊆ U := by
      intro r hr
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact free x hx hr
    obtain ⟨P,ps,pc,shape⟩ := split U sup uc
    let Q := U \ P
    have qc : Q.card = (B K).card := by
      unfold Q
      rw [card_sdiff_of_subset ps,uc,pc,sz]
      omega
    have first := solve H P pc two dense (.inr ⟨three,lt,fun h => .inr (.inl (shape h).1)⟩)
    have second := solve K Q qc (sz.symm ▸ two)
      (by change _ < 256*((B K).card-1); rw [sz]; exact dense)
      (.inr ⟨by change 3 ≤ (B K).card; omega,by change (B K).card < _; omega,
        fun h => .inr (.inr (shape (sz ▸ h)).2)⟩)
    have db : Disjoint D (B H) := Finset.disjoint_left.mpr
      (fun _ d h => (mem_sdiff.mp d).2 (mem_union_left _ h))
    have pf : Disjoint P (D.image f) := Finset.disjoint_left.mpr
      (fun _ p => (mem_sdiff.mp (ps p)).2)
    obtain ⟨g,ig,pg,rg⟩ := splice A (B H) small (block H) D sdiff_subset db f inj pow P pf first
    have dk : Disjoint (D ∪ B H) (B K) := disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr (fun _ d h => (mem_sdiff.mp d).2 (mem_union_right _ h)),dis⟩
    have qf : Disjoint Q ((D ∪ B H).image g) := by
      apply Finset.disjoint_left.mpr
      intro r hr h
      obtain ⟨a,b⟩ := mem_sdiff.mp hr
      exact (mem_union.mp (rg h)).elim (mem_sdiff.mp a).2 b
    obtain ⟨h,ih,ph,_⟩ := splice A (B K) small (block K) (D ∪ B H)
      (union_subset sdiff_subset (sub H)) dk g ig pg Q qf second
    exact conclude A _ (by rw [union_assoc]; exact sdiff_union_of_subset (union_subset (sub H) (sub K)))
      h ih ph
  let D := A \ B H
  have sum : D.card + k = A.card := card_sdiff_add_card_eq_card (sub H)
  let a : Fin A.card := ⟨0,by omega⟩
  let b : Fin A.card := ⟨1,by omega⟩
  let z : Fin A.card := ⟨3,by omega⟩
  let R : Finset (Fin A.card) := {a,b}
  have rc : R.card = 2 := card_pair (by simp [a,b])
  have space (x) (hx : x ∈ D) : D.card + R.card +
      (A.filter fun y => Subgroup.zpowers y = Subgroup.zpowers x).card ≤ A.card+1 := by
    let K := Subgroup.zpowers x
    have ne : K ≠ H := fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have lt : (B K).card < k := lt_of_le_of_ne (mx K) fun e => tie ⟨K,ne,e⟩
    change _ + (B K).card ≤ _
    omega
  obtain ⟨f,inj,pow,free,hit⟩ := greedy A small R z (by simp [R,z,a,b]) D sdiff_subset space
  let U := univ \ D.image f
  have keep (r) (hr : r ∈ R) : r ∈ U := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact free x hx hr
  have uc : U.card = k := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_iff.mpr inj]
    omega
  have avoid : ¬ ∃ i ∈ U, i.val.succ = 4 := by
    rintro ⟨r,hr,h⟩
    have eq : r = z := Fin.ext (by simp [z]; omega)
    exact (mem_sdiff.mp hr).2 (eq.symm ▸ hit (card_pos.mp (by omega)))
  have sol := solve H U uc two dense (.inr ⟨three,lt,fun _ => .inl
    ⟨⟨a,keep a (by simp [R]),rfl⟩,⟨b,keep b (by simp [R]),rfl⟩,avoid⟩⟩)
  have db : Disjoint D (B H) := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have uf : Disjoint U (D.image f) := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨h,ih,ph,_⟩ := splice A (B H) small (block H) D sdiff_subset db f inj pow U uf sol
  exact conclude A _ (sdiff_union_of_subset (sub H)) h ih ph

/-- Any three-by-three array with distinct entries in each row and
in each column has a transversal. Check the six possible placements. -/
lemma nine {X : Type} (a b c d e f g h i : X)
    (r₀ : a ≠ b ∧ a ≠ c ∧ b ≠ c) (r₁ : d ≠ e ∧ d ≠ f ∧ e ≠ f)
    (r₂ : g ≠ h ∧ g ≠ i ∧ h ≠ i) (c₀ : a ≠ d ∧ a ≠ g ∧ d ≠ g)
    (c₁ : b ≠ e ∧ b ≠ h ∧ e ≠ h) (c₂ : c ≠ f ∧ c ≠ i ∧ f ≠ i) :
    (a ≠ e ∧ a ≠ i ∧ e ≠ i) ∨ (a ≠ f ∧ a ≠ h ∧ f ≠ h) ∨
    (b ≠ d ∧ b ≠ i ∧ d ≠ i) ∨ (b ≠ f ∧ b ≠ g ∧ f ≠ g) ∨
    (c ≠ d ∧ c ≠ h ∧ d ≠ h) ∨ (c ≠ e ∧ c ≠ g ∧ e ≠ g) := by
  grind

lemma trio {X : Type} (v : Fin 3 → X) :
    Function.Injective v ↔ v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 := by
  constructor
  · intro h
    exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩
  · rintro ⟨h,k,l⟩ i j e
    fin_cases i <;> fin_cases j <;> (first | rfl | exact (h e).elim | exact (k e).elim | exact (l e).elim | exact (h e.symm).elim | exact (k e.symm).elim | exact (l e.symm).elim)

lemma three_match {I E : Type} [Fintype I] [Group E] (size : Fintype.card I = 3)
    (x y : I → E) (dx : Function.Injective x) (dy : Function.Injective y) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i)) := by
  let v := (Fintype.equivFinOfCardEq size).symm
  let T (i j) := x (v i) * y (v j)
  have row (i) := (trio (T i)).mp (fun _ _ h => v.injective (dy (mul_left_cancel h)))
  have col (j) := (trio (fun i => T i j)).mp
    (fun _ _ h => v.injective (dx (mul_right_cancel h)))
  have use (r : Fin 3 → Fin 3) (inj : Function.Injective r)
      (ok : T 0 (r 0) ≠ T 1 (r 1) ∧ T 0 (r 0) ≠ T 2 (r 2) ∧ T 1 (r 1) ≠ T 2 (r 2)) :
      ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i)) := by
    let e : Equiv.Perm (Fin 3) := Equiv.ofBijective r
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
    have act := (trio (fun i => T i (r i))).mpr ok
    refine ⟨(v.symm.trans e).trans v,fun i j eq => v.symm.injective (act ?_)⟩
    simpa only [T,Equiv.apply_symm_apply,Equiv.trans_apply,e,Equiv.ofBijective_apply] using eq
  rcases nine _ _ _ _ _ _ _ _ _ (row 0) (row 1) (row 2) (col 0) (col 1) (col 2)
      with h|h|h|h|h|h
  · exact use ![0,1,2] (by decide) h
  · exact use ![0,2,1] (by decide) h
  · exact use ![1,0,2] (by decide) h
  · exact use ![1,2,0] (by decide) h
  · exact use ![2,0,1] (by decide) h
  · exact use ![2,1,0] (by decide) h

lemma pair_match {I E : Type} [Fintype I] [CommGroup E] (size : Fintype.card I = 2)
    (x y : I → E) (dy : Function.Injective (fun i => y i ^ 2)) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i)) := by
  by_cases h : Function.Injective (fun i => x i * y i)
  · exact ⟨Equiv.refl _,h⟩
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp h
  have other : x i * y j ≠ x j * y i := by
    intro v
    apply ne
    apply dy
    apply mul_left_cancel (a := x i)
    change x i * y i = x j * y j at eq
    change x i * y i ^ 2 = x i * y j ^ 2
    rw [sq,sq,← mul_assoc,← mul_assoc,eq,v]
    ac_rfl
  have u : ({i,j} : Finset I) = univ := (card_eq_iff_eq_univ _).mp (by rw [card_pair ne,size])
  have cases (k : I) : k = i ∨ k = j := by
    have hk : k ∈ ({i,j} : Finset I) := u.symm ▸ mem_univ k
    simpa using hk
  refine ⟨Equiv.swap i j,?_⟩
  intro a b e
  rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at e <;> grind

lemma short_match {I : Type} [Fintype I] {n m : ℕ} [NeZero m]
    (large : n+1 < m.minFac) (size : Fintype.card I = 3 ∨ Fintype.card I = 2 ∧ n = 2)
    (x y : I → ℕ) (cx : ∀ i, (x i).Coprime m) (cy : ∀ i, (y i).Coprime m)
    (dx : Function.Injective fun i => x i % m)
    (dy : Function.Injective fun i => y i % m) (range : ∀ i, 1 ≤ y i ∧ y i ≤ n) :
    ∃ τ : Equiv.Perm I, Function.Injective (fun i => x i * y (τ i) % m) := by
  let X := fun i => ZMod.unitOfCoprime (x i) (cx i)
  let Y := fun i => ZMod.unitOfCoprime (y i) (cy i)
  have h : ∃ τ : Equiv.Perm I, Function.Injective (fun i => X i * Y (τ i)) := by
    rcases size with t|⟨t,hn⟩
    · exact three_match t X Y (lift_inj x cx dx) (lift_inj y cy dy)
    apply pair_match t
    intro i j eq
    apply dy
    have hm : y i ^ 2 ≡ y j ^ 2 [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_pow,Nat.cast_pow]
      exact congrArg Units.val eq
    by_cases ne : y i = y j
    · exact congrArg (fun a => a % m) ne
    have a := hm.add_left (y i * y j)
    rw [show y i * y j + y i ^ 2 = (y i + y j)*y i by ring,
      show y i * y j + y j ^ 2 = (y i + y j)*y j by ring] at a
    have := range i
    have := range j
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_of_lt_minFac (by omega) (by omega)) a
  obtain ⟨τ,inj⟩ := h
  refine ⟨τ,fun i j he => inj (Units.ext ?_)⟩
  have eq := (ZMod.natCast_eq_natCast_iff' (x i * y (τ i)) (x j * y (τ j)) m).mpr he
  rw [Nat.cast_mul,Nat.cast_mul] at eq
  exact eq

set_option maxHeartbeats 600000 in
/-- The only matching problem left by the counting and greedy
arguments has one modulus and at least a fixed fraction of all rows.
The modular tests have removed all one-sided cases. -/
lemma unit_test {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (solve : ∀ (I : Type) [Fintype I] (m : ℕ),
      let n := A.card
      let k := Fintype.card I
      4 ≤ k → 27 * (n-1) < 256 * (k-1) → 1 < m → n+1 < m.minFac →
      ∀ x y : I → ℕ,
      (∀ i, (x i).Coprime m) → Function.Injective (fun i => x i % m) →
      (∀ i, 1 ≤ y i ∧ y i ≤ n) → Function.Injective y →
      ¬ Function.Injective (fun i => x i ^ (2 ^ m) % m) →
      ¬ Function.Injective (fun i => y i ^ (2 ^ m) % m) →
      (k = n ∨ (3 ≤ k ∧ k < n ∧ (4 ≤ k →
        let L := fun s => ∃ i, y i = s
        (L 1 ∧ L 2 ∧ ¬ L 4) ∨ (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∨ (L 2 ∧ L 4 ∧ ¬ L 1)))) →
      ∃ τ : Equiv.Perm I, Function.Injective fun i => x i * y (τ i) % m) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  obtain ⟨g,a,code⟩ := encode (G := G)
  apply pivot A small
  intro H R B k L card two dense shape
  let m := Nat.card H
  let e : B ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,card])
  let x (i : B) := a i.val
  let y (i : B) := (e i).val.val.succ
  have hx (i : B) : Subgroup.zpowers i.val = H := (mem_filter.mp i.property).2
  have cx (i : B) : (x i).Coprime (Nat.card H) := (hx i) ▸ (code i).2.2
  have dx : Function.Injective (fun i => x i % m) := fun i j h =>
    Subtype.ext (code_inj g a code H (hx i) (hx j) h)
  have large : 1 < m ∧ A.card+1 < m.minFac := by
    rcases modulus_gap small H with one|gt
    · have : Subsingleton B :=
        ⟨fun i j => dx (by simp only [m,one,Nat.mod_one])⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr this
      rw [Fintype.card_coe] at this
      exact (two.not_gt (Nat.lt_succ_of_le this)).elim
    exact gt
  have : NeZero m := ⟨by omega⟩
  have range (i) : 1 ≤ y i ∧ y i ≤ A.card := ⟨Nat.succ_pos _,(e i).val.isLt⟩
  have cy (i) : (y i).Coprime m := (Nat.coprime_of_lt_minFac
    (show y i ≠ 0 by have := range i; omega) ((range i).2.trans_lt (by omega))).symm
  have dy : Function.Injective y := fun _ _ eq =>
    e.injective (Subtype.ext (Fin.ext (Nat.succ.inj eq)))
  have dm : Function.Injective (fun i => y i % m) := by
    intro i j h
    have gt := large.2.trans_le (Nat.minFac_le (by omega))
    exact dy ((show y i ≡ y j [MOD m] from h).eq_of_lt_of_lt
      ((range i).2.trans_lt (by omega)) ((range j).2.trans_lt (by omega)))
  have row (s) : (∃ i, y i = s) ↔ L s := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(e i).property,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨e.symm ⟨r,hr⟩,by simp [y]⟩
  have sol : ∃ τ : Equiv.Perm B, Function.Injective (fun i => x i * y (τ i) % m) := by
    by_cases short : k < 4
    · have sz : Fintype.card B = 3 ∨ Fintype.card B = 2 ∧ A.card = 2 := by
        rw [Fintype.card_coe]
        change k = 3 ∨ k = 2 ∧ A.card = 2
        rcases shape with h|h
        · omega
        · exact .inl (by have := h.1; omega)
      exact short_match large.2 sz x y cx cy dx dm range
    by_cases sep : (Function.Injective fun i => x i ^ (2 ^ m) % m) ∨
        (Function.Injective fun i => y i ^ (2 ^ m) % m)
    · exact modular_match x y cx cy dx dm sep
    have nc := not_or.mp sep
    exact solve B m (by rw [Fintype.card_coe]; exact le_of_not_gt short)
      (by rw [Fintype.card_coe]; exact dense) large.1 large.2 x y cx dx range dy nc.1 nc.2
      (by simpa only [Fintype.card_coe,row] using shape)
  obtain ⟨τ,inj⟩ := sol
  refine ⟨τ.trans e,fun i j eq => inj ?_⟩
  have act (i : B) : g H ^ x i = i.val := (hx i) ▸ (code i).2.1
  have ord : orderOf (g H) = Nat.card H := (hx i) ▸ (code i).1
  apply (show x i * y (τ i) ≡ x j * y (τ j) [MOD m] from ?_)
  unfold m
  rw [← ord]
  apply pow_eq_pow_iff_modEq.mp
  rw [pow_mul,pow_mul,act,act]
  exact eq

/-- One generator class. Both lists must lose distinctness after
powering by the specified power of two. -/
def H1 : Prop := ∀ (I : Type) [Fintype I] (n m : ℕ), Fintype.card I = n →
  4 ≤ n → n+2 < m → n+1 < m.minFac → ∀ x : I → ℕ, (∀ i, (x i).Coprime m) →
  Function.Injective (fun i => x i % m) →
  ¬ Function.Injective (fun i => x i ^ (2 ^ m) % m) →
  ¬ Function.Injective (fun r : Fin n => r.val.succ ^ (2 ^ m) % m) →
  ∃ e : I ≃ Fin n, Function.Injective (fun i => x i * (e i).val.succ % m)

/-- A maximum class among multiple classes. The second list contains
a small prescribed set of rows and avoids a specified row. -/
def H2 : Prop := ∀ (I : Type) [Fintype I] (n m : ℕ),
  let k := Fintype.card I
  4 ≤ k → k < n → 27 * (n-1) < 256 * (k-1) → 1 < m → n+1 < m.minFac →
  ∀ x y : I → ℕ,
  (∀ i, (x i).Coprime m) → Function.Injective (fun i => x i % m) →
  (∀ i, 1 ≤ y i ∧ y i ≤ n) → Function.Injective y →
  ¬ Function.Injective (fun i => x i ^ (2 ^ m) % m) →
  ¬ Function.Injective (fun i => y i ^ (2 ^ m) % m) →
  let L := fun s => ∃ i, y i = s
  ((L 1 ∧ L 2 ∧ ¬ L 4) ∨ (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∨ (L 2 ∧ L 4 ∧ ¬ L 1)) →
  ∃ τ : Equiv.Perm I, Function.Injective fun i => x i * y (τ i) % m

lemma small_endpoint_or_case (h : H1) (I : Type) [Fintype I] (n m : ℕ)
    (size : Fintype.card I = n) (four : 4 ≤ n) (large : n+1 < m.minFac)
    (x : I → ℕ) (cop : ∀ i, (x i).Coprime m)
    (distinct : Function.Injective (fun i => x i % m))
    (cols : ¬ Function.Injective (fun i => x i ^ (2 ^ m) % m))
    (rows : ¬ Function.Injective (fun r : Fin n => r.val.succ ^ (2 ^ m) % m)) :
    ∃ e : I ≃ Fin n, Function.Injective (fun i => x i * (e i).val.succ % m) := by
  by_cases gt : n+2 < m
  · exact h I n m size four gt large x cop distinct cols rows
  have pos : 0 < m := by
    by_contra! hz
    have e : m = 0 := by omega
    rw [e] at cols
    apply cols
    intro i j eq
    simp only [Nat.mod_zero,Nat.pow_zero,pow_one] at eq
    exact distinct (congrArg (fun y => y % m) eq)
  have le := Nat.minFac_le pos
  have prime : m.Prime := Nat.prime_def_minFac.mpr ⟨by omega,by omega⟩
  subst n
  exact endpoint prime (by omega) x cop distinct

theorem order_of_cases (h₁ : H1) (h₂ : H2) {G : Type} [Group G] [Fintype G]
    (A : Finset G) (small : A.card+1 < (Fintype.card G).minFac) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  apply unit_test A small
  intro I _ m n k four dense pos large x y cop dx range dy cols rows shape
  rcases shape with size|⟨three,lt,form⟩
  · let r (i : I) : Fin n := ⟨y i - 1,by have := range i; omega⟩
    have val (i : I) : (r i).val.succ = y i := by
      have := range i
      simp only [r]
      omega
    have ri : Function.Injective r := by
      intro i j h
      apply dy
      rw [← val i,← val j,h]
    let e : I ≃ Fin n := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨ri,by rw [Fintype.card_fin]; exact size⟩)
    have bad : ¬ Function.Injective (fun t : Fin n => t.val.succ ^ (2 ^ m) % m) := by
      intro inj
      exact rows (by simpa only [Function.comp_def,val] using inj.comp ri)
    obtain ⟨f,hf⟩ := small_endpoint_or_case h₁ I n m size (size ▸ four) large x cop dx cols bad
    have back (t : Fin n) : y (e.symm t) = t.val.succ :=
      (val _).symm.trans (congrArg (fun z : Fin n => z.val.succ) (e.apply_symm_apply t))
    refine ⟨f.trans e.symm,?_⟩
    simpa only [Equiv.trans_apply,back] using hf
  exact h₂ I n m four lt dense pos large x y cop dx range dy cols rows (form four)

/-- In every large residual instance, the exponent set cannot be
a multiplicative coset or a subset of a coset of an elementary
abelian two-group. We give explicit witnesses to both facts. -/
lemma witnesses {I : Type} [Fintype I] {n m : ℕ} (four : 4 ≤ Fintype.card I)
    (pos : 1 < m) (large : n+1 < m.minFac)
    (y : I → ℕ) (range : ∀ i, 1 ≤ y i ∧ y i ≤ n) (dy : Function.Injective y)
    (shape : Fintype.card I = n ∨ (Fintype.card I < n ∧
      let L := fun s => ∃ i, y i = s
      (L 1 ∧ L 2 ∧ ¬ L 4) ∨ (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∨ (L 2 ∧ L 4 ∧ ¬ L 1))) :
    (∃ a b c, ∀ d, y a * y b % m ≠ y c * y d % m) ∧
    (∃ a b, y a ^ 2 % m ≠ y b ^ 2 % m) := by
  let L := fun s => ∃ i, y i = s
  have gt := large.trans_le (Nat.minFac_le (by omega))
  have missing {a b c d : ℕ} (ha : L a) (hb : L b) (hc : L c) (hd : ¬ L d)
      (eq : a*b = c*d) (le : d ≤ m) :
      ∃ i j k, ∀ l, y i * y j % m ≠ y k * y l % m := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    refine ⟨i,j,k,fun l h => ?_⟩
    rw [eq] at h
    have ck := Nat.coprime_of_lt_minFac (show y k ≠ 0 by have := range k; omega)
      (show y k < m.minFac by have := range k; omega)
    have mod := Nat.ModEq.cancel_left_of_coprime ck
      (show y k * d ≡ y k * y l [MOD m] from h)
    have rl := range l
    rcases le.eq_or_lt with rfl|lt
    · change d % d = y l % d at mod
      rw [Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at mod
      omega
    exact hd ⟨l,(mod.eq_of_lt_of_lt lt (by omega)).symm⟩
  have square {a b : ℕ} (ha : L a) (hb : L b) (ne : a ≠ b) (sum : a+b ≤ n+1) :
      ∃ i j, y i ^ 2 % m ≠ y j ^ 2 % m := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨lo,hi⟩ := range i
    have := range j
    refine ⟨i,j,fun h => ?_⟩
    have hm : y i ^ 2 ≡ y j ^ 2 [MOD m] := h
    have a := hm.add_left (y i * y j)
    rw [show y i * y j + y i ^ 2 = (y i + y j)*y i by ring,
      show y i * y j + y j ^ 2 = (y i + y j)*y j by ring] at a
    have b := Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_of_lt_minFac (by omega) (sum.trans_lt large)) a
    exact ne (b.eq_of_lt_of_lt (by omega) (by omega))
  rcases shape with full|⟨lt,h⟩
  · let r (i : I) : Fin n := ⟨y i - 1,by have := range i; omega⟩
    have val (i : I) : (r i).val.succ = y i := by
      have := range i
      simp only [r]
      omega
    have ri : Function.Injective r := by
      intro i j h
      apply dy
      rw [← val i,← val j,h]
    have onto := ((Fintype.bijective_iff_injective_and_card r).mpr
      ⟨ri,by rw [Fintype.card_fin]; exact full⟩).2
    have all (s : ℕ) (low : 1 ≤ s) (high : s ≤ n) : L s := by
      obtain ⟨i,hi⟩ := onto ⟨s-1,by omega⟩
      refine ⟨i,?_⟩
      rw [← val,hi]
      simp
      omega
    have one := all 1 (by omega) (by omega)
    have two := all 2 (by omega) (by omega)
    have miss : ¬ L (2 * (n/2+1)) := by
      rintro ⟨i,h⟩
      have := range i
      omega
    exact ⟨missing two (all (n/2+1) (by omega) (by omega)) one miss (by ring) (by omega),
      square one two (by decide) (by omega)⟩
  rcases h with ⟨a,b,c⟩|⟨a,b,c,d⟩|⟨a,b,c⟩
  · exact ⟨missing b b a c (by decide) (by omega),square a b (by decide) (by omega)⟩
  · exact ⟨missing a c b d (by decide) (by omega),square a b (by decide) (by omega)⟩
  · exact ⟨missing a a b c (by decide) (by omega),square a b (by decide) (by omega)⟩

/-- Conditional transfer of the large-size theorem of Müyesser and
Pokrovskiy (Theorem 1.4). The antecedent is its consequence for lists
certified to avoid both exceptional configurations. A coset is closed
under ab/c and every translate of an elementary abelian two-group has
constant square in an abelian group. The external theorem itself is
not formalized here. No explicit numerical value of N is assumed. -/
theorem asymptotic (N : ℕ) (four : 4 ≤ N)
    (known : ∀ (I E : Type) [Fintype I] [CommGroup E] [Finite E],
      N ≤ Fintype.card I → ∀ X Y : I → E,
      Function.Injective X → Function.Injective Y →
      (∃ a b c, ∀ d, Y a * Y b ≠ Y c * Y d) →
      (∃ a b, Y a ^ 2 ≠ Y b ^ 2) →
      ∃ τ : Equiv.Perm I, Function.Injective fun i => X i * Y (τ i))
    {G : Type} [Group G] [Fintype G] (A : Finset G)
    (small : A.card+1 < (Fintype.card G).minFac)
    (big : 256 * (N-1) ≤ 27 * (A.card-1)) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ (k.val+1)) := by
  apply unit_test A small
  intro I _ m n k _ dense pos large x y cx dx range dy _ _ shape
  have bound : N ≤ Fintype.card I := by
    change 27 * (A.card-1) < 256 * (Fintype.card I-1) at dense
    by_contra! h
    exact (Nat.mul_le_mul_left 256 (Nat.sub_le_sub_right h.le 1)).not_gt (big.trans_lt dense)
  have enough := four.trans bound
  have form : Fintype.card I = n ∨ (Fintype.card I < n ∧
      let L := fun s => ∃ i, y i = s
      (L 1 ∧ L 2 ∧ ¬ L 4) ∨ (L 1 ∧ L 3 ∧ L 6 ∧ ¬ L 2) ∨ (L 2 ∧ L 4 ∧ ¬ L 1)) := by
    exact shape.imp_right fun h => ⟨h.2.1,h.2.2 enough⟩
  obtain ⟨⟨a,b,c,miss⟩,⟨u,v,ne⟩⟩ := witnesses enough pos large y range dy form
  have : NeZero m := ⟨by omega⟩
  have cy (i) : (y i).Coprime m := (Nat.coprime_of_lt_minFac
    (show y i ≠ 0 by have := range i; omega) ((range i).2.trans_lt (by omega))).symm
  let X (i) := ZMod.unitOfCoprime (x i) (cx i)
  let Y (i) := ZMod.unitOfCoprime (y i) (cy i)
  have dm : Function.Injective (fun i => y i % m) := by
    intro i j h
    have gt := large.trans_le (Nat.minFac_le (by omega))
    exact dy ((show y i ≡ y j [MOD m] from h).eq_of_lt_of_lt
      ((range i).2.trans_lt (by omega)) ((range j).2.trans_lt (by omega)))
  have ac (d) : Y a * Y b ≠ Y c * Y d := by
    intro eq
    apply miss d
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_mul]
    exact congrArg Units.val eq
  have sq : Y u ^ 2 ≠ Y v ^ 2 := by
    intro eq
    apply ne
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_pow,Nat.cast_pow]
    exact congrArg Units.val eq
  obtain ⟨τ,inj⟩ := known I (ZMod m)ˣ bound X Y (lift_inj x cx dx)
    (lift_inj y cy dm) ⟨a,b,c,ac⟩ ⟨u,v,sq⟩
  refine ⟨τ,fun i j he => inj (Units.ext ?_)⟩
  have eq := (ZMod.natCast_eq_natCast_iff' (x i * y (τ i)) (x j * y (τ j)) m).mpr he
  rw [Nat.cast_mul,Nat.cast_mul] at eq
  exact eq

theorem main : H1 → H2 → type_of% @OMA.S_mo_316921.main := by
  intro h₁ h₂ G _ _ _ A _ small
  exact order_of_cases h₁ h₂ A small

end OMA.R_mo_316921_R2
