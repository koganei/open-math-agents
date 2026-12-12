import OMAReductions.R_mo_440608_R1
import Mathlib

-- Reduction mo-440608.R1.H2.R2 of step mo-440608.R1.H2
-- Credit: @koganei

/-!
# Reducing the double-ray problem by transitive graph quotients

In this file a projection is a surjection onto another countably infinite
graph, with the quotient edges induced by the original edges, ignoring
loops. We require a perfect matching across the two fibers of each quotient
edge and vertex transitivity of the quotient. The fibers can be infinite.
The partition need not be invariant under any transitive group.

* Theorem `terminal_quotient` produces such a quotient admitting no proper
  further projection of the same kind. Along a chain, local finiteness
  prevents the limit collapsing to a finite quotient. Rado selection
  preserves the matchings and, by bounding representatives along walks,
  preserves transitivity as well.
* Theorem `finite_hamilton_cover` resolves the two-ended case directly
  from Mathlib's definition of ends. A signed index for a cut separating
  the ends has a kernel with finite orbits. On these orbits a translation
  or two alternating reflections give a successor. Match neighboring
  orbits by Hall's theorem. Each resulting double ray crosses a bounded
  strip exactly once, so there are only finitely many double rays.
* Theorem `lift_factor` lifts a spanning family of disjoint double rays
  by matching fibers. In particular a two-ended quotient suffices even
  when the original graph has a different number of ends.

The two remaining questions ask for a double-ray factor on a graph with
one end or at least three ends and no proper projection as above.
An adjacent permutation with no positive return encodes the factor.

The two-ended result is related to Conjecture 5 of B. Miraftab,
On infinite graphs and infinite groups. In the locally finite setting
it also follows from the structure and matching arguments of M. DeVos
and B. Mohar, Small separations in vertex transitive graphs,
arXiv:1110.4885, Lemma 3.4 and the proof of Lemma 3.7. The argument
here uses a cut index and does not invoke their structure theorem.
The finite test and permutation viewpoint come from the parent
reduction by @Deldor14 and the discussion there.
-/

namespace OMA.R_mo_440608_R1_H2_R2
open Function SimpleGraph Finset Opposite
open scoped Classical

variable {G : SimpleGraph ℕ}

/-- Every vertex can be moved into a finite set in only finitely many ways
as witnessed on a second vertex. -/
lemma near_finite (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (x y : ℕ) {B : Set ℕ} (fin : B.Finite) :
    {v | ∃ f : G ≃g G, f x ∈ B ∧ f y = v}.Finite := by
  obtain ⟨p⟩ := conn y x
  induction p with
  | nil => exact fin.subset (by rintro _ ⟨f,h,rfl⟩; exact h)
  | @cons u v w e _ ih =>
    apply (ih.biUnion (fun a _ => loc a)).subset
    rintro _ ⟨f,h,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨f v,⟨f,h,rfl⟩,f.map_adj_iff.mpr e.symm⟩

lemma boundary_constant (conn : G.Connected)
    (P : ℕ → Prop) (h : ∀ x y, G.Adj x y → P x → P y)
    (x y : ℕ) (hx : P x) : P y := by
  obtain ⟨p⟩ := conn x y
  by_contra hy
  obtain ⟨⟨⟨u,v⟩,e⟩,_,hu,hv⟩ := p.exists_boundary_dart {w | P w} hx hy
  exact hv (h u v e hu)

/-- If a translated coloring is not constant on a fixed finite set, the
image of a fixed base vertex is confined to a finite region. -/
lemma few_vary (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (c : ℕ → ℤ) (cut : {x | ∃ y, G.Adj x y ∧ c x ≠ c y}.Finite)
    (a b u : ℕ) :
    {v | ∃ f : G ≃g G, c (f a) ≠ c (f b) ∧ f u = v}.Finite := by
  obtain ⟨p⟩ := conn a b
  induction p with
  | nil =>
    apply (Set.finite_empty).subset
    rintro _ ⟨_,ne,_⟩
    exact (ne rfl).elim
  | @cons x y z e _ ih =>
    apply ((near_finite conn loc x u cut).union ih).subset
    rintro _ ⟨f,ne,rfl⟩
    by_cases h : c (f x) = c (f y)
    · exact Or.inr ⟨f,h ▸ ne,rfl⟩
    · exact Or.inl ⟨f,⟨f y,f.map_adj_iff.mpr e,h⟩,rfl⟩

/-- Two signed colorings differing on only finitely many vertices and
equal in total signed mass are equal unless one coloring varies on the
boundary of the other. No connectedness of the shores is required. -/
lemma cuts_touch (conn : G.Connected) (c d : ℕ → ℤ)
    (val : ∀ x, c x = 1 ∨ c x = -1) (val' : ∀ x, d x = 1 ∨ d x = -1)
    (inf : ∀ s : ℤ, s = 1 ∨ s = -1 → {x | c x = s}.Infinite)
    (fin : HasFiniteSupport fun x => d x - c x)
    (zero : ∑ᶠ x, (d x - c x) = 0)
    (sep : ∀ x y u v, G.Adj x y → c x ≠ c y → G.Adj u v → c u ≠ c v → d x = d u)
    (sep' : ∀ x y u v, G.Adj x y → d x ≠ d y → G.Adj u v → d u ≠ d v → c x = c u) :
    c = d := by
  have both (s : ℤ) (hs : s = 1 ∨ s = -1) : ∃ x, c x = s ∧ d x = s := by
    obtain ⟨x,hx,hx'⟩ := ((inf s hs).sdiff fin).nonempty
    exact ⟨x,hx,(sub_eq_zero.mp (not_not.mp hx')).trans hx⟩
  by_contra ne
  have pos : ∃ x, 0 < d x - c x := by
    by_contra! h
    have nz : ∃ x, d x ≠ c x := Function.ne_iff.mp (Ne.symm ne)
    obtain ⟨x,hx⟩ := nz
    have aux := finsum_pos (f := fun z => -1 * (d z - c z))
      (fun z => by have := h z; linarith)
      ⟨x,by have := h x; omega⟩ (fin.mul_right (fun _ => -1))
    rw [← mul_finsum,zero,mul_zero] at aux
    exact lt_irrefl _ aux
  have neg : ∃ x, d x - c x < 0 := by
    by_contra! h
    exact (finsum_pos h pos fin).ne zero.symm
  obtain ⟨p,hp⟩ := pos
  obtain ⟨q,hq⟩ := neg
  have all (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      ∃ x, c x = s ∧ d x = t := by
    rcases eq_or_ne s t with rfl|st
    · exact both s hs
    have := val p
    have := val' p
    have := val q
    have := val' q
    by_cases h : s = 1
    · exact ⟨q, by omega⟩
    · exact ⟨p, by omega⟩
  have exit (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      ∃ x y, G.Adj x y ∧ c x = s ∧ d x = t ∧ (c x ≠ c y ∨ d x ≠ d y) := by
    obtain ⟨x,hx⟩ := all s t hs ht
    obtain ⟨y,hy⟩ := all (-s) t (by omega) ht
    by_contra! h
    obtain ⟨e,_⟩ := boundary_constant conn (fun z => c z = s ∧ d z = t)
      (fun a b ab ha => by
        obtain ⟨r,r'⟩ := h a b ab ha.1 ha.2
        exact ⟨r.symm.trans ha.1,r'.symm.trans ha.2⟩) x y hx
    have := hy.1
    omega
  obtain ⟨a,b,ab,ca,da,ha⟩ := exit 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨i,j,ij,ci,di,hi⟩ := exit (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨k,l,kl,ck,dk,hk⟩ := exit 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨m,n,mn,cm,dm,hm⟩ := exit (-1) 1 (Or.inr rfl) (Or.inl rfl)
  rcases ha with ca'|da'
  · have ii := hi.resolve_left (fun ci' => by have := sep _ _ _ _ ab ca' ij ci'; omega)
    have kk := hk.resolve_left (fun ck' => by have := sep _ _ _ _ ab ca' kl ck'; omega)
    have := sep' _ _ _ _ ij ii kl kk
    omega
  · have ii := hi.resolve_right (fun di' => by have := sep' _ _ _ _ ab da' ij di'; omega)
    have mm := hm.resolve_right (fun dm' => by have := sep' _ _ _ _ ab da' mn dm'; omega)
    have := sep _ _ _ _ ij ii mn mm
    omega

/-- The kernel of the signed index has finite orbits. -/
lemma index_kernel_finite (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (c : ℕ → ℤ) (val : ∀ x, c x = 1 ∨ c x = -1)
    (cut : {x | ∃ y, G.Adj x y ∧ c x ≠ c y}.Finite)
    (inf : ∀ s : ℤ, s = 1 ∨ s = -1 → {x | c x = s}.Infinite)
    (u : ℕ) :
    {v | ∃ f : G ≃g G, f u = v ∧ (HasFiniteSupport fun x => c (f x) - c x) ∧
      ∑ᶠ x, (c (f x) - c x) = 0}.Finite := by
  let A := {x | ∃ y, G.Adj x y ∧ c x ≠ c y}
  let B (v : ℕ) := ⋃ a ∈ A, ⋃ b ∈ A, {w | ∃ f : G ≃g G, c (f a) ≠ c (f b) ∧ f v = w}
  have bad (v) : (B v).Finite :=
    cut.biUnion (fun a _ => cut.biUnion (fun b _ => few_vary conn loc c cut a b v))
  have neA : A.Nonempty := by
    obtain ⟨x,hx⟩ := (inf 1 (Or.inl rfl)).nonempty
    obtain ⟨y,hy⟩ := (inf (-1) (Or.inr rfl)).nonempty
    by_contra h
    have he := boundary_constant conn (fun z => c z = 1)
      (fun v w vw hv => by_contra fun hw => h ⟨v,w,vw,fun e => hw (e ▸ hv)⟩) x y hx
    change c y = -1 at hy
    omega
  obtain ⟨a,ha⟩ := neA
  have bound := ((bad u).union (near_finite conn loc a u cut)).union
    ((bad a).biUnion (fun b _ => near_finite conn loc b u (Set.finite_singleton a)))
  apply bound.subset
  rintro _ ⟨f,rfl,fin,hz⟩
  by_contra out
  have sep (x y i j : ℕ) (xy : G.Adj x y) (cx : c x ≠ c y)
      (ij : G.Adj i j) (ci : c i ≠ c j) : c (f x) = c (f i) := by
    by_contra ne
    exact out (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨x,⟨y,xy,cx⟩,
      Set.mem_iUnion₂.mpr ⟨i,⟨j,ij,ci⟩,f,ne,rfl⟩⟩)))
  have sep' (x y i j : ℕ) (xy : G.Adj x y) (cx : c (f x) ≠ c (f y))
      (ij : G.Adj i j) (ci : c (f i) ≠ c (f j)) : c x = c i := by
    by_contra ne
    have bad' : f.symm a ∈ B a := Set.mem_iUnion₂.mpr ⟨f x,⟨f y,f.map_adj_iff.mpr xy,cx⟩,
      Set.mem_iUnion₂.mpr ⟨f i,⟨f j,f.map_adj_iff.mpr ij,ci⟩,f.symm,by simpa using ne,rfl⟩⟩
    exact out (Or.inr (Set.mem_iUnion₂.mpr ⟨_,bad',f,f.apply_symm_apply a,rfl⟩))
  have same := cuts_touch conn c (fun x => c (f x)) val (fun x => val _) inf fin hz sep sep'
  have he (x : ℕ) : c x = c (f x) := congrFun same x
  obtain ⟨b,e,hb⟩ := ha
  exact out (Or.inl (Or.inr ⟨f,⟨f b,f.map_adj_iff.mpr e,by rwa [← he, ← he]⟩,rfl⟩))

/-- A symmetry fixing a vertex has zero translational index if it preserves
the chosen shore up to finite differences. Sum over a finite invariant set. -/
lemma index_fixed (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (c : ℕ → ℤ) (f : G ≃g G)
    (fin : HasFiniteSupport fun x => c (f x) - c x)
    (u : ℕ) (fix : f u = u) : ∑ᶠ x, (c (f x) - c x) = 0 := by
  let S := support (fun x => c (f x) - c x)
  let T := ⋃ x ∈ S, {v | ∃ g : G ≃g G, g u ∈ ({u} : Set ℕ) ∧ g x = v}
  have ht : T.Finite := Set.Finite.biUnion fin (fun x _ =>
    near_finite conn loc u x (Set.finite_singleton u))
  have inv (x) : x ∈ T ↔ f x ∈ T := by
    simp only [T,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨y,hy,g,h,rfl⟩
      exact ⟨y,hy,g.trans f,by rw [RelIso.trans_apply,h,fix],rfl⟩
    · rintro ⟨y,hy,g,h,h'⟩
      exact ⟨y,hy,g.trans f.symm,by rw [RelIso.trans_apply,h,← fix,f.symm_apply_apply,fix],
        by rw [RelIso.trans_apply,h',f.symm_apply_apply]⟩
  have sub : S ⊆ (ht.toFinset : Set ℕ) := by
    intro x hx
    exact ht.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨x,hx,Iso.refl,rfl,rfl⟩)
  rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_equiv f.toEquiv (fun i => by simpa using inv i) (fun _ _ => rfl)

/-- A transitive finite block on either side of a bipartite slice gives
a perfect matching once there is an edge and the orders agree. -/
lemma match_blocks (S T : Finset ℕ)
    (size : S.card = T.card) (hit : ∃ x ∈ S, ∃ y ∈ T, G.Adj x y)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∃ f : G ≃g G, f x = y ∧ ∀ z, z ∈ T ↔ f z ∈ T)
    (ht : ∀ x ∈ T, ∀ y ∈ T, ∃ f : G ≃g G, f x = y ∧ ∀ z, z ∈ S ↔ f z ∈ S) :
    ∃ m : ℕ → ℕ, Set.BijOn m S T ∧ ∀ x ∈ S, G.Adj x (m x) := by
  obtain ⟨a,ha,b,hb,e⟩ := hit
  let U x := bipartiteAbove G.Adj T x
  let D y := bipartiteBelow G.Adj S y
  have lu (x) (hx : x ∈ S) : (U x).card = (U a).card := by
    obtain ⟨f,rfl,h⟩ := hs x hx a ha
    exact card_bij' (fun i _ => f i) (fun j _ => f.symm j)
      (by simp [U,mem_bipartiteAbove,f.map_adj_iff,← h])
      (by intro j hj; obtain ⟨i,rfl⟩ := f.surjective j
          simpa [U,mem_bipartiteAbove,f.map_adj_iff,← h] using hj)
      (fun _ _ => f.symm_apply_apply _) (fun _ _ => f.apply_symm_apply _)
  have ld (x) (hx : x ∈ T) : (D x).card = (D b).card := by
    obtain ⟨f,rfl,h⟩ := ht x hx b hb
    exact card_bij' (fun i _ => f i) (fun j _ => f.symm j)
      (by simp [D,mem_bipartiteBelow,f.map_adj_iff,← h])
      (by intro j hj; obtain ⟨i,rfl⟩ := f.surjective j
          simpa [D,mem_bipartiteBelow,f.map_adj_iff,← h] using hj)
      (fun _ _ => f.symm_apply_apply _) (fun _ _ => f.apply_symm_apply _)
  have bal : (U a).card = (D b).card := by
    have e' := card_mul_eq_card_mul G.Adj lu ld
    rw [← size] at e'
    exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨a,ha⟩) e'
  have dpos : 0 < (U a).card := card_pos.mpr ⟨b,(mem_bipartiteAbove _).mpr ⟨hb,e⟩⟩
  have hall (L : Finset S) : L.card ≤ (L.biUnion fun x => U x.val).card := by
    let A := L.image Subtype.val
    let B := L.biUnion fun x => U x.val
    have ca : A.card = L.card := card_image_of_injective _ Subtype.val_injective
    rw [← ca]
    apply le_of_mul_le_mul_right _ dpos
    apply card_mul_le_card_mul G.Adj
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [← lu _ i.prop]
      apply card_le_card
      intro y hy
      exact (mem_bipartiteAbove _).mpr ⟨mem_biUnion.mpr ⟨i,hi,hy⟩,
        ((mem_bipartiteAbove _).mp hy).2⟩
    · intro y hy
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
      rw [bal,← ld y ((mem_bipartiteAbove _).mp h).1]
      apply card_le_card
      intro x hx
      obtain ⟨hA,adj⟩ := (mem_bipartiteBelow _).mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hA
      exact (mem_bipartiteBelow _).mpr ⟨i.prop,adj⟩
  obtain ⟨m,inj,fit⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun x : S => U x.val)).mp hall
  let p := fun x => if hx : x ∈ S then m ⟨x,hx⟩ else x
  have good (x) (hx : x ∈ S) : p x ∈ T ∧ G.Adj x (p x) := by
    simpa [p,hx] using (mem_bipartiteAbove _).mp (fit ⟨x,hx⟩)
  have sub : Set.MapsTo p S T := fun x h => (good x h).1
  have one : Set.InjOn p S := by
    intro x hx y hy h
    have eq : m ⟨x,hx⟩ = m ⟨y,hy⟩ := by simpa [p,show x ∈ S from hx,show y ∈ S from hy] using h
    exact congrArg Subtype.val (inj eq)
  exact ⟨p,⟨sub,one,surjOn_of_injOn_of_card_le p sub one size.ge⟩,fun x h => (good x h).2⟩

/-- Lift an injective successor on the blocks to a bijection of the vertices.
The level function will later give every lifted orbit a transversal. -/
lemma lift_blocks {α : Type} (C : ℕ → α) (F : α → α) (inj : Injective F)
    (finite : ∀ x, {y | C y = C x}.Finite)
    (size : ∀ x y, {z | C z = C x}.ncard = {z | C z = C y}.ncard)
    (move : ∀ x y, C x = C y → ∃ f : G ≃g G, f x = y ∧ ∀ z, C (f z) = C z)
    (edge : ∀ x, ∃ y, G.Adj x y ∧ C y = F (C x))
    (prev : ∀ y, ∃ x, C y = F (C x)) :
    ∃ p : Equiv.Perm ℕ, ∀ x, G.Adj x (p x) ∧ C (p x) = F (C x) := by
  have lift (i : α) :
      ∃ m : ℕ → ℕ, Set.BijOn m {x | C x = i} {y | C y = F i} ∧
        ∀ x, C x = i → G.Adj x (m x) := by
    by_cases ex : ∃ x, C x = i
    · obtain ⟨x,rfl⟩ := ex
      obtain ⟨y,e,ey⟩ := edge x
      rw [← ey]
      have pair (a b : ℕ) : ∀ u ∈ (finite a).toFinset, ∀ v ∈ (finite a).toFinset,
          ∃ f : G ≃g G, f u = v ∧ ∀ z, z ∈ (finite b).toFinset ↔ f z ∈ (finite b).toFinset := by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        intro u hu v hv
        obtain ⟨f,hf,h⟩ := move u v (hu.trans hv.symm)
        exact ⟨f,hf,fun z => by rw [h]⟩
      have eq : (finite x).toFinset.card = (finite y).toFinset.card := by
        simpa only [Set.ncard_eq_toFinset_card _ (finite x), Set.ncard_eq_toFinset_card _ (finite y)] using size x y
      obtain ⟨m,hm,fit⟩ := match_blocks (finite x).toFinset (finite y).toFinset eq
        ⟨x,(finite x).mem_toFinset.mpr rfl,y,(finite y).mem_toFinset.mpr rfl,e⟩ (pair x y) (pair y x)
      exact ⟨m,by simpa using hm,fun u hu => fit u ((finite x).mem_toFinset.mpr hu)⟩
    · have a : {x | C x = i} = ∅ := Set.eq_empty_of_forall_notMem (fun x h => ex ⟨x,h⟩)
      have b : {y | C y = F i} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨x,hx⟩ := prev y
        exact ex ⟨x,inj (hx.symm.trans hy)⟩
      rw [a,b]
      exact ⟨id,Set.bijOn_id _,fun x h => (ex ⟨x,h⟩).elim⟩
  choose m hm fit using lift
  let p x := m (C x) x
  have step (x) : C (p x) = F (C x) := (hm (C x)).mapsTo (show x ∈ {z | C z = C x} from rfl)
  have one : Injective p := by
    intro x y h
    have eq := inj ((step x).symm.trans ((congrArg C h).trans (step y)))
    unfold p at h
    rw [← eq] at h
    exact (hm (C x)).injOn (show x ∈ {z | C z = C x} from rfl)
      (show y ∈ {z | C z = C x} from eq.symm) h
  have onto : Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := prev y
    obtain ⟨z,hz,eq⟩ := (hm (C x)).surjOn (show y ∈ {u | C u = F (C x)} from hx)
    exact ⟨z,by unfold p; rw [show C z = C x from hz,eq]⟩
  exact ⟨Equiv.ofBijective p ⟨one,onto⟩,fun x => ⟨fit _ x rfl,step x⟩⟩

/-- Sum the finite error of the signed action on the indicator taking
values ±1. Its index obeys the composition rule for affine maps. -/
lemma affine (c : ℕ → ℤ) (val : ∀ x, c x = 1 ∨ c x = -1)
    (orient : ∀ f : G ≃g G, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      HasFiniteSupport (fun x => c (f x) - s * c x)) :
    ∃ s t : (G ≃g G) → ℤ,
      (∀ f, s f = 1 ∨ s f = -1) ∧
      (∀ f, HasFiniteSupport (fun x => c (f x) - s f * c x)) ∧
      (∀ f, t f = ∑ᶠ x, (c (f x) - s f * c x)) ∧
      (∀ f g, s (f.trans g) = s g * s f) ∧
      (∀ f g, t (f.trans g) = t g + s g * t f) := by
  choose s hs hf using orient
  let t f := ∑ᶠ x, (c (f x) - s f * c x)
  have prod (f g : G ≃g G) : s (f.trans g) = s g * s f := by
    have all : (support (fun x => c ((f.trans g) x) - s (f.trans g) * c x) ∪
      support (fun x => c (f x) - s f * c x) ∪
      support (fun x => c (g (f x)) - s g * c (f x))).Finite :=
      ((hf _).union (hf _)).union ((hf g).comp_of_injective f.injective)
    obtain ⟨x,hx⟩ := all.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Function.mem_support, not_or,
      not_not, sub_eq_zero, RelIso.trans_apply] at hx
    apply mul_right_cancel₀ (show c x ≠ 0 by rcases val x with v|v <;> omega)
    rw [← hx.1.1,hx.2,hx.1.2,mul_assoc]
  refine ⟨s,t,hs,hf,fun _ => rfl,prod,?_⟩
  intro f g
  unfold t
  rw [prod,mul_finsum,← finsum_comp_equiv f.toEquiv (f := fun x => c (g x) - s g * c x)]
  have h₁ : HasFiniteSupport (fun z => c (g (f z)) - s g * c (f z)) :=
    (hf g).comp_of_injective f.injective
  have h₂ : HasFiniteSupport (fun z => s g * (c (f z) - s f * c z)) :=
    (hf f).mul_right (fun _ => s g)
  refine Eq.trans ?_ (finsum_add_distrib h₁ h₂)
  congr 1
  funext x
  change c (g (f x)) - s g * s f * c x = c (g (f x)) - s g * c (f x) + s g * (c (f x) - s f * c x)
  ring

/-- Describe all vertices by signed coordinates. The first coordinate
distinguishes at most two orbits under orientation-preserving symmetries.
The sign is uniquely determined unless that subgroup is transitive. -/
theorem coordinates (s t : (G ≃g G) → ℤ)
    (sign : ∀ f, s f = 1 ∨ s f = -1)
    (mul : ∀ f g, s (f.trans g) = s g * s f)
    (add : ∀ f g, t (f.trans g) = t g + s g * t f)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y)
    (fix : ∀ f x, s f = 1 → f x = x → t f = 0)
    (ker : ∀ x, {y | ∃ f : G ≃g G, f x = y ∧ s f = 1 ∧ t f = 0}.Finite) :
    ∃ C : ℕ → ℤ × ℤ,
      C 0 = (1,0) ∧
      (∀ x, (C x).1 = 1 ∨ (C x).1 = -1) ∧
      (∀ x, {y | C y = C x}.Finite) ∧
      (∀ x y, {z | C z = C x}.ncard = {z | C z = C y}.ncard) ∧
      (∀ x y, C x = C y → ∃ f : G ≃g G, f x = y ∧ ∀ z, C (f z) = C z) ∧
      (∀ x y, G.Adj 0 y → ∃ z, G.Adj x z ∧
        C z = ((C x).1 * (C y).1, (C x).2 + (C x).1 * (C y).2)) ∧
      (∀ x z, G.Adj x z → ∃ y, G.Adj 0 y ∧
        C z = ((C x).1 * (C y).1, (C x).2 + (C x).1 * (C y).2)) := by
  have idS : s Iso.refl = 1 := by
    have h := mul Iso.refl Iso.refl
    change s Iso.refl = s Iso.refl * s Iso.refl at h
    rcases sign Iso.refl with h'|h' <;> nlinarith
  have idT : t Iso.refl = 0 := fix _ 0 idS rfl
  have inv (f : G ≃g G) : s f.symm = s f ∧ t f.symm = -(s f * t f) := by
    have h := mul f f.symm
    have h' := add f f.symm
    rw [RelIso.self_trans_symm] at h h'
    change s Iso.refl = _ at h
    change t Iso.refl = _ at h'
    rw [idS] at h
    rw [idT] at h'
    have eq : s f.symm = s f := by
      rcases sign f with q|q <;> rw [q] at h ⊢ <;> linarith
    rw [eq] at h' ⊢
    exact ⟨rfl, by linarith⟩
  have cancel (f g : G ≃g G) (eq : s f = s g) :
      s (f.symm.trans g) = 1 ∧ t (f.symm.trans g) = t g - t f := by
    rw [mul, add, (inv f).1, (inv f).2, eq]
    rcases sign g with h|h <;> rw [h] <;> constructor <;> ring
  have unique (f g : G ≃g G) (h : f 0 = g 0) (hs : s f = s g) : t f = t g := by
    have key := fix (f.symm.trans g) (f 0) (cancel _ _ hs).1
      (by rw [RelIso.trans_apply, f.symm_apply_apply,h])
    rw [(cancel _ _ hs).2] at key
    omega
  let P := ∃ f : G ≃g G, f 0 = 0 ∧ s f = -1
  have existsR (x) : ∃ f : G ≃g G, f 0 = x ∧ (P → s f = 1) := by
    obtain ⟨f,h⟩ := tr 0 x
    by_cases a : P
    · rcases sign f with q|q
      · exact ⟨f,h,fun _ => q⟩
      · obtain ⟨g,hg,qg⟩ := a
        exact ⟨g.trans f,by rw [RelIso.trans_apply,hg,h],fun _ => by rw [mul,q,qg]; norm_num⟩
    · exact ⟨f,h,fun h' => (a h').elim⟩
  choose r hr rp using existsR
  let C x := (s (r x),t (r x))
  have rep (f : G ≃g G) (x : ℕ) (h : f 0 = x) (hp : P → s f = 1) :
      C x = (s f,t f) := by
    have he : s (r x) = s f := by
      by_cases a : P
      · rw [rp x a,hp a]
      · by_contra ne
        apply a
        refine ⟨f.trans (r x).symm,by rw [RelIso.trans_apply,h,show (r x).symm x = 0 by simpa [hr] using (r x).symm_apply_apply 0],?_⟩
        rw [mul,(inv _).1]
        rcases sign f with hf|hf <;> rcases sign (r x) with hx|hx <;> rw [hf,hx] <;> first | exact (ne (hx.trans hf.symm)).elim | norm_num
    exact Prod.ext he (unique _ _ ((hr x).trans h.symm) he)
  have same (x y) : C x = C y → ∃ f : G ≃g G, f x = y ∧ s f = 1 ∧ t f = 0 := by
    intro h
    obtain ⟨a,b⟩ := cancel (r x) (r y) (congrArg Prod.fst h)
    exact ⟨_,by rw [RelIso.trans_apply,show (r x).symm x = 0 by simpa [hr] using (r x).symm_apply_apply 0,hr y],
      a, b.trans (sub_eq_zero.mpr (congrArg Prod.snd h.symm))⟩
  have keep (f : G ≃g G) (h : s f = 1) (u : t f = 0) (z : ℕ) : C (f z) = C z := by
    rw [rep ((r z).trans f) _ (by rw [RelIso.trans_apply, hr z])
      (by intro a; rw [mul,h,rp _ a,one_mul]),mul,add,h,u,one_mul,one_mul,zero_add]
  have stable (f : G ≃g G) (x y) (h : C x = C y) : C (f x) = C (f y) := by
    obtain ⟨g,eq,sg,tg⟩ := same _ _ h
    let j := (f.symm.trans g).trans f
    have e : s j = 1 ∧ t j = 0 := by
      simp only [j,mul,add,sg,tg,one_mul,zero_add]
      exact ⟨(mul f.symm f).symm.trans (cancel f f rfl).1,
        (add f.symm f).symm.trans ((cancel f f rfl).2.trans (sub_self _))⟩
    have q := keep j e.1 e.2 (f x)
    simp only [j,RelIso.trans_apply,RelIso.symm_apply_apply,eq] at q
    exact q.symm
  have transport (x y) : C (r x y) = ((C x).1 * (C y).1, (C x).2 + (C x).1 * (C y).2) := by
    rw [rep ((r y).trans (r x)) _ (by rw [RelIso.trans_apply,hr y])
      (by intro a; rw [mul,rp _ a,rp _ a,one_mul]),mul,add]
  refine ⟨C,(rep Iso.refl 0 rfl (fun _ => idS)).trans (Prod.ext idS idT),
    fun x => sign _,fun x => (ker x).subset (fun y h => same x y (Eq.symm h)),?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨f,rfl⟩ := tr x y
    apply Set.ncard_congr (fun z _ => f z)
    · exact fun z h => stable _ _ _ h
    · exact fun _ _ _ _ h => f.injective h
    · intro w h
      exact ⟨f.symm w,by simpa using stable f.symm w (f x) h, f.apply_symm_apply _⟩
  · intro x y h
    obtain ⟨f,e,a,b⟩ := same x y h
    exact ⟨f,e,keep _ a b⟩
  · intro x y e
    exact ⟨_,by simpa only [hr] using (r x).map_adj_iff.mpr e,transport x y⟩
  · intro x z e
    obtain ⟨y,rfl⟩ := (r x).surjective z
    exact ⟨y,(r x).map_adj_iff.mp (by rw [hr]; exact e),transport x y⟩

/-- The elementary dihedral step. Either translate by a nonzero shift,
or apply two different reflections alternately. -/
lemma successor (conn : G.Connected) (C : ℕ → ℤ × ℤ)
    (root : C 0 = (1,0))
    (sign : ∀ x, (C x).1 = 1 ∨ (C x).1 = -1)
    (large : (Set.range C).Infinite)
    (out : ∀ x y, G.Adj 0 y → ∃ z, G.Adj x z ∧
        C z = ((C x).1 * (C y).1, (C x).2 + (C x).1 * (C y).2))
    (back : ∀ x z, G.Adj x z → ∃ y, G.Adj 0 y ∧
        C z = ((C x).1 * (C y).1, (C x).2 + (C x).1 * (C y).2)) :
    ∃ (F : ℤ × ℤ → ℤ × ℤ) (h : ℤ × ℤ → ℤ) (d : ℤ), 0 < d ∧
      Injective F ∧
      (∀ x, ∃ y, G.Adj x y ∧ C y = F (C x)) ∧
      (∀ y, ∃ x, C y = F (C x)) ∧
      (∀ x, h (F (C x)) = h (C x) + d) ∧
      (∀ i : ℤ, {z | h z = i ∧ (z.1 = 1 ∨ z.1 = -1)}.Finite) := by
  by_cases tr : ∃ a, G.Adj 0 a ∧ (C a).1 = 1 ∧ (C a).2 ≠ 0
  · obtain ⟨a,ea,sa,ta⟩ := tr
    obtain ⟨b,eb,hb⟩ := back a _ ea.symm
    obtain ⟨sb,tb⟩ : (C b).1 = 1 ∧ (C b).2 = -(C a).2 := by
      rw [root,sa] at hb
      simp only [one_mul,Prod.mk.injEq] at hb
      exact ⟨hb.1.symm, by omega⟩
    let d := |(C a).2|
    have dir (x : ℕ) (k : ℤ) (hk : k = d ∨ k = -d) :
        ∃ y, G.Adj x y ∧ C y = ((C x).1,(C x).2+k) := by
      have cases : k = (C x).1 * (C a).2 ∨ k = (C x).1 * (C b).2 := by
        have aa := abs_choice (C a).2
        rcases sign x with sx|sx <;> rw [sx] <;> simp only [one_mul,neg_mul] <;> omega
      rcases cases with h|h
      · obtain ⟨y,e,q⟩ := out x a ea
        exact ⟨y,e,by rw [q,sa,mul_one,h]⟩
      · obtain ⟨y,e,q⟩ := out x b eb
        exact ⟨y,e,by rw [q,sb,mul_one,h]⟩
    refine ⟨fun z => (z.1,z.2+d), Prod.snd,d,abs_pos.mpr ta,?_,
      fun x => dir x d (Or.inl rfl),?_,fun _ => rfl,?_⟩
    · rintro ⟨s,t⟩ ⟨u,v⟩ e
      simp only [Prod.mk.injEq] at *
      omega
    · intro y
      obtain ⟨x,_,h⟩ := dir y (-d) (Or.inr rfl)
      exact ⟨x,by simp [h]⟩
    · intro i
      apply ((Set.finite_singleton ((-1:ℤ),i)).insert (1,i)).subset
      rintro ⟨s,t⟩ ⟨h,v|v⟩ <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff, Prod.mk.injEq] <;> omega
  have still (v) (e : G.Adj 0 v) (s : (C v).1 = 1) : (C v).2 = 0 :=
    by_contra fun h => tr ⟨v,e,s,h⟩
  have refl : ∃ a b, G.Adj 0 a ∧ G.Adj 0 b ∧ (C a).1 = -1 ∧ (C b).1 = -1 ∧
      (C b).2 < (C a).2 := by
    by_contra! none
    have one : ∃ k : ℤ, ∀ a, G.Adj 0 a → (C a).1 = -1 → (C a).2 = k := by
      by_cases has : ∃ a, G.Adj 0 a ∧ (C a).1 = -1
      · obtain ⟨a,ha,sa⟩ := has
        exact ⟨(C a).2,fun b hb sb => le_antisymm (none b a hb ha sb sa) (none a b ha hb sa sb)⟩
      · exact ⟨0,fun a ha sa => (has ⟨a,ha,sa⟩).elim⟩
    obtain ⟨k,hk⟩ := one
    apply large
    apply ((Set.finite_singleton ((-1:ℤ),k)).insert (1,0)).subset
    rintro _ ⟨x,rfl⟩
    have prop := boundary_constant conn (fun v => C v = (1,0) ∨ C v = (-1,k))
    refine prop ?_ 0 x (Or.inl root)
    intro v w e hv
    obtain ⟨y,h,e'⟩ := back v w e
    rcases sign y with sy|sy
    · rcases hv with hv|hv <;> simp [e',hv,sy,still _ h sy]
    · rcases hv with hv|hv <;> simp [e',hv,sy,hk _ h sy]
  obtain ⟨a,b,ea,eb,sa,sb,lt⟩ := refl
  let F := fun z : ℤ × ℤ => (-z.1,z.2 + if z.1 = 1 then (C a).2 else -(C b).2)
  let h := fun z : ℤ × ℤ => 2*z.2 + if z.1 = 1 then (C a).2 + (C b).2 else 0
  refine ⟨F,h,(C a).2 - (C b).2,sub_pos.mpr lt,?_,?_,?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨u,v⟩ eq
    simp only [F,Prod.mk.injEq,neg_inj] at eq
    obtain ⟨rfl,he⟩ := eq
    rw [add_right_cancel he]
  · intro x
    rcases sign x with sx|sx
    · obtain ⟨y,e,hy⟩ := out x a ea
      exact ⟨y,e,by simp [hy,F,sx,sa]⟩
    · obtain ⟨y,e,hy⟩ := out x b eb
      exact ⟨y,e,by norm_num [hy,F,sx,sb]⟩
  · intro x
    rcases sign x with sx|sx
    · obtain ⟨y,e,hy⟩ := out x b eb
      exact ⟨y,by apply Prod.ext <;> norm_num [hy,F,sx,sb]⟩
    · obtain ⟨y,e,hy⟩ := out x a ea
      exact ⟨y,by apply Prod.ext <;> norm_num [hy,F,sx,sa]⟩
  · intro x
    rcases sign x with sx|sx <;> norm_num [F,h,sx] <;> omega
  · intro i
    apply ((Set.finite_singleton ((-1:ℤ),i/2)).insert (1,(i-((C a).2 + (C b).2))/2)).subset
    rintro ⟨s,t⟩ ⟨ht,v|v⟩ <;> norm_num [h,v] at ht ⊢ <;> omega

/-- Every infinite component outside a finite set is selected by some end.
This is the surjectivity of evaluation on the eventual ranges. -/
lemma section_at [G.LocallyFinite] [Fact G.Preconnected] (K : Finset ℕ)
    (C : G.ComponentCompl K) (inf : C.supp.Infinite) :
    ∃ e : G.end, e.val (op K) = C := by
  let F := G.componentComplFunctor
  have ml : F.IsMittagLeffler := F.isMittagLeffler_of_exists_finite_range
    (fun j => ⟨j,CategoryTheory.CategoryStruct.id j,Set.toFinite _⟩)
  have : ∀ j, Nonempty (F.toEventualRanges.obj j) := F.toEventualRanges_nonempty ml
  have r : C ∈ F.eventualRange (op K) := (G.infinite_iff_in_eventualRange (K := op K) C).mp inf
  obtain ⟨s,h⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
    (F.surjective_toEventualRanges ml) (op K) ⟨C,r⟩
  exact ⟨F.toEventualRangesSectionsEquiv s,congrArg Subtype.val h⟩

/-- Off finitely many vertices, two colors suffice for every coloring
with finite boundary if there are only two ends. -/
lemma eventual_two [G.LocallyFinite] [Fact G.Preconnected] {α : Type}
    (ends : Nat.card G.end = 2) (c : ℕ → α)
    (cut : {x | ∃ y, G.Adj x y ∧ c x ≠ c y}.Finite) :
    ∃ a b : α, {x | c x ≠ a ∧ c x ≠ b}.Finite := by
  let K := cut.toFinset
  let q : G.ComponentCompl K → α := ComponentCompl.lift
    (fun ⦃v⦄ _ => c v)
    (fun ⦃v w⦄ hv _ e => by_contra fun ne => hv (cut.mem_toFinset.mpr ⟨w,e,ne⟩))
  obtain ⟨e,d,_,all⟩ := Nat.card_eq_two_iff.mp ends
  let B (C : G.ComponentCompl K) := if C.supp.Finite then C.supp else ∅
  have fin (C) : (B C).Finite := by unfold B; split <;> simp_all only [Set.finite_empty]
  refine ⟨q (e.val (op K)),q (d.val (op K)),?_⟩
  apply (K.finite_toSet.union (Set.finite_iUnion fin)).subset
  rintro x ⟨h,h'⟩
  by_cases hx : x ∈ (K : Set ℕ)
  · exact Or.inl hx
  let C := G.componentComplMk hx
  right
  refine Set.mem_iUnion.mpr ⟨C,?_⟩
  have small : C.supp.Finite := by
    by_contra big
    obtain ⟨a,ha⟩ := section_at K C big
    have mem : a ∈ ({e,d} : Set G.end) := all.symm ▸ Set.mem_univ a
    rcases mem with rfl|rfl
    · exact h (congrArg q ha.symm)
    · exact h' (congrArg q ha.symm)
  rw [show B C = C.supp from if_pos small]
  exact G.componentComplMk_mem hx

/-- Both values appear infinitely often, so only the diagonal pair or
only the off-diagonal pair can persist. -/
lemma signed_pair (f g : ℕ → ℤ)
    (large : ∀ s : ℤ, s = 1 ∨ s = -1 → {x | f x = s}.Infinite)
    (large' : ∀ s : ℤ, s = 1 ∨ s = -1 → {x | g x = s}.Infinite)
    (a b : ℤ × ℤ) (fin : {x | (f x,g x) ≠ a ∧ (f x,g x) ≠ b}.Finite) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ HasFiniteSupport (fun x => g x - s * f x) := by
  have both (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (s = a.1 ∨ s = b.1) ∧ (s = a.2 ∨ s = b.2) := by
    obtain ⟨x,hx,xx⟩ := ((large _ hs).sdiff fin).nonempty
    obtain ⟨y,hy,yy⟩ := ((large' _ hs).sdiff fin).nonempty
    simp only [Set.mem_ofPred_eq,not_and_or,not_not] at xx yy hx hy
    exact ⟨xx.imp (fun h => hx.symm.trans (congrArg Prod.fst h))
        (fun h => hx.symm.trans (congrArg Prod.fst h)),
      yy.imp (fun h => hy.symm.trans (congrArg Prod.snd h))
        (fun h => hy.symm.trans (congrArg Prod.snd h))⟩
  have := both 1 (Or.inl rfl)
  have := both (-1) (Or.inr rfl)
  have claim : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a.2 = s*a.1 ∧ b.2 = s*b.1 := by
    by_cases eq : a.2 = a.1
    · exact ⟨1,Or.inl rfl,by simp [eq],by rw [one_mul]; omega⟩
    · exact ⟨-1,Or.inr rfl,by simp only [neg_mul,one_mul]; omega,by simp only [neg_mul,one_mul]; omega⟩
  obtain ⟨s,hs,h,k⟩ := claim
  refine ⟨s,hs,fin.subset ?_⟩
  intro x hx
  exact ⟨fun e => hx (sub_eq_zero.mpr (by simpa [← e] using h)),
    fun e => hx (sub_eq_zero.mpr (by simpa [← e] using k))⟩

/-- The sign coloring of a cut separating the two ends. -/
lemma color_ends (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (ends : Nat.card G.end = 2) :
    ∃ c : ℕ → ℤ, (∀ x, c x = 1 ∨ c x = -1) ∧
      {x | ∃ y, G.Adj x y ∧ c x ≠ c y}.Finite ∧
      (∀ s : ℤ, s = 1 ∨ s = -1 → {x | c x = s}.Infinite) ∧
      ∀ f : G ≃g G, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        HasFiniteSupport (fun x => c (f x) - s * c x) := by
  let : G.LocallyFinite := fun x => (loc x).fintype
  have : Fact G.Preconnected := ⟨conn.preconnected⟩
  obtain ⟨e,d,ne,_⟩ := Nat.card_eq_two_iff.mp ends
  obtain ⟨K,h⟩ := Function.ne_iff.mp (show e.val ≠ d.val from fun h => ne (Subtype.ext h))
  let A : G.ComponentCompl K.unop := e.val K
  let B : G.ComponentCompl K.unop := d.val K
  let c := fun x => if x ∈ A then (1 : ℤ) else -1
  have val (x) : c x = 1 ∨ c x = -1 := by unfold c; split <;> simp
  have inf (s : ℤ) (hs : s = 1 ∨ s = -1) : {x | c x = s}.Infinite := by
    rcases hs with rfl|rfl
    · exact (G.end_componentCompl_infinite e K).mono (fun x hx => if_pos (show x ∈ A from hx))
    · exact (G.end_componentCompl_infinite d K).mono (fun x hx =>
        if_neg (fun a : x ∈ A => h (a.choose_spec.symm.trans (show x ∈ B from hx).choose_spec)))
  let U := (K.unop : Set ℕ)
  have cut : {x | ∃ y, G.Adj x y ∧ c x ≠ c y}.Finite := by
    apply (K.unop.finite_toSet.union (K.unop.finite_toSet.biUnion (fun x _ => loc x))).subset
    rintro x ⟨y,e,ne⟩
    by_cases hx : x ∈ U
    · exact Or.inl hx
    by_cases hy : y ∈ U
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y,hy,e.symm⟩)
    have eq : x ∈ A ↔ y ∈ A :=
      ⟨fun h => ComponentCompl.mem_of_adj _ _ h hy e,
       fun h => ComponentCompl.mem_of_adj _ _ h hx e.symm⟩
    exact (ne (by simp only [c,eq])).elim
  refine ⟨c,val,cut,inf,?_⟩
  intro f
  have pair : {x | ∃ y, G.Adj x y ∧ (c x,c (f x)) ≠ (c y,c (f y))}.Finite := by
    apply (cut.union (cut.preimage f.injective.injOn)).subset
    rintro x ⟨y,e,ne⟩
    by_cases h : c x = c y
    · exact Or.inr ⟨f y,f.map_adj_iff.mpr e,fun h' => ne (Prod.ext h h')⟩
    · exact Or.inl ⟨y,e,h⟩
  obtain ⟨a,b,fin⟩ := eventual_two ends (fun x => (c x,c (f x))) pair
  have inf' (s : ℤ) (hs : s = 1 ∨ s = -1) : {x | c (f x) = s}.Infinite := by
    intro small
    exact inf s hs ((small.image f).subset (by
      intro x hx
      exact ⟨f.symm x,by simpa using hx,f.apply_symm_apply _⟩))
  exact signed_pair c _ inf inf' a b fin

/-- Every double-ray meets the half-open strip [0,d) exactly once. -/
lemma level_strip (p : Equiv.Perm ℕ) (step : ∀ x, G.Adj x (p x))
    (h : ℕ → ℤ) (d : ℤ) (pos : 0 < d)
    (rise : ∀ x, h (p x) = h x + d)
    (finite : ∀ i, {x | h x = i}.Finite) :
    ∃ (T : Type) (_ : Finite T) (e : T × ℤ ≃ ℕ),
      ∀ c i, G.Adj (e (c,i)) (e (c,i+1)) := by
  let S : Set ℕ := {x | 0 ≤ h x ∧ h x < d}
  have fin : S.Finite := by
    apply ((Set.finite_Ico 0 d).biUnion (fun i _ => finite i)).subset
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨h x,hx,rfl⟩
  have iter (x : ℕ) (n : ℤ) : h ((p ^ n) x) = h x + d*n := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm _ 1,zpow_add,zpow_one,Equiv.Perm.mul_apply,rise,ih]
      ring
    | pred n ih =>
      have eq := rise ((p ^ (-(n : ℤ)-1)) x)
      have step : p * p ^ (-(n:ℤ)-1) = p ^ (-(n:ℤ)) := by
        conv_rhs => rw [← show (1 : ℤ) + (-(n:ℤ)-1) = -(n:ℤ) by ring, zpow_add, zpow_one]
      rw [← Equiv.Perm.mul_apply,step,ih] at eq
      linarith
  let f (a : S × ℤ) := (p ^ a.2) a.1.val
  have rank (a : S) (i : ℤ) : h (f (a,i)) / d = i := by
    change h ((p ^ i) a.val) / d = i
    rw [iter,Int.add_mul_ediv_left _ _ pos.ne',Int.ediv_eq_zero_of_lt a.prop.1 a.prop.2,zero_add]
  have one : Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have ij : i = j := by rw [← rank a i,eq,rank]
    subst j
    exact Prod.ext (Subtype.ext ((p ^ i).injective eq)) rfl
  have onto : Surjective f := by
    intro y
    let i := h y / d
    let x := (p ^ (-i)) y
    have eq : h x = h y % d := by
      unfold x i
      rw [iter,mul_neg]
      have := Int.emod_add_mul_ediv (h y) d
      omega
    have hx : x ∈ S := by
      change 0 ≤ h x ∧ h x < d
      rw [eq]
      exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
    refine ⟨(⟨x,hx⟩,i),?_⟩
    change (p ^ i) ((p ^ (-i)) y) = y
    rw [← Equiv.Perm.mul_apply,← zpow_add,add_neg_cancel,zpow_zero]
    rfl
  refine ⟨S,fin.to_subtype,Equiv.ofBijective f ⟨one,onto⟩,?_⟩
  intro c i
  change G.Adj ((p ^ i) c.val) ((p ^ (i+1)) c.val)
  rw [add_comm i 1,zpow_add,zpow_one,Equiv.Perm.mul_apply]
  exact step _

/-- Every locally finite connected vertex-transitive graph with exactly
two ends has a finite Hamilton cover by pairwise disjoint double rays. -/
theorem finite_hamilton_cover (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) (ends : Nat.card G.end = 2) :
    ∃ (T : Type) (_ : Finite T) (e : T × ℤ ≃ ℕ),
      ∀ c i, G.Adj (e (c,i)) (e (c,i+1)) := by
  obtain ⟨c,val,cut,inf,orient⟩ := color_ends conn loc ends
  obtain ⟨s,t,sign,fin,total,mul,add⟩ := affine c val orient
  have fix (f : G ≃g G) (x) (hs : s f = 1) (hf : f x = x) : t f = 0 := by
    rw [total,hs]
    simp only [one_mul]
    exact index_fixed conn loc c _ (by simpa [hs] using fin f) _ hf
  have ker (x) : {y | ∃ f : G ≃g G, f x = y ∧ s f = 1 ∧ t f = 0}.Finite := by
    apply (index_kernel_finite conn loc c val cut inf x).subset
    rintro _ ⟨f,rfl,hs,ht⟩
    exact ⟨f,rfl,by simpa [hs] using fin f,by simpa [total,hs] using ht⟩
  obtain ⟨C,root,sgn,fib,size,move,out,back⟩ :=
    coordinates s t sign mul add tr fix ker
  have small (i : ℤ × ℤ) : {y | C y = i}.Finite := by
    by_cases h : i ∈ Set.range C
    · obtain ⟨x,rfl⟩ := h
      exact fib x
    · exact (Set.finite_empty).subset fun y hy => (h ⟨y,hy⟩).elim
  have large : (Set.range C).Infinite := by
    intro h
    exact Set.infinite_univ ((h.biUnion (fun i _ => small i)).subset
      (fun x _ => Set.mem_iUnion₂.mpr ⟨C x,⟨x,rfl⟩,rfl⟩))
  obtain ⟨F,h,d,pos,inj,edge,prev,climb,level⟩ := successor conn C root sgn large out back
  obtain ⟨p,hp⟩ := lift_blocks C F inj fib size move edge prev
  apply level_strip p (fun x => (hp x).1) (fun x => h (C x)) d pos
  · intro x
    rw [(hp x).2,climb]
  · intro i
    apply ((level i).biUnion (fun z _ => small z)).subset
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨C x,⟨hx,sgn x⟩,rfl⟩

/-- A chain of partitions stabilizes on any specified finite window. -/
lemma chain_stable {c : Set (Setoid ℕ)} (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty)
    (s : Finset (ℕ × ℕ)) :
    ∃ r ∈ c, ∀ p ∈ s, (∃ t ∈ c, t p.1 p.2) → r p.1 p.2 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨r,hr⟩ := ne
    exact ⟨r,hr,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,good⟩ := ih
    by_cases h : ∃ t ∈ c, t a.1 a.2
    · obtain ⟨t,ht,ha⟩ := h
      rcases hc.total hr ht with le | le
      · refine ⟨t,ht,?_⟩
        intro p hp hp'
        rcases mem_insert.mp hp with rfl | hp
        · exact ha
        · exact Setoid.le_def.mp le (good _ hp hp')
      · refine ⟨r,hr,?_⟩
        intro p hp hp'
        rcases mem_insert.mp hp with rfl | hp
        · exact Setoid.le_def.mp le ha
        · exact good _ hp hp'
    · refine ⟨r,hr,?_⟩
      intro p hp hp'
      rcases mem_insert.mp hp with rfl | hp
      · exact (h hp').elim
      · exact good _ hp hp'

/-- An increasing union cannot collapse to a finite quotient if each
quotient map lifts edges at every vertex. Otherwise finitely many
representatives and their neighbors would already certify collapse in
one of the given quotients. -/
lemma chain_projection (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (P : (ℕ → ℕ) → Prop) (onto : ∀ p, P p → Surjective p)
    (lift : ∀ p, P p → ∀ x b, (G.map p).Adj (p x) b → ∃ y, G.Adj x y ∧ p y = b)
    {c : Set (Setoid ℕ)} (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty)
    (valid : ∀ r ∈ c, ∃ p, P p ∧ r = Setoid.ker p) :
    ∃ π : ℕ → ℕ, Surjective π ∧ (∀ r ∈ c, r ≤ Setoid.ker π) ∧
      ∀ s : Finset ℕ, ∃ q, P q ∧ (∀ x y, q x = q y → π x = π y) ∧
        ∀ x ∈ s, ∀ y ∈ s, π x = π y → q x = q y := by
  let R : Setoid ℕ := {
    r := fun x y => ∃ r ∈ c, r x y
    iseqv := by
      refine ⟨?_,?_,?_⟩
      · obtain ⟨r,hr⟩ := ne
        exact fun x => ⟨r,hr,r.iseqv.refl x⟩
      · rintro _ _ ⟨r,hr,h⟩
        exact ⟨r,hr,r.iseqv.symm h⟩
      · rintro x y z ⟨r,hr,h⟩ ⟨t,ht,k⟩
        rcases hc.total hr ht with le | le
        · exact ⟨t,ht,t.iseqv.trans (Setoid.le_def.mp le h) k⟩
        · exact ⟨r,hr,r.iseqv.trans h (Setoid.le_def.mp le k)⟩ }
  let ρ := Quotient.mk R
  have exactR (x y : ℕ) : ρ x = ρ y ↔ R x y :=
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have stable (s : Finset ℕ) :
      ∃ q, P q ∧ (∀ x y, q x = q y → R x y) ∧
        ∀ x ∈ s, ∀ y ∈ s, R x y → q x = q y := by
    obtain ⟨r,hr,h⟩ := chain_stable hc ne (s ×ˢ s)
    obtain ⟨q,pq,rfl⟩ := valid r hr
    exact ⟨q,pq, fun _ _ e => ⟨_,hr,e⟩, fun x hx y hy => h (x,y) (mk_mem_product hx hy)⟩
  have inf : Infinite (Quotient R) := by
    by_contra! fin
    let := Fintype.ofFinite (Quotient R)
    let S := univ.image (Quotient.out (s := R))
    have cover (x : ℕ) : ∃ y ∈ S, R x y :=
      ⟨(ρ x).out, mem_image_of_mem _ (mem_univ _), (exactR _ _).mp (ρ x).out_eq.symm⟩
    let B := S ∪ S.biUnion (fun x => (loc x).toFinset)
    obtain ⟨q,pq,_,agree⟩ := stable B
    have rep (x : ℕ) (hx : x ∈ B) : ∃ y ∈ S, q x = q y := by
      obtain ⟨y,hy,e⟩ := cover x
      exact ⟨y,hy,agree x hx y (mem_union_left _ hy) e⟩
    have step (x y : ℕ) (adj : G.Adj x y)
        (h : ∃ a ∈ S, q x = q a) : ∃ a ∈ S, q y = q a := by
      obtain ⟨a,ha,e⟩ := h
      by_cases same : q x = q y
      · exact ⟨a,ha,same.symm.trans e⟩
      have edge : (G.map q).Adj (q a) (q y) := by
        rw [← e]
        exact (map_adj' _ _ _ _).mpr ⟨same,x,y,adj,rfl,rfl⟩
      obtain ⟨z,az,ez⟩ := lift q pq a _ edge
      have hz : z ∈ B :=
        mem_union_right _ (mem_biUnion.mpr ⟨a,ha,(loc a).mem_toFinset.mpr az⟩)
      obtain ⟨w,hw,ew⟩ := rep z hz
      exact ⟨w,hw,ez.symm.trans ew⟩
    obtain ⟨x,hx,_⟩ := cover 0
    have all (u : ℕ) : ∃ a ∈ S, q u = q a :=
      boundary_constant conn _ step x u ⟨x,hx,rfl⟩
    apply Set.infinite_univ (α := ℕ)
    apply (S.finite_toSet.image q).subset
    intro v _
    obtain ⟨u,rfl⟩ := onto q pq v
    obtain ⟨a,ha,e⟩ := all u
    exact ⟨a,ha,e.symm⟩
  obtain ⟨e⟩ : Nonempty (Quotient R ≃ ℕ) := nonempty_equiv_of_countable
  let π := e ∘ ρ
  have ker (x y : ℕ) : π x = π y ↔ R x y := e.injective.eq_iff.trans (exactR x y)
  refine ⟨π,e.surjective.comp Quotient.mk_surjective,?_,?_⟩
  · exact fun r hr => Setoid.le_def.mpr fun {x y} h => (ker x y).mpr ⟨r,hr,h⟩
  · intro s
    obtain ⟨q,hq,le,agree⟩ := stable s
    exact ⟨q,hq,fun x y h => (ker x y).mpr (le x y h),
      fun x hx y hy h => agree x hx y hy ((ker x y).mp h)⟩

/-- Passing to a limit of partitions preserves the ability to inject
one fiber into the other along edges. Finitely many vertices only test
finitely many identifications in the limit. -/
lemma fiber_injections (loc : ∀ x, (G.neighborSet x).Finite)
    (π : ℕ → ℕ) (x y : ℕ)
    (approx : ∀ s : Finset ℕ, ∃ m : ℕ → ℕ,
      (∀ u ∈ s, π u = π x → G.Adj u (m u) ∧ π (m u) = π y) ∧
      ∀ u ∈ s, ∀ v ∈ s, π u = π x → π v = π x → m u = m v → u = v) :
    ∃ f : {u // π u = π x} → {v // π v = π y},
      Injective f ∧ ∀ u, G.Adj u.val (f u).val := by
  choose m edge inj using approx
  let B (u : ℕ) := insert u (loc u).toFinset
  let M (s : Finset ℕ) (u : ℕ) : B u :=
    if h : u ∈ s ∧ π u = π x then
      ⟨m s u, mem_insert_of_mem ((loc u).mem_toFinset.mpr (edge s u h.1 h.2).1)⟩
    else ⟨u,mem_insert_self _ _⟩
  obtain ⟨f,agree⟩ := Finset.rado_selection (β := fun u => ↥(B u)) M
  have same (s : Finset ℕ) :
      ∃ t, s ⊆ t ∧ ∀ u ∈ s, π u = π x → (f u).val = m t u := by
    obtain ⟨t,st,h⟩ := agree s
    refine ⟨t,st,?_⟩
    intro u hu e
    rw [h u hu]
    simp only [M,dif_pos (And.intro (st hu) e)]
  have ok (u : ℕ) (hu : π u = π x) : G.Adj u (f u).val ∧ π (f u).val = π y := by
    obtain ⟨t,st,h⟩ := same {u}
    rw [h u (by simp) hu]
    exact edge t u (st (by simp)) hu
  refine ⟨fun u => ⟨_,(ok u.val u.property).2⟩, ?_, fun u => (ok u.val u.property).1⟩
  intro u v e
  obtain ⟨t,st,h⟩ := same {u.val,v.val}
  have hu : u.val ∈ ({u.val,v.val} : Finset ℕ) := by simp
  have hv : v.val ∈ ({u.val,v.val} : Finset ℕ) := by simp
  apply Subtype.ext
  apply inj t u.val (st hu) v.val (st hv) u.property v.property
  rw [← h _ hu u.property, ← h _ hv v.property]
  exact congrArg Subtype.val e

/-- The two injections admit a common perfect matching by the
relation-preserving form of Schröder–Bernstein. -/
lemma matching_limit (loc : ∀ x, (G.neighborSet x).Finite) (π : ℕ → ℕ)
    (P : (ℕ → ℕ) → Prop)
    (pairs : ∀ p, P p → ∀ a b, (G.map p).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | p u = a} {v | p v = b} ∧
        ∀ u, p u = a → G.Adj u (m u))
    (approx : ∀ s : Finset ℕ, ∃ q, P q ∧ (∀ x y, q x = q y → π x = π y) ∧
      ∀ x ∈ s, ∀ y ∈ s, π x = π y → q x = q y) :
    ∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u) := by
  have one (x y : ℕ) (e : G.Adj x y) (ne : π x ≠ π y) :
      ∃ f : {u // π u = π x} → {v // π v = π y},
        Injective f ∧ ∀ u, G.Adj u.val (f u).val := by
    apply fiber_injections loc π x y
    intro s
    obtain ⟨q,pq,le,agree⟩ := approx (insert x s)
    have adj : (G.map q).Adj (q x) (q y) :=
      (map_adj' _ _ _ _).mpr ⟨fun h => ne (le x y h),x,y,e,rfl,rfl⟩
    obtain ⟨m,bij,edge⟩ := pairs q pq _ _ adj
    have eq (u : ℕ) (hu : u ∈ s) (h : π u = π x) : q u = q x :=
      agree u (mem_insert_of_mem hu) x (mem_insert_self _ _) h
    exact ⟨m, fun u hu h => ⟨edge u (eq u hu h),le _ _ (bij.mapsTo (eq u hu h))⟩,
      fun u hu v hv eu ev => bij.injOn (eq u hu eu) (eq v hv ev)⟩
  intro a b adj
  obtain ⟨ne,x,y,e,rfl,rfl⟩ := (map_adj' _ _ _ _).mp adj
  obtain ⟨f,hf,af⟩ := one x y e ne
  obtain ⟨g,hg,ag⟩ := one y x e.symm ne.symm
  obtain ⟨h,bij,ah⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun u v => G.Adj u.val v.val) af (fun v => (ag v).symm)
  let m (u : ℕ) := if hu : π u = π x then (h ⟨u,hu⟩).val else u
  have act (u : ℕ) (hu : π u = π x) : m u = (h ⟨u,hu⟩).val := by simp [m,hu]
  refine ⟨m,⟨?_,?_,?_⟩,?_⟩
  · intro u hu
    change π (m u) = π y
    rw [act u hu]
    exact (h _).property
  · intro u hu v hv he
    rw [act u hu,act v hv] at he
    exact congrArg Subtype.val (bij.1 (Subtype.ext he))
  · intro v hv
    obtain ⟨u,eu⟩ := bij.2 ⟨v,hv⟩
    exact ⟨u.val,u.property,(act u.val u.property).trans (congrArg Subtype.val eu)⟩
  · intro u hu
    rw [act u hu]
    exact ah ⟨u,hu⟩

/-- For any family of projections lifting edges and any family of
automorphisms sending one fixed root to another, the images of a given
vertex have representatives in a single finite set. Follow a fixed walk
from the root, allowing a projected edge to collapse. -/
lemma bounded_reps (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (q : Finset ℕ → ℕ → ℕ)
    (lift : ∀ s x b, (G.map (q s)).Adj (q s x) b → ∃ y, G.Adj x y ∧ q s y = b)
    (f : ∀ s, G.map (q s) ≃g G.map (q s)) (x y : ℕ)
    (root : ∀ s, f s (q s x) = q s y) (u : ℕ) :
    ∃ B : Finset ℕ, ∀ s, ∃ v ∈ B, q s v = f s (q s u) := by
  obtain ⟨p⟩ := conn u x
  induction p with
  | nil => exact ⟨{y},fun s => ⟨y,by simp,(root s).symm⟩⟩
  | @cons a b c e tail ih =>
    obtain ⟨B,hB⟩ := ih root
    refine ⟨B ∪ B.biUnion (fun v => (loc v).toFinset),?_⟩
    intro s
    obtain ⟨v,hv,ev⟩ := hB s
    by_cases same : q s b = q s a
    · exact ⟨v,mem_union_left _ hv,ev.trans (congrArg (f s) same)⟩
    have adj : (G.map (q s)).Adj (q s v) (f s (q s a)) := by
      rw [ev]
      apply (f s).map_adj_iff.mpr
      exact (map_adj' _ _ _ _).mpr ⟨same,b,a,e.symm,rfl,rfl⟩
    obtain ⟨w,vw,ew⟩ := lift s v _ adj
    exact ⟨w,mem_union_right _ (mem_biUnion.mpr ⟨v,hv,(loc v).mem_toFinset.mpr vw⟩),ew⟩

/-- A function approximated by quotient automorphisms descends to
the limit projection, where it maps edges to edges or singletons. -/
lemma descend_limit (π : ℕ → ℕ) (surj : Surjective π) (q : Finset ℕ → ℕ → ℕ)
    (le : ∀ s x y, q s x = q s y → π x = π y)
    (agree : ∀ s, ∀ x ∈ s, ∀ y ∈ s, π x = π y → q s x = q s y)
    (lift : ∀ s x b, (G.map (q s)).Adj (q s x) b → ∃ y, G.Adj x y ∧ q s y = b)
    (f : ∀ s, G.map (q s) ≃g G.map (q s)) (F : ℕ → ℕ)
    (real : ∀ s : Finset ℕ, ∃ t, s ⊆ t ∧ ∀ u ∈ s, q t (F u) = f t (q t u)) :
    ∃ φ : ℕ → ℕ, (∀ u, φ (π u) = π (F u)) ∧
      ∀ a b, (G.map π).Adj a b → φ a ≠ φ b → (G.map π).Adj (φ a) (φ b) := by
  have ker (u v : ℕ) (e : π u = π v) : π (F u) = π (F v) := by
    obtain ⟨t,st,h⟩ := real {u,v}
    apply le t
    rw [h _ (by simp),h _ (by simp),agree t u (st (by simp)) v (st (by simp)) e]
  obtain ⟨r,hr⟩ := surj.hasRightInverse
  let φ (a : ℕ) := π (F (r a))
  have act (u : ℕ) : φ (π u) = π (F u) := ker _ _ (hr _)
  refine ⟨φ,act,?_⟩
  intro a b adj ne
  obtain ⟨diff,u,v,e,rfl,rfl⟩ := (map_adj' _ _ _ _).mp adj
  obtain ⟨t,_,h⟩ := real {u,v}
  have edge : (G.map (q t)).Adj (q t (F u)) (q t (F v)) := by
    rw [h _ (by simp),h _ (by simp)]
    apply (f t).map_adj_iff.mpr
    exact (map_adj' _ _ _ _).mpr ⟨fun eq => diff (le t _ _ eq),u,v,e,rfl,rfl⟩
  obtain ⟨w,uw,ew⟩ := lift t _ _ edge
  exact (map_adj' _ _ _ _).mpr
    ⟨ne,F u,w,uw,(act u).symm,(le t _ _ ew).trans (act v).symm⟩

/-- Transitivity is closed under these limits, even when the partitions
are not invariant under the automorphisms of the original graph.
Rado selection is applied to representatives for each automorphism and
its inverse simultaneously. -/
lemma transitive_limit (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (π : ℕ → ℕ) (surj : Surjective π) (P : (ℕ → ℕ) → Prop)
    (lift : ∀ p, P p → ∀ x b, (G.map p).Adj (p x) b → ∃ y, G.Adj x y ∧ p y = b)
    (transitive : ∀ p, P p → ∀ a b, ∃ f : G.map p ≃g G.map p, f a = b)
    (approx : ∀ s : Finset ℕ, ∃ q, P q ∧ (∀ x y, q x = q y → π x = π y) ∧
      ∀ x ∈ s, ∀ y ∈ s, π x = π y → q x = q y) :
    ∀ a b, ∃ φ : G.map π ≃g G.map π, φ a = b := by
  intro a b
  obtain ⟨x,rfl⟩ := surj a
  obtain ⟨y,rfl⟩ := surj b
  choose q pq le agree using approx
  have up := fun s => lift (q s) (pq s)
  choose f root using fun s => transitive (q s) (pq s) (q s x) (q s y)
  choose B hB using bounded_reps conn loc q up f x y root
  choose C hC using bounded_reps conn loc q up (fun s => (f s).symm) y x
    (fun s => by simp [← root s])
  choose l hl el using hB
  choose r hr er using hC
  let M (s : Finset ℕ) (u : ℕ) : ↥(B u) × ↥(C u) :=
    (⟨l u s,hl u s⟩,⟨r u s,hr u s⟩)
  obtain ⟨m,hm⟩ := Finset.rado_selection (β := fun u => ↥(B u) × ↥(C u)) M
  let F (u : ℕ) := (m u).1.val
  let R (u : ℕ) := (m u).2.val
  have real (s : Finset ℕ) :
      ∃ t, s ⊆ t ∧ ∀ u ∈ s, q t (F u) = f t (q t u) ∧ q t (R u) = (f t).symm (q t u) := by
    obtain ⟨t,st,h⟩ := hm s
    refine ⟨t,st,?_⟩
    intro u hu
    unfold F R
    rw [h u hu]
    exact ⟨el u t,er u t⟩
  obtain ⟨φ,hφ,eφ⟩ := descend_limit π surj q le agree up f F (by
    intro s
    obtain ⟨t,st,h⟩ := real s
    exact ⟨t,st,fun u hu => (h u hu).1⟩)
  obtain ⟨ψ,hψ,eψ⟩ := descend_limit π surj q le agree up (fun s => (f s).symm) R (by
    intro s
    obtain ⟨t,st,h⟩ := real s
    exact ⟨t,st,fun u hu => (h u hu).2⟩)
  have left : LeftInverse ψ φ := by
    intro a
    obtain ⟨u,rfl⟩ := surj a
    rw [hφ,hψ]
    obtain ⟨t,_,h⟩ := real {u,F u}
    apply le t
    rw [(h _ (by simp)).2,(h _ (by simp)).1]
    simp
  have right : RightInverse ψ φ := by
    intro a
    obtain ⟨u,rfl⟩ := surj a
    rw [hψ,hφ]
    obtain ⟨t,_,h⟩ := real {u,R u}
    apply le t
    rw [(h _ (by simp)).1,(h _ (by simp)).2]
    simp
  let i : G.map π ≃g G.map π := {
    toEquiv := ⟨φ,ψ,left,right⟩
    map_rel_iff' := by
      intro u v
      change (G.map π).Adj (φ u) (φ v) ↔ (G.map π).Adj u v
      refine ⟨fun h => ?_,fun h => eφ _ _ h (left.injective.ne h.ne)⟩
      simpa only [left u,left v] using eψ _ _ h (right.injective.ne h.ne) }
  refine ⟨i,?_⟩
  change φ (π x) = π y
  rw [hφ]
  obtain ⟨t,_,h⟩ := real {x}
  exact le t _ _ ((h x (by simp)).1.trans (root t))

/-- Lift a matching between sets of quotient vertices by matching
the corresponding fibers separately. -/
lemma lift_bijOn (π : ℕ → ℕ)
    (pairs : ∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u))
    {A B : Set ℕ} {h : ℕ → ℕ} (bij : Set.BijOn h A B)
    (edge : ∀ a ∈ A, (G.map π).Adj a (h a)) :
    ∃ H : ℕ → ℕ, Set.BijOn H (π ⁻¹' A) (π ⁻¹' B) ∧
      ∀ x, π x ∈ A → G.Adj x (H x) ∧ π (H x) = h (π x) := by
  choose! m bm em using fun a ha => pairs a _ (edge a ha)
  let H (x : ℕ) := m (π x) x
  have act (x : ℕ) (hx : π x ∈ A) : π (H x) = h (π x) := (bm _ hx).mapsTo rfl
  refine ⟨H,⟨?_,?_,?_⟩,fun x hx => ⟨em _ hx x rfl,act x hx⟩⟩
  · intro x hx
    change π (H x) ∈ B
    rw [act x hx]
    exact bij.mapsTo hx
  · intro x hx y hy eq
    have e : π x = π y := by
      apply bij.injOn hx hy
      rw [← act x hx,← act y hy,eq]
    apply (bm _ hx).injOn (show π x = π x from rfl) e.symm
    unfold H at eq
    rw [← e] at eq
    exact eq
  · intro y hy
    obtain ⟨a,ha,ea⟩ := bij.surjOn hy
    obtain ⟨x,hx,ex⟩ := (bm _ ha).surjOn (show π y = h a from ea.symm)
    change π x = a at hx
    refine ⟨x,show π x ∈ A from hx.symm ▸ ha,?_⟩
    unfold H
    rw [hx,ex]

/-- Lifting a spanning double-ray factor works with infinite fibers too.
A finite cycle upstairs would project to a finite return downstairs. -/
lemma lift_factor (π : ℕ → ℕ)
    (pairs : ∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u))
    (p : Equiv.Perm ℕ) (step : ∀ a, (G.map π).Adj a (p a))
    (aper : ∀ a, ∀ n : ℕ, 0 < n → (p ^ n) a ≠ a) :
    ∃ f : Equiv.Perm ℕ, (∀ x, G.Adj x (f x)) ∧
      (∀ x, π (f x) = p (π x)) ∧ ∀ x, ∀ n : ℕ, 0 < n → (f ^ n) x ≠ x := by
  obtain ⟨F,bF,aF⟩ := lift_bijOn π pairs (Set.bijOn_univ.mpr p.bijective)
    (fun a _ => step a)
  let f : Equiv.Perm ℕ := Equiv.ofBijective F (Set.bijOn_univ.mp bF)
  have act (x : ℕ) : π (f x) = p (π x) := (aF x trivial).2
  refine ⟨f,fun x => (aF x trivial).1,act,?_⟩
  intro x n pos fix
  have iter (i : ℕ) : π ((f ^ i) x) = (p ^ i) (π x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,act,ih]
  exact aper (π x) n pos ((iter n).symm.trans (congrArg π fix))

/-- Matched projections compose. -/
lemma compose_pairs (π σ : ℕ → ℕ)
    (pairs : ∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u))
    (more : ∀ a b, ((G.map π).map σ).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | σ u = a} {v | σ v = b} ∧
        ∀ u, σ u = a → (G.map π).Adj u (m u)) :
    ∀ a b, (G.map (σ ∘ π)).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | (σ ∘ π) u = a} {v | (σ ∘ π) v = b} ∧
        ∀ u, (σ ∘ π) u = a → G.Adj u (m u) := by
  intro a b e
  rw [← SimpleGraph.map_map] at e
  obtain ⟨h,bh,ah⟩ := more a b e
  obtain ⟨m,bm,am⟩ := lift_bijOn π pairs bh ah
  exact ⟨m,bm,fun x hx => (am x hx).1⟩

/-- A connected locally finite transitive graph has a transitive
infinite quotient admitting matchings across adjacent fibers and no
proper further transitive infinite quotient of that form. -/
theorem terminal_quotient (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) :
    ∃ π : ℕ → ℕ, Surjective π ∧ (G.map π).Connected ∧
      (∀ a, ((G.map π).neighborSet a).Finite) ∧
      (∀ a b, ∃ f : G.map π ≃g G.map π, f a = b) ∧
      (∀ a b, (G.map π).Adj a b →
        ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
          ∀ u, π u = a → G.Adj u (m u)) ∧
      ∀ σ : ℕ → ℕ, Surjective σ →
        (∀ a b, ∃ f : (G.map π).map σ ≃g (G.map π).map σ, f a = b) →
        (∀ a b, ((G.map π).map σ).Adj a b →
          ∃ m : ℕ → ℕ, Set.BijOn m {u | σ u = a} {v | σ v = b} ∧
            ∀ u, σ u = a → (G.map π).Adj u (m u)) → Injective σ := by
  let P (p : ℕ → ℕ) : Prop :=
    Surjective p ∧ (∀ x y, ∃ f : G.map p ≃g G.map p, f x = y) ∧
      ∀ a b, (G.map p).Adj a b →
        ∃ m : ℕ → ℕ, Set.BijOn m {u | p u = a} {v | p v = b} ∧
          ∀ u, p u = a → G.Adj u (m u)
  let S : Set (Setoid ℕ) := {r | ∃ p, P p ∧ r = Setoid.ker p}
  have start : Setoid.ker (id : ℕ → ℕ) ∈ S := by
    refine ⟨id,⟨surjective_id,by rw [SimpleGraph.map_id]; exact tr,?_⟩,rfl⟩
    intro a b e
    rw [SimpleGraph.map_id] at e
    refine ⟨fun _ => b,⟨fun _ _ => rfl,?_,?_⟩,?_⟩
    · exact fun _ hx _ hy _ => (show _ = a from hx).trans (show _ = a from hy).symm
    · exact fun y hy => ⟨a,rfl,(show y = b from hy).symm⟩
    · intro u h
      exact (show u = a from h).symm ▸ e
  have lift (p : ℕ → ℕ) (hp : P p) (x b : ℕ) (e : (G.map p).Adj (p x) b) :
      ∃ y, G.Adj x y ∧ p y = b := by
    obtain ⟨m,bm,am⟩ := hp.2.2 _ _ e
    exact ⟨m x,am x rfl,bm.mapsTo rfl⟩
  have chain (c : Set (Setoid ℕ)) (sub : c ⊆ S) (hc : IsChain (· ≤ ·) c)
      (r : Setoid ℕ) (hr : r ∈ c) : ∃ ub ∈ S, ∀ t ∈ c, t ≤ ub := by
    obtain ⟨π,surj,coarse,approx⟩ := chain_projection conn loc P (fun _ h => h.1)
      lift hc ⟨r,hr⟩ (fun _ h => sub h)
    have trans := transitive_limit conn loc π surj P lift (fun _ h => h.2.1) approx
    have pairs := matching_limit loc π P (fun _ h => h.2.2) approx
    exact ⟨_,⟨π,⟨surj,trans,pairs⟩,rfl⟩,coarse⟩
  obtain ⟨r,_,maxr⟩ := zorn_le_nonempty₀ S chain _ start
  obtain ⟨π,hπ,rfl⟩ := maxr.prop
  refine ⟨π,hπ.1,?_,?_,hπ.2.1,hπ.2.2,?_⟩
  · refine ⟨?_⟩
    intro a b
    obtain ⟨x,rfl⟩ := hπ.1 a
    obtain ⟨y,rfl⟩ := hπ.1 b
    refine boundary_constant conn (fun v => (G.map π).Reachable (π x) (π v)) ?_
      x y (Reachable.refl _)
    intro u v e h
    by_cases same : π u = π v
    · rwa [← same]
    · exact h.trans ((map_adj' _ _ _ _).mpr ⟨same,u,v,e,rfl,rfl⟩).reachable
  · intro a
    obtain ⟨x,rfl⟩ := hπ.1 a
    apply ((loc x).image π).subset
    intro b e
    obtain ⟨y,xy,ey⟩ := lift π hπ x b e
    exact ⟨y,xy,ey⟩
  · intro σ os ts ms
    have valid : P (σ ∘ π) := by
      refine ⟨os.comp hπ.1,?_,compose_pairs π σ hπ.2.2 ms⟩
      rw [← SimpleGraph.map_map]
      exact ts
    have le : Setoid.ker (σ ∘ π) ≤ Setoid.ker π :=
      maxr.le_of_ge ⟨_,valid,rfl⟩ (Setoid.le_def.mpr fun {_ _} h => congrArg σ h)
    intro a b e
    obtain ⟨x,rfl⟩ := hπ.1 a
    obtain ⟨y,rfl⟩ := hπ.1 b
    exact Setoid.le_def.mp le e

lemma double_ray_shift {T : Type} (e : T × ℤ ≃ ℕ)
    (step : ∀ c i, G.Adj (e (c,i)) (e (c,i+1))) :
    ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
      ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
  let s : Equiv.Perm (T × ℤ) := {
    toFun := fun z => (z.1,z.2+1)
    invFun := fun z => (z.1,z.2-1)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }
  let p : Equiv.Perm ℕ := (e.symm.trans s).trans e
  have act (c : T) (i : ℤ) : p (e (c,i)) = e (c,i+1) := by
    change e (s (e.symm (e (c,i)))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨p,?_,?_⟩
  · intro x
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    rw [act]
    exact step _ _
  · intro x n pos fix
    obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective x
    have iter (j : ℕ) : (p ^ j) (e (c,i)) = e (c,i+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,ih,act,Nat.cast_succ,add_assoc]
    rw [iter] at fix
    have eq : i + (n : ℤ) = i := congrArg Prod.snd (e.injective fix)
    omega

/-- In particular, a two-ended quotient suffices even if the given
graph has a different number of ends. -/
theorem factor_from_two_ended_projection (π : ℕ → ℕ)
    (conn : (G.map π).Connected) (loc : ∀ x, ((G.map π).neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G.map π ≃g G.map π, f x = y)
    (pairs : ∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u))
    (ends : Nat.card (G.map π).end = 2) :
    ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
      ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
  obtain ⟨_,_,e,step⟩ := finite_hamilton_cover conn loc tr ends
  obtain ⟨p,hp,ap⟩ := double_ray_shift e step
  obtain ⟨f,hf,_,af⟩ := lift_factor π pairs p hp ap
  exact ⟨f,hf,af⟩

/-- One end and no proper quotient of the specified form. -/
def H1 : Prop := ∀ G : SimpleGraph ℕ, G.Connected →
  (∀ x, (G.neighborSet x).Finite) → (∀ x y, ∃ f : G ≃g G, f x = y) →
  (∃ e : G.end, ∀ f : G.end, f = e) →
  (∀ π : ℕ → ℕ, Surjective π →
    (∀ a b, ∃ f : G.map π ≃g G.map π, f a = b) →
    (∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u)) → Injective π) →
  ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x

/-- At least three ends and no proper quotient of the specified form. -/
def H2 : Prop := ∀ G : SimpleGraph ℕ, G.Connected →
  (∀ x, (G.neighborSet x).Finite) → (∀ x y, ∃ f : G ≃g G, f x = y) →
  (∃ e f g : G.end, e ≠ f ∧ e ≠ g ∧ f ≠ g) →
  (∀ π : ℕ → ℕ, Surjective π →
    (∀ a b, ∃ f : G.map π ≃g G.map π, f a = b) →
    (∀ a b, (G.map π).Adj a b →
      ∃ m : ℕ → ℕ, Set.BijOn m {u | π u = a} {v | π v = b} ∧
        ∀ u, π u = a → G.Adj u (m u)) → Injective π) →
  ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
    ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x

theorem factor_of_terminal_cases (one : H1) (many : H2)
    (conn : G.Connected) (loc : ∀ x, (G.neighborSet x).Finite)
    (tr : ∀ x y, ∃ f : G ≃g G, f x = y) :
    ∃ p : Equiv.Perm ℕ, (∀ x, G.Adj x (p x)) ∧
      ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
  obtain ⟨π,_,con,fin,trans,pairs,last⟩ := terminal_quotient conn loc tr
  let Q := G.map π
  by_cases two : Nat.card Q.end = 2
  · exact factor_from_two_ended_projection π con fin trans pairs two
  have factor : ∃ p : Equiv.Perm ℕ, (∀ x, Q.Adj x (p x)) ∧
      ∀ x, ∀ n : ℕ, 0 < n → (p ^ n) x ≠ x := by
    let : Q.LocallyFinite := fun x => (fin x).fintype
    have : Fact Q.Preconnected := ⟨con.preconnected⟩
    obtain ⟨a,ha⟩ := Q.nonempty_ends_of_infinite
    let e : Q.end := ⟨a,ha⟩
    by_cases h : ∀ f : Q.end, f = e
    · exact one Q con fin trans ⟨e,h⟩ last
    push Not at h
    obtain ⟨f,ne⟩ := h
    have third : ∃ g : Q.end, e ≠ g ∧ f ≠ g := by
      by_contra! no
      apply two
      apply Nat.card_eq_two_iff.mpr
      refine ⟨e,f,ne.symm,Set.eq_univ_of_forall fun g => ?_⟩
      by_cases eq : e = g
      · exact Or.inl eq.symm
      · exact Or.inr (no g eq).symm
    obtain ⟨g,hg⟩ := third
    exact many Q con fin trans ⟨e,f,g,ne.symm,hg⟩ last
  obtain ⟨p,hp,ap⟩ := factor
  obtain ⟨f,hf,_,af⟩ := lift_factor π pairs p hp ap
  exact ⟨f,hf,af⟩

theorem main : H1 → H2 → OMA.R_mo_440608_R1.H2 := by
  intro one many G conn loc tr S r _ _ _ _ _ _ _ _
  obtain ⟨p,edge,aper⟩ := factor_of_terminal_cases one many conn loc tr
  refine ⟨p.symm,p,?_,?_,?_⟩
  · intro v _
    refine ⟨?_,edge v,?_⟩
    · simpa only [p.apply_symm_apply] using (edge (p.symm v)).symm
    · intro eq
      apply aper v 2 (by decide)
      rw [pow_two,Equiv.Perm.mul_apply,← eq,p.apply_symm_apply]
  · exact fun _ _ _ _ => p.eq_symm_apply.symm.trans eq_comm
  · intro v _ j pos _ _
    rw [← Equiv.Perm.coe_pow]
    exact aper v j pos

end OMA.R_mo_440608_R1_H2_R2
