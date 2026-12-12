import OMAStatements.S_mo_369515

/-!
# Pascal blocks of the symmetrized Boolean zeta matrix

Source: Mare, https://mathoverflow.net/questions/369515. Richard Stanley suggested
the isotypic decomposition in the comments. See also P. Feinsilver,
https://arxiv.org/abs/1102.0368 on the Boolean lattice representation.
Credit for the symmetric-power approach and numerical evidence goes to the desk
notes of CydeWeys (434684), dtcrb (473365), SRestia (974375) and
sunidhiashtekar (1978865). The following proofs use explicit matrices.

For degree d the block is U+D where U(i,j) = choose(j,i) and D reverses
both indices. The matrix of multiplication (v,w) ↦ yv+xw on binary forms
has kernel t ↦ (xt,−yt). Choosing a section gives simultaneous triangular
forms for both shears. Tensoring with the other Boolean coordinates proves
a two-neighbor recursion. Iteration gives exact ballot-number multiplicities
and a union formula for the irreducible factors, with no size restriction.
The multiplicity of 2 in even ranks is proved to be the Catalan number,
and the corresponding odd-rank Catalan lower bound for 3 is unconditional.
Theorem multiplicity_zero gives the exact nullity in odd rank.
Theorems multiplicity_even_signs and multiplicity_odd_signs give the exact
multiplicities of both 1 and -1 in every positive rank.
The odd-rank equality for 3 is equivalent to avoiding 3 in degrees 4a+1 with a>0,
where only reversal-symmetric eigenvectors can occur.

SRestia (desk notes 967938 and 974375) proposed and announced the
unconditional lower bound via two trial tensors in opposite complement
sectors. Here the disjointness matrix gives an explicit spectral bound.
The two new factors are distinguished by the rational odd projection.
This proves the lower bound and removes the need for a separate hypothesis
on collisions between blocks. Only local upper bounds for even and odd Pascal
blocks remain. The odd case alone would imply the odd-rank multiplicity
conjecture.

Theorem two_new_simple_factors proves unconditionally that each step adds
two distinct irreducible factors of multiplicity one. The proof combines
a spectral bound in degrees at least 15 with short Krylov certificates
for degrees 5 to 14. Under the local upper bound for the relevant parity,
remaining_multiplicities gives the complete set of exponents away from
0 and ±1. Theorem quadratic_multiplicity treats Mare's proposed A000245
sequence, with an unconditional lower bound and a conditional equality.
-/

namespace OMA.R_mo_369515_R3

open OMA.S_mo_369515
open Matrix
open scoped Kronecker

/- The d-dimensional symmetric power has degree d−1. Dimension zero
   gives an empty matrix, so one formula includes the boundary.
   U and D are the two Pascal matrices. X and Y multiply by the variables. -/
section Pascal
variable (U D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ)
  (X Y : ∀ d : ℕ, Matrix (Fin (d+1)) (Fin d) ℚ)
  (hu : ∀ d i j, U d i j = (Nat.choose j.val i.val : ℚ))
  (hd : ∀ d i j, D d i j = (Nat.choose j.rev.val i.rev.val : ℚ))
  (hx : ∀ d i j, X d i j = if i = j.succ then 1 else 0)
  (hy : ∀ d i j, Y d i j = if i = j.castSucc then 1 else 0)

include hx in
lemma timesX {d : ℕ} {ι : Type} (A : Matrix ι (Fin (d+1)) ℚ) (i : ι) (j : Fin d) :
    (A * X d) i j = A i j.succ := by
  simp [Matrix.mul_apply, hx]

include hy in
lemma timesY {d : ℕ} {ι : Type} (A : Matrix ι (Fin (d+1)) ℚ) (i : ι) (j : Fin d) :
    (A * Y d) i j = A i j.castSucc := by
  simp [Matrix.mul_apply, hy]

include hx in
lemma Xtimes {d : ℕ} {ι : Type} (A : Matrix (Fin d) ι ℚ) (i : Fin d) (j : ι) :
    (X d * A) i.succ j = A i j := by
  simp [Matrix.mul_apply, hx]

include hy in
lemma Ytimes {d : ℕ} {ι : Type} (A : Matrix (Fin d) ι ℚ) (i : Fin d) (j : ι) :
    (Y d * A) i.castSucc j = A i j := by
  simp [Matrix.mul_apply, hy]

lemma last_ne_castSucc {d : ℕ} (i : Fin d) : Fin.last d ≠ i.castSucc := by
  simp [Fin.ext_iff]
  omega

lemma zero_ne_succ {d : ℕ} (i : Fin d) : (0 : Fin (d+1)) ≠ i.succ := by
  simp [Fin.ext_iff]

include hu hx hy in
lemma upper_shear (d : ℕ) :
    U (d+1) * Y d = Y d * U d ∧ U (d+1) * X d = (Y d + X d) * U d := by
  constructor
  · ext i j
    rw [timesY Y hy]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [Matrix.mul_apply, hy, hu, Nat.choose_eq_zero_of_lt j.isLt, last_ne_castSucc]
    · rw [Ytimes Y hy]
      simp [hu]
  · ext i j
    rw [timesX X hx, Matrix.add_mul, Matrix.add_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · have bound := j.isLt
      have hh : (0 : Fin (d+1)) = (⟨0, by omega⟩ : Fin d).castSucc := rfl
      rw [hh, Ytimes Y hy]
      simp [hu, Matrix.mul_apply, hx, Fin.ext_iff]
    · rw [Xtimes X hx]
      by_cases h : k.val + 1 < d
      · let l : Fin d := ⟨k.val+1,h⟩
        have hh : k.succ = l.castSucc := rfl
        rw [hh, Ytimes Y hy]
        simp [hu, l, Nat.choose_succ_succ, add_comm]
      · have hh : k.succ = Fin.last d := by ext; simp; omega
        have hk := Nat.choose_eq_zero_of_lt (show j.val < k.val+1 by omega)
        rw [hh]
        simp [Matrix.mul_apply, hy, hu, last_ne_castSucc,
          show d = k.val + 1 by omega, Nat.choose_succ_succ, hk]

include hd hx hy in
lemma lower_shear (d : ℕ) :
    D (d+1) * X d = X d * D d ∧ D (d+1) * Y d = (Y d + X d) * D d := by
  constructor
  · ext i j
    rw [timesX X hx]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [hd, Fin.rev_succ, Fin.val_castSucc, Fin.rev_zero, Fin.val_last,
         Nat.choose_eq_zero_of_lt j.rev.isLt, Matrix.mul_apply, hx, zero_ne_succ,
         if_false, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    · rw [Xtimes X hx]
      simp [hd, Fin.rev_succ]
  · ext i j
    rw [timesY Y hy, Matrix.add_mul, Matrix.add_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have bound := j.isLt
      let l : Fin d := ⟨d-1, by omega⟩
      have hh : Fin.last d = l.succ := by ext; simp [l]; omega
      rw [hh, Xtimes X hx, ← hh]
      simp [hd, Matrix.mul_apply, hy, last_ne_castSucc, l, Fin.val_rev, show d-1+1=d by omega]
    · rw [Ytimes Y hy]
      by_cases h : 0 < k.val
      · let l : Fin d := ⟨k.val-1,by omega⟩
        have hh : k.castSucc = l.succ := by ext; simp [l]; omega
        rw [hh, Xtimes X hx, ← hh]
        have hl : l.rev.val = k.rev.val + 1 := by simp [Fin.val_rev, l]; omega
        simp only [hd, Fin.rev_castSucc, Fin.val_succ, Nat.choose_succ_succ, hl, Nat.cast_add]
      · have hh : k.castSucc = 0 := by ext; simp; omega
        have hv : k.rev.val + 1 = d := by simp [Fin.val_rev]; omega
        have hk := Nat.choose_eq_zero_of_lt (show j.rev.val < k.rev.val + 1 by omega)
        have hz : (X d * D d) k.castSucc j = 0 := by
          rw [hh]
          simp [Matrix.mul_apply, hx, zero_ne_succ]
        rw [hz]
        simp only [hd, Fin.rev_castSucc, Fin.val_succ, Nat.choose_succ_succ, hk, add_zero]

include hu hd hx hy in
lemma split_pascal (m : ℕ) :
    ∃ (P : Matrix (Fin (m+2) ⊕ Fin m) (Fin (m+1) ⊕ Fin (m+1)) ℚ)
      (S : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+2) ⊕ Fin m) ℚ)
      (A B : Matrix (Fin m) (Fin (m+2)) ℚ),
      P * S = 1 ∧
      P * fromBlocks (U (m+1)) (U (m+1)) 0 (U (m+1)) * S =
        fromBlocks (U (m+2)) 0 A (U m) ∧
      P * fromBlocks (D (m+1)) 0 (D (m+1)) (D (m+1)) * S =
        fromBlocks (D (m+2)) 0 B (D m) := by
  let Z : Matrix (Fin (m+1)) (Fin (m+2)) ℚ :=
    fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hz : Y (m+1) * Z + X (m+1) * (X (m+1))ᵀ = 1 := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · have h0 : (0 : Fin (m+2)) = (0 : Fin (m+1)).castSucc := rfl
      rw [Matrix.add_apply, h0, Ytimes Y hy, ← h0]
      simp [Z, Matrix.mul_apply, hx, Matrix.one_apply, eq_comm]
    · rw [Matrix.add_apply, Xtimes X hx]
      have ha : (Y (m+1) * Z) k.succ j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l = 0
        · subst l
          rw [hy, if_neg (show k.succ ≠ (0 : Fin (m+1)).castSucc from Fin.succ_ne_zero k), zero_mul]
        · simp [Z,hl]
      rw [ha, zero_add, transpose_apply, hx, Matrix.one_apply]
      simp [eq_comm]
  have hxy : Y (m+1) * X m + X (m+1) * (-Y m) = 0 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero]
    ext i j
    rw [timesX X hx, timesY Y hy, hx, hy]
    rfl
  have hxz : (X m)ᵀ * Z = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i.succ
    · simp [hk, Z]
    · simp [hx, hk]
  have hxx : (X m)ᵀ * X m = 1 := by
    ext i j
    rw [timesX X hx, transpose_apply, hx, Matrix.one_apply]
    simp [eq_comm]
  let P := fromBlocks (Y (m+1)) (X (m+1)) (X m)ᵀ 0
  let S := fromBlocks Z (X m) (X (m+1))ᵀ (-Y m)
  refine ⟨P, S, (X m)ᵀ * U (m+1) * Z + (X m)ᵀ * U (m+1) * (X (m+1))ᵀ,
    (X m)ᵀ * D (m+1) * Z, ?_, ?_, ?_⟩
  · simp only [P, S, fromBlocks_multiply, hz, hxy, hxz, hxx,
      Matrix.zero_mul, add_zero, fromBlocks_one]
  · have ⟨uy,ux⟩ := upper_shear U X Y hu hx hy (m+1)
    have ⟨uy',ux'⟩ := upper_shear U X Y hu hx hy m
    rw [Matrix.add_mul] at ux
    simp only [P, S, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [← ux, ← uy, fromBlocks_inj]
    refine ⟨?_, ?_, rfl, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hz, Matrix.mul_one]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hxy, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_neg, ux', uy',
        ← Matrix.mul_add, Matrix.add_mul, ← sub_eq_add_neg, add_sub_cancel_left, ← Matrix.mul_assoc, hxx,
        Matrix.one_mul]
  · have ⟨dx,dy⟩ := lower_shear D X Y hd hx hy (m+1)
    have ⟨dx',_⟩ := lower_shear D X Y hd hx hy m
    rw [Matrix.add_mul] at dy
    simp only [P, S, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← dy, ← dx, fromBlocks_inj]
    refine ⟨?_, ?_, rfl, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hz, Matrix.mul_one]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hxy, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, dx', ← Matrix.mul_assoc, hxx, Matrix.one_mul]

end Pascal

section Tensor
variable {α β γ τ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype τ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq τ]

lemma change_basis (P : Matrix α β ℚ) (S : Matrix β α ℚ)
    (hc : Fintype.card α = Fintype.card β) (hp : P * S = 1) (W : Matrix β β ℚ) :
    (P * W * S).charpoly = W.charpoly := by
  have hs := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ hc).mp hp
  rw [Matrix.charpoly_mul_comm_of_le _ _ hc.ge, hc, Nat.sub_self, pow_zero, one_mul,
    ← Matrix.mul_assoc, hs, Matrix.one_mul]

lemma tensor_triangular (P : Matrix (α ⊕ β) γ ℚ) (S : Matrix γ (α ⊕ β) ℚ)
    (hc : Fintype.card (α ⊕ β) = Fintype.card γ) (hp : P * S = 1)
    (U V : Matrix γ γ ℚ)
    (A B : Matrix α α ℚ) (F G : Matrix β β ℚ) (J K : Matrix β α ℚ)
    (hu : P * U * S = fromBlocks A 0 J F)
    (hv : P * V * S = fromBlocks B 0 K G)
    (R T : Matrix τ τ ℚ) :
    (R ⊗ₖ U + T ⊗ₖ V).charpoly =
      (R ⊗ₖ A + T ⊗ₖ B).charpoly * (R ⊗ₖ F + T ⊗ₖ G).charpoly := by
  have h₁ : ((1 : Matrix τ τ ℚ) ⊗ₖ P) * ((1 : Matrix τ τ ℚ) ⊗ₖ S) = 1 := by
    rw [← mul_kronecker_mul, hp, Matrix.mul_one, one_kronecker_one]
  have h₂ : Fintype.card (τ × (α ⊕ β)) = Fintype.card (τ × γ) := by
    rw [Fintype.card_prod, Fintype.card_prod, hc]
  rw [← change_basis _ _ h₂ h₁, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hu, hv, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  let e := Equiv.prodSumDistrib τ α β
  have distribute (A : Matrix α α ℚ) (F : Matrix β β ℚ)
      (J : Matrix β α ℚ) (R : Matrix τ τ ℚ) :
      reindex e e (R ⊗ₖ fromBlocks A 0 J F) =
        fromBlocks (R ⊗ₖ A) 0 (R ⊗ₖ J) (R ⊗ₖ F) := by
    ext i j
    rcases i with ⟨t,i⟩ | ⟨t,i⟩ <;> rcases j with ⟨u,j⟩ | ⟨u,j⟩
    · rfl
    · change R t u * 0 = 0
      exact mul_zero _
    · rfl
    · rfl
  have he (L N : Matrix (τ × (α ⊕ β)) (τ × (α ⊕ β)) ℚ) :
      reindex e e (L + N) = reindex e e L + reindex e e N := rfl
  rw [← charpoly_reindex e, he, distribute, distribute, fromBlocks_add, add_zero,
      charpoly_fromBlocks_zero₁₂]

end Tensor

/-- Separate the fresh bit of a subset. The reindexing is the same for both shears. -/
lemma bit_reindex (n : ℕ) :
    ∃ e : (Finset (Fin n) ⊕ Finset (Fin n)) ≃ Finset (Fin (n+1)),
      reindex e.symm e.symm (C (n+1)) = fromBlocks (C n) (C n) 0 (C n) ∧
      (∀ i, (e (Sum.inl i))ᶜ = e (Sum.inr iᶜ)) ∧
      (∀ i, (e (Sum.inl i)).card = i.card) ∧
      (∀ i, (e (Sum.inr i)).card = i.card+1) := by
  let f : Finset (Fin n) → Finset (Fin (n+1)) := fun s => s.map (Fin.succEmb n)
  have hz (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ f s := by simp [f]
  have h₁ (s t : Finset (Fin n)) : f s ⊆ f t ↔ s ⊆ t := Finset.map_subset_map
  have h₂ (s t : Finset (Fin n)) : f s ⊆ insert 0 (f t) ↔ s ⊆ t := by
    rw [← h₁]
    refine ⟨fun h i hi => ?_, fun h => h.trans (Finset.subset_insert _ _)⟩
    exact (Finset.mem_insert.mp (h hi)).resolve_left fun he => hz s (he ▸ hi)
  let g : (Finset (Fin n) ⊕ Finset (Fin n)) → Finset (Fin (n+1)) :=
    Sum.elim f (fun t => insert 0 (f t))
  have hi : Function.Injective g := by
    rintro (s | s) (t | t) h
    · exact congrArg Sum.inl (Finset.map_injective _ h)
    · change f s = insert 0 (f t) at h
      exact False.elim (hz s (h.symm ▸ Finset.mem_insert_self _ _))
    · change insert 0 (f s) = f t at h
      exact False.elim (hz t (h ▸ Finset.mem_insert_self _ _))
    · have hst : f s ⊆ insert 0 (f t) :=
        (Finset.subset_insert 0 (f s)).trans (le_of_eq h)
      have hts : f t ⊆ insert 0 (f s) :=
        (Finset.subset_insert 0 (f t)).trans (le_of_eq h.symm)
      exact congrArg Sum.inr (Finset.Subset.antisymm ((h₂ s t).mp hst) ((h₂ t s).mp hts))
  have hc : Fintype.card (Finset (Fin n) ⊕ Finset (Fin n)) =
      Fintype.card (Finset (Fin (n+1))) := by simp [pow_succ, mul_two]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    intro i
    change (f i)ᶜ = insert 0 (f iᶜ)
    ext j
    cases j using Fin.cases with
    | zero => simp [hz]
    | succ k => simp [f]
  case refine_3 =>
    intro i
    exact Finset.card_map _
  case refine_4 =>
    intro i
    change (insert 0 (f i)).card = i.card+1
    rw [Finset.card_insert_of_notMem (hz i), Finset.card_map]
  ext i j
  rcases i with s | s <;> rcases j with t | t
  · change (if f s ⊆ f t then (1:ℚ) else 0) = C n s t
    simp [C,h₁]
  · change (if f s ⊆ insert 0 (f t) then (1:ℚ) else 0) = C n s t
    simp [C,h₂]
  · change (if insert 0 (f s) ⊆ f t then (1:ℚ) else 0) = 0
    simp [Finset.insert_subset_iff, hz]
  · change (if insert 0 (f s) ⊆ insert 0 (f t) then (1:ℚ) else 0) = C n s t
    simp [C,Finset.insert_subset_iff,h₂]

lemma boolean_reindex (n : ℕ) :
    ∃ e : (Finset (Fin n) ⊕ Finset (Fin n)) ≃ Finset (Fin (n+1)),
      reindex e.symm e.symm (C (n+1)) = fromBlocks (C n) (C n) 0 (C n) := by
  obtain ⟨e,he,_⟩ := bit_reindex n
  exact ⟨e,he⟩

lemma add_bit {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (U D : Matrix ι ι ℚ) :
    ((C (n+1)) ⊗ₖ U + (C (n+1))ᵀ ⊗ₖ D).charpoly =
    ((C n) ⊗ₖ fromBlocks U U 0 U + (C n)ᵀ ⊗ₖ fromBlocks D 0 D D).charpoly := by
  obtain ⟨e,he⟩ := boolean_reindex n
  let r : Finset (Fin (n+1)) × ι ≃ Finset (Fin n) × (ι ⊕ ι) :=
    (Equiv.prodCongr e.symm (Equiv.refl ι)).trans
      ((Equiv.sumProdDistrib _ _ _).trans (Equiv.prodSumDistrib _ _ _).symm)
  have c₁ (s t) : C (n+1) (e (Sum.inl s)) (e (Sum.inl t)) = C n s t :=
    congrFun (congrFun he (Sum.inl s)) (Sum.inl t)
  have c₂ (s t) : C (n+1) (e (Sum.inl s)) (e (Sum.inr t)) = C n s t :=
    congrFun (congrFun he (Sum.inl s)) (Sum.inr t)
  have c₃ (s t) : C (n+1) (e (Sum.inr s)) (e (Sum.inl t)) = 0 :=
    congrFun (congrFun he (Sum.inr s)) (Sum.inl t)
  have c₄ (s t) : C (n+1) (e (Sum.inr s)) (e (Sum.inr t)) = C n s t :=
    congrFun (congrFun he (Sum.inr s)) (Sum.inr t)
  rw [← charpoly_reindex r]
  congr 1
  ext ⟨s,i⟩ ⟨t,j⟩
  rcases i with i | i <;> rcases j with j | j
  · change C (n+1) (e (Sum.inl s)) (e (Sum.inl t)) * U i j +
      C (n+1) (e (Sum.inl t)) (e (Sum.inl s)) * D i j = _
    rw [c₁, c₁]
    rfl
  · change C (n+1) (e (Sum.inl s)) (e (Sum.inr t)) * U i j +
      C (n+1) (e (Sum.inr t)) (e (Sum.inl s)) * D i j = C n s t * U i j + C n t s * 0
    rw [c₂, c₃, zero_mul, mul_zero]
  · change C (n+1) (e (Sum.inr s)) (e (Sum.inl t)) * U i j +
      C (n+1) (e (Sum.inl t)) (e (Sum.inr s)) * D i j = C n s t * 0 + C n t s * D i j
    rw [c₂, c₃, zero_mul, mul_zero]
  · change C (n+1) (e (Sum.inr s)) (e (Sum.inr t)) * U i j +
      C (n+1) (e (Sum.inr t)) (e (Sum.inr s)) * D i j = _
    rw [c₄, c₄]
    rfl

section Boolean
variable (U D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ)
  (hu : ∀ d i j, U d i j = (Nat.choose j.val i.val : ℚ))
  (hd : ∀ d i j, D d i j = (Nat.choose j.rev.val i.rev.val : ℚ))

include hu hd in
lemma boolean_rec (n m : ℕ) :
    ((C (n+1)) ⊗ₖ U (m+1) + (C (n+1))ᵀ ⊗ₖ D (m+1)).charpoly =
      ((C n) ⊗ₖ U (m+2) + (C n)ᵀ ⊗ₖ D (m+2)).charpoly *
      ((C n) ⊗ₖ U m + (C n)ᵀ ⊗ₖ D m).charpoly := by
  obtain ⟨P,S,A,B,hp,h₁,h₂⟩ := split_pascal U D
    (fun _ i j => if i = j.succ then 1 else 0)
    (fun _ i j => if i = j.castSucc then 1 else 0)
    hu hd (fun _ _ _ => rfl) (fun _ _ _ => rfl) m
  rw [add_bit]
  apply tensor_triangular P S _ hp _ _ _ _ _ _ A B h₁ h₂
  simp
  omega

end Boolean

/- Ballot multiplicities. The reflected binomial coefficient at j=0 vanishes. -/
lemma ballot_ge (n j : ℕ) (hj : 2*j ≤ n+1) :
    n.choose (n+1-j) ≤ n.choose j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_symm (by omega)]
    by_cases h : 2*j+1 = n
    · rw [← h, Nat.choose_symm_half]
    exact Nat.choose_le_succ_of_lt_half_left (by omega)

lemma ballot_step (n j : ℕ) (hj : 2*j+2 ≤ n+1) :
    (n+1).choose (j+1) - (n+1).choose (n+2-(j+1)) =
      (n.choose j - n.choose (n+1-j)) +
      (n.choose (j+1) - n.choose (n+1-(j+1))) := by
  have a := ballot_ge n j (by omega)
  have b := ballot_ge n (j+1) (by omega)
  rw [Nat.choose_succ_succ, show n+2-(j+1) = n+1-(j+1)+1 by omega,
    Nat.choose_succ_succ, show (n+1-(j+1)).succ = n+1-j by omega, Nat.succ_eq_add_one]
  omega

lemma ballot_pos (n j : ℕ) (hj : 2*j ≤ n) :
    0 < n.choose j - n.choose (n+1-j) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_symm (by omega)]
    have h : n.choose j * (j+1) < n.choose (j+1) * (j+1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right h)

lemma ballot_catalan (n : ℕ) :
    (2*n).choose n - (2*n).choose (2*n+1-n) = catalan n := by
  rw [show 2*n+1-n = n+1 by omega, catalan_eq_centralBinom_div, Nat.centralBinom]
  have h := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n = n by omega] at h
  have h₁ : ((2*n).choose n - (2*n).choose (n+1)) * (n+1) = (2*n).choose n := by
    rw [Nat.sub_mul, h, Nat.mul_succ]
    omega
  exact (Nat.div_eq_of_eq_mul_left (by omega) h₁.symm).symm

lemma ballot_odd (n : ℕ) :
    (2*n+1).choose n - (2*n+1).choose (2*n+1+1-n) = catalan (n+1) := by
  rw [← ballot_catalan, show 2*(n+1) = 2*n+1+1 by omega, ballot_step _ n (by omega)]
  rw [show 2*n+1+1-(n+1) = n+1 by omega, Nat.sub_self, add_zero]

/-- Iterate any multiplicative nearest-neighbor recurrence on the positive integers
    with the empty state assigned one. The time t is arbitrary. -/
lemma ballot_product {R : Type} [CommMonoid R] (F : ℕ → ℕ → R)
    (empty : ∀ n, F n 0 = 1)
    (step : ∀ n m, F (n+1) (m+1) = F n (m+2) * F n m)
    (n t : ℕ) :
    F (t+n) 1 = ∏ j ∈ Finset.range (n+1),
      F t (n+1-2*j) ^ (n.choose j - n.choose (n+1-j)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show t+(n+1) = t+1+n by omega, ih]
    let W := fun j => n.choose j - n.choose (n+1-j)
    let A := fun j => F t (n+2-2*j) ^ W j
    let B := fun j => F t (n-2*j) ^ W j
    let L := fun j => F t (n+2-2*j) ^
        ((n+1).choose j - (n+1).choose (n+2-j))
    have hAB (j : ℕ) : F (t+1) (n+1-2*j) ^ W j = A j * B j := by
      dsimp only [A,B]
      by_cases hj : 2*j ≤ n
      · rw [show n+1-2*j = n-2*j+1 by omega, step, show n+2-2*j = n-2*j+2 by omega, mul_pow]
      · rw [show n+1-2*j = 0 by omega, show n-2*j = 0 by omega, empty, empty, one_pow,
          mul_one]
        by_cases h : 2*j = n+1
        · have hn : n+1-j = j := by omega
          simp [W, hn]
        rw [show n+2-2*j = 0 by omega, empty, one_pow]
    have hL (j : ℕ) : L (j+1) = A (j+1) * B j := by
      dsimp only [A,B,L,W]
      rw [show n+2-2*(j+1) = n-2*j by omega]
      by_cases hj : 2*j+2 ≤ n+1
      · rw [ballot_step n j hj, pow_add, mul_comm]
      simp [show n-2*j = 0 by omega, empty]
    have hlast : A (n+1) = 1 := by
      simp [A, show n+2-2*(n+1) = 0 by omega, empty]
    have hzero : L 0 = A 0 := by simp [A, L, W]
    change (∏ j ∈ Finset.range (n+1), F (t+1) (n+1-2*j) ^ W j) =
      ∏ j ∈ Finset.range (n+2), L j
    simp_rw [hAB]
    rw [Finset.prod_mul_distrib, Finset.prod_range_succ' L (n+1), hzero]
    simp_rw [hL]
    rw [Finset.prod_mul_distrib]
    have hA : (∏ j ∈ Finset.range (n+1), A j) =
        (∏ j ∈ Finset.range (n+1), A (j+1)) * A 0 := by
      rw [← Finset.prod_range_succ' A (n+1), Finset.prod_range_succ A (n+1), hlast, mul_one]
    rw [hA, mul_right_comm]

open Polynomial hiding C

/-- Block formula in terms of the explicit Pascal matrices at dimensions
    n+1,n−1,... . Zero-dimensional factors are one. -/
lemma boolean_product (U D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ)
    (hu : ∀ d i j, U d i j = (Nat.choose j.val i.val : ℚ))
    (hd : ∀ d i j, D d i j = (Nat.choose j.rev.val i.rev.val : ℚ)) (n : ℕ) :
    (M n).charpoly = ∏ j ∈ Finset.range (n+1),
      (U (n+1-2*j) + D (n+1-2*j)).charpoly ^ (n.choose j - n.choose (n+1-j)) := by
  let F := fun n m => ((C n) ⊗ₖ U m + (C n)ᵀ ⊗ₖ D m).charpoly
  have h₁ : F n 1 = (M n).charpoly := by
    dsimp only [F]
    rw [← charpoly_reindex (Equiv.prodUnique (Finset (Fin n)) (Fin 1))]
    congr 1
    ext s t
    change C n s t * U 1 0 0 + C n t s * D 1 0 0 = C n s t + C n t s
    simp [hu,hd]
  have h₂ (m) : F 0 m = (U m + D m).charpoly := by
    let e : Finset (Fin 0) × Fin m ≃ Fin m :=
      { toFun := Prod.snd
        invFun := fun i => (∅,i)
        left_inv := by
          rintro ⟨s,i⟩
          exact Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
    dsimp only [F]
    rw [← charpoly_reindex e]
    congr 1
    ext i j
    change C 0 ∅ ∅ * U m i j + C 0 ∅ ∅ * D m i j = U m i j + D m i j
    simp [C]
  have h := ballot_product F (fun _ => charpoly_isEmpty) (boolean_rec U D hu hd) n 0
  rw [Nat.zero_add, h₁] at h
  simp_rw [h₂] at h
  exact h

theorem pascal_factorization (n : ℕ) :
    (M n).charpoly = ∏ j ∈ Finset.range (n+1),
      (Matrix.of fun i k : Fin (n+1-2*j) =>
        (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly ^
          (n.choose j - n.choose (n+1-j)) :=
  boolean_product (fun _ i j => (Nat.choose j.val i.val : ℚ))
    (fun _ i j => (Nat.choose j.rev.val i.rev.val : ℚ))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) n

open UniqueFactorizationMonoid

lemma factor_support {ι : Type} (s : Finset ι) (p : ι → ℚ[X]) (w : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (f : ℚ[X]) :
    f ∈ normalizedFactors (∏ i ∈ s, p i ^ w i) ↔
      ∃ i ∈ s, w i ≠ 0 ∧ f ∈ normalizedFactors (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, normalizedFactors_mul (pow_ne_zero _ (hp a))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i))),
      normalizedFactors_pow, Multiset.mem_add, ih]
    simp [Multiset.mem_nsmul]

/-- In particular the set of irreducible factors is a union without multiplicities. -/
lemma pascal_support (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (f : ℚ[X]) :
    f ∈ normalizedFactors (M n).charpoly ↔
      ∃ d ≤ n, n % 2 = d % 2 ∧ f ∈ normalizedFactors (P d) := by
  let Q (d : ℕ) := (Matrix.of fun i k : Fin d =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hq (d : ℕ) : Q (d+1) = P d := (hp d).symm
  have ho : Q 0 = 1 := Matrix.charpoly_isEmpty
  rw [pascal_factorization, factor_support _ (fun j => Q (n+1-2*j))
    (fun j => n.choose j - n.choose (n+1-j)) (fun _ => (Matrix.charpoly_monic _).ne_zero)]
  constructor
  · rintro ⟨j,_,_,hj⟩
    by_cases h : 2*j ≤ n
    · refine ⟨n-2*j, by omega, by omega, ?_⟩
      rwa [show n+1-2*j = n-2*j+1 by omega, hq] at hj
    simp [show n+1-2*j = 0 by omega, ho] at hj
  · rintro ⟨d,hd,hpar,hf⟩
    let j := (n-d)/2
    have hj : n = d+2*j := by unfold j; omega
    refine ⟨j, Finset.mem_range.mpr (by omega), (ballot_pos n j (by omega)).ne', ?_⟩
    rwa [show n+1-2*j = d+1 by omega, hq]

section Seeds
variable (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)

lemma charm_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    A.charmatrix i j = (if i.val = j.val then X else 0) - Polynomial.C (A i j) := by
  simp only [charmatrix_apply, diagonal_apply, Fin.ext_iff]

include hp in
lemma pascal_zero : P 0 = X - Polynomial.C 2 := by
  let _ : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  rw [hp, Matrix.charpoly, Matrix.det_unique]
  simp only [charm_entry, Matrix.of_apply]
  norm_num [Fin.val_rev, Nat.choose, Polynomial.C_ofNat, Fin.default_eq_zero]

include hp in
lemma pascal_one : P 1 = (X - Polynomial.C 1) * (X - Polynomial.C 3) := by
  rw [hp, Matrix.charpoly, Matrix.det_fin_two]
  simp only [charm_entry, Matrix.of_apply]
  norm_num [Fin.val_rev, Nat.choose, Polynomial.C_ofNat]
  ring

include hp in
lemma pascal_two : P 2 = (X - Polynomial.C 1) * (X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2) := by
  rw [hp, Matrix.charpoly, Matrix.det_fin_three]
  simp only [charm_entry, Matrix.of_apply]
  norm_num [Fin.val_rev, Nat.choose, Polynomial.C_ofNat]
  ring

set_option maxHeartbeats 1600000 in
include hp in
lemma pascal_three : P 3 = X ^ 2 * (X - Polynomial.C 1) * (X - Polynomial.C 7) := by
  let A := Matrix.of fun i k : Fin (3+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val
  let S : Matrix (Fin (3+1)) (Fin 2 ⊕ Fin 2) ℚ :=
    Matrix.fromCols !![1,0; 0,1; 0,1; 1,0] !![1,0; 0,1; 0,-1; -1,0]
  let T : Matrix (Fin 2 ⊕ Fin 2) (Fin (3+1)) ℚ :=
    Matrix.fromRows !![1/2,0,0,1/2; 0,1/2,1/2,0] !![1/2,0,0,-1/2; 0,1/2,-1/2,0]
  let L : Matrix (Fin 2) (Fin 2) ℚ := !![3,2; 6,4]
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,0; 0,0]
  have inv : T * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have h : T * A * S = fromBlocks L 0 0 R := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [hp, ← change_basis T S (by simp) inv A, h, charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two]
  norm_num [charm_entry, L, R, Polynomial.C_ofNat]
  ring

set_option maxHeartbeats 2000000 in
include hp in
lemma pascal_four : P 4 = (X - Polynomial.C 1) * (X - Polynomial.C (-1)) ^ 2 *
    (X ^ 2 - Polynomial.C 11 * X + Polynomial.C 2) := by
  let A := Matrix.of fun i k : Fin (4+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val
  let S : Matrix (Fin (4+1)) (Fin 3 ⊕ Fin 2) ℚ :=
    Matrix.fromCols !![1,0,0; 0,1,0; 0,0,1; 0,1,0; 1,0,0] !![1,0; 0,1; 0,0; 0,-1; -1,0]
  let T : Matrix (Fin 3 ⊕ Fin 2) (Fin (4+1)) ℚ :=
    Matrix.fromRows !![1/2,0,0,0,1/2; 0,1/2,0,1/2,0; 0,0,1,0,0]
      !![1/2,0,0,0,-1/2; 0,1/2,0,-1/2,0]
  let L : Matrix (Fin 3) (Fin 3) ℚ := !![3,2,1; 8,5,2; 12,6,2]
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,0; 0,-1]
  have inv : T * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have h : T * A * S = fromBlocks L 0 0 R := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [hp, ← change_basis T S (by simp) inv A, h, charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [charm_entry]
  rw [show L 0 0 = 3 by rfl, show L 0 1 = 2 by rfl, show L 0 2 = 1 by rfl,
    show L 1 0 = 8 by rfl, show L 1 1 = 5 by rfl, show L 1 2 = 2 by rfl,
    show L 2 0 = 12 by rfl, show L 2 1 = 6 by rfl, show L 2 2 = 2 by rfl]
  norm_num [R, Polynomial.C_ofNat]
  ring

end Seeds

lemma quadratic_seed (a : ℚ) (k : ℕ) (hk : a^2-8 = (k : ℚ)) (hns : ¬ IsSquare k) :
    Irreducible (X ^ 2 - Polynomial.C a * X + Polynomial.C 2 : ℚ[X]) ∧
      (X ^ 2 - Polynomial.C a * X + Polynomial.C 2 : ℚ[X]).Monic := by
  constructor
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have h := natDegree_quadratic (a := (1 : ℚ)) (b := -a) (c := 2) one_ne_zero
      simp only [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at h
      rw [h]
      decide
    · intro x hx
      change eval x _ = 0 at hx
      simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hx
      exact hns (Rat.isSquare_natCast_iff.mp ⟨2*x-a, by nlinarith⟩)
  · rw [sub_eq_add_neg, add_assoc, ← neg_mul, ← map_neg]
    exact monic_X_pow_add (lt_of_le_of_lt degree_linear_le (by norm_num))

lemma linear_factors (a : ℚ) :
    normalizedFactors (X - Polynomial.C a) = {X - Polynomial.C a} := by
  rw [normalizedFactors_irreducible (irreducible_X_sub_C _), (monic_X_sub_C _).normalize_eq_self]

lemma quadratic_factors (a : ℚ) (k : ℕ) (hk : a^2-8 = (k : ℚ)) (hns : ¬ IsSquare k) :
    normalizedFactors (X ^ 2 - Polynomial.C a * X + Polynomial.C 2) =
      {X ^ 2 - Polynomial.C a * X + Polynomial.C 2} := by
  have ⟨hi,hm⟩ := quadratic_seed a k hk hns
  rw [normalizedFactors_irreducible hi, hm.normalize_eq_self]

open UniqueFactorizationMonoid

section Initial
variable (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)

include hp in
lemma initial_multisets :
    normalizedFactors (P 0) = {X - Polynomial.C 2} ∧
    normalizedFactors (P 1) = {X - Polynomial.C 1} + {X - Polynomial.C 3} ∧
    normalizedFactors (P 2) =
      {X - Polynomial.C 1} + {X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2} ∧
    normalizedFactors (P 3) = 2 • ({X} : Multiset ℚ[X]) + {X - Polynomial.C 1} + {X - Polynomial.C 7} ∧
    normalizedFactors (P 4) =
      {X - Polynomial.C 1} + 2 • ({X - Polynomial.C (-1)} : Multiset ℚ[X]) +
      {X ^ 2 - Polynomial.C 11 * X + Polynomial.C 2} := by
  have ns₁ : ¬ IsSquare (17 : ℕ) := by
    rintro ⟨n,h⟩
    by_cases g : n ≤ 4 <;> nlinarith
  have ns₂ : ¬ IsSquare (113 : ℕ) := by
    rintro ⟨n,h⟩
    by_cases g : n ≤ 10 <;> nlinarith
  have hj := (quadratic_seed 5 17 (by norm_num) ns₁).1.ne_zero
  have hk := (quadratic_seed 11 113 (by norm_num) ns₂).1.ne_zero
  have h₁ := X_sub_C_ne_zero (1:ℚ)
  have hm := X_sub_C_ne_zero (-1:ℚ)
  have hr : normalizedFactors (X : ℚ[X]) = {X} := by
    rw [normalizedFactors_irreducible irreducible_X, monic_X.normalize_eq_self]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [pascal_zero P hp, linear_factors]
  · rw [pascal_one P hp, normalizedFactors_mul h₁ (X_sub_C_ne_zero _), linear_factors,
      linear_factors]
  · rw [pascal_two P hp, normalizedFactors_mul h₁ hj, linear_factors,
      quadratic_factors _ 17 (by norm_num) ns₁]
  · rw [pascal_three P hp, normalizedFactors_mul
      (mul_ne_zero (pow_ne_zero 2 X_ne_zero) h₁) (X_sub_C_ne_zero _),
      normalizedFactors_mul (pow_ne_zero 2 X_ne_zero) h₁,
      normalizedFactors_pow, hr, linear_factors, linear_factors]
  · rw [pascal_four P hp, normalizedFactors_mul (mul_ne_zero h₁ (pow_ne_zero 2 hm)) hk,
      normalizedFactors_mul h₁ (pow_ne_zero 2 hm), normalizedFactors_pow,
      linear_factors, linear_factors, quadratic_factors _ 113 (by norm_num) ns₂]

end Initial

section Initial
variable (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)

include hp in
lemma initial_factors :
    (normalizedFactors (P 0)).toFinset = {X - Polynomial.C 2} ∧
    (normalizedFactors (P 1)).toFinset = {X - Polynomial.C 1, X - Polynomial.C 3} ∧
    (normalizedFactors (P 2)).toFinset =
      {X - Polynomial.C 1, X ^ 2 - Polynomial.C 5 * X + Polynomial.C 2} ∧
    (normalizedFactors (P 3)).toFinset = {X, X - Polynomial.C 1, X - Polynomial.C 7} ∧
    (normalizedFactors (P 4)).toFinset =
      {X - Polynomial.C 1, X - Polynomial.C (-1), X ^ 2 - Polynomial.C 11 * X + Polynomial.C 2} := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := initial_multisets P hp
  simp only [h₀,h₁,h₂,h₃,h₄]
  refine ⟨by simp,by simp,by simp,?_,?_⟩
  · ext x; simp
  · ext x; simp

end Initial

/- The second question on the same page asks for the multiplicity of 2.
   The signed variable interchange J gives a short exclusion argument in
   all nonconstant even degrees. SRestia announced the multiplicity in
   desk note 974375. The order-six structure also appears in note 1978865
   by sunidhiashtekar. -/
section SignedReversal
variable (U D J : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ)
  (X Y : ∀ d : ℕ, Matrix (Fin (d+1)) (Fin d) ℚ)
  (hu : ∀ d i j, U d i j = (Nat.choose j.val i.val : ℚ))
  (hd : ∀ d i j, D d i j = (Nat.choose j.rev.val i.rev.val : ℚ))
  (hj : ∀ d i j, J d i j = if i = j.rev then (-1 : ℚ)^j.val else 0)
  (hx : ∀ d i j, X d i j = if i = j.succ then 1 else 0)
  (hy : ∀ d i j, Y d i j = if i = j.castSucc then 1 else 0)

include hx hy in
lemma cover_columns {d : ℕ} (h : 0 < d) {A B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ}
    (a : A * Y d = B * Y d) (b : A * X d = B * X d) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · let k : Fin d := ⟨0,h⟩
    have h₀ : (0 : Fin (d+1)) = k.castSucc := rfl
    rw [h₀, ← timesY Y hy A i k, a, timesY Y hy]
  · rw [← timesX X hx A i k, b, timesX X hx]

include hx hy hj in
lemma signed_shear (d : ℕ) :
    J (d+1) * Y d = X d * J d ∧ J (d+1) * X d = -(Y d * J d) := by
  constructor
  · ext i j
    rw [timesY Y hy, hj, Matrix.mul_apply]
    simp [hj, hx, Fin.rev_castSucc]
  · ext i j
    rw [timesX X hx, hj, Matrix.neg_apply, Matrix.mul_apply]
    simp [hj, hy, Fin.rev_succ, pow_succ]
    split <;> simp

include hx hy hu hd hj in
lemma signed_relations (m : ℕ) :
    U (m+1) * J (m+1) * U (m+1) = D (m+1) ∧
    U (m+1) * J (m+1) * D (m+1) = J (m+1) ∧
    D (m+1) * J (m+1) * U (m+1) = J (m+1) ∧
    D (m+1) * J (m+1) * D (m+1) = ((-1 : ℚ)^m) • U (m+1) := by
  induction m with
  | zero =>
    have hu₁ : U 1 = 1 := by ext i j; fin_cases i; fin_cases j; simp [hu]
    have hd₁ : D 1 = 1 := by ext i j; fin_cases i; fin_cases j; simp [hd]
    have hj₁ : J 1 = 1 := by ext i j; fin_cases i; fin_cases j; simp [hj]
    simp [hu₁,hd₁,hj₁]
  | succ m ih =>
    obtain ⟨a,b,c,e⟩ := ih
    obtain ⟨uy,ux⟩ := upper_shear U X Y hu hx hy (m+1)
    obtain ⟨dx,dy⟩ := lower_shear D X Y hd hx hy (m+1)
    obtain ⟨jy,jx⟩ := signed_shear J X Y hj hx hy (m+1)
    have uj := congrArg (fun A => U (m+2) * A) jy
    have ujx := congrArg (fun A => U (m+2) * A) jx
    have dj := congrArg (fun A => D (m+2) * A) jy
    have djx := congrArg (fun A => D (m+2) * A) jx
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ux, Matrix.mul_assoc (Y _ + X _)] at uj
    rw [← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, uy, Matrix.mul_assoc (Y _)] at ujx
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, dx, Matrix.mul_assoc (X _)] at dj
    rw [← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, dy, Matrix.mul_assoc (Y _ + X _)] at djx
    have ujs : U (m+2) * J (m+2) * (Y (m+1) + X (m+1)) =
        X (m+1) * (U (m+1) * J (m+1)) := by
      rw [Matrix.mul_add, uj, ujx, Matrix.add_mul, ← sub_eq_add_neg, add_sub_cancel_left]
    have djs : D (m+2) * J (m+2) * (Y (m+1) + X (m+1)) =
        -(Y (m+1) * (D (m+1) * J (m+1))) := by
      rw [Matrix.mul_add, dj, djx, Matrix.add_mul]
      abel
    refine ⟨?_,?_,?_,?_⟩
    · apply cover_columns X Y hx hy (Nat.succ_pos _)
      · rw [Matrix.mul_assoc, uy, ← Matrix.mul_assoc, uj, Matrix.mul_assoc, a, dy]
      · rw [Matrix.mul_assoc, ux, ← Matrix.mul_assoc, ujs, Matrix.mul_assoc, a, dx]
    · apply cover_columns X Y hx hy (Nat.succ_pos _)
      · rw [Matrix.mul_assoc, dy, ← Matrix.mul_assoc, ujs, Matrix.mul_assoc, b, jy]
      · rw [Matrix.mul_assoc, dx, ← Matrix.mul_assoc, ujx, Matrix.neg_mul, Matrix.mul_assoc, b, jx]
    · apply cover_columns X Y hx hy (Nat.succ_pos _)
      · rw [Matrix.mul_assoc, uy, ← Matrix.mul_assoc, dj, Matrix.mul_assoc, c, jy]
      · rw [Matrix.mul_assoc, ux, ← Matrix.mul_assoc, djs, Matrix.neg_mul, Matrix.mul_assoc, c, jx]
    · apply cover_columns X Y hx hy (Nat.succ_pos _)
      · rw [Matrix.mul_assoc, dy, ← Matrix.mul_assoc, djs, Matrix.neg_mul, Matrix.mul_assoc, e,
          Matrix.mul_smul, Matrix.smul_mul, uy, pow_succ, mul_neg_one, neg_smul]
      · rw [Matrix.mul_assoc, dx, ← Matrix.mul_assoc, djx, Matrix.neg_mul, Matrix.mul_assoc, e,
          Matrix.mul_smul, Matrix.smul_mul, ux, pow_succ, mul_neg_one, neg_smul]

end SignedReversal

section Balance
variable {n : ℕ} (A J : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
  (ha : ∀ i j, A i j = (Nat.choose j.val i.val : ℚ) + Nat.choose j.rev.val i.rev.val)
  (hj : ∀ i j, J i j = if i = j.rev then (-1 : ℚ)^j.val else 0)

lemma reflecting_choose (i : Fin (n+1)) : n.choose i.rev.val = n.choose i.val := by
  rw [show i.rev.val = n-i.val by simp [Fin.val_rev], Nat.choose_symm (by omega)]

lemma choose_product (i j : Fin (n+1)) :
    n.choose j.val * j.val.choose i.val =
      n.choose i.val * i.rev.val.choose j.rev.val := by
  have hi : i.rev.val = n-i.val := by simp [Fin.val_rev]
  have hj : j.rev.val = n-j.val := by simp [Fin.val_rev]
  by_cases h : i.val ≤ j.val
  · rw [Nat.choose_mul h, hi, hj,
      ← Nat.choose_symm (show j.val-i.val ≤ n-i.val by omega),
      show n-i.val-(j.val-i.val) = n-j.val by omega]
  · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega),
      Nat.choose_eq_zero_of_lt (show i.rev.val < j.rev.val by omega), mul_zero, mul_zero]

include ha in
lemma weighted_entries (i j : Fin (n+1)) :
    A i j * (n.choose j.val : ℚ) = (n.choose i.val : ℚ) * A j i := by
  have a : (n.choose j.val : ℚ) * (j.val.choose i.val : ℚ) =
      (n.choose i.val : ℚ) * (i.rev.val.choose j.rev.val : ℚ) := by
    exact_mod_cast choose_product i j
  have b : (n.choose i.val : ℚ) * (i.val.choose j.val : ℚ) =
      (n.choose j.val : ℚ) * (j.rev.val.choose i.rev.val : ℚ) := by
    exact_mod_cast choose_product j i
  rw [ha,ha]
  linear_combination a - b

lemma binom_weight_pos (i : Fin (n+1)) : 0 < (n.choose i.val : ℚ) := by
  exact_mod_cast Nat.choose_pos (show i.val ≤ n by omega)

include ha in
lemma weighted_left (v : Fin (n+1) → ℚ) (hv : A *ᵥ v = (2:ℚ) • v) :
    (fun i => v i / (n.choose i.val : ℚ)) ᵥ* A =
      (2:ℚ) • (fun i => v i / (n.choose i.val : ℚ)) := by
  funext i
  change (∑ j, v j / (n.choose j.val : ℚ) * A j i) = 2 * (v i / (n.choose i.val : ℚ))
  rw [← mul_div_assoc, ← show (A *ᵥ v) i = 2 * v i from congrFun hv i]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hi := (binom_weight_pos i).ne'
  have hj' := (binom_weight_pos j).ne'
  have h := weighted_entries A ha i j
  field_simp
  linear_combination - v j * h

include hj in
lemma signed_action (v : Fin (n+1) → ℚ) (i : Fin (n+1)) :
    (J *ᵥ v) i = (-1:ℚ)^i.rev.val * v i.rev := by
  simp only [Matrix.mulVec, dotProduct, hj, ← Fin.rev_eq_iff]
  simp [ite_mul]

include hj in
lemma signed_norm (v : Fin (n+1) → ℚ) :
    (∑ i, ((J *ᵥ v) i)^2 / (n.choose i.val : ℚ)) =
      ∑ i, (v i)^2 / (n.choose i.val : ℚ) := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))
    (fun i => (v i)^2 / (n.choose i.val : ℚ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [signed_action J hj, Fin.revPerm_apply, reflecting_choose, mul_pow, ← pow_mul,
    mul_comm i.rev.val, pow_mul]
  norm_num

include ha hj in
lemma reversal_fixed (h : A * J * A = A + J + J)
    (v : Fin (n+1) → ℚ) (hv : A *ᵥ v = (2:ℚ) • v) : J *ᵥ v = v := by
  let w := fun i : Fin (n+1) => v i / (n.choose i.val : ℚ)
  have hw : w ᵥ* A = (2:ℚ) • w := weighted_left A ha v hv
  have hi := congrArg (fun M => w ⬝ᵥ (M *ᵥ v)) h
  change w ⬝ᵥ ((A * J * A) *ᵥ v) = w ⬝ᵥ ((A + J + J) *ᵥ v) at hi
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_mulVec, hw, smul_dotProduct,
    add_mulVec, add_mulVec, hv, dotProduct_add, dotProduct_add, dotProduct_smul] at hi
  have heq : w ⬝ᵥ (J *ᵥ v) = w ⬝ᵥ v := by
    simp only [smul_eq_mul] at hi
    linarith
  let err := fun i : Fin (n+1) => ((J *ᵥ v) i - v i)^2 / (n.choose i.val : ℚ)
  have hz : ∑ i, err i = 0 := by
    calc
      _ = (∑ i, ((J *ᵥ v) i)^2 / (n.choose i.val : ℚ)) +
          (w ⬝ᵥ v) - 2 * (w ⬝ᵥ (J *ᵥ v)) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [err,w]
        ring
      _ = 0 := by
        rw [signed_norm J hj, heq]
        have hdot : w ⬝ᵥ v = ∑ i, (v i)^2 / (n.choose i.val : ℚ) := by
          simp only [dotProduct, w, div_mul_eq_mul_div, sq]
        rw [hdot]
        ring
  have hn (i : Fin (n+1)) (_ : i ∈ Finset.univ) : 0 ≤ err i :=
    div_nonneg (sq_nonneg _) (binom_weight_pos i).le
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hh).resolve_right
    (binom_weight_pos i).ne'))

end Balance

/-- Look at the highest nonzero coefficient of a polynomial fixed by translation. -/
lemma fixed_pascal {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hu : ∀ i j, U i j = (Nat.choose j.val i.val : ℚ))
    (v : Fin (n+1) → ℚ) (hv : U *ᵥ v = v) (k : Fin (n+1)) (hk : k ≠ 0) :
    v k = 0 := by
  by_contra bad
  let t := Finset.univ.filter (fun j => v j ≠ 0)
  have hm (j : Fin (n+1)) : j ∈ t ↔ v j ≠ 0 := by simp [t]
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image t Fin.val ⟨k, (hm k).mpr bad⟩
  have hj' := (hm j).mp hj
  have hpos : 0 < j.val := by
    have := top k ((hm k).mpr bad)
    have hkval : k.val ≠ 0 := fun h => hk (Fin.ext h)
    omega
  let i : Fin (n+1) := ⟨j.val-1,by omega⟩
  have he : j.val = i.val + 1 := by dsimp [i]; omega
  have hsum : (U *ᵥ v) i = U i i * v i + U i j * v j := by
    change (∑ l, U i l * v l) = _
    rw [← Finset.sum_pair (f := fun l => U i l * v l) (show i ≠ j by omega)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    by_cases hl' : v l = 0
    · rw [hl',mul_zero]
    have hle := top l ((hm l).mpr hl')
    have hlt : l.val < i.val := by omega
    rw [hu,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]
  rw [hv,hu,hu,Nat.choose_self,he,Nat.choose_succ_self_right,Nat.cast_one,one_mul] at hsum
  have hne : (↑(i.val+1) : ℚ) ≠ 0 := by positivity
  exact hj' ((mul_eq_zero.mp (show (↑(i.val+1) : ℚ) * v j = 0 by linarith)).resolve_left hne)

/-- In all nonconstant even degrees 2 is absent from the spectrum. -/
theorem even_pascal_avoids_two (m : ℕ) (hm : 0 < m) (he : Even m) :
    eval (2 : ℚ) (Matrix.of fun i k : Fin (m+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly ≠ 0 := by
  let U : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.val i.val : ℚ)
  let D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.rev.val i.rev.val : ℚ)
  let J : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => if i = j.rev then (-1 : ℚ)^j.val else 0
  let A := U (m+1) + D (m+1)
  let S := J (m+1)
  have hj (i j) : S i j = if i = j.rev then (-1:ℚ)^j.val else 0 := rfl
  obtain ⟨a,b,c,e⟩ := signed_relations U D J
    (fun _ i j => if i = j.succ then 1 else 0)
    (fun _ i j => if i = j.castSucc then 1 else 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) m
  rw [he.neg_one_pow, one_smul] at e
  have h : A * S * A = A + S + S := by
    dsimp only [A,S]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, a,b,c,e]
    abel
  change eval (2:ℚ) A.charpoly ≠ 0
  rw [Matrix.eval_charpoly, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,hz⟩
  have ha : A *ᵥ v = (2:ℚ) • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hz
    rw [← hz]
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  have hs := reversal_fixed A S (fun _ _ => rfl) hj h v ha
  have hu : U (m+1) *ᵥ v = v := by
    have h₁ : U (m+1) * S * A = D (m+1) + S := by
      unfold S A
      rw [Matrix.mul_add, a, b]
    have h₂ := congrArg (fun M => M *ᵥ v) h₁
    change (U (m+1) * S * A) *ᵥ v = (D (m+1) + S) *ᵥ v at h₂
    rw [← mulVec_mulVec, ha, mulVec_smul, ← mulVec_mulVec, hs, add_mulVec, hs] at h₂
    unfold A at ha
    rw [add_mulVec] at ha
    funext i
    have l := congrFun ha i
    have r := congrFun h₂ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at l r
    linarith
  have ht := fixed_pascal (U (m+1)) (fun _ _ => rfl) v hu
  apply hv
  funext i
  by_cases hi : i = 0
  · subst i
    have hr : (0 : Fin (m+1)).rev ≠ 0 := by simp [Fin.ext_iff,hm.ne']
    have hh := congrFun hs 0
    rw [signed_action S hj, ht _ hr, mul_zero] at hh
    exact hh.symm
  exact ht i hi

lemma root_order_product {ι : Type} (s : Finset ι) (p : ι → ℚ[X]) (w : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (a : ℚ) :
    rootMultiplicity a (∏ i ∈ s, p i ^ w i) =
      ∑ i ∈ s, w i * rootMultiplicity a (p i) := by
  have hpow (i : ι) (k : ℕ) :
      rootMultiplicity a (p i ^ k) = k * rootMultiplicity a (p i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (hp i)) (hp i)),
        ih, Nat.succ_mul]
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ (hp i))
        (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hp j)))), hpow, ih]

/-- Every root multiplicity is an explicit sum over blocks. Indexing by
    dimension makes all out-of-range terms zero without any parity guards. -/
lemma pascal_root_order (Q : ℕ → ℚ[X])
    (hq : ∀ d, Q d = (Matrix.of fun i k : Fin d =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (a : ℚ) :
    rootMultiplicity a (M n).charpoly = ∑ j ∈ Finset.range (n+1),
       (n.choose j - n.choose (n+1-j)) * rootMultiplicity a (Q (n+1-2*j)) := by
  rw [pascal_factorization]
  simp_rw [hq]
  exact root_order_product _ _ _ (fun _ => (Matrix.charpoly_monic _).ne_zero) a

/-- Question 2 of MO 369515. This theorem has no hypotheses about irreducibility. -/
theorem multiplicity_two (n : ℕ) :
    rootMultiplicity (2:ℚ) (M (2*n)).charpoly = catalan n := by
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hq : Q 1 = X - Polynomial.C 2 :=
    pascal_zero (fun d => Q (d+1)) (fun _ => rfl)
  have ho : Q 0 = 1 := Matrix.charpoly_isEmpty
  rw [pascal_root_order Q (fun _ => rfl), Finset.sum_eq_single n]
  · rw [show 2*n+1-2*n = 1 by omega, hq, rootMultiplicity_X_sub_C_self,
      mul_one, ballot_catalan]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have hev : Even (2*n-2*j) := ⟨n-j, by omega⟩
      have hnr : ¬(Q (2*n-2*j+1)).IsRoot 2 :=
        even_pascal_avoids_two _ (by omega) hev
      rw [show 2*n+1-2*j = 2*n-2*j+1 by omega, rootMultiplicity_eq_zero hnr, mul_zero]
    · simp [show 2*n+1-2*j = 0 by omega, ho]
  · intro h
    simp at h
    omega

/-- Question 3 admits the matching Catalan lower bound in every odd rank. -/
theorem multiplicity_three_lower (n : ℕ) :
    catalan (n+1) ≤ rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly := by
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hq : Q 2 = (X - Polynomial.C 1) * (X - Polynomial.C 3) :=
    pascal_one (fun d => Q (d+1)) (fun _ => rfl)
  have hr : rootMultiplicity (3:ℚ) (Q 2) = 1 := by
    rw [hq, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C_self]
    norm_num
  rw [pascal_root_order Q (fun _ => rfl)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    ((2*n+1).choose j - (2*n+1).choose (2*n+1+1-j)) *
        rootMultiplicity (3:ℚ) (Q (2*n+1+1-2*j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show n < 2*n+1+1 by omega)))
  rw [show 2*n+1+1-2*n = 2 by omega, hr, ballot_odd, mul_one]

/- The odd-rank obstruction. Split a 3-eigenvector by reversal, then by
   even and odd coefficients. Working modulo 2 and retaining one further
   binary digit on odd rows excludes the entire antisymmetric summand and
   all degrees 3 modulo 4. This narrows Question 3 unconditionally.
   SRestia's desk note 974375 announced these restrictions. -/
lemma primitive_vector {ι : Type} [Fintype ι] (v : ι → ℚ) (hv : v ≠ 0) :
    ∃ (c : ℚ) (z : ι → ℤ), (∀ i, (z i : ℚ) = c * v i) ∧
      (fun i => (z i : ZMod 2)) ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let P := fun n : ℕ => ∃ (c : ℚ) (z : ι → ℤ),
    (∀ j, (z j : ℚ) = c * v j) ∧ z i ≠ 0 ∧ (z i).natAbs = n
  have he : ∃ n, P n := by
    let D := ∏ j, (v j).den
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (v j).den_ne_zero)
    have hz (j : ι) : ∃ x : ℤ, (x : ℚ) = (D : ℚ) * v j := by
      have h : (v j).den ∣ D := Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ j)
      obtain ⟨a,ha⟩ := h
      refine ⟨(a : ℤ) * (v j).num,?_⟩
      rw [ha, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
      ring
    choose z hz using hz
    refine ⟨(z i).natAbs, D, z, hz, ?_, rfl⟩
    intro h
    have hn := hz i
    rw [h, Int.cast_zero] at hn
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD) hi hn.symm
  obtain ⟨c,z,hz,hi',hm⟩ := Nat.find_spec he
  refine ⟨c,z,hz,?_⟩
  intro h
  have hs (j : ι) : ∃ a : ℤ, z j = 2 * a := by
    have hzero : (z j : ZMod 2) = 0 := congrFun h j
    simpa [dvd_def] using (ZMod.intCast_zmod_eq_zero_iff_dvd (z j) 2).mp hzero
  choose y hy using hs
  have hiy : y i ≠ 0 := fun g => hi' (by simp [hy,g])
  have hmin : Nat.find he ≤ (y i).natAbs := by
    apply Nat.find_min' he
    refine ⟨c/2,y,?_,hiy,rfl⟩
    intro j
    have t := hz j
    rw [hy j, Int.cast_mul, Int.cast_ofNat] at t
    linarith
  rw [hy i, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by rfl] at hm
  have hpos := Int.natAbs_pos.mpr hiy
  omega

section Double
variable {m : ℕ}
  (e o : Fin (m+1) → Fin (2*m+1+1))
  (he : ∀ i, (e i).val = 2*i.val)
  (ho : ∀ i, (o i).val = 2*i.val+1)

include he ho in
lemma double_rev (i : Fin (m+1)) :
    (e i).rev = o i.rev ∧ (o i).rev = e i.rev := by
  constructor <;> apply Fin.ext <;> simp only [he,ho,Fin.val_rev] <;> omega

include he ho in
lemma double_exhaust (x : Fin (2*m+1+1)) : (∃ i, x = e i) ∨ (∃ i, x = o i) := by
  let k : Fin (m+1) := ⟨x.val/2,by omega⟩
  by_cases hx : x.val % 2 = 0
  · left
    exact ⟨k, Fin.ext (by rw [he]; dsimp [k]; omega)⟩
  · right
    exact ⟨k, Fin.ext (by rw [ho]; dsimp [k]; omega)⟩

include he ho in
lemma double_sum {R : Type} [AddCommMonoid R] (f : Fin (2*m+1+1) → R) :
    ∑ i, f i = (∑ i, f (e i)) + ∑ i, f (o i) := by
  let g := Sum.elim e o
  have hi : Function.Injective g := by
    rintro (i|i) (j|j) h <;> have h' := congrArg Fin.val h <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr, he, ho] at h'
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hs : Function.Surjective g := by
    intro x
    rcases double_exhaust e o he ho x with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective g ⟨hi,hs⟩) f, Fintype.sum_sum_type]
  rfl

end Double

lemma lucas_two (n k : ℕ) :
    (((2*n).choose (2*k) : ℕ) : ZMod 2) = (n.choose k : ZMod 2) ∧
    (((2*n+1).choose (2*k) : ℕ) : ZMod 2) = (n.choose k : ZMod 2) ∧
    (((2*n).choose (2*k+1) : ℕ) : ZMod 2) = 0 ∧
    (((2*n+1).choose (2*k+1) : ℕ) : ZMod 2) = (n.choose k : ZMod 2) := by
  have aux (a b : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := b))
  rw [aux (2*n) (2*k), aux (2*n+1) (2*k), aux (2*n) (2*k+1),
    aux (2*n+1) (2*k+1)]
  simp [show (2*n+1)/2 = n by omega, show (2*k+1)/2 = k by omega]

/-- Divide the odd Pascal row after multiplying by its odd index.
    This retains the bit that would disappear under direct reduction modulo two. -/
lemma odd_choose (j i : ℕ) :
    ((2*i+1 : ℤ) * ((2*j).choose (2*i+1) : ℤ)) =
      2 * ((j:ℤ)-i) * ((2*j).choose (2*i) : ℤ) := by
  by_cases h : i ≤ j
  · have ht : (((2*j).choose (2*i+1) : ℤ) * (↑(2*i+1) : ℤ)) =
        ((2*j).choose (2*i) : ℤ) * ((↑(2*j-2*i) : ℤ)) := by
      exact_mod_cast Nat.choose_succ_right_eq (2*j) (2*i)
    rw [Nat.cast_sub (by omega)] at ht
    push_cast at ht
    linear_combination ht
  · rw [Nat.choose_eq_zero_of_lt (show 2*j < 2*i+1 by omega),
      Nat.choose_eq_zero_of_lt (show 2*j < 2*i by omega)]
    simp

lemma modtwo_matrix_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℤ}
    (h : (Int.castRingHom ℚ).mapMatrix A = (Int.castRingHom ℚ).mapMatrix B) :
    (Int.castRingHom (ZMod 2)).mapMatrix A = (Int.castRingHom (ZMod 2)).mapMatrix B := by
  have h' : A = B := by
    ext i j
    exact Rat.intCast_injective (congrFun (congrFun h i) j)
  rw [h']

section Braid
variable {m : ℕ}
  (H R : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2))
  (hH : ∀ i j, H i j = (j.val.choose i.val : ZMod 2))
  (hR : ∀ i j, R i j = if i = j.rev then 1 else 0)

include hR in
lemma flip_action (v : Fin (m+1) → ZMod 2) (i : Fin (m+1)) :
    (R *ᵥ v) i = v i.rev := by
  simp [Matrix.mulVec,dotProduct,hR,← Fin.rev_eq_iff]

include hH hR in
lemma modtwo_braid : H * H = 1 ∧ R * R = 1 ∧ H * R * H = R * H * R := by
  let U : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.val i.val : ℚ)
  let D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.rev.val i.rev.val : ℚ)
  let J : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => if i = j.rev then (-1 : ℚ)^j.val else 0
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => j.val.choose i.val
  let G : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => j.rev.val.choose i.rev.val
  let S : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j =>
    if i = j.rev then (-1 : ℤ)^j.val else 0
  have bq : (Int.castRingHom ℚ).mapMatrix B = U (m+1) := by
    ext i j
    change (B i j : ℚ) = _
    simp [B,U]
  have gq : (Int.castRingHom ℚ).mapMatrix G = D (m+1) := by
    ext i j
    change (G i j : ℚ) = _
    simp [G,D]
  have sq : (Int.castRingHom ℚ).mapMatrix S = J (m+1) := by
    ext i j
    change (S i j : ℚ) = _
    by_cases h : i = j.rev <;> simp [h,S,J]
  have b₂ : (Int.castRingHom (ZMod 2)).mapMatrix B = H := by
    ext i j
    change (B i j : ZMod 2) = _
    simp [B,hH]
  have s₂ : (Int.castRingHom (ZMod 2)).mapMatrix S = R := by
    ext i j
    change (S i j : ZMod 2) = _
    simp [S,hR,apply_ite,CharTwo.neg_eq]
  have g₂ : (Int.castRingHom (ZMod 2)).mapMatrix G = R * H * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Matrix.mul_apply]
    change (G i j : ZMod 2) = _
    simp [G,hH,hR,← Fin.rev_eq_iff]
  obtain ⟨a,b,_,_⟩ := signed_relations U D J
    (fun _ i j => if i = j.succ then 1 else 0)
    (fun _ i j => if i = j.castSucc then 1 else 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) m
  have hr : R * R = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [Matrix.one_apply]
  have ha := modtwo_matrix_eq (A := B * S * B) (B := G)
    (by rw [map_mul,map_mul,bq,sq,gq,a])
  have hb := modtwo_matrix_eq (A := B * S * G) (B := S)
    (by rw [map_mul,map_mul,bq,sq,gq,b])
  rw [map_mul,map_mul,b₂,s₂,g₂] at ha
  rw [map_mul,map_mul,b₂,s₂,g₂] at hb
  refine ⟨?_,hr,ha⟩
  have hc := congrArg (fun A => A * R) hb
  change H * R * (R * H * R) * R = R * R at hc
  rw [Matrix.mul_assoc (H * R), Matrix.mul_assoc (R * H), hr, Matrix.mul_one,
    ← Matrix.mul_assoc (H * R) R H, Matrix.mul_assoc H R R, hr, Matrix.mul_one] at hc
  exact hc

/- In dimension 4a+4 the twice-split congruences force the vector to vanish. -/
include hH hR in
lemma modtwo_rigidity (u v : Fin (m+1) → ZMod 2)
    (a : H *ᵥ (u+v) = u)
    (b : H *ᵥ v = v)
    (c : H *ᵥ (R *ᵥ u) = R *ᵥ u)
    (d : H *ᵥ (R *ᵥ v + R *ᵥ u) = R *ᵥ v + v) :
    u = 0 ∧ v = 0 := by
  obtain ⟨hh,rr,br⟩ := modtwo_braid H R hH hR
  have hu : H *ᵥ u = u + v := by
    conv_lhs => rw [← a]
    rw [mulVec_mulVec, hh, one_mulVec]
  have hv : H *ᵥ (R *ᵥ v) = u + R *ᵥ u := by
    have h : H *ᵥ (R *ᵥ (H *ᵥ u)) = u := by
      rw [mulVec_mulVec, mulVec_mulVec, br, ← mulVec_mulVec, ← mulVec_mulVec, c, mulVec_mulVec, rr, one_mulVec]
    rw [hu, mulVec_add, mulVec_add, c] at h
    calc
      _ = (R *ᵥ u + H *ᵥ (R *ᵥ v)) + R *ᵥ u := by
        rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      _ = _ := by rw [h]
  have hv' : R *ᵥ v = H *ᵥ u := by
    rw [mulVec_add,c,hv,add_assoc,CharTwo.add_self_eq_zero,add_zero] at d
    rw [hu,d,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have eq : u + R *ᵥ u = u := by
    rw [← hv, hv', mulVec_mulVec, hh, one_mulVec]
  have hru : R *ᵥ u = 0 := add_left_cancel (eq.trans (add_zero u).symm)
  have hzu : u = 0 := by
    have hx := congrArg (fun x => R *ᵥ x) hru
    change R *ᵥ (R *ᵥ u) = R *ᵥ (0 : Fin (m+1) → ZMod 2) at hx
    rwa [mulVec_mulVec,rr,one_mulVec,mulVec_zero] at hx
  rw [hzu,zero_add,b] at a
  exact ⟨hzu,a⟩

end Braid

lemma shear_three {n : ℕ} (v : Fin (n+1) → ℚ)
    (hv : (Matrix.of fun i k : Fin (n+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val) *ᵥ v = (3:ℚ) • v)
    (s : ℤ) (hs : ∀ i, v i.rev = (s:ℚ) * v i)
    (z : Fin (n+1) → ℤ) (c : ℚ) (hz : ∀ i, (z i : ℚ) = c * v i) (i : Fin (n+1)) :
    (∑ j : Fin (n+1), (j.val.choose i.val : ℤ) *
      ((1 + 3 * ((-1:ℤ)^j.rev.val * s)) * z j)) =
      (3 + (-1:ℤ)^i.rev.val * s) * z i := by
  let U : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.val i.val : ℚ)
  let D : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => (Nat.choose j.rev.val i.rev.val : ℚ)
  let J : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℚ :=
    fun _ i j => if i = j.rev then (-1 : ℚ)^j.val else 0
  obtain ⟨a,b,_,_⟩ := signed_relations U D J
    (fun _ i j => if i = j.succ then 1 else 0)
    (fun _ i j => if i = j.castSucc then 1 else 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) n
  change (U (n+1) + D (n+1)) *ᵥ v = (3:ℚ) • v at hv
  have h₁ : U (n+1) * J (n+1) * (U (n+1) + D (n+1)) = D (n+1) + J (n+1) := by
    rw [Matrix.mul_add, a, b]
  have h₂ := congrArg (fun M => M *ᵥ v) h₁
  change (U (n+1) * J (n+1) * (U (n+1) + D (n+1))) *ᵥ v =
    (D (n+1) + J (n+1)) *ᵥ v at h₂
  rw [← mulVec_mulVec, hv, ← mulVec_mulVec, add_mulVec] at h₂
  let u := J (n+1) *ᵥ v
  have h₃ : U (n+1) *ᵥ (v + (3:ℚ) • u) = (3:ℚ) • v + u := by
    dsimp only [u]
    rw [mulVec_add, ← mulVec_smul (J (n+1)), h₂, ← add_assoc, ← add_mulVec, hv]
  have hu (j : Fin (n+1)) : u j = (-1:ℚ)^j.rev.val * ((s:ℚ) * v j) := by
    rw [← hs]
    exact signed_action (J (n+1)) (fun _ _ => rfl) v j
  apply Rat.intCast_injective
  push_cast
  rw [hz]
  calc
    _ = c * (U (n+1) *ᵥ (v + (3:ℚ) • u)) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,hz]
      ring
    _ = _ := by rw [h₃]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu]; ring

section ParityRows
variable {m : ℕ} (e o : Fin (m+1) → Fin (2*m+1+1))
  (he : ∀ i, (e i).val = 2*i.val)
  (ho : ∀ i, (o i).val = 2*i.val+1)
  (z : Fin (2*m+1+1) → ℤ)
  (s : ℤ)
  (shear : ∀ i : Fin (2*m+1+1),
    (∑ j : Fin (2*m+1+1), (j.val.choose i.val : ℤ) *
      ((1 + 3 * ((-1:ℤ)^j.rev.val * s)) * z j)) =
      (3 + (-1:ℤ)^i.rev.val * s) * z i)

include he ho shear in
lemma parity_equation (i : Fin (2*m+1+1)) :
    (1-3*s) * (∑ j, ((2*j.val).choose i.val : ℤ) * z (e j)) +
    (1+3*s) * (∑ j, ((2*j.val+1).choose i.val : ℤ) * z (o j)) =
      (3 + (-1:ℤ)^i.rev.val * s) * z i := by
  have a (j) : (-1:ℤ)^(e j).rev.val = -1 := by
    rw [(double_rev e o he ho j).1,ho,pow_succ,pow_mul]
    norm_num
  have b (j) : (-1:ℤ)^(o j).rev.val = 1 := by
    rw [(double_rev e o he ho j).2,he,pow_mul]
    norm_num
  rw [← shear, double_sum e o he ho, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [he,a]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [ho,b]
    ring

include he ho in
lemma odd_position_zero
    (h : ∀ i : Fin (2*m+1+1),
      (∑ j : Fin (2*m+1+1), (j.val.choose i.val : ℤ) *
        ((1 + 3 * ((-1:ℤ)^j.rev.val * (-1))) * z j)) =
        (3 + (-1:ℤ)^i.rev.val * (-1)) * z i) :
    (fun i : Fin (m+1) => (z (o i) : ZMod 2)) = 0 := by
  let H : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2) :=
    fun i j => (j.val.choose i.val : ZMod 2)
  let R : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2) :=
    fun i j => if i = j.rev then 1 else 0
  have hh := (modtwo_braid H R (fun _ _ => rfl) (fun _ _ => rfl)).1
  let x := fun i => (z (o i) : ZMod 2)
  have hx : H *ᵥ x = 0 := by
    funext i
    have t := parity_equation e o he ho z (-1) h (e i)
    rw [(double_rev e o he ho i).1, ho, he, pow_succ, pow_mul] at t
    norm_num at t
    have te : (∑ j : Fin (m+1), ((2*j.val+1).choose (2*i.val) : ℤ) * z (o j)) =
        2 * ((∑ j : Fin (m+1), ((2*j.val).choose (2*i.val) : ℤ) * z (e j)) - z (e i)) := by
      linarith
    have tt := congrArg (Int.castRingHom (ZMod 2)) te
    have l (j k : ℕ) := (lucas_two j k).2.1
    simpa [Matrix.mulVec,dotProduct,H,x,l, show (2:ZMod 2)=0 by decide] using tt
  have t := congrArg (fun y => H *ᵥ y) hx
  change H *ᵥ (H *ᵥ x) = H *ᵥ (0 : Fin (m+1) → ZMod 2) at t
  rwa [mulVec_mulVec,hh,one_mulVec,mulVec_zero] at t

include he ho in
lemma symmetric_rows
    (h : ∀ i : Fin (2*m+1+1),
      (∑ j : Fin (2*m+1+1), (j.val.choose i.val : ℤ) *
        ((1 + 3 * ((-1:ℤ)^j.rev.val * 1)) * z j)) =
        (3 + (-1:ℤ)^i.rev.val * 1) * z i) (i : Fin (m+1)) :
    (∑ j : Fin (m+1), (j.val.choose i.val : ZMod 2) * (z (e j) : ZMod 2)) =
       (z (e i) : ZMod 2) ∧
    (∑ j : Fin (m+1), (j.val.choose i.val : ZMod 2) * (z (o j) : ZMod 2)) =
       (z (o i) : ZMod 2) +
       ∑ j : Fin (m+1), ((j.val : ZMod 2) - (i.val : ZMod 2)) *
           (j.val.choose i.val : ZMod 2) * (z (e j) : ZMod 2) := by
  constructor
  · have t := parity_equation e o he ho z 1 h (e i)
    rw [(double_rev e o he ho i).1, ho, he, pow_succ, pow_mul] at t
    norm_num at t
    have te : (∑ j : Fin (m+1), ((2*j.val).choose (2*i.val) : ℤ) * z (e j)) =
        2 * (∑ j : Fin (m+1), ((2*j.val+1).choose (2*i.val) : ℤ) * z (o j)) - z (e i) := by
      linarith
    have tt := congrArg (Int.castRingHom (ZMod 2)) te
    have l (j k : ℕ) := (lucas_two j k).1
    simpa [l, show (2:ZMod 2)=0 by decide, CharTwo.sub_eq_add] using tt
  · have t := parity_equation e o he ho z 1 h (o i)
    rw [(double_rev e o he ho i).2, he, ho, pow_mul] at t
    norm_num at t
    have m₁ : ((2:ℤ)*i.val+1) *
        (∑ j : Fin (m+1), ((2*j.val).choose (2*i.val+1) : ℤ) * z (e j)) =
        2 * ∑ j : Fin (m+1), ((j.val:ℤ) - i.val) *
           ((2*j.val).choose (2*i.val) : ℤ) * z (e j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, odd_choose]
      ring
    have m₂ : ((2:ℤ)*i.val+1) *
        (∑ j : Fin (m+1), ((2*j.val+1).choose (2*i.val+1) : ℤ) * z (o j)) =
        ((2:ℤ)*i.val+1) * z (o i) +
          ∑ j : Fin (m+1), ((j.val:ℤ) - i.val) *
           ((2*j.val).choose (2*i.val) : ℤ) * z (e j) := by
      apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination ((2:ℤ)*i.val+1) * t + 2 * m₁
    have tt := congrArg (Int.castRingHom (ZMod 2)) m₂
    have l (j k : ℕ) := (lucas_two j k).1
    have r (j k : ℕ) := (lucas_two j k).2.2.2
    simpa [l,r,show (2:ZMod 2)=0 by decide] using tt

end ParityRows

section SecondSplit
variable {m : ℕ} (e o : Fin (m+1) → Fin (2*m+1+1))
  (he : ∀ i, (e i).val = 2*i.val)
  (ho : ∀ i, (o i).val = 2*i.val+1)
  (H R : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod 2))
  (hH : ∀ i j, H i j = (j.val.choose i.val : ZMod 2))
  (hR : ∀ i j, R i j = if i = j.rev then 1 else 0)

include he ho hH hR in
lemma twice_split (q : Fin (2*m+1+1) → ZMod 2)
    (h : ∀ i : Fin (2*m+1+1),
      (∑ j : Fin (2*m+1+1), (j.val.choose i.val : ZMod 2) * q j) = q i ∧
      (∑ j : Fin (2*m+1+1), (j.val.choose i.val : ZMod 2) * q j.rev) =
        q i.rev + ∑ j : Fin (2*m+1+1), ((j.val : ZMod 2) - (i.val : ZMod 2)) *
           (j.val.choose i.val : ZMod 2) * q j) :
    q = 0 := by
  let u := fun i => q (e i)
  let v := fun i => q (o i)
  have l₁ (j k : ℕ) := (lucas_two j k).1
  have l₂ (j k : ℕ) := (lucas_two j k).2.1
  have l₃ (j k : ℕ) := (lucas_two j k).2.2.1
  have l₄ (j k : ℕ) := (lucas_two j k).2.2.2
  have r₁ (i) := (double_rev e o he ho i).1
  have r₂ (i) := (double_rev e o he ho i).2
  have a : H *ᵥ (u+v) = u := by
    funext i
    rw [mulVec_add,Pi.add_apply]
    have t := (h (e i)).1
    rw [double_sum e o he ho] at t
    simpa [Matrix.mulVec,dotProduct,u,v,hH,he,ho,l₁,l₂] using t
  have b : H *ᵥ v = v := by
    funext i
    have t := (h (o i)).1
    rw [double_sum e o he ho] at t
    simpa [Matrix.mulVec,dotProduct,v,hH,he,ho,l₃,l₄] using t
  have c : H *ᵥ (R *ᵥ u) = R *ᵥ u := by
    funext i
    have t := (h (o i)).2
    rw [double_sum e o he ho, double_sum e o he ho] at t
    simp only [Matrix.mulVec, dotProduct,hH]
    simpa [hR, ← Fin.rev_eq_iff, u, he,ho,r₁,r₂,l₃,l₄,
      show (2:ZMod 2)=0 by decide] using t
  have d : H *ᵥ (R *ᵥ v + R *ᵥ u) = R *ᵥ v + v := by
    funext i
    rw [mulVec_add,Pi.add_apply]
    have t := (h (e i)).2
    rw [double_sum e o he ho, double_sum e o he ho] at t
    rw [Pi.add_apply (R *ᵥ v) v, ← congrFun b i]
    simp only [Matrix.mulVec,dotProduct,hH]
    simpa [hR,← Fin.rev_eq_iff,u,v,he,ho,r₁,r₂,l₁,l₂,
      show (2:ZMod 2)=0 by decide] using t
  obtain ⟨hu,hv⟩ := modtwo_rigidity H R hH hR u v a b c d
  funext j
  rcases double_exhaust e o he ho j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrFun hu i
  · exact congrFun hv i

end SecondSplit

lemma odd_pascal_symmetric (m : ℕ) (v : Fin (2*m+1+1) → ℚ)
    (hv : (Matrix.of fun i k : Fin (2*m+1+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val) *ᵥ v = (3:ℚ) • v) :
    ∀ i, v i.rev = v i := by
  let A := Matrix.of fun i k : Fin (2*m+1+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val
  let u := fun i : Fin (2*m+1+1) => v i.rev
  have hu : A *ᵥ u = (3:ℚ) • u := by
    funext i
    change (∑ j, A i j * v j.rev) = (3:ℚ) * v i.rev
    rw [← show (A *ᵥ v) i.rev = (3:ℚ) * v i.rev from congrFun hv i.rev]
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (2*m+1+1)))
      (fun j => A i.rev j * v j)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [A, Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev, add_comm]
  let w := u-v
  have hw : A *ᵥ w = (3:ℚ) • w := by
    unfold w
    rw [mulVec_sub,hu,hv,smul_sub]
  have hs (i) : w i.rev = ((-1:ℤ):ℚ) * w i := by simp [w,u]
  have hw₀ : w = 0 := by
    by_contra h
    obtain ⟨c,z,hz,hne⟩ := primitive_vector w h
    let e : Fin (m+1) → Fin (2*m+1+1) := fun i => ⟨2*i.val, by omega⟩
    let o : Fin (m+1) → Fin (2*m+1+1) := fun i => ⟨2*i.val+1,by omega⟩
    have ht := odd_position_zero e o (fun _ => rfl) (fun _ => rfl) z
      (shear_three w hw (-1) hs z c hz)
    apply hne
    funext j
    rcases double_exhaust e o (fun _ => rfl) (fun _ => rfl) j with ⟨i,rfl⟩|⟨i,rfl⟩
    · have h₁ : z (e i) = -z (o i.rev) := by
        apply Rat.intCast_injective
        rw [Int.cast_neg, hz, hz,
          ← (double_rev e o (fun _ => rfl) (fun _ => rfl) i).1, hs]
        push_cast
        ring
      change (z (e i) : ZMod 2) = 0
      rw [h₁, Int.cast_neg, show (z (o i.rev) : ZMod 2) = 0 from congrFun ht i.rev, neg_zero]
    · exact congrFun ht i
  exact fun i => congrFun (show u = v from sub_eq_zero.mp hw₀) i

lemma symmetric_obstruction (m : ℕ) (v : Fin (2*m+1+1) → ℚ)
    (hv : (Matrix.of fun i k : Fin (2*m+1+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val) *ᵥ v = (3:ℚ) • v)
    (hne : v ≠ 0) :
    ∃ q : Fin (m+1) → ZMod 2, q ≠ 0 ∧
      ∀ i : Fin (m+1),
      (∑ j : Fin (m+1), (j.val.choose i.val : ZMod 2) * q j) = q i ∧
      (∑ j : Fin (m+1), (j.val.choose i.val : ZMod 2) * q j.rev) =
        q i.rev + ∑ j : Fin (m+1), ((j.val : ZMod 2) - (i.val : ZMod 2)) *
           (j.val.choose i.val : ZMod 2) * q j := by
  have hsym := odd_pascal_symmetric m v hv
  obtain ⟨c,z,hz,hnz⟩ := primitive_vector v hne
  let e : Fin (m+1) → Fin (2*m+1+1) := fun i => ⟨2*i.val,by omega⟩
  let o : Fin (m+1) → Fin (2*m+1+1) := fun i => ⟨2*i.val+1,by omega⟩
  have hr (i) : z (o i) = z (e i.rev) := by
    apply Rat.intCast_injective
    rw [hz,hz,← (double_rev e o (fun _ => rfl) (fun _ => rfl) i).2, hsym]
  have hs (i) : v i.rev = ((1:ℤ):ℚ) * v i := by simp [hsym]
  have ht := symmetric_rows e o (fun _ => rfl) (fun _ => rfl) z
    (shear_three v hv 1 hs z c hz)
  simp only [hr] at ht
  refine ⟨fun i => (z (e i) : ZMod 2),?_,ht⟩
  intro h
  apply hnz
  funext j
  rcases double_exhaust e o (fun _ => rfl) (fun _ => rfl) j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrFun h i
  · change (z (o i) : ZMod 2) = 0
    rw [hr]
    exact congrFun h i.rev

/-- In degree 3 modulo 4 the Pascal block cannot have eigenvalue 3. -/
theorem three_mod_four (a : ℕ) :
    eval (3:ℚ) (Matrix.of fun i k : Fin (4*a+3+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly ≠ 0 := by
  rw [show 4*a+3 = 2*(2*a+1)+1 by omega,
    Matrix.eval_charpoly, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,hz⟩
  rw [Matrix.sub_mulVec,sub_eq_zero] at hz
  have h₁ : (Matrix.of fun i k : Fin (2*(2*a+1)+1+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val) *ᵥ v = (3:ℚ) • v := by
    rw [← hz]
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  obtain ⟨q,hq,h⟩ := symmetric_obstruction (2*a+1) v h₁ hv
  exact hq (twice_split
    (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun i j => (j.val.choose i.val : ZMod 2))
    (fun i j => if i = j.rev then 1 else 0)
    (fun _ _ => rfl) (fun _ _ => rfl) q h)

/-- The exact equality of Question 3 now needs only degrees 1 mod 4 above 1.
    A failure in such a degree gives strict excess in the corresponding rank. -/
theorem multiplicity_three_iff :
    (∀ n : ℕ, rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly = catalan (n+1)) ↔
    ∀ a : ℕ, 0 < a → eval (3:ℚ) (Matrix.of fun i k : Fin (4*a+1+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly ≠ 0 := by
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hq : Q 2 = (X - Polynomial.C 1) * (X - Polynomial.C 3) :=
    pascal_one (fun d => Q (d+1)) (fun _ => rfl)
  have hr : rootMultiplicity (3:ℚ) (Q 2) = 1 := by
    rw [hq, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C_self]
    norm_num
  have he (n : ℕ) :
      rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly = catalan (n+1) ↔
      ∀ j ∈ (Finset.range (2*n+1+1)).erase n, ((2*n+1).choose j - (2*n+1).choose (2*n+1+1-j)) *
        rootMultiplicity (3:ℚ) (Q (2*n+1+1-2*j)) = 0 := by
    rw [pascal_root_order Q (fun _ => rfl),
      ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (show n < 2*n+1+1 by omega)),
      show 2*n+1+1-2*n = 2 by omega, hr, mul_one, ballot_odd, Nat.add_eq_right,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h a ha hz
    have ht := (he (2*a)).mp (h (2*a)) 0
      (Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩)
    have hp : 0 < rootMultiplicity (3:ℚ) (Q (4*a+1+1)) :=
      (rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mpr hz
    have hb := ballot_pos (2*(2*a)+1) 0 (by omega)
    rw [show 2*(2*a)+1+1-2*0 = 4*a+1+1 by omega] at ht hb
    exact (Nat.mul_pos hb hp).ne' ht
  · intro h n
    apply (he n).mpr
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt|hgt
    · have hn : ¬ (Q (2*n+1+1-2*j)).IsRoot 3 := by
        rcases Nat.even_or_odd (n-j) with ⟨a,ha⟩|⟨a,ha⟩
        · rw [show 2*n+1+1-2*j = 4*a+1+1 by omega]
          exact h a (by omega)
        · rw [show 2*n+1+1-2*j = 4*a+3+1 by omega]
          exact three_mod_four a
      rw [rootMultiplicity_eq_zero hn, mul_zero]
    · have ho : Q 0 = 1 := Matrix.charpoly_isEmpty
      simp [show 2*n+1+1-2*j = 0 by omega, ho]

lemma support_step (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) :
    (normalizedFactors (M (n+2)).charpoly).toFinset =
      (normalizedFactors (P (n+2))).toFinset ∪
        (normalizedFactors (M n).charpoly).toFinset := by
  ext f
  simp only [Finset.mem_union, Multiset.mem_toFinset, pascal_support P hp]
  constructor
  · rintro ⟨d,hd,hpar,hf⟩
    by_cases h : d = n+2
    · exact Or.inl (h ▸ hf)
    · exact Or.inr ⟨d,by omega,by omega,hf⟩
  · rintro (h|⟨d,hd,hpar,hf⟩)
    · exact ⟨n+2,by omega,rfl,h⟩
    · exact ⟨d,by omega,by omega,hf⟩

lemma small_seed_counts (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (hn : n ≤ 4) :
    (normalizedFactors (M n).charpoly).toFinset.card = n+1 := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := initial_factors P hp
  have s (j : ℕ) (hj : j < 2) :
      (normalizedFactors (M j).charpoly).toFinset =
        (normalizedFactors (P j)).toFinset := by
    ext f
    simp only [Multiset.mem_toFinset, pascal_support P hp]
    constructor
    · rintro ⟨d,hd,he,hf⟩
      rwa [show j = d by omega]
    · exact fun h => ⟨j,le_rfl,rfl,h⟩
  have s₀ := (s 0 (by decide)).trans p₀
  have s₁ := (s 1 (by decide)).trans p₁
  have s₂ := support_step P hp 0
  have s₃ := support_step P hp 1
  have s₄ := support_step P hp 2
  simp only [show 0+2 = (2:ℕ) by rfl, show 1+2 = (3:ℕ) by rfl, show 2+2 = (4:ℕ) by rfl] at s₂ s₃ s₄
  have ne (p q : ℚ[X]) (h : eval 10 p ≠ eval 10 q) : p ≠ q :=
    fun e => h (congrArg (eval 10) e)
  interval_cases n
  · rw [s₀]
    rfl
  · rw [s₁]
    rw [Finset.card_insert_of_notMem]
    · rfl
    simp only [Finset.mem_singleton]
    apply ne
    norm_num
  · rw [s₂, p₂, s₀]
    simp only [Finset.insert_union, Finset.singleton_union]
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals first | rfl | simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | constructor | apply ne; norm_num
  · rw [s₃, p₃, s₁]
    simp only [Finset.insert_union, Finset.singleton_union]
    rw [Finset.insert_comm (X - Polynomial.C 1 : ℚ[X]) (X - Polynomial.C 7),
      Finset.insert_idem]
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals first | rfl | simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | constructor | apply ne; norm_num
  · rw [s₄, p₄, s₂, p₂, s₀]
    simp only [Finset.insert_union, Finset.singleton_union]
    rw [Finset.insert_comm (X - Polynomial.C 1 : ℚ[X]) (X - Polynomial.C (-1)),
      Finset.insert_comm (X - Polynomial.C 1 : ℚ[X]) (X^2-Polynomial.C 11*X+Polynomial.C 2),
      Finset.insert_idem]
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals first | rfl | simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' first | constructor | apply ne; norm_num

/- Variation of the Rayleigh quotient for real symmetric matrices,
   and translation back to rational irreducible factors. -/
section Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma self_product_positive (v : ι → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma real_eigenvalue (A : Matrix ι ι ℝ) (t : ℝ) :
    A.charpoly.IsRoot t ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = t • v := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have h : scalar ι t *ᵥ v = t • v :=
    funext fun i => Matrix.mulVec_diagonal _ _ _
  rw [Matrix.sub_mulVec, sub_eq_zero, h, eq_comm]

lemma rational_eigenvalue (A : Matrix ι ι ℚ) (t : ℝ) :
    aeval t A.charpoly = 0 ↔ ∃ v : ι → ℝ, v ≠ 0 ∧
      (A.map (algebraMap ℚ ℝ)) *ᵥ v = t • v := by
  rw [← real_eigenvalue, Matrix.charpoly_map, Polynomial.IsRoot, eval_map, aeval_def]

lemma minimum_form [Nonempty ι] (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    ∃ (t : ℝ) (v : ι → ℝ), v ≠ 0 ∧ A *ᵥ v = t • v ∧
      ∀ u : ι → ℝ, t * (u ⬝ᵥ u) ≤ u ⬝ᵥ A *ᵥ u := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  let t := h.eigenvalues i
  obtain ⟨v,hv,ht⟩ := (real_eigenvalue A t).mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp (h.eigenvalues_mem_spectrum_real i))
  refine ⟨t,v,hv,ht,?_⟩
  let B := A - t • (1 : Matrix ι ι ℝ)
  have hB : B.IsHermitian := h.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hp : B.PosSemidef := by
    apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
    intro j
    let r := hB.eigenvalues j
    obtain ⟨w,hw,hr⟩ := (real_eigenvalue B r).mp
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp (hB.eigenvalues_mem_spectrum_real j))
    have hz : r + t ∈ spectrum ℝ A := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, real_eigenvalue]
      refine ⟨w,hw,?_⟩
      unfold B at hr
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hr
      rwa [add_smul]
    rw [h.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨k,hk⟩ := hz
    have hm : t ≤ r+t := hk ▸ hi k (Finset.mem_univ _)
    change 0 ≤ r
    linarith
  intro u
  have hx := hp.dotProduct_mulVec_nonneg u
  unfold B at hx
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hx
  exact sub_nonneg.mp hx

lemma maximum_form [Nonempty ι] (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    ∃ (t : ℝ) (v : ι → ℝ), v ≠ 0 ∧ A *ᵥ v = t • v ∧
      ∀ u : ι → ℝ, u ⬝ᵥ A *ᵥ u ≤ t * (u ⬝ᵥ u) := by
  obtain ⟨r,v,hv,hr,hm⟩ := minimum_form (-A) h.neg
  refine ⟨-r,v,hv,?_,?_⟩
  · rw [neg_smul, ← hr, neg_mulVec, neg_neg]
  · intro u
    have h' := hm u
    rw [neg_mulVec, dotProduct_neg] at h'
    linarith

end Spectral

section Bit
variable {n : ℕ}
  (e : (Finset (Fin n) ⊕ Finset (Fin n)) ≃ Finset (Fin (n+1)))
  (he : reindex e.symm e.symm (C (n+1)) = fromBlocks (C n) (C n) 0 (C n))
  (hc : ∀ i, (e (Sum.inl i))ᶜ = e (Sum.inr iᶜ))

include hc in
lemma complement_right (i : Finset (Fin n)) : (e (Sum.inr i))ᶜ = e (Sum.inl iᶜ) := by
  simpa using (congrArg Compl.compl (hc iᶜ)).symm

lemma dot_bit (x y : Finset (Fin (n+1)) → ℝ) :
    x ⬝ᵥ y =
      (fun i => x (e (Sum.inl i))) ⬝ᵥ (fun i => y (e (Sum.inl i))) +
      (fun i => x (e (Sum.inr i))) ⬝ᵥ (fun i => y (e (Sum.inr i))) := by
  rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

variable (D : ∀ k : ℕ, Matrix (Finset (Fin k)) (Finset (Fin k)) ℝ)
  (hd : ∀ k i j, D k i j = (C k i jᶜ : ℝ))

include he hc hd in
lemma disjoint_bit (x y : Finset (Fin (n+1)) → ℝ) :
    x ⬝ᵥ (D (n+1) *ᵥ y) =
      (fun i => x (e (Sum.inl i))) ⬝ᵥ (D n *ᵥ (fun i => y (e (Sum.inl i)))) +
      (fun i => x (e (Sum.inl i))) ⬝ᵥ (D n *ᵥ (fun i => y (e (Sum.inr i)))) +
      (fun i => x (e (Sum.inr i))) ⬝ᵥ (D n *ᵥ (fun i => y (e (Sum.inl i)))) := by
  have h (i j) : C (n+1) (e i) (e j) = fromBlocks (C n) (C n) 0 (C n) i j :=
    congrFun (congrFun he i) j
  have l (i) : (D (n+1) *ᵥ y) (e (Sum.inl i)) =
      (D n *ᵥ (fun j => y (e (Sum.inl j)))) i + (D n *ᵥ (fun j => y (e (Sum.inr j)))) i := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [Matrix.mulVec,dotProduct,hd,hc,complement_right e hc,h]
  have r (i) : (D (n+1) *ᵥ y) (e (Sum.inr i)) =
      (D n *ᵥ (fun j => y (e (Sum.inl j)))) i := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [Matrix.mulVec,dotProduct,hd,hc,complement_right e hc,h]
  rw [dot_bit e]
  simp only [dotProduct,l,r,mul_add,Finset.sum_add_distrib]

end Bit

section Disjoint
variable (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
  (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ))

/- Test tensors. Each bit has weight a if absent and b if present. -/
include hd in
lemma power_forms (T : ∀ n : ℕ, ℝ → ℝ → Finset (Fin n) → ℝ)
    (ht : ∀ n a b i, T n a b i = a ^ iᶜ.card * b ^ i.card)
    (a b c d : ℝ) (n : ℕ) :
    T n a b ⬝ᵥ T n c d = (a*c+b*d)^n ∧
    T n a b ⬝ᵥ (D n *ᵥ T n c d) = (a*c+a*d+b*c)^n := by
  induction n with
  | zero =>
    simp [Matrix.mulVec,dotProduct,ht,hd,C,Finset.card_compl,show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
  | succ n ih =>
    obtain ⟨e,he,hc,hl,hr⟩ := bit_reindex n
    have l (x y : ℝ) : (fun i => T (n+1) x y (e (Sum.inl i))) = x • T n x y := by
      funext i
      simp [ht,hc,hl,hr,pow_succ]
      ring
    have r (x y : ℝ) : (fun i => T (n+1) x y (e (Sum.inr i))) = y • T n x y := by
      funext i
      simp [ht,complement_right e hc,hl,hr,pow_succ]
      ring
    rw [dot_bit e, disjoint_bit e he hc D hd]
    simp only [l,r,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,ih.1,ih.2,pow_succ]
    constructor <;> ring

include hd in
lemma lift_odd (n : ℕ) (x : Finset (Fin n) → ℝ) (hx : ∀ i, x iᶜ = -x i) :
    ∃ y : Finset (Fin (n+1)) → ℝ, (∀ i, y iᶜ = -y i) ∧
      y ⬝ᵥ y = 2 * (x ⬝ᵥ x) ∧ y ⬝ᵥ (D (n+1) *ᵥ y) = 3 * (x ⬝ᵥ (D n *ᵥ x)) := by
  obtain ⟨e,he,hc,_,_⟩ := bit_reindex n
  let y := (Sum.elim x x) ∘ e.symm
  have l : (fun i => y (e (Sum.inl i))) = x := by ext i; simp [y]
  have r : (fun i => y (e (Sum.inr i))) = x := by ext i; simp [y]
  refine ⟨y,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [hc,complement_right e hc,y,hx]
  · rw [dot_bit e,l,r,two_mul]
  · rw [disjoint_bit e he hc D hd,l,r]
    ring

end Disjoint

/- The disjointness matrix is a tensor power of [[1,1],[1,0]].
   Write its two eigenvalues as p=a+1 and -a, with a²+a=1. -/
lemma golden_step {ι : Type} [Fintype ι] (L : Matrix ι ι ℝ) (x y : ι → ℝ)
    (a r : ℝ) (ha : 0 < a) (he : a^2+a=1) (hr : 0 ≤ r)
    (hl : ∀ z, -(a^2*r)*(z ⬝ᵥ z) ≤ z ⬝ᵥ (L *ᵥ z) ∧ z ⬝ᵥ (L *ᵥ z) ≤ r*(z ⬝ᵥ z)) :
    let q := x ⬝ᵥ (L *ᵥ x) + x ⬝ᵥ (L *ᵥ y) + y ⬝ᵥ (L *ᵥ x)
    let s := x ⬝ᵥ x + y ⬝ᵥ y
    (-(a^2*(r*(a+1)))*s ≤ q) ∧ q ≤ (r*(a+1))*s := by
  let z := x+a•y
  let w := a•x-y
  have hs : z ⬝ᵥ z + w ⬝ᵥ w = (1+a^2)*(x ⬝ᵥ x + y ⬝ᵥ y) := by
    simp only [z,w,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hq : (a+1)*(z ⬝ᵥ (L *ᵥ z)) - a*(w ⬝ᵥ (L *ᵥ w)) =
      (1+a^2)*(x ⬝ᵥ (L *ᵥ x) + x ⬝ᵥ (L *ᵥ y) + y ⬝ᵥ (L *ᵥ x)) := by
    simp only [z,w,mulVec_add,mulVec_sub,mulVec_smul,add_dotProduct,sub_dotProduct,
      dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    linear_combination (-a*(x ⬝ᵥ (L *ᵥ x)) + x ⬝ᵥ (L *ᵥ y) +
      y ⬝ᵥ (L *ᵥ x) + a*(y ⬝ᵥ (L *ᵥ y))) * he
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hk : 0 < 1+a^2 := by positivity
  have hu : (a+1)*a^2 = a := by linear_combination a * he
  have hv : a*a^2 ≤ a+1 := by nlinarith [congrArg (a * ·) he]
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ hk
    rw [← hq]
    calc
      _ = (a+1)*(-(a^2*r)*(z ⬝ᵥ z)) - a*(r*(w ⬝ᵥ w)) := by
        rw [mul_left_comm (1+a^2),← hs]
        linear_combination -r*(w ⬝ᵥ w) * hu
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left (hl z).1 (by positivity))
        (mul_le_mul_of_nonneg_left (hl w).2 ha.le)
  · apply le_of_mul_le_mul_left _ hk
    rw [← hq]
    calc
      _ ≤ (a+1)*(r*(z ⬝ᵥ z)) - a*(-(a^2*r)*(w ⬝ᵥ w)) :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hl z).2 (by positivity))
          (mul_le_mul_of_nonneg_left (hl w).1 ha.le)
      _ ≤ _ := by
        rw [mul_left_comm (1+a^2),← hs]
        linarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg hr hw)]

lemma disjoint_bounds (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
    (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) (x : Finset (Fin n) → ℝ) :
    -(a^2*(a+1)^n)*(x ⬝ᵥ x) ≤ x ⬝ᵥ (D n *ᵥ x) ∧
      x ⬝ᵥ (D n *ᵥ x) ≤ (a+1)^n*(x ⬝ᵥ x) := by
  induction n with
  | zero =>
    have h : D 0 = 1 := by
      ext i j
      simp [hd,C,Matrix.one_apply,Subsingleton.elim i j, Subsingleton.elim jᶜ j]
    rw [h,one_mulVec,pow_zero,mul_one,one_mul]
    have hpos : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a)) hpos) hpos,
      le_rfl⟩
  | succ n ih =>
    obtain ⟨e,he',hc,_,_⟩ := bit_reindex n
    rw [dot_bit e,disjoint_bit e he' hc D hd,pow_succ]
    exact golden_step (D n) _ _ a ((a+1)^n) ha he (by positivity) ih

/- Scalar estimates for the two trial vectors. -/
lemma minus_above (a : ℝ) (ha : 0 < a) (he : a^2+a=1)
    (n k : ℕ) (hn : k ≤ n) (b : ℝ) (hb : 0 ≤ 1-2*b)
    (hk : (2-2*b)*(2*(a+1))^k < (1-2*b)*((a+1)^2+1)^k) :
    let p := a+1
    (p^2+2*p)^n + (1+2*p)^n - 2*(p^2+p+1)^n >
      2*(b*p^n)*((p^2+1)^n-(2*p)^n) := by
  let p := a+1
  let A := p^2+1
  let B := 2*p
  have hAB : B ≤ A := by dsimp [A,B]; nlinarith [sq_nonneg (p-1)]
  have hB : 0 < B := by unfold B p; positivity
  have hpp : 0 < p := by unfold p; positivity
  have hprec (n : ℕ) (hn : k ≤ n) :
      (2-2*b)*B^n < (1-2*b)*A^n := by
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ n _ ih =>
      rw [pow_succ B n,pow_succ A n,←mul_assoc _ (B^n),←mul_assoc _ (A^n)]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ih hB)
        (mul_le_mul_of_nonneg_left hAB (mul_nonneg hb (pow_nonneg (hB.le.trans hAB) _)))
  dsimp only
  have e : p^2+2*p = p*A := by unfold A p; linear_combination -(a+1)*he
  have g : p^2+p+1 = p*B := by unfold B p; linear_combination -he
  change (p^2+2*p)^n + (1+2*p)^n - 2*(p^2+p+1)^n >
      2*(b*p^n)*(A^n - B^n)
  rw [e,g,mul_pow,mul_pow]
  have h := mul_lt_mul_of_pos_left (hprec n hn) (pow_pos hpp n)
  linarith only [h, show 0 < (1+2*p)^n by positivity]

/- Scalar estimates for the two trial vectors. -/
lemma minus_large (a : ℝ) (ha : 0 < a) (he : a^2+a=1)
    (n : ℕ) (hn : 15 ≤ n) :
    let p := a+1
    (p^2+2*p)^n + (1+2*p)^n - 2*(p^2+p+1)^n >
      2*(a^2*p^n)*((p^2+1)^n-(2*p)^n) := by
  have h₁ : (61803:ℝ)/100000 ≤ a := by nlinarith
  have h₂ : a ≤ (61804:ℝ)/100000 := by nlinarith
  have h₃ : (161803:ℝ)/100000 ≤ a+1 := by linarith
  have h₄ : a+1 ≤ (161804:ℝ)/100000 := by linarith
  have hb : 0 ≤ 1-2*a^2 := by nlinarith
  apply minus_above a ha he n 15 hn (a^2) hb
  calc
        _ ≤ (2-2*((61803:ℝ)/100000)^2)*(2*((161804:ℝ)/100000))^15 := by gcongr
        _ < (1-2*((61804:ℝ)/100000)^2)*(((161803:ℝ)/100000)^2+1)^15 := by norm_num
        _ ≤ _ := by gcongr

/- Scalar estimates for the two trial vectors. -/
lemma minus_power_gap (a : ℝ) (ha : 0 < a) (he : a^2+a=1)
    (n : ℕ) (hn : 5 ≤ n) :
    let p := a+1
    let b := if n < 7 then (1:ℝ)/2 else a^4*p^n
    (p^2+2*p)^n + (1+2*p)^n - 2*(p^2+p+1)^n >
      2*b*((p^2+1)^n-(2*p)^n) := by
  have h₁ : (61803:ℝ)/100000 ≤ a := by nlinarith
  have h₂ : a ≤ (61804:ℝ)/100000 := by nlinarith
  have h₃ : (161803:ℝ)/100000 ≤ a+1 := by linarith
  have h₄ : a+1 ≤ (161804:ℝ)/100000 := by linarith
  have h₅ : a^4 < 1/6 := by
    calc
      _ ≤ ((61804:ℝ)/100000)^4 := by gcongr
      _ < _ := by norm_num
  let p := a+1
  let A := p^2+1
  let B := 2*p
  have hAB : B ≤ A := by dsimp [A,B]; nlinarith [sq_nonneg (p-1)]
  have hB : 0 < B := by unfold B p; positivity
  have hpp : 0 < p := by unfold p; positivity
  have hb : 0 ≤ 1-2*a^4 := by linarith
  have sub : 0 ≤ A^n-B^n := sub_nonneg.mpr (by gcongr)
  dsimp only
  by_cases h8 : 8 ≤ n
  · rw [if_neg (by omega)]
    apply minus_above a ha he n 8 h8 (a^4) hb
    calc
        _ ≤ (2-2*((61803:ℝ)/100000)^4)*(2*((161804:ℝ)/100000))^8 := by gcongr
        _ < (1-2*((61804:ℝ)/100000)^4)*(((161803:ℝ)/100000)^2+1)^8 := by norm_num
        _ ≤ _ := by gcongr
  ·
    have r₂ : A^n-B^n ≤ ((161804/100000:ℝ)^2+1)^n - (2*(161803/100000:ℝ))^n := by
      unfold A B p
      gcongr
    have r₃ :
        ((161803/100000:ℝ)^2+2*(161803/100000:ℝ))^n+(1+2*(161803/100000:ℝ))^n -
          2*((161804/100000:ℝ)^2+161804/100000+1)^n ≤
        ((a+1)^2+2*(a+1))^n + (1+2*(a+1))^n - 2*((a+1)^2+(a+1)+1)^n := by
      gcongr
    apply lt_of_lt_of_le _ r₃
    have t : (if n < 7 then (1:ℝ)/2 else a^4*(a+1)^n) ≤
        if n < 7 then (1:ℝ)/2 else (61804/100000:ℝ)^4*(161804/100000:ℝ)^n := by
      split <;> gcongr
    apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num)) r₂ sub
      (by split <;> positivity))
    interval_cases n <;> norm_num

lemma plus_power_gap (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) :
    let p := a+1
    (p^2+2*p)^n + (1+2*p)^n + 2*(p^2+p+1)^n >
      2*(a^2*p^n)*((p^2+1)^n+(2*p)^n) := by
  let p := a+1
  have e : p^2+2*p = p*(p^2+1) := by unfold p; linear_combination -(a+1)*he
  have g : p^2+p+1 = p*(2*p) := by unfold p; linear_combination -he
  have hl : a^2 < 1/2 := by nlinarith
  have hp : 0 < p := by unfold p; positivity
  change (p^2+2*p)^n + (1+2*p)^n + 2*(p^2+p+1)^n >
      2*(a^2*p^n)*((p^2+1)^n+(2*p)^n)
  rw [e,g,mul_pow,mul_pow]
  have h := mul_lt_mul_of_pos_right hl
    (show 0 < p^n*((p^2+1)^n+(2*p)^n) by positivity)
  linarith only [h,show 0 < (1+2*p)^n by positivity,show 0 < p^n*(2*p)^n by positivity]

lemma trial_pair_at (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
    (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) (b : ℝ)
    (hgap :
      let p := a+1
      (p^2+2*p)^n + (1+2*p)^n - 2*(p^2+p+1)^n >
        2*b*((p^2+1)^n-(2*p)^n)) :
    (∃ x : Finset (Fin n) → ℝ, (∀ i, x iᶜ = x i) ∧
      a^2*(a+1)^n*(x ⬝ᵥ x) < x ⬝ᵥ (D n *ᵥ x)) ∧
    (∃ y : Finset (Fin n) → ℝ, (∀ i, y iᶜ = -y i) ∧
      b*(y ⬝ᵥ y) < y ⬝ᵥ (D n *ᵥ y)) := by
  let T := fun (n : ℕ) (a b : ℝ) (i : Finset (Fin n)) => a ^ iᶜ.card * b ^ i.card
  let p := a+1
  let x := T n p 1
  let y := T n 1 p
  have h₁ (i) : x iᶜ = y i := by simp [x,y,T]
  have h₂ (i) : y iᶜ = x i := by simp [x,y,T]
  have hxx : x ⬝ᵥ x = (p^2+1)^n ∧ x ⬝ᵥ (D n *ᵥ x) = (p^2+2*p)^n := by
    rw [show p^2+1=p*p+1*1 by ring,show p^2+2*p=p*p+p*1+1*p by ring]
    exact power_forms D hd T (fun _ _ _ _ => rfl) p 1 p 1 n
  have hyy : y ⬝ᵥ y = (p^2+1)^n ∧ y ⬝ᵥ (D n *ᵥ y) = (1+2*p)^n := by
    rw [show p^2+1=1*1+p*p by ring,show 1+2*p=1*1+1*p+p*1 by ring]
    exact power_forms D hd T (fun _ _ _ _ => rfl) 1 p 1 p n
  have hxy : x ⬝ᵥ y = (2*p)^n ∧ x ⬝ᵥ (D n *ᵥ y) = (p^2+p+1)^n := by
    rw [show 2*p = p*1+1*p by ring,show p^2+p+1=p*1+p*p+1*1 by ring]
    exact power_forms D hd T (fun _ _ _ _ => rfl) p 1 1 p n
  have hyx : y ⬝ᵥ x = (2*p)^n ∧ y ⬝ᵥ (D n *ᵥ x) = (p^2+p+1)^n := by
    rw [show 2*p = 1*p+p*1 by ring,show p^2+p+1=1*p+1*1+p*p by ring]
    exact power_forms D hd T (fun _ _ _ _ => rfl) 1 p p 1 n
  refine ⟨⟨x+y,fun i => by simp [h₁,h₂,add_comm],?_⟩,
    ⟨x-y,fun i => by simp [h₁,h₂],?_⟩⟩
  · simp only [mulVec_add,add_dotProduct,dotProduct_add,hxx.1,hxx.2,hyy.1,hyy.2,hxy.1,hxy.2,
      hyx.1,hyx.2]
    unfold p
    linarith only [plus_power_gap a ha he n]
  · simp only [mulVec_sub,sub_dotProduct,dotProduct_sub,hxx.1,hxx.2,hyy.1,hyy.2,hxy.1,hxy.2,
      hyx.1,hyx.2]
    unfold p
    linarith only [hgap]

lemma trial_pair (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
    (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) (hn : 5 ≤ n) :
    (∃ x : Finset (Fin n) → ℝ, (∀ i, x iᶜ = x i) ∧
      a^2*(a+1)^n*(x ⬝ᵥ x) < x ⬝ᵥ (D n *ᵥ x)) ∧
    (∃ y : Finset (Fin n) → ℝ, (∀ i, y iᶜ = -y i) ∧
      (if n < 7 then (1:ℝ)/2 else a^4*(a+1)^n)*(y ⬝ᵥ y) < y ⬝ᵥ (D n *ᵥ y)) := by
  exact trial_pair_at D hd a ha he n _ (minus_power_gap a ha he n hn)

lemma large_negative_gap (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ)) (a : ℝ) (ha : 0 < a) (he : a^2+a=1)
    (n : ℕ) (hn : 15 ≤ n) (u : ℝ)
    (hm : ∀ x : Finset (Fin n) → ℝ, (∀ i, x iᶜ = -x i) →
        u*(x ⬝ᵥ x) ≤ -2*(x ⬝ᵥ (D n *ᵥ x))) :
    u < -(2*a^2*(a+1)^n) := by
  obtain ⟨_,y,hy,hr⟩ := trial_pair_at D hd a ha he n (a^2*(a+1)^n) (minus_large a ha he n hn)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ y ⬝ᵥ y from Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _)
  linarith only [hm y hy,hr]

lemma small_negative_gap (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) (u : ℝ)
    (hu : u < -2*(if n < 7 then (1:ℝ)/2 else a^4*(a+1)^n)) :
    u < -1 := by
  split at hu
  · linarith
  · have ht : a*(a+1)=1 := by nlinarith
    have h : 1 ≤ a^4*(a+1)^n := by
      calc
        _ = a^4*(a+1)^4 := by rw [←mul_pow,ht,one_pow]
        _ ≤ _ := by gcongr <;> linarith
    linarith

/- Project onto the odd eigenspace of complementation. This projection
   is rational, so its nonzero eigenvalues occur in full Galois orbits. -/
section Sector
variable {n : ℕ} (A B D : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
  (ha : ∀ i j, A i j = (M n i j : ℝ))
  (hb : ∀ i j, B i j = (A i j - A iᶜ j)/2)
  (hd : ∀ i j, D i j = (C n i jᶜ : ℝ))

include ha in
lemma boolean_symmetric (i j) : A i j = A j i := by
  simp [ha,M,add_comm]

include ha in
lemma flip_boolean (i j) : A iᶜ j = A i jᶜ := by
  have hc (i j : Finset (Fin n)) : C n iᶜ j = C n jᶜ i := by
    have he : iᶜ ⊆ j ↔ jᶜ ⊆ i := by
      exact compl_le_iff_compl_le
    simp [C,he]
  have hd (i j : Finset (Fin n)) : C n i jᶜ = C n j iᶜ := by
    simp [C,Finset.subset_compl_iff_disjoint_right,disjoint_comm]
  rw [ha,ha]
  simp only [M,Matrix.add_apply,Matrix.transpose_apply]
  rw [hc i j,hd i j,add_comm]

include ha hb in
lemma boolean_hermitian : A.IsHermitian ∧ B.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm,Matrix.isHermitian_iff_isSymm]
  constructor
  · ext i j
    exact boolean_symmetric A ha j i
  · ext i j
    simp only [Matrix.transpose_apply,hb]
    rw [boolean_symmetric A ha j i,flip_boolean A ha j i,boolean_symmetric A ha j iᶜ]

include ha in
lemma commute_complement (v : Finset (Fin n) → ℝ) (i) :
    (A *ᵥ v) iᶜ = (A *ᵥ (fun j => v jᶜ)) i := by
  let r : Equiv.Perm (Finset (Fin n)) := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
  change (∑ j, A iᶜ j * v j) = ∑ j, A i j * v jᶜ
  rw [← Equiv.sum_comp r (fun j => A iᶜ j * v j)]
  simp [r,flip_boolean A ha]

include ha hd in
lemma signed_form (v : Finset (Fin n) → ℝ) (s : ℝ) (h : ∀ i, v iᶜ = s * v i) :
    v ⬝ᵥ (A *ᵥ v) = 2*s*(v ⬝ᵥ (D *ᵥ v)) := by
  let r : Equiv.Perm (Finset (Fin n)) := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
  let L := (C n).map (algebraMap ℚ ℝ)
  have ht : A = L+Lᵀ := by
    ext i j
    simp [ha,M,L]
  have hu : L *ᵥ v = s • (D *ᵥ v) := by
    funext i
    rw [Matrix.mulVec,dotProduct,←Equiv.sum_comp r]
    simp only [r,Equiv.coe_fn_mk,h,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,hd,
      L,Matrix.map_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp
    ring
  have ht' : v ⬝ᵥ (Lᵀ *ᵥ v) = v ⬝ᵥ (L *ᵥ v) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ht,Matrix.add_mulVec,dotProduct_add,ht',hu,dotProduct_smul,smul_eq_mul]
  ring

include ha hb in
lemma odd_projection (v : Finset (Fin n) → ℝ) (h : ∀ i, v iᶜ = -v i) :
    B *ᵥ v = A *ᵥ v := by
  funext i
  have eq : (A *ᵥ v) iᶜ = -(A *ᵥ v) i := by
    rw [commute_complement A ha v, show (fun j => v jᶜ) = -v from funext h,mulVec_neg]
    rfl
  have hx : (B *ᵥ v) i = ((A *ᵥ v) i - (A *ᵥ v) iᶜ)/2 := by
    simp only [Matrix.mulVec,dotProduct,hb,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,
      Finset.sum_sub_distrib]
  rw [hx,eq]
  ring

include ha hb in
lemma odd_nonzero_eigen (v : Finset (Fin n) → ℝ) (t : ℝ) (ht : t ≠ 0)
    (h : B *ᵥ v = t • v) :
    (∀ i, v iᶜ = -v i) ∧ A *ᵥ v = t • v := by
  have ho (i) : v iᶜ = -v i := by
    apply mul_left_cancel₀ ht
    rw [mul_neg, ← show (B *ᵥ v) i = t * v i from congrFun h i,
      ← show (B *ᵥ v) iᶜ = t * v iᶜ from congrFun h iᶜ]
    simp only [Matrix.mulVec,dotProduct,hb,compl_compl,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ⟨ho, (odd_projection A B ha hb v ho).symm.trans h⟩

include ha in
lemma signed_eigen (t : ℝ) (v : Finset (Fin n) → ℝ) (hv : v ≠ 0)
    (h : A *ᵥ v = t • v) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ A *ᵥ w = t • w ∧
      ((∀ i, w iᶜ = w i) ∨ (∀ i, w iᶜ = -w i)) := by
  by_cases h₀ : ∀ i, v iᶜ = v i
  · exact ⟨v,hv,h,Or.inl h₀⟩
  let u := fun i : Finset (Fin n) => v iᶜ
  have hu : A *ᵥ u = t • u := by
    funext i
    rw [show (A *ᵥ u) i = (A *ᵥ v) iᶜ from (commute_complement A ha v i).symm,h]
    rfl
  refine ⟨u-v,fun hx => h₀ (fun i => congrFun (sub_eq_zero.mp hx) i),?_,Or.inr ?_⟩
  · rw [mulVec_sub,hu,h,smul_sub]
  · intro i
    simp [u]

end Sector

open UniqueFactorizationMonoid

lemma minimal_support {p : ℚ[X]} (hp : p.Monic) (t : ℝ) :
    minpoly ℚ t ∈ normalizedFactors p → aeval t p = 0 := by
  intro h
  obtain ⟨g,hg⟩ := ((mem_normalizedFactors_iff' hp.ne_zero).mp h).2.2
  rw [hg,map_mul,minpoly.aeval,zero_mul]

lemma root_support {p : ℚ[X]} (hp : p.Monic) (t : ℝ) (h : aeval t p = 0) :
    minpoly ℚ t ∈ normalizedFactors p := by
  have ht : IsIntegral ℚ t := ⟨p,hp,h⟩
  exact (mem_normalizedFactors_iff' hp.ne_zero).mpr
    ⟨minpoly.irreducible ht,(minpoly.monic ht).normalize_eq_self,minpoly.dvd ℚ t h⟩

lemma initial_lower (n : ℕ) (hn : n ≤ 4) (t : ℝ) (h : aeval t (M n).charpoly = 0) :
    -1 ≤ t := by
  let P := fun d : ℕ => (Matrix.of fun i k : Fin (d+1) =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have h₁ := root_support (Matrix.charpoly_monic _) t h
  obtain ⟨d,hd,_,hm⟩ := (pascal_support P (fun _ => rfl) n _).mp h₁
  have hr : aeval t (P d) = 0 := minimal_support (Matrix.charpoly_monic _) t hm
  have h₄ := hd.trans hn
  by_contra! hneg
  interval_cases d
  · rw [pascal_zero P (fun _ => rfl)] at hr
    norm_num at hr
    linarith
  · rw [pascal_one P (fun _ => rfl)] at hr
    norm_num at hr
    rcases hr with hr|hr <;> linarith
  · rw [pascal_two P (fun _ => rfl)] at hr
    norm_num at hr
    rcases hr with hr|hr <;> nlinarith
  · rw [pascal_three P (fun _ => rfl)] at hr
    norm_num at hr
    rcases hr with (hr|hr)|hr <;> nlinarith
  · rw [pascal_four P (fun _ => rfl)] at hr
    norm_num at hr
    rcases hr with (hr|hr)|hr <;> nlinarith

section Extremes
variable (A B D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
  (hA : ∀ n i j, A n i j = (M n i j : ℝ))
  (hB : ∀ n i j, B n i j = (A n i j - A n iᶜ j)/2)
  (hD : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
  (a : ℝ) (ha : 0 < a) (he : a^2+a=1)

include hA hD ha he in
lemma signed_bounds (n : ℕ) (t : ℝ) (v : Finset (Fin n) → ℝ) (hv : v ≠ 0)
    (h : A n *ᵥ v = t • v) :
    ((∀ i, v iᶜ = v i) → -(2*a^2*(a+1)^n) ≤ t ∧ t ≤ 2*(a+1)^n) ∧
    ((∀ i, v iᶜ = -v i) → t ≤ 2*a^2*(a+1)^n) := by
  have hp := self_product_positive v hv
  have ⟨h₁,h₂⟩ := disjoint_bounds D hD a ha he n v
  constructor
  · intro hs
    have hx := signed_form (A n) (D n) (hA n) (hD n) v 1 (by simpa)
    rw [h,dotProduct_smul,smul_eq_mul] at hx
    constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith only [h₁,h₂,hx]
  · intro hs
    have hx := signed_form (A n) (D n) (hA n) (hD n) v (-1) (by simpa)
    rw [h,dotProduct_smul,smul_eq_mul] at hx
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,hx]

include hA hB hD ha he in
lemma separated_extremes (n : ℕ) (hn : 5 ≤ n) :
    ∃ t u : ℝ, (A n).charpoly.IsRoot t ∧ (A n).charpoly.IsRoot u ∧
      (B n).charpoly.IsRoot u ∧ ¬ (B n).charpoly.IsRoot t ∧
      2*a^2*(a+1)^n < t ∧
      u < -2*(if n < 7 then (1:ℝ)/2 else a^4*(a+1)^n) ∧
      ∀ x : Finset (Fin n) → ℝ, (∀ i, x iᶜ = -x i) →
        u*(x ⬝ᵥ x) ≤ -2*(x ⬝ᵥ (D n *ᵥ x)) := by
  obtain ⟨h₁,h₂⟩ := boolean_hermitian (A n) (B n) (hA n) (hB n)
  obtain ⟨t,v,hv,ht,hmax⟩ := maximum_form (A n) h₁
  obtain ⟨u,w,hw,hu,hmin⟩ := minimum_form (B n) h₂
  obtain ⟨⟨x,hx,hl⟩,y,hy,hr⟩ := trial_pair D hD a ha he n hn
  have hm (z : Finset (Fin n) → ℝ) (hz : ∀ i, z iᶜ = -z i) :
      u*(z ⬝ᵥ z) ≤ -2*(z ⬝ᵥ (D n *ᵥ z)) := by
    have hh := hmin z
    rw [odd_projection (A n) (B n) (hA n) (hB n) z hz,
      signed_form (A n) (D n) (hA n) (hD n) z (-1) (by simpa)] at hh
    linarith
  have ht' : 2*a^2*(a+1)^n < t := by
    have hh := hmax x
    rw [signed_form (A n) (D n) (hA n) (hD n) x 1 (by simpa)] at hh
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _)
    linarith only [hh,hl]
  have hu' : u < -2*(if n < 7 then (1:ℝ)/2 else a^4*(a+1)^n) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y ⬝ᵥ y from Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _)
    linarith only [hm y hy,hr]
  have hu₀ : u < 0 := lt_trans hu' (by split <;> exact mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  have ht₀ : 0 < t := lt_trans (by positivity) ht'
  refine ⟨t,u,(real_eigenvalue _ _).mpr ⟨v,hv,ht⟩,
    (real_eigenvalue _ _).mpr ⟨w,hw,(odd_nonzero_eigen (A n) (B n) (hA n) (hB n)
      w u hu₀.ne hu).2⟩,(real_eigenvalue _ _).mpr ⟨w,hw,hu⟩,?_,ht',hu',hm⟩
  intro hh
  obtain ⟨z,hz,hzt⟩ := (real_eigenvalue _ _).mp hh
  obtain ⟨ho,hz'⟩ := odd_nonzero_eigen (A n) (B n) (hA n) (hB n) z t ht₀.ne' hzt
  exact ht'.not_ge ((signed_bounds A D hA hD a ha he n t z hz hz').2 ho)

end Extremes

section NewPair
variable (A D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
  (hA : ∀ n i j, A n i j = (M n i j : ℝ))
  (hD : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
  (a : ℝ) (ha : 0 < a) (he : a^2+a=1)

include hA hD ha he in
lemma between_extremes (n : ℕ) (t u : ℝ)
    (ht : 2*a^2*(a+1)^(n+2) < t)
    (hu : u < -2*(if n+2 < 7 then (1:ℝ)/2 else a^4*(a+1)^(n+2)))
    (hm : ∀ x : Finset (Fin (n+2)) → ℝ, (∀ i, x iᶜ = -x i) →
        u*(x ⬝ᵥ x) ≤ -2*(x ⬝ᵥ (D (n+2) *ᵥ x)))
    (r : ℝ) (hr : aeval r (M n).charpoly = 0) :
    u < r ∧ r < t := by
  have hp : a^2*(a+1)^(n+2) = (a+1)^n := by
    have h : a*(a+1)=1 := by nlinarith
    rw [pow_add, mul_comm ((a+1)^n), ← mul_assoc, ← mul_pow,h,one_pow,one_mul]
  have hh : 2*(a+1)^n < t := by rwa [mul_assoc,hp] at ht
  have hu₀ : u < 0 := lt_trans hu (by split <;> exact mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hA' : (M n).map (algebraMap ℚ ℝ) = A n := by ext i j; simp [hA]
  rw [rational_eigenvalue,hA'] at hr
  obtain ⟨v,hv,h⟩ := hr
  obtain ⟨w,hw,hw',hs⟩ := signed_eigen (A n) (hA n) r v hv h
  have ⟨h₁,h₂⟩ := signed_bounds A D hA hD a ha he n r w hw hw'
  rcases hs with hs|hs
  · refine ⟨?_,lt_of_le_of_lt (h₁ hs).2 hh⟩
    split at hu
    · have hsmall := initial_lower n (by omega) r ((rational_eigenvalue _ _).mpr
        ⟨v,hv,by rw [hA']; exact h⟩)
      linarith
    · have hp' : a^4*(a+1)^(n+2) = a^2*(a+1)^n := by rw [← hp]; ring
      rw [hp'] at hu
      linarith only [hu,(h₁ hs).1]
  · constructor
    · obtain ⟨x,hx,hxx,hxd⟩ := lift_odd D hD n w hs
      obtain ⟨y,hy,hyy,hyd⟩ := lift_odd D hD (n+1) x hx
      have hb := hm y hy
      rw [hyy,hyd,hxx,hxd] at hb
      have hc := signed_form (A n) (D n) (hA n) (hD n) w (-1) (by simpa)
      rw [hw',dotProduct_smul,smul_eq_mul] at hc
      have hval : 4*u ≤ 9*r := by
        apply le_of_mul_le_mul_right _ (self_product_positive w hw)
        linarith only [hb,hc]
      linarith
    · have hbound := mul_le_mul_of_nonneg_right (show 2*a^2 ≤ 2 by nlinarith)
        (show 0 ≤ (a+1)^n by positivity)
      exact lt_of_le_of_lt ((h₂ hs).trans hbound) hh

end NewPair

lemma rational_root_map {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (t : ℝ) :
    aeval t A.charpoly = 0 ↔ (A.map (algebraMap ℚ ℝ)).charpoly.IsRoot t := by
  rw [Matrix.charpoly_map, Polynomial.IsRoot, eval_map, aeval_def]

section Powers
open UniqueFactorizationMonoid

lemma factor_count_product {ι : Type} (s : Finset ι) (p : ι → ℚ[X]) (w : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (f : ℚ[X]) :
    (normalizedFactors (∏ i ∈ s, p i ^ w i)).count f =
      ∑ i ∈ s, w i * (normalizedFactors (p i)).count f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, normalizedFactors_mul
      (pow_ne_zero _ (hp a)) (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i))),
      normalizedFactors_pow,Multiset.count_add,Multiset.count_nsmul,ih]

/-- Each irreducible multiplicity, including those of higher-degree factors,
    is an explicit weighted sum with ballot coefficients. -/
theorem pascal_factor_count (Q : ℕ → ℚ[X])
    (hq : ∀ d, Q d = (Matrix.of fun i k : Fin d =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (f : ℚ[X]) :
    (normalizedFactors (M n).charpoly).count f = ∑ j ∈ Finset.range (n+1),
       (n.choose j - n.choose (n+1-j)) * (normalizedFactors (Q (n+1-2*j))).count f := by
  rw [pascal_factorization]
  simp_rw [hq]
  exact factor_count_product _ _ _ (fun _ => (Matrix.charpoly_monic _).ne_zero) f

lemma isolated_factor (P : ℕ → ℚ[X])
    (hp : ∀ d, P d = (Matrix.of fun i k : Fin (d+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n j : ℕ) (hj : 2*j ≤ n) (f : ℚ[X])
    (hu : ∀ d ≤ n, n%2 = d%2 → d ≠ n-2*j → f ∉ normalizedFactors (P d)) :
    (normalizedFactors (M n).charpoly).count f =
       (n.choose j - n.choose (n+1-j)) * (normalizedFactors (P (n-2*j))).count f := by
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hq (d : ℕ) : Q (d+1) = P d := (hp d).symm
  rw [pascal_factor_count Q (fun _ => rfl),Finset.sum_eq_single j]
  · rw [show n+1-2*j = n-2*j+1 by omega,hq]
  · intro i _ hi
    by_cases h : 2*i ≤ n
    · rw [show n+1-2*i = n-2*i+1 by omega,hq, Multiset.count_eq_zero.mpr
        (hu (n-2*i) (by omega) (by omega) (by omega)),mul_zero]
    · have h₀ : Q 0 = 1 := Matrix.charpoly_isEmpty
      simp [show n+1-2*i = 0 by omega,h₀]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

lemma first_factor_power (P : ℕ → ℚ[X])
    (hp : ∀ d, P d = (Matrix.of fun i k : Fin (d+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (m : ℕ) (f : ℚ[X])
    (hnew : ∀ d < m, m%2 = d%2 → f ∉ normalizedFactors (P d)) :
    (normalizedFactors (M m).charpoly).count f = (normalizedFactors (P m)).count f := by
  have h := isolated_factor P hp m 0 (by omega) f
    (fun d hd he hn => hnew d (by omega) he)
  simpa using h

end Powers

/- Algebraic and geometric multiplicities coincide for matrices balanced
   by strictly positive rational weights. -/
section RationalRank
open Module Module.End
variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma balanced_multiplicity {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (A : Matrix ι ι 𝕜) (w : ι → 𝕜)
    (hw : ∀ i, 0 < w i) (hA : ∀ i j, w i * A i j = w j * A j i) (t : 𝕜) :
    rootMultiplicity t A.charpoly = finrank 𝕜 (eigenspace A.toLin' t) := by
  let T : Module.End 𝕜 (ι → 𝕜) := A.toLin' - t • 1
  have symm (x y : ι → 𝕜) :
      ∑ i, w i * (T x) i * y i = ∑ i, w i * x i * (T y) i := by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Matrix.toLin'_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.mulVec,dotProduct,Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      linear_combination x i * y j * hA j i
    · exact Finset.sum_congr rfl fun i _ => by ring
  have kill (x : ι → 𝕜) (hx : T (T x) = 0) : T x = 0 := by
    have hz := symm x (T x)
    simp only [hx,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hz
    funext i
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      show 0 ≤ w j * (T x) j * (T x) j by
        rw [mul_assoc]; exact mul_nonneg (hw j).le (mul_self_nonneg _))).mp hz i (Finset.mem_univ _)
    simpa [(hw i).ne'] using he
  have hk (x : ι → 𝕜) (k : ℕ) (hx : (T^k) x = 0) : T x = 0 := by
    induction k generalizing x with
    | zero => simp only [pow_zero,Module.End.one_apply] at hx; rw [hx,map_zero]
    | succ k ih =>
      rw [pow_succ,Module.End.mul_apply] at hx
      exact kill x (ih _ hx)
  have h : maxGenEigenspace A.toLin' t = eigenspace A.toLin' t := by
    refine le_antisymm (fun x hx => ?_) eigenspace_le_maxGenEigenspace
    obtain ⟨k,hk'⟩ := (mem_maxGenEigenspace _ _ _).mp hx
    have h₁ := hk x k hk'
    rwa [mem_eigenspace_iff,← sub_eq_zero]
  rw [← h,LinearMap.finrank_maxGenEigenspace_eq,Matrix.charpoly_toLin']

end RationalRank

section Simple
open Module Module.End UniqueFactorizationMonoid
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma simple_of_test (A : Matrix ι ι ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hA : ∀ i j, w i * A i j = w j * A j i) (t : ℝ)
    (u : ι → ℝ)
    (h : ∀ x : ι → ℝ, A *ᵥ x = t • x → u ⬝ᵥ x = 0 → x = 0) :
    rootMultiplicity t A.charpoly ≤ 1 := by
  let V := eigenspace A.toLin' t
  let l : V →ₗ[ℝ] ℝ := {
    toFun := fun x => u ⬝ᵥ (x : ι → ℝ)
    map_add' := fun x y => dotProduct_add u (x : ι → ℝ) (y : ι → ℝ)
    map_smul' := fun a x => dotProduct_smul a u (x : ι → ℝ) }
  have hi : Function.Injective l := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact h x (mem_eigenspace_iff.mp x.property) hx
  rw [balanced_multiplicity A w hw hA]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

lemma count_le_real_order (p : ℚ[X]) (hp : p ≠ 0) (t : ℝ) :
    (normalizedFactors p).count (minpoly ℚ t) ≤
      rootMultiplicity t (p.map (algebraMap ℚ ℝ)) := by
  let f := minpoly ℚ t
  let k := (normalizedFactors p).count f
  have h : f^k ∣ p := by
    rw [← Multiset.prod_replicate]
    exact dvd_trans (Multiset.prod_dvd_prod_of_le
      (Multiset.le_count_iff_replicate_le.mp (le_refl _))) (prod_normalizedFactors hp).dvd
  have hr : X - Polynomial.C t ∣ f.map (algebraMap ℚ ℝ) := by
    rw [dvd_iff_isRoot,Polynomial.IsRoot,eval_map,←aeval_def]
    exact minpoly.aeval ℚ t
  apply (le_rootMultiplicity_iff (Polynomial.map_ne_zero hp)).mpr
  refine dvd_trans (pow_dvd_pow_of_dvd hr k) ?_
  obtain ⟨q,hq⟩ := h
  exact ⟨q.map (algebraMap ℚ ℝ),by rw [hq,Polynomial.map_mul,Polynomial.map_pow]⟩

end Simple

/- A finite cyclicity certificate. If LA₀ equals a nonzero multiple of
   A³−A and the rows of A₀ are successive right translates by A of its
   initial row, that row separates each eigenspace outside 0,1,-1. -/
lemma cyclic_certificate {n : ℕ} (A K L : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (c : ℤ) (hc : c ≠ 0)
    (hk : ∀ i : Fin n, ∀ j, (K*A) i.castSucc j = K i.succ j)
    (hl : ∀ i j, (L*K) i j = c * ((A*A*A) i j - A i j))
    (t : ℝ) (ht : t ≠ 0) (ht₁ : t ≠ 1) (ht₂ : t ≠ -1) :
    ∃ u : Fin (n+1) → ℝ, ∀ x, (A.map (Int.castRingHom ℝ)) *ᵥ x = t • x →
      u ⬝ᵥ x = 0 → x = 0 := by
  let r := Int.castRingHom ℝ
  let B := r.mapMatrix A
  let H := r.mapMatrix K
  let G := r.mapMatrix L
  have hy (i : Fin n) (j : Fin (n+1)) : (H*B) i.castSucc j = H i.succ j := by
    unfold H B
    rw [← map_mul]
    exact congrArg r (hk i j)
  have hz : G*H = (r c) • (B*B*B-B) := by
    unfold G H B
    rw [← map_mul,← map_mul,← map_mul,← map_sub]
    ext i j
    change r ((L*K) i j) = r c * r (((A*A*A)-A) i j)
    rw [hl,map_mul,Matrix.sub_apply]
  refine ⟨H 0,?_⟩
  intro x hx h₀
  change B *ᵥ x = t • x at hx
  have hH : H *ᵥ x = 0 := by
    funext i
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i ih =>
      have hh : (H *ᵥ x) i.succ = ((H*B) *ᵥ x) i.castSucc := by
        simp only [Matrix.mulVec,dotProduct,hy]
      rw [hh,←mulVec_mulVec,hx,mulVec_smul,Pi.smul_apply,ih]
      simp
  have hG : (G*H) *ᵥ x = 0 := by rw [← mulVec_mulVec,hH,mulVec_zero]
  simp only [hz,smul_mulVec,sub_mulVec,←mulVec_mulVec,hx,mulVec_smul,smul_smul] at hG
  have ht' : t*t*t - t ≠ 0 := by
    rw [show t*t*t-t=t*(t-1)*(t+1) by ring]
    exact mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr ht₁))
      (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr ht₂)
  have hr : r c ≠ 0 := by simpa [r] using hc
  exact (smul_eq_zero.mp (show (t*t*t-t) • x = 0 from by
    rw [sub_smul,mul_assoc]; exact (smul_eq_zero.mp hG).resolve_left hr)).resolve_left ht'

lemma golden_tail {ι : Type} [Fintype ι] (L : Matrix ι ι ℝ) (x y : ι → ℝ)
    (a r : ℝ) (ha : 0 < a) (he : a^2+a=1) (hr : 0 ≤ r)
    (hl : -(a^2*r)*((a•x-y) ⬝ᵥ (a•x-y)) ≤ (a•x-y) ⬝ᵥ (L *ᵥ (a•x-y)))
    (hu : (x+a•y) ⬝ᵥ (L *ᵥ (x+a•y)) ≤ a^2*r*((x+a•y) ⬝ᵥ (x+a•y))) :
    let q := x ⬝ᵥ (L *ᵥ x) + x ⬝ᵥ (L *ᵥ y) + y ⬝ᵥ (L *ᵥ x)
    let s := x ⬝ᵥ x + y ⬝ᵥ y
    q ≤ (a^2*(r*(a+1)))*s := by
  let z := x+a•y
  let w := a•x-y
  have hs : z ⬝ᵥ z + w ⬝ᵥ w = (1+a^2)*(x ⬝ᵥ x + y ⬝ᵥ y) := by
    simp only [z,w,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hq : (a+1)*(z ⬝ᵥ (L *ᵥ z)) - a*(w ⬝ᵥ (L *ᵥ w)) =
      (1+a^2)*(x ⬝ᵥ (L *ᵥ x) + x ⬝ᵥ (L *ᵥ y) + y ⬝ᵥ (L *ᵥ x)) := by
    simp only [z,w,mulVec_add,mulVec_sub,mulVec_smul,add_dotProduct,sub_dotProduct,
      dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    linear_combination (-a*(x ⬝ᵥ (L *ᵥ x)) + x ⬝ᵥ (L *ᵥ y) +
      y ⬝ᵥ (L *ᵥ x) + a*(y ⬝ᵥ (L *ᵥ y))) * he
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hk : 0 < 1+a^2 := by positivity
  dsimp only
  apply le_of_mul_le_mul_left _ hk
  rw [← hq]
  calc
    _ ≤ (a+1)*(a^2*r*(z ⬝ᵥ z)) - a*(-(a^2*r)*(w ⬝ᵥ w)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hl ha.le)
    _ ≤ _ := by
      rw [mul_left_comm (1+a^2),← hs]
      linarith only [show 0 ≤ a^2*r*(w ⬝ᵥ w) by positivity]

/-- A single linear functional cuts out a space on which the large
    eigenvalue of the disjointness matrix is absent. -/
lemma disjoint_tail (D : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hd : ∀ n i j, D n i j = (C n i jᶜ : ℝ))
    (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (n : ℕ) :
    ∃ y : Finset (Fin n) → ℝ, ∀ x : Finset (Fin n) → ℝ, y ⬝ᵥ x = 0 →
      x ⬝ᵥ (D n *ᵥ x) ≤ a^2*(a+1)^n*(x ⬝ᵥ x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    intro x hx
    have he : x = 0 := by
      simp [dotProduct] at hx
      funext i
      rw [Subsingleton.elim i default]
      exact hx
    simp [he]
  | succ n ih =>
    obtain ⟨e,he',hc,_,_⟩ := bit_reindex n
    obtain ⟨y,hy⟩ := ih
    let z := (Sum.elim y (a • y)) ∘ e.symm
    refine ⟨z,?_⟩
    intro x hx
    have l : (fun i => z (e (Sum.inl i))) = y := by ext i; simp [z]
    have r : (fun i => z (e (Sum.inr i))) = a • y := by ext i; simp [z]
    rw [dot_bit e,l,r,smul_dotProduct] at hx
    rw [dot_bit e x x,disjoint_bit e he' hc D hd,pow_succ]
    apply golden_tail (D n) _ _ a ((a+1)^n) ha he (by positivity)
    · exact (disjoint_bounds D hd a ha he n _).1
    · apply hy
      rwa [dotProduct_add,dotProduct_smul]

/-- Every eigenvalue beyond the indicated threshold is simple. -/
theorem large_eigenvalue_simple (n : ℕ) (a : ℝ) (ha : 0 < a) (he : a^2+a=1) (t : ℝ)
    (ht : 2*a^2*(a+1)^n < t ∨ t < -(2*a^2*(a+1)^n)) :
    rootMultiplicity t ((M n).charpoly.map (algebraMap ℚ ℝ)) ≤ 1 := by
  let A := fun d => (M d).map (algebraMap ℚ ℝ)
  let D := fun d => Matrix.of fun i j : Finset (Fin d) => (C d i jᶜ : ℝ)
  have hA (d i j) : A d i j = (M d i j : ℝ) := by simp [A]
  have hD (d i j) : D d i j = (C d i jᶜ : ℝ) := rfl
  obtain ⟨y,hy⟩ := disjoint_tail D hD a ha he n
  rw [←Matrix.charpoly_map]
  apply simple_of_test (A n) (fun _ => 1) (by simp)
    (by intro i j; simp only [one_mul];exact boolean_symmetric (A n) (hA n) i j) t y
  intro x hx hxy
  by_contra hne
  let u := fun i : Finset (Fin n) => x iᶜ
  have hu : A n *ᵥ u = t • u := by
    funext i
    rw [show (A n *ᵥ u) i = (A n *ᵥ x) iᶜ from
      (commute_complement (A n) (hA n) x i).symm,hx]
    rfl
  have hupp := hy x hxy
  have hp := self_product_positive x hne
  rcases ht with ht|ht
  · have h₀ : u-x = 0 := by
      by_contra hh
      have hw : A n *ᵥ (u-x) = t • (u-x) := by rw [mulVec_sub,hu,hx,smul_sub]
      exact ht.not_ge ((signed_bounds A D hA hD a ha he n t (u-x) hh hw).2
        (fun i => by simp [u]))
    have hs (i) : x iᶜ = (1:ℝ)*x i := by rw [one_mul]; exact congrFun (sub_eq_zero.mp h₀) i
    have hv := signed_form (A n) (D n) (hA n) (hD n) x 1 hs
    rw [hx,dotProduct_smul,smul_eq_mul] at hv
    linarith only [hupp,hv,mul_lt_mul_of_pos_right ht hp]
  · have h₀ : u+x = 0 := by
      by_contra hh
      have hw : A n *ᵥ (u+x) = t • (u+x) := by rw [mulVec_add,hu,hx,smul_add]
      exact ht.not_ge (((signed_bounds A D hA hD a ha he n t (u+x) hh hw).1
        (fun i => by simp [u,add_comm])).1)
    have hs (i) : x iᶜ = (-1:ℝ)*x i := by
      rw [neg_one_mul]
      exact congrFun (eq_neg_of_add_eq_zero_left h₀) i
    have hv := signed_form (A n) (D n) (hA n) (hD n) x (-1) hs
    rw [hx,dotProduct_smul,smul_eq_mul] at hv
    linarith only [hupp,hv,mul_lt_mul_of_pos_right ht hp]

/- The following small integer certificates avoid estimates in degrees 5 to 14.
   For each degree use rows e₁ᵀ Aⁱ. Solve L K = c (A³−A) over the integers
   by first solving over the rationals and clearing denominators. Only the
   displayed identities need checking. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma finite_cyclic (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 14) :
    let A := Matrix.of fun i k : Fin (n+1) =>
      (Nat.choose k.val i.val : ℤ) + Nat.choose k.rev.val i.rev.val
    ∃ (K L : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (c : ℤ), c ≠ 0 ∧
      (∀ i : Fin n, ∀ j, (K*A) i.castSucc j = K i.succ j) ∧
      (∀ i j, (L*K) i j = c * ((A*A*A) i j - A i j)) := by
  interval_cases n <;> intro A
  · let K : Matrix (Fin 6) (Fin 6) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 6 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 6) (Fin 6) ℤ :=
      !![0,378,108,-6,0,0;
        0,-5,0,5,0,0;
        0,-1925,-520,45,0,0;
        0,-985,-240,25,0,0;
        0,935,280,-15,0,0;
        0,378,108,-6,0,0]
    exact ⟨K,L,5,by decide +kernel⟩
  · let K : Matrix (Fin 7) (Fin 7) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 7 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 7) (Fin 7) ℤ :=
      !![88,-792,-3654,-22,62,-2,0;
        0,-288,0,288,0,0,0;
        -396,4308,17343,-1329,-507,21,0;
        520,-5176,-27386,-14426,-1118,66,0;
        -36,588,4053,1701,183,-9,0;
        -336,2928,14964,7764,636,-36,0;
        88,-792,-3654,-22,62,-2,0]
    exact ⟨K,L,288,by decide +kernel⟩
  · let K : Matrix (Fin 8) (Fin 8) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 8 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 8) (Fin 8) ℤ :=
      !![0,-105768,-164672,-11904,96,8,0,0;
        0,-5208,0,5208,0,0,0,0;
        0,549189,840844,43338,-2028,17,0,0;
        0,-346089,-652612,-203298,-7932,331,0,0;
        0,-547521,-914748,-166842,-4068,219,0,0;
        0,521721,882508,163122,5364,-235,0,0;
        0,168756,303800,88536,3528,-140,0,0;
        0,-105768,-164672,-11904,96,8,0,0]
    exact ⟨K,L,5208,by decide +kernel⟩
  · let K : Matrix (Fin 9) (Fin 9) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 9 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 9) (Fin 9) ℤ :=
      !![18804,-272424,-6880305,-7101828,-517278,-4308,219,0,0;
        0,-479808,0,479808,0,0,0,0,0;
        -150268,3902732,58973741,59121542,4238812,36206,-1805,0,0;
        336924,-7750428,-139292937,-140366772,-9223662,-58800,3675,0,0;
        -238612,5460536,114430145,117162572,8505814,70652,-3587,0,0;
        -107604,1568196,16748739,16205868,1140426,7056,-441,0,0;
        228404,-4032916,-74001871,-75109450,-5417324,-46114,2311,0,0;
        -127008,2182656,44583336,45214848,2961168,18816,-1176,0,0;
        18804,-272424,-6880305,-7101828,-517278,-4308,219,0,0]
    exact ⟨K,L,479808,by decide +kernel⟩
  · let K : Matrix (Fin 10) (Fin 10) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 10 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 10) (Fin 10) ℤ :=
      !![0,89608848,87161376,4643856,26688,-768,0,0,0,0;
        0,-1477224,0,1477224,0,0,0,0,0,0;
        0,-449830843,-441234620,-26778990,-247748,5801,0,0,0,0;
        0,-126295036,-153437840,-35484456,-497264,8996,0,0,0,0;
        0,331727459,278869516,-23747178,-442700,6983,0,0,0,0;
        0,329375543,300014692,-1562106,-46628,899,0,0,0,0;
        0,-130998868,-111147488,8885688,294880,-3172,0,0,0,0;
        0,-408326443,-369132092,4958898,293692,-2695,0,0,0,0;
        0,42379092,50957352,11030040,145368,-2412,0,0,0,0;
        0,89608848,87161376,4643856,26688,-768,0,0,0,0]
    exact ⟨K,L,1477224,by decide +kernel⟩
  · let K : Matrix (Fin 11) (Fin 11) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 11 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 11) (Fin 11) ℤ :=
      !![2263856,-51366276,-5563750020,-77033547,5561331512,128407162,154652,-7339,0,0,0;
        0,-308720160,0,308720160,0,0,0,0,0,0,0;
        -28983948,2119832136,76826031579,-348143922,-76794917226,-1771789476,-2130405,101262,0,0,0;
        85211120,-5116859696,-237616258172,-362283380,237524472456,5479456152,6574596,-313076,0,0,0;
        -105214664,5992576708,319860512482,1387015999,-319746417148,-7380014498,-8880670,421791,0,0,0;
        49574904,-3139716696,-201445927710,-1505643738,201390778692,4645625868,5574114,-265434,0,0,0;
        37897256,-1161206572,-23877621418,612020099,23839064812,549217862,659350,-31389,0,0,0;
        -86844560,3483746384,175641339428,566055020,-175549635384,-4050032808,-4859484,231404,0,0,0;
        63016572,-2479028544,-144148483071,-846355572,144081464034,3325574184,4002465,-190068,0,0,0;
        -21506960,766355600,51657199700,424762460,-51634263480,-1191186120,-1429260,68060,0,0,0;
        2263856,-51366276,-5563750020,-77033547,5561331512,128407162,154652,-7339,0,0,0]
    exact ⟨K,L,308720160,by decide +kernel⟩
  · let K : Matrix (Fin 12) (Fin 12) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 12 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 12) (Fin 12) ℤ :=
      !![0,-275724851678640,-154012313532000,112851182729520,-13539555551040,-200427366480,-103332960,4347600,0,0,0,0;
        0,-1739237132160,0,1739237132160,0,0,0,0,0,0,0,0;
        0,1231075906505796,526751089484440,-630766122633060,97080051515408,1405658422076,675676248,-30465308,0,0,0,0;
        0,-242458011351639,-370200068582490,-87986087257845,39371022249108,538166356911,203119878,-11615523,0,0,0,0;
        0,-804978229900281,-57721798673270,637644495446565,-129706344836788,-1845242450911,-849080598,40032883,0,0,0,0;
        0,909076009828854,1184007587933260,165033425708330,-105428242248408,-1437736460086,-563551988,31154838,0,0,0,0;
        0,203966164599834,-100181986997420,-249757783552890,61385157123992,859219433894,367061652,-18597062,0,0,0,0;
        0,-1627939535467011,-1541213045970890,165586083695375,61520614826292,789216738539,228242902,-17063607,0,0,0,0;
        0,-125606009412549,-126708625851030,4875112392825,4791443144268,64695000861,31232778,-1428753,0,0,0,0;
        0,1518999694621716,1044903854673400,-466304497765300,30362379451728,489614851436,318292408,-10666188,0,0,0,0;
        0,51481088706960,75359650090560,16072459859280,-7724532668160,-105068919120,-38786880,2267760,0,0,0,0;
        0,-275724851678640,-154012313532000,112851182729520,-13539555551040,-200427366480,-103332960,4347600,0,0,0,0]
    exact ⟨K,L,1739237132160,by decide +kernel⟩
  · let K : Matrix (Fin 13) (Fin 13) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 13 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 13) (Fin 13) ℤ :=
      !![2404550420550400,-71550303376742400,-37634215241917097600,384531982146009190400,-748381908550358699600,-997783114730991011200,166873808501929199600,-5873790835629779200,-56575633319446000,-12181941897600,467315253200,0,0;
        0,-1406545568800358400,0,1406545568800358400,0,0,0,0,0,0,0,0,0;
        -45107557312272832,9455966685637534464,779902197684371803424,-5619935387577132058688,2887119772340274208196,7963970979587082411232,-1269957613399219083980,43952451586635228160,424857538809194380,92815090062432,-3509610671588,0,0;
        157139223119971520,-26427354884965674240,-2789552397655412743840,28383895643643148070080,-51847044526041679202260,-70771513094731732001120,11810971805303673375100,-415424218373741417600,-4001940487661114300,-862254487665120,33056181025780,0,0;
        -259981983253724400,41478592783185609600,4798463488363172476200,-66469143531751055683200,179973772467259041720225,213786826264117746748200,-36147984243633177351075,1277119128866294674800,12291463692367962675,2638156174890600,-101525804843625,0,0;
        248067004816226880,-40110049248918543360,-5083635424366791454560,81443923001097271547520,-250237633846197209227740,-286410493701412045382880,48611226977159751210900,-1719655953746618462400,-16546161016683350100,-3547437614150880,136668191602620,0,0;
        -91742614626885536,18556447399138198272,3031335618661039501552,-42853467675377386167424,123712415478018897091558,144281671061666072545136,-24441156518716465245490,864056049849465858080,8314900557878348690,1783689698570736,-68679733805974,0,0;
        -118656973939485120,9126695963813207040,269312349974887047840,-18390268182960892356480,82222372840958749919460,85668309811413849426720,-14688046157255927318700,521363844661027502400,5012905397872440300,1071618849388320,-41404995435780,0,0;
        239012767482454800,-24081485060568336000,-2661147984592530864600,46363737665450369779200,-150549031396261856361375,-169691684599600020173400,28846723331135987754525,-1021009284079482877200,-9822852504193162125,-2105030690712600,81134717858775,0,0;
        -217741904537410880,21490748369184802560,2978333271582038193760,-34978973844015993133120,83112048496964671404940,103084668504088488325280,-17356537830679387099300,612334570671025577600,5895098685315404900,1266842356699680,-48693038221420,0,0;
        110307111495138368,-10069408396074798336,-1652975284991974238176,15197547453102505035712,-24197383421972040355804,-35020122694075146395168,5815377731593904921620,-204193357916653207040,-1967779880491118420,-424599666257568,16254070030012,0,0;
        -28523678593766400,2203634345020416000,443247973349742835200,-4246215056581149388800,7231735628043668856000,10167549789092354956800,-1692511889113374004800,59477771755469030400,573078312474292800,123568554585600,-4733668612800,0,0;
        2404550420550400,-71550303376742400,-37634215241917097600,384531982146009190400,-748381908550358699600,-997783114730991011200,166873808501929199600,-5873790835629779200,-56575633319446000,-12181941897600,467315253200,0,0]
    exact ⟨K,L,1406545568800358400,by decide +kernel⟩
  · let K : Matrix (Fin 14) (Fin 14) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 14 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 14) (Fin 14) ℤ :=
      !![0,37963785450572688716199741600,-111571775472659088882893068800,2515093891710545669125190400,142435461006676007464619808000,-9194116767765525522764107200,124174186379900398746547200,791289031729167475660800,69799175833498272000,-2492782624258668000,0,0,0,0;
        0,-173292915470807018755814400,0,173292915470807018755814400,0,0,0,0,0,0,0,0,0,0;
        0,-158233884768700502936509106172,551676861518750444656870924608,-93865019885033957776455059376,-752791186583940713124109827456,48858544296288431629418893752,-661212136358209613211477696,-4210804497342581825713776,-370068901134834707712,13265089061907350628,0,0,0,0;
        0,-22132864834921068660051368562,2450896635937824002489992428,60886969428949127022768076004,33866052575568501149551979004,-2410577436858792290132628288,33998422266294801325288004,213824703458991704775324,17446330247684302548,-673514692525466062,0,0,0,0;
        0,63686512871629196602574501955,-456493962740214534108416469240,262709765319374128969625593940,732873008271577428871681195800,-48158152537100557445349032670,654997496693835516692555960,4164715712994058555465140,362747304017684276520,-13119629981644183405,0,0,0,0;
        0,91639949611305137487566452515,-24602952936105127490892629760,-233676368031094783303705517220,-109501364861365434145726238640,7891557360887467198732496490,-111531683593033523953038240,-700938081462444474513780,-56925397448586160560,2207796564635565195,0,0,0,0;
        0,51364889233817335628166089424,153838794296446536098879816724,-287346468038208696214017544428,-364549082583910894733932628508,24538200461752827390968463876,-337434587374999091247029508,-2138350597603435294853508,-182649162156221699316,6735969434197087644,0,0,0,0;
        0,-183349059341537318129430025356,145423598095126589163829287804,370294865228518581087705308172,38158254493139585618119903212,-3705489830035855349032551804,56741241976800571158554292,348137934547518852919812,23958320686087900644,-1096157805377133576,0,0,0,0;
        0,-36788925494342794759400604825,-29620465352693339151398542560,126595480300687395714463786140,111579096580898062410405545040,-7670912609856255510940606350,106722081929321876654200320,673983781942314546153900,56404574653484607120,-2123049324500362785,0,0,0,0;
        0,255932577296730495277141914135,-449647638384417314039945518440,-275860684670947082204653020380,403080753453439798655550984840,-25098004470594401669746538790,334417183878206665915334440,2140297940363090864782980,193451493905644050360,-6742983831038101145,0,0,0,0;
        0,694418570945386741540597698,4277989854474321095629408068,-4054859636263940802405403796,-7144343008924642376235604236,478567742770731600197586672,-6644756702511647965039796,-42003547762771955049516,-3536100388322730372,132318260993176078,0,0,0,0;
        0,-217908467898058657410317412732,549550237363321147297856923968,73307323010737721250188787024,-650413631826296457657401529216,41710197109372850195458251192,-562020048598302419638792896,-3584100448646073371565936,-317499595135711310592,11291056189950255588,0,0,0,0;
        0,3285831504699160269782267520,-505076802900309658227081600,-8913500178920559020151924480,-4777428841213247427713581440,341435378916090420983723520,-4822982257470946115863680,-30318803966500449603840,-2466562736670963840,95498974692051840,0,0,0,0;
        0,37963785450572688716199741600,-111571775472659088882893068800,2515093891710545669125190400,142435461006676007464619808000,-9194116767765525522764107200,124174186379900398746547200,791289031729167475660800,69799175833498272000,-2492782624258668000,0,0,0,0]
    exact ⟨K,L,173292915470807018755814400,by decide +kernel⟩
  · let K : Matrix (Fin 15) (Fin 15) ℤ :=
      fun i => Nat.rec (motive := fun _ => Fin 15 → ℤ)
        (fun j => if j.val = 1 then 1 else 0) (fun _ x => x ᵥ* A) i.val
    let L : Matrix (Fin 15) (Fin 15) ℤ :=
      !![35687976540574420800,-562488787554640495200,-3594322781313473099743200,160134198301231302615037200,-1405953100865138359474327500,-118047318571075047852514950,1409301416121440248929082500,-42087366606104245500565950,245971800374188542745500,1049365997361555864750,36660854527821900,-1261816177325850,0,0,0;
        0,-77198480549829247795200,0,77198480549829247795200,0,0,0,0,0,0,0,0,0,0,0;
        -894159725672824933248,537516456479389920235968,99458119188751668271592256,-3664588280539349375886909600,14032035029168072288864414280,3243595873545205674205246236,-14129038576350659393958843000,420465364938165166844019948,-2453677478647135567541352,-10474413095937914689644,-367791754784688936,12595082832097092,0,0,0;
        3647571185820318650880,-1719287232658249812695552,-410529774825028792125424896,19956718487204509361710057984,-190829452171621885409368694368,-14243672827809253398628621664,191206595532362283224778662432,-5711468784068297786755345120,33382761539704985797718240,142412076944238709123040,4973740170599087712,-171244165222518688,0,0,0;
        -7427187553471987730720,3320794162668236836743440,840385635268277878562795056,-56416857162492276124363291736,832347467535544022893947024782,31508622687585551034142834561,-833042222069890306687742785002,24905534819105744667982392837,-145623652068672016454121078,-621139108578907587520253,-21665768596325183038,746891092988841151,0,0,0;
        9436262825740812734400,-4307424884306688341595200,-1095171766779871494915396000,98510342260948554193159314400,-1813020443917180770187388032900,-44262565165565532970728875300,1813798391435120100776961305900,-54244822631024651932647027700,317214765407340328854643700,1352962152811143638273300,47170374835674744900,-1626873745080089500,0,0,0;
        -7399902240761604010464,3680021473570316223965424,977588402576450772341897808,-104440336890861293493518649000,2129916527747913980534519101890,40713139683920397085558424223,-2130521434814488573118580308550,63725106650390784774849016539,-372673880693762560364431386,-1589466834717899959858467,-55405854866312249298,1911259216847101281,0,0,0;
        1964378438486928858240,-1569587019037624841498496,-572383941108097685221948608,50528746241212000763560410432,-988568998384257727999783220664,-20948783712964788848738353272,988968400816976115779718044136,-29579130710368914530260019160,172979518292140135155151320,737770027874112373696920,25719131283203115576,-887133872094236424,0,0,0;
        4352172825410320012320,-870713171455768317906960,30580727201720742921311568,24559685545300447191501916632,-689941058682806817987682845534,-3920655314143297881519028017,689789759157020980266154111674,-20638674339275316135768448149,120714428473882048079400006,514821908671470086566701,17937409520208009966,-619048875983100207,0,0,0;
        -8702475339093759988800,2352303902219048403108800,480273873184725903064456800,-62753090211914519194700596000,1369936647747635730714204768700,21765798969847503801233577500,-1370177213075784184780176842900,40985961250846274791524033100,-239699806928944008938573900,-1022313910762771302886700,-35631988734393819900,1229284324842763300,0,0,0;
        8894422710342225973472,-2336568213113584170643952,-681987030395641552926790864,53853604325076148047027370280,-955216388284560650042933218130,-25270564041520454905277515759,955731230438354184812034447510,-28581416577189894527148940107,167135957324031086894847018,712862704499110197087731,24855365354704740994,-857184140627358193,0,0,0;
        -5820024365638839928320,1411904718298109177435648,519561893697508671680834304,-28371229234360289924563081216,362899902697485003570621574432,17509516334067032811297237536,-363355963237371717958312451168,10860571839210187568754040480,-63495524335814350012595360,-270843960906037597907360,-9450614295137433888,325677472932274912,0,0,0;
        2340400726027286029440,-504097616189266309984320,-227098570960040418662572224,9921463907963040928112752224,-84762018326654190558563823288,-7383543161796089478673168644,84974285196172510822150903368,-2537479914393369879837281268,14829358830484295908915992,63265918682172736311732,2210509831880546712,-76074476028629724,0,0,0;
        -498563794928273356800,84059643897821255731200,50113233780464744152704000,-2167548990119077194951552000,17499618073241278694331292800,1643589622121781618913104000,-17546669348027674329936316800,523888369702371730023004800,-3061459973803230901238400,-13061364679693750492800,-456470949373084800,15705718510204800,0,0,0;
        35687976540574420800,-562488787554640495200,-3594322781313473099743200,160134198301231302615037200,-1405953100865138359474327500,-118047318571075047852514950,1409301416121440248929082500,-42087366606104245500565950,245971800374188542745500,1049365997361555864750,36660854527821900,-1261816177325850,0,0,0]
    exact ⟨K,L,77198480549829247795200,by decide +kernel⟩

lemma finite_block_simple (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 14)
    (t : ℝ) (ht : t ≠ 0) (ht₁ : t ≠ 1) (ht₂ : t ≠ -1) :
    let A := Matrix.of fun i k : Fin (n+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val
    rootMultiplicity t (A.charpoly.map (algebraMap ℚ ℝ)) ≤ 1 := by
  intro A
  let B := Matrix.of fun i k : Fin (n+1) =>
      (Nat.choose k.val i.val : ℤ) + Nat.choose k.rev.val i.rev.val
  obtain ⟨K,L,c,hc,hk,hm⟩ := finite_cyclic n hl hu
  obtain ⟨u,h⟩ := cyclic_certificate B K L c hc hk hm t ht ht₁ ht₂
  have he : B.map (Int.castRingHom ℝ) = A.map (algebraMap ℚ ℝ) := by
    ext i j
    simp [A,B]
  rw [he] at h
  rw [← Matrix.charpoly_map]
  refine simple_of_test _ (fun i => (n.choose i.val : ℝ)⁻¹) ?_ ?_ t u h
  · intro i
    apply inv_pos.mpr
    exact_mod_cast Nat.choose_pos (show i.val ≤ n by omega)
  · intro i j
    have hpos (x : Fin (n+1)) : (n.choose x.val : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (show x.val ≤ n by omega)).ne'
    rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff (hpos i) (hpos j),
      mul_comm _ (n.choose i.val : ℝ)]
    have h₁ := congrArg (algebraMap ℚ ℝ) (weighted_entries A (fun _ _ => rfl) i j)
    simpa using h₁

open UniqueFactorizationMonoid

/-- Two different irreducible factors are new at every degree above 4.
    The first contains a root larger than all earlier roots of like parity.
    The second has a root below that entire spectrum, in the odd sector. -/
theorem two_new_simple_factors (n : ℕ) (hn : 3 ≤ n) :
    let S := fun k => (normalizedFactors (M k).charpoly).toFinset
    ∃ f g : ℚ[X], f ≠ g ∧ f ∈ S (n+2) \ S n ∧ g ∈ S (n+2) \ S n ∧
      (normalizedFactors (M (n+2)).charpoly).count f = 1 ∧
      (normalizedFactors (M (n+2)).charpoly).count g = 1 := by
  let A := fun n => (M n).map (algebraMap ℚ ℝ)
  let W := fun n => Matrix.of fun i j : Finset (Fin n) => (M n i j - M n iᶜ j)/2
  let B := fun n => (W n).map (algebraMap ℚ ℝ)
  let D := fun n => Matrix.of fun i j : Finset (Fin n) => (C n i jᶜ : ℝ)
  have hA (n i j) : A n i j = (M n i j : ℝ) := by simp [A]
  have hB (n i j) : B n i j = (A n i j - A n iᶜ j)/2 := by simp [A,B,W]
  have hD (n i j) : D n i j = (C n i jᶜ : ℝ) := rfl
  let a := (Real.sqrt 5-1)/2
  have he : a^2+a=1 := by unfold a; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have ha : 0 < a := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]
  obtain ⟨t,u,ht,hu,hu',ht',hmax,hmin,hm⟩ :=
    separated_extremes A B D hA hB hD a ha he (n+2) (by omega)
  have sep := between_extremes A D hA hD a ha he n t u hmax hmin hm
  have ht₁ := root_support (Matrix.charpoly_monic (M (n+2))) t ((rational_root_map _ _).mpr ht)
  have hu₁ := root_support (Matrix.charpoly_monic (M (n+2))) u ((rational_root_map _ _).mpr hu)
  have hu₂ := root_support (Matrix.charpoly_monic (W (n+2))) u ((rational_root_map _ _).mpr hu')
  refine ⟨minpoly ℚ t,minpoly ℚ u,?_,Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr ht₁,?_⟩,
    Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hu₁,?_⟩,?_,?_⟩
  · intro h
    rw [← h] at hu₂
    exact ht' ((rational_root_map _ _).mp (minimal_support (Matrix.charpoly_monic _) t hu₂))
  · intro h
    exact lt_irrefl t (sep t (minimal_support (Matrix.charpoly_monic _) t
      (Multiset.mem_toFinset.mp h))).2
  · intro h
    exact lt_irrefl u (sep u (minimal_support (Matrix.charpoly_monic _) u
      (Multiset.mem_toFinset.mp h))).1
  · apply le_antisymm _ (Multiset.count_pos.mpr ht₁)
    exact (count_le_real_order _ (Matrix.charpoly_monic _).ne_zero t).trans
      (large_eigenvalue_simple (n+2) a ha he t (Or.inl hmax))
  · apply le_antisymm _ (Multiset.count_pos.mpr hu₁)
    by_cases hb : 15 ≤ n+2
    · have hgap := large_negative_gap D hD a ha he (n+2) hb u hm
      exact (count_le_real_order _ (Matrix.charpoly_monic _).ne_zero u).trans
        (large_eigenvalue_simple (n+2) a ha he u (Or.inr hgap))
    · let P := fun d : ℕ => (Matrix.of fun i k : Fin (d+1) =>
        (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
      have hf (d : ℕ) (hd : d < n+2) (hp : (n+2)%2=d%2) :
          minpoly ℚ u ∉ normalizedFactors (P d) := by
        intro h
        have h₀ := (pascal_support P (fun _ => rfl) n (minpoly ℚ u)).mpr
          ⟨d,by omega,by omega,h⟩
        exact lt_irrefl u (sep u (minimal_support (Matrix.charpoly_monic _) u h₀)).1
      rw [first_factor_power P (fun _ => rfl) (n+2) _ hf]
      have hu₀ := small_negative_gap a ha he (n+2) u hmin
      exact (count_le_real_order (P (n+2)) (Matrix.charpoly_monic _).ne_zero u).trans
        (finite_block_simple _ (by omega) (by omega) u (by linarith) (by linarith) hu₀.ne)

theorem two_new_factors (n : ℕ) (hn : 3 ≤ n) :
    let S := fun k => (normalizedFactors (M k).charpoly).toFinset
    ∃ f g : ℚ[X], f ≠ g ∧ f ∈ S (n+2) \ S n ∧ g ∈ S (n+2) \ S n := by
  obtain ⟨f,g,hne,hf,hg,_⟩ := two_new_simple_factors n hn
  exact ⟨f,g,hne,hf,hg⟩

lemma layer_size (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (hn : 3 ≤ n) :
    let G := (normalizedFactors (M n).charpoly).toFinset
    let F := (normalizedFactors (P (n+2))).toFinset
    (normalizedFactors (M (n+2)).charpoly).toFinset.card = G.card + (F \ G).card ∧
      2 ≤ (F \ G).card := by
  obtain ⟨f,g,hne,hf,hg⟩ := two_new_factors n hn
  dsimp only at hf hg ⊢
  rw [support_step P hp,Finset.union_sdiff_right] at hf hg
  rw [support_step P hp]
  constructor
  · rw [Finset.union_comm,← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  · exact Finset.one_lt_card.mpr ⟨f,hf,g,hg,hne⟩

/-- Unconditional half of the conjectured count. -/
theorem factor_count_lower (n : ℕ) :
    n+1 ≤ (normalizedFactors (M n).charpoly).toFinset.card := by
  let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hj : n ≤ 4
    · exact le_of_eq (small_seed_counts P (fun _ => rfl) n hj).symm
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    obtain ⟨hk,hl⟩ := layer_size P (fun _ => rfl) k (by omega)
    rw [hk]
    have h := ih k (by omega)
    omega

/- Algebraic and geometric multiplicities coincide for matrices balanced
   by strictly positive rational weights. -/
section RationalRank
open Module Module.End
variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma symmetric_multiplicity (A : Matrix ι ι ℚ) (hA : Aᵀ = A) (t : ℚ) :
    rootMultiplicity t A.charpoly = finrank ℚ (eigenspace A.toLin' t) :=
  balanced_multiplicity A (fun _ => 1) (by simp)
    (fun i j => by rw [one_mul,one_mul]; exact congrFun (congrFun hA j) i) t

lemma rank_of_projection (P : Matrix ι ι ℚ) (hp : P * P = P) :
    (P.rank : ℚ) = P.trace := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = _
    rw [← Matrix.toLin'_mul,hp]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace]
  rfl

lemma image_projection_iff (P : Matrix ι ι ℚ) (hp : P * P = P) (v : ι → ℚ) :
    v ∈ LinearMap.range P.toLin' ↔ P *ᵥ v = v := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [Matrix.toLin'_apply, mulVec_mulVec,hp]
  · exact fun h => ⟨v,h⟩

lemma product_rank_nullity (X Y : Matrix ι ι ℚ) :
    (X*Y).rank + finrank ℚ ↥(LinearMap.range Y.toLin' ⊓ LinearMap.ker X.toLin') = Y.rank := by
  let V := LinearMap.range Y.toLin'
  let f := X.toLin'.comp V.subtype
  have hr : LinearMap.range f = LinearMap.range (X*Y).toLin' := by
    rw [Matrix.toLin'_mul,LinearMap.range_comp]
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker f).map V.subtype = V ⊓ LinearMap.ker X.toLin' := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ (show V.subtype y ∈ V ⊓ LinearMap.ker X.toLin' from
      ⟨y.property,hy⟩), fun ⟨hv,hx⟩ => ⟨⟨x,hv⟩,hx,rfl⟩⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hr,(Submodule.equivMapOfInjective V.subtype V.injective_subtype
    (LinearMap.ker f)).finrank_eq,hk] at h
  exact h

end RationalRank

/- The signed complement on the whole Boolean algebra.
   In the notation W=JC, one has W²=JCᵀ and W³=(-1)^n. -/
section BooleanSigns
variable (J : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ)
    (hj : ∀ n i j, J n i j = if i = jᶜ then (-1:ℚ)^j.card else 0)

include hj in
lemma signed_bit (n : ℕ) :
    ∃ e : (Finset (Fin n) ⊕ Finset (Fin n)) ≃ Finset (Fin (n+1)),
      reindexAlgEquiv ℚ ℚ e.symm (C (n+1)) = fromBlocks (C n) (C n) 0 (C n) ∧
      reindexAlgEquiv ℚ ℚ e.symm (J (n+1)) = fromBlocks 0 (-J n) (J n) 0 := by
  obtain ⟨e,he,hc,hl,hr⟩ := bit_reindex n
  have hc' (i) : (e (Sum.inr i))ᶜ = e (Sum.inl iᶜ) := by
    simpa using (congrArg Compl.compl (hc iᶜ)).symm
  refine ⟨e,he,?_⟩
  ext i j
  change J (n+1) (e i) (e j) = fromBlocks 0 (-J n) (J n) 0 i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [hj,hc,hc',hl,hr,pow_succ]
  split <;> simp

include hj in
lemma boolean_signed_relations (n : ℕ) :
    C n * J n * C n = (C n)ᵀ ∧ C n * J n * (C n)ᵀ = J n ∧
    (J n)ᵀ = ((-1:ℚ)^n) • J n ∧ J n * J n = ((-1:ℚ)^n) • (1 : Matrix _ _ ℚ) ∧
    (J n * C n).trace = 1 ∧ (0 < n → (J n).trace = 0) := by
  induction n with
  | zero =>
    have hJ : J 0 = 1 := by
      ext i j
      have he (k : Finset (Fin 0)) : k = ∅ := Subsingleton.elim _ _
      simp [hj,Matrix.one_apply,he i,he j,Subsingleton.elim (∅ : Finset (Fin 0))ᶜ ∅]
    have hC : C 0 = 1 := by
      ext i j
      simp [C,Matrix.one_apply,Subsingleton.elim i j]
    simp [hJ,hC,Matrix.trace_one]
  | succ n ih =>
    obtain ⟨e,he,hs⟩ := signed_bit J hj n
    let r := reindexAlgEquiv ℚ ℚ e.symm
    have hr (A : Matrix (Finset (Fin (n+1))) (Finset (Fin (n+1))) ℚ) :
        r Aᵀ = (r A)ᵀ := rfl
    change r (C _) = _ at he
    change r (J _) = _ at hs
    obtain ⟨hu,hv,h₁,h₂,h₃,_⟩ := ih
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply r.injective
      rw [map_mul,map_mul,hr,he,hs]
      simp [fromBlocks_multiply,fromBlocks_transpose,hu]
    · apply r.injective
      rw [map_mul,map_mul,hr,he,hs]
      simp [fromBlocks_multiply,fromBlocks_transpose,hv]
    · apply r.injective
      rw [hr,map_smul,hs]
      simp [fromBlocks_transpose,fromBlocks_smul,fromBlocks_neg,h₁,pow_succ]
    · apply r.injective
      rw [map_mul,map_smul,map_one,hs,← fromBlocks_one,fromBlocks_smul]
      simp [fromBlocks_multiply,h₂,pow_succ]
    · rw [← Matrix.trace_map r,map_mul,he,hs,fromBlocks_multiply]
      simpa [Matrix.trace,Fintype.sum_sum_type] using h₃
    · intro _
      rw [← Matrix.trace_map r,hs]
      simp [Matrix.trace,Fintype.sum_sum_type]

include hj in
lemma order_six (n : ℕ) :
    (J n * C n)^2 = J n * (C n)ᵀ ∧
    (J n * C n)^3 = ((-1:ℚ)^n) • (1 : Matrix _ _ ℚ) ∧
    ((J n * C n)^2).trace = (-1:ℚ)^n := by
  obtain ⟨hu,hv,ht,hs,h₁,_⟩ := boolean_signed_relations J hj n
  have hw : (J n * C n)^2 = J n * (C n)ᵀ := by
    rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc (C n),hu]
  refine ⟨hw,?_,?_⟩
  · rw [pow_succ',hw,Matrix.mul_assoc,← Matrix.mul_assoc (C n),hv,hs]
  · rw [hw,← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,ht,
      Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm,h₁,smul_eq_mul,mul_one]

end BooleanSigns

lemma no_negative_shear (n : ℕ) (v : Finset (Fin n) → ℚ) (h : C n *ᵥ v = -v) :
    v = 0 := by
  by_contra hne
  have hp : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty := by
    by_contra h'
    apply hne
    funext j
    by_contra h''
    exact h' ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h''⟩⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image _ Finset.card hp
  have hh : (C n *ᵥ v) s = v s := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single s]
    · simp [C]
    · intro t ht hne
      by_cases hst : s ⊆ t
      · by_cases ht' : v t = 0
        · simp [ht']
        exact False.elim (hne (Finset.eq_of_subset_of_card_le hst
          (hmax t (Finset.mem_filter.mpr ⟨ht,ht'⟩))).symm)
      · simp [C,hst]
    · simp
  rw [h,Pi.neg_apply] at hh
  exact (Finset.mem_filter.mp hs).2 (by linarith)

lemma boolean_transpose (n : ℕ) : (M n)ᵀ = M n := by
  simp [M,add_comm]

/-- For odd ranks the (-1)-eigenspace of W is the kernel of M. -/
lemma odd_projector {ι : Type} [Fintype ι] [DecidableEq ι]
    (A J W : Matrix ι ι ℚ) (ha : Aᵀ=A) (hj : J*J = -1)
    (h₁ : J*A = W + W^2) (h₂ : W^3 = -1) :
    (rootMultiplicity (0:ℚ) A.charpoly : ℚ) =
      ((1/3:ℚ) • (1-W+W^2)).trace := by
  let K := (1/3:ℚ) • (1-W+W^2)
  have hh : (1+W)*K = 0 := by
    unfold K
    rw [Matrix.mul_smul]
    have e : (1+W)*(1-W+W^2) = 1+W^3 := by noncomm_ring
    rw [e,h₂,add_neg_cancel,smul_zero]
  have hk : A*K = 0 := by
    have e : J*A*K = 0 := by
      rw [h₁,show W+W^2 = W*(1+W) by noncomm_ring,Matrix.mul_assoc,hh,mul_zero]
    have he := congrArg (fun x => J*x) e
    change J*(J*A*K) = J*0 at he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hj,neg_mul,one_mul,neg_mul,mul_zero,neg_eq_zero] at he
    exact he
  have hid : K-1 = (1/3:ℚ) • ((W-1-1)*(1+W)) := by
    have t : (W-1-1)*(1+W) = (1-W+W^2)-3 • (1 : Matrix ι ι ℚ) := by
      noncomm_ring
    rw [t,smul_sub]
    have r : (1/3:ℚ) • (3 • (1 : Matrix ι ι ℚ)) = 1 := by
      rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
      norm_num
    exact congrArg (K-·) r.symm
  have hp : LinearMap.IsProj (Module.End.eigenspace A.toLin' 0) K.toLin' := by
    constructor
    · intro x
      rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,Matrix.toLin'_apply,
        mulVec_mulVec,hk,zero_mulVec,zero_smul]
    · intro x hx
      rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,zero_smul] at hx
      have hx' : (1+W) *ᵥ x = 0 := by
        have hx₁ : (W^2*(J*A)) *ᵥ x = 0 := by
          rw [← mulVec_mulVec,← mulVec_mulVec,hx,mulVec_zero,mulVec_zero]
        rw [h₁,show W^2*(W+W^2) = W^3*(1+W) by noncomm_ring,h₂,neg_mul,one_mul,
          neg_mulVec,neg_eq_zero] at hx₁
        exact hx₁
      rw [Matrix.toLin'_apply,←sub_eq_zero,←one_mulVec x]
      have e : (K-1) *ᵥ x = 0 := by
        rw [hid,smul_mulVec,←mulVec_mulVec,hx',mulVec_zero,smul_zero]
      simpa [sub_mulVec] using e
  rw [symmetric_multiplicity A ha,← hp.trace,Matrix.trace_toLin'_eq]

theorem multiplicity_zero (n : ℕ) :
    rootMultiplicity (0:ℚ) (M (2*n+1)).charpoly = (2^(2*n+1)-2)/3 := by
  let J := fun d => Matrix.of fun i j : Finset (Fin d) =>
    if i = jᶜ then (-1:ℚ)^j.card else 0
  let d := 2*n+1
  have he : (-1:ℚ)^d = -1 := (show Odd d from ⟨n,rfl⟩).neg_one_pow
  obtain ⟨_,_,_,hj,hw,_⟩ := boolean_signed_relations J (fun _ _ _ => rfl) d
  obtain ⟨h₂,h₃,h₄⟩ := order_six J (fun _ _ _ => rfl) d
  rw [he,neg_one_smul] at hj h₃
  rw [he] at h₄
  have hx := odd_projector (M d) (J d) (J d * C d) (boolean_transpose d) hj
    (by rw [M,Matrix.mul_add,h₂]) h₃
  rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_one,hw,h₄,
    smul_eq_mul,Fintype.card_finset,Fintype.card_fin] at hx
  have heq : 3 * rootMultiplicity (0:ℚ) (M d).charpoly + 2 = 2^d := by
    have hr : (3:ℚ) * (rootMultiplicity (0:ℚ) (M d).charpoly : ℚ) + 2 = ((2^d:ℕ):ℚ) :=
      by linarith
    exact_mod_cast hr
  change rootMultiplicity (0:ℚ) (M d).charpoly = (2^d-2)/3
  omega

/- Complementary projectors in even rank. The order-three projection is
   the one used by sunidhiashtekar in desk note 1978865. The equality of
   the ranks of PQ and QP below makes its multiplicity consequences exact. -/
section EvenProjectors
open Module Module.End
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (A J : Matrix ι ι ℚ) (ha : Aᵀ = A) (hj : Jᵀ = J) (hs : J*J = 1)
    (h : A*J*A = A+J+J)

include ha hj hs h in
lemma exceptional_eigen (t c : ℚ) (ht : t ≠ 0) (hc : c*c=1)
    (he : t*t = c*t+2) (v : ι → ℚ) (hv : A *ᵥ v = t • v) :
    J *ᵥ v = c • v := by
  have hn : (J *ᵥ v) ⬝ᵥ (J *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hj, mulVec_mulVec, hs,one_mulVec]
  have hi := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) h
  change v ⬝ᵥ ((A * J * A) *ᵥ v) = v ⬝ᵥ ((A + J + J) *ᵥ v) at hi
  rw [← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_smul,mulVec_smul,
    dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,ha,hv,smul_dotProduct,
    add_mulVec,add_mulVec,hv,dotProduct_add,dotProduct_add,dotProduct_smul] at hi
  simp only [smul_eq_mul] at hi
  have hi' : c*(v ⬝ᵥ (J *ᵥ v)) = v ⬝ᵥ v := by
    apply mul_left_cancel₀ ht
    linear_combination hi - (v ⬝ᵥ (J *ᵥ v)) * he
  rw [←sub_eq_zero,←dotProduct_self_eq_zero]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hn]
  simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul,dotProduct_comm (J *ᵥ v) v]
  linear_combination -2 * hi' + (v ⬝ᵥ v)*hc

variable (P Q : Matrix ι ι ℚ) (s : ℚ) (hs₁ : s*s = 1)
    (hp : P = (1/3:ℚ) • (1 + J*A))
    (hq : Q = (1/2:ℚ) • (1 + s • J))

include hs h hp hq hs₁ in
lemma two_projections :
    P*P=P ∧ Q*Q=Q := by
  have ha' : J*A*(J*A) = J*A + 1 + 1 := by
    rw [Matrix.mul_assoc J A,← Matrix.mul_assoc A J A,h,Matrix.mul_add,Matrix.mul_add,hs]
  constructor
  · rw [hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one,ha']
    module
  · rw [hq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs₁,hs,one_smul]
    module

include ha hj hs hp hq in
lemma equal_product_ranks : (P*Q).rank = (Q*P).rank := by
  have ht : Pᵀ = J*P*J := by
    rw [hp,transpose_smul,transpose_add,transpose_one,transpose_mul,ha,hj,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,hs,Matrix.one_mul,
      Matrix.add_mul,hs]
  have hq' : Qᵀ = Q := by simp [hq,hj]
  have hc : Q*J = J*Q := by
    rw [hq,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul]
  have he : (P*Q)ᵀ = J*(Q*P)*J := by
    rw [transpose_mul,ht,hq',← Matrix.mul_assoc,← Matrix.mul_assoc,hc,Matrix.mul_assoc J Q P]
  have hdet : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  rw [←Matrix.rank_transpose,he,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]

include hq hs₁ in
lemma complement_projection (v : ι → ℚ) :
    (Q *ᵥ v = v ↔ J *ᵥ v = s • v) ∧
    (Q *ᵥ v = 0 ↔ J *ᵥ v = (-s) • v) := by
  have e : Q *ᵥ v = (1/2:ℚ) • (v + s • (J *ᵥ v)) := by
    rw [hq,smul_mulVec,add_mulVec,one_mulVec,smul_mulVec]
  rw [e]
  constructor
  · constructor
    · intro h
      have h' := congrArg (fun x => (2*s) • x) h
      simp only [smul_add,smul_smul] at h'
      rw [show 2*s*(1/2*s) = 1 by linear_combination hs₁,one_smul] at h'
      exact sub_eq_zero.mp (by linear_combination (norm := module) h')
    · intro h
      rw [h,smul_smul,hs₁,one_smul]
      module
  · constructor
    · intro h
      have h' := congrArg (fun x => (2*s) • x) h
      simp only [smul_add,smul_smul,smul_zero] at h'
      rw [show 2*s*(1/2*s) = 1 by linear_combination hs₁,one_smul] at h'
      exact sub_eq_zero.mp (by linear_combination (norm := module) h')
    · intro h
      rw [h,smul_smul,mul_neg,hs₁,neg_one_smul,add_neg_cancel,smul_zero]

include hp hs in
lemma order_projection (v : ι → ℚ) :
    (P *ᵥ v = 0 ↔ A *ᵥ v = -(J *ᵥ v)) ∧
    (P *ᵥ v = v ↔ A *ᵥ v = (2:ℚ) • (J *ᵥ v)) := by
  have hv : J *ᵥ (J *ᵥ v) = v := by rw [mulVec_mulVec,hs,one_mulVec]
  have e : J *ᵥ (P *ᵥ v) = (1/3:ℚ) • (J *ᵥ v + A *ᵥ v) := by
    rw [hp,smul_mulVec,add_mulVec,one_mulVec,←mulVec_mulVec,mulVec_smul,mulVec_add,
      mulVec_mulVec,hs,one_mulVec]
  have hp' : J *ᵥ (J *ᵥ (P *ᵥ v)) = P *ᵥ v := by rw [mulVec_mulVec,hs,one_mulVec]
  constructor
  · constructor
    · intro hz
      rw [hz,mulVec_zero] at e
      linear_combination (norm := module) (-3:ℚ) • e
    · intro h
      rw [h,add_neg_cancel,smul_zero] at e
      rw [← hp',e,mulVec_zero]
  · constructor
    · intro hz
      rw [hz] at e
      linear_combination (norm := module) (-3:ℚ) • e
    · intro h
      rw [h] at e
      have e' : J *ᵥ (P *ᵥ v) = J *ᵥ v := by rw [e];module
      rw [← hp',e',hv]

include ha hj hs h hs₁ hp hq in
lemma exceptional_difference :
    (rootMultiplicity (-s) A.charpoly : ℚ) - (rootMultiplicity (-2*s) A.charpoly : ℚ) =
      Q.trace - P.trace := by
  obtain ⟨hpp,hqq⟩ := two_projections A J hs h P Q s hs₁ hp hq
  have hr := equal_product_ranks A J ha hj hs P Q s hp hq
  have hs₀ : s ≠ 0 := by intro h; rw [h,zero_mul] at hs₁; contradiction
  have small : eigenspace A.toLin' (-s) =
      LinearMap.range Q.toLin' ⊓ LinearMap.ker P.toLin' := by
    ext v
    rw [mem_eigenspace_iff,Matrix.toLin'_apply,Submodule.mem_inf,image_projection_iff _ hqq,
      LinearMap.mem_ker,Matrix.toLin'_apply,(complement_projection J Q s hs₁ hq v).1,
      (order_projection A J hs P hp v).1]
    constructor
    · intro hv
      have he := exceptional_eigen A J ha hj hs h (-s) s (neg_ne_zero.mpr hs₀) hs₁
        (by linear_combination 2*hs₁) v hv
      exact ⟨he,by rw [he,hv,neg_smul]⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₂,h₁,neg_smul]
  have large : eigenspace A.toLin' (-2*s) =
      LinearMap.range P.toLin' ⊓ LinearMap.ker Q.toLin' := by
    ext v
    rw [mem_eigenspace_iff,Matrix.toLin'_apply,Submodule.mem_inf,image_projection_iff _ hpp,
      LinearMap.mem_ker,Matrix.toLin'_apply,(complement_projection J Q s hs₁ hq v).2,
      (order_projection A J hs P hp v).2]
    constructor
    · intro hv
      have he := exceptional_eigen A J ha hj hs h (-2*s) (-s) (by positivity)
        (by simpa using hs₁) (by linear_combination 2*hs₁) v hv
      exact ⟨by rw [hv,he,smul_smul,neg_mul,mul_neg],he⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂,smul_smul,neg_mul,mul_neg]
  have eq := product_rank_nullity P Q
  have ep := product_rank_nullity Q P
  rw [← small,hr] at eq
  rw [← large] at ep
  rw [symmetric_multiplicity A ha,symmetric_multiplicity A ha,
    ← rank_of_projection Q hqq,←rank_of_projection P hpp,← eq,← ep]
  push_cast
  ring

end EvenProjectors

lemma even_signed_boolean (J : ∀ n : ℕ, Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ)
    (hj : ∀ n i j, J n i j = if i = jᶜ then (-1:ℚ)^j.card else 0)
    (n : ℕ) (he : Even n) :
    (J n)ᵀ = J n ∧ J n * J n = 1 ∧
    M n * J n * M n = M n + J n + J n ∧ (J n * M n).trace = 2 := by
  obtain ⟨_,_,ht,hs,hu,_⟩ := boolean_signed_relations J hj n
  obtain ⟨h₂,h₃,h₄⟩ := order_six J hj n
  rw [he.neg_one_pow,one_smul] at ht hs h₃
  rw [he.neg_one_pow] at h₄
  let W := J n * C n
  have hm : J n * M n = W + W^2 := by
    unfold W
    rw [M,Matrix.mul_add,h₂]
  refine ⟨ht,hs,?_,?_⟩
  · have hx : J n * M n * (J n * M n) = J n * M n + 1 + 1 := by
      have hw : W^3 = 1 := h₃
      rw [hm,show (W + W^2)*(W + W^2) = W^2+W^3+W^3+W^3*W by noncomm_ring,
        hw,one_mul]
      abel
    have hy := congrArg (fun X => J n * X) hx
    change J n * (J n * M n * (J n * M n)) = J n * (J n * M n + 1 + 1) at hy
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (J n) (J n),hs,one_mul,← Matrix.mul_assoc,Matrix.mul_add,
      Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,hs,one_mul] at hy
    exact hy
  · rw [hm,Matrix.trace_add]
    unfold W
    rw [hu,h₄]
    norm_num

/-- In even rank -2 is never a root. -/
theorem even_avoids_negative_two (n : ℕ) (he : Even n) :
    rootMultiplicity (-2:ℚ) (M n).charpoly = 0 := by
  let J := fun d => Matrix.of fun i j : Finset (Fin d) =>
    if i = jᶜ then (-1:ℚ)^j.card else 0
  obtain ⟨ht,hs,h,_⟩ := even_signed_boolean J (fun _ _ _ => rfl) n he
  obtain ⟨hu,hv,_⟩ := boolean_signed_relations J (fun _ _ _ => rfl) n
  apply rootMultiplicity_eq_zero
  rw [Polynomial.IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv₀,hv'⟩
  rw [Matrix.sub_mulVec,sub_eq_zero] at hv'
  have ha : M n *ᵥ v = (-2:ℚ) • v := by
    rw [←hv']
    exact funext fun i => Matrix.mulVec_diagonal _ _ _
  have hj := exceptional_eigen (M n) (J n) (boolean_transpose n) ht hs h
      (-2) (-1) (by norm_num) (by norm_num) (by norm_num) v ha
  have h₁ : C n * J n * M n = (C n)ᵀ + J n := by
    rw [M,Matrix.mul_add,hu,hv]
  have h₂ := congrArg (fun A => A *ᵥ v) h₁
  change (C n * J n * M n) *ᵥ v = ((C n)ᵀ + J n) *ᵥ v at h₂
  rw [←mulVec_mulVec,ha,mulVec_smul,←mulVec_mulVec,hj,mulVec_smul,add_mulVec,hj] at h₂
  rw [M,add_mulVec] at ha
  apply hv₀
  apply no_negative_shear
  linear_combination (norm := module) (1/3:ℚ) • h₂ + (1/3:ℚ) • ha

lemma signed_difference (n : ℕ) (he : Even n) (hn : 0 < n)
    (s : ℚ) (hs₁ : s*s = 1) :
    6*((rootMultiplicity (-s) (M n).charpoly : ℚ) -
      (rootMultiplicity (-2*s) (M n).charpoly : ℚ)) + 4 = ((2^n : ℕ):ℚ) := by
  let J := fun d => Matrix.of fun i j : Finset (Fin d) =>
    if i = jᶜ then (-1:ℚ)^j.card else 0
  obtain ⟨ht,hs,h,hm⟩ := even_signed_boolean J (fun _ _ _ => rfl) n he
  obtain ⟨_,_,_,_,_,hj⟩ := boolean_signed_relations J (fun _ _ _ => rfl) n
  have hd := exceptional_difference (M n) (J n) (boolean_transpose n) ht hs h
      _ _ s hs₁ rfl rfl
  rw [hd,Matrix.trace_smul, Matrix.trace_add,Matrix.trace_one,Matrix.trace_smul,hj hn,
      Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,hm,Fintype.card_finset,Fintype.card_fin]
  simp only [smul_eq_mul]
  ring

/-- The two recurring roots in positive even ranks. In particular the two
    powers differ by the Catalan multiplicity at 2. -/
theorem multiplicity_even_signs (n : ℕ) (hn : 0 < n) :
    rootMultiplicity (-1:ℚ) (M (2*n)).charpoly = (2^(2*n)-4)/6 ∧
    rootMultiplicity (1:ℚ) (M (2*n)).charpoly = (2^(2*n)-4)/6 + catalan n := by
  have he : Even (2*n) := ⟨n, by omega⟩
  have h₁ := signed_difference (2*n) he (by omega) 1 (by norm_num)
  have h₂ := signed_difference (2*n) he (by omega) (-1) (by norm_num)
  rw [mul_one,even_avoids_negative_two _ he,Nat.cast_zero,sub_zero] at h₁
  rw [neg_neg,neg_mul_neg,mul_one,multiplicity_two] at h₂
  have h₃ : 6 * rootMultiplicity (-1:ℚ) (M (2*n)).charpoly + 4 = 2^(2*n) := by
    exact_mod_cast h₁
  have h₄ : rootMultiplicity (1:ℚ) (M (2*n)).charpoly =
      rootMultiplicity (-1:ℚ) (M (2*n)).charpoly + catalan n := by
    have h : (rootMultiplicity (1:ℚ) (M (2*n)).charpoly : ℚ) =
        rootMultiplicity (-1:ℚ) (M (2*n)).charpoly + (catalan n : ℚ) := by linarith
    exact_mod_cast h
  omega

lemma even_avoids_zero (n : ℕ) (he : Even n) :
    rootMultiplicity (0:ℚ) (M n).charpoly = 0 := by
  let J := fun d => Matrix.of fun i j : Finset (Fin d) =>
    if i = jᶜ then (-1:ℚ)^j.card else 0
  obtain ⟨_,hs,h,_⟩ := even_signed_boolean J (fun _ _ _ => rfl) n he
  apply rootMultiplicity_eq_zero
  rw [Polynomial.IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,hz⟩
  rw [map_zero,zero_sub,neg_mulVec,neg_eq_zero] at hz
  have hh := congrArg (fun B => B *ᵥ v) h
  change (M n * J n * M n) *ᵥ v = (M n + J n + J n) *ᵥ v at hh
  rw [← mulVec_mulVec,hz,mulVec_zero,add_mulVec,add_mulVec,hz,zero_add] at hh
  have hj : J n *ᵥ v = 0 := by linear_combination (norm := module) (-1/2:ℚ) • hh
  apply hv
  rw [← one_mulVec v, ← hs,←mulVec_mulVec,hj,mulVec_zero]

lemma no_negative_pascal {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hu : ∀ i j, U i j = (Nat.choose j.val i.val : ℚ))
    (v : Fin (n+1) → ℚ) (h : U *ᵥ v = -v) : v = 0 := by
  by_contra hne
  have hp : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty := by
    by_contra h'
    apply hne
    funext j
    by_contra h''
    exact h' ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h''⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ Fin.val hp
  have hh : (U *ᵥ v) i = v i := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
    · simp [hu]
    · intro j hj hne
      by_cases h' : v j = 0
      · simp [h']
      have hlt : j.val < i.val := by
        have := hmax j (Finset.mem_filter.mpr ⟨hj,h'⟩)
        omega
      rw [hu,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]
    · simp
  rw [h,Pi.neg_apply] at hh
  exact (Finset.mem_filter.mp hi).2 (by linarith)

/-- On every odd Pascal block, 1 occurs exactly once and -1 is absent.
    The map v ↦ v ± Jv takes these eigenspaces into those of U. -/
lemma odd_block_signs (n : ℕ) (hn : Odd n) :
    let A := Matrix.of fun i k : Fin (n+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val
    rootMultiplicity (1:ℚ) A.charpoly = 1 ∧ rootMultiplicity (-1:ℚ) A.charpoly = 0 := by
  let U := fun d : ℕ => Matrix.of fun i j : Fin d => (Nat.choose j.val i.val : ℚ)
  let D := fun d : ℕ => Matrix.of fun i j : Fin d =>
    (Nat.choose j.rev.val i.rev.val : ℚ)
  let J := fun d : ℕ => Matrix.of fun i j : Fin d =>
    if i = j.rev then (-1:ℚ)^j.val else 0
  let A := U (n+1) + D (n+1)
  let S := J (n+1)
  have hj (i j) : S i j = if i = j.rev then (-1:ℚ)^j.val else 0 := rfl
  obtain ⟨a,b,c,_⟩ := signed_relations U D J
    (fun _ i j => if i = j.succ then 1 else 0)
    (fun _ i j => if i = j.castSucc then 1 else 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) n
  have hs (v : Fin (n+1) → ℚ) : S *ᵥ (S *ᵥ v) = -v := by
    funext i
    rw [signed_action S hj,signed_action S hj,Fin.rev_rev,←mul_assoc,←pow_add,
      show i.rev.val + i.val = n by simp [Fin.val_rev];omega,hn.neg_one_pow,neg_one_mul]
    rfl
  have hm (t : ℚ) : rootMultiplicity t A.charpoly =
      Module.finrank ℚ (Module.End.eigenspace A.toLin' t) := by
    apply balanced_multiplicity A (fun i => (n.choose i.val : ℚ)⁻¹)
      (fun i => inv_pos.mpr (binom_weight_pos i))
    intro i j
    rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff (binom_weight_pos i).ne'
      (binom_weight_pos j).ne',mul_comm (A j i)]
    exact weighted_entries A (fun _ _ => rfl) i j
  have h₁ (v : Fin (n+1) → ℚ) :
      U (n+1) *ᵥ (S *ᵥ (A *ᵥ v)) = D (n+1) *ᵥ v + S *ᵥ v := by
    have h' : U (n+1) * J (n+1) * A = D (n+1) + J (n+1) := by
      unfold A
      rw [Matrix.mul_add,a,b]
    unfold S
    rw [mulVec_mulVec,mulVec_mulVec,h',add_mulVec]
  change rootMultiplicity (1:ℚ) A.charpoly = 1 ∧ rootMultiplicity (-1:ℚ) A.charpoly = 0
  rw [hm,hm]
  constructor
  · let e : Fin (n+1) → ℚ := Pi.single 0 1
    have he : U (n+1) *ᵥ e = e := by
      funext i
      simp [Matrix.mulVec,dotProduct,e,Pi.single_apply,U]
      split
      · subst i; simp
      · rw [Nat.choose_eq_zero_of_lt (show 0 < i.val by have hz : (0:Fin (n+1)).val = 0 := rfl; omega)]
        simp
    let w := e - S *ᵥ e
    have hw : A *ᵥ w = w := by
      have hx : U (n+1) *ᵥ (S *ᵥ e) = D (n+1) *ᵥ e := by
        have hh := congrArg (fun M => M *ᵥ e) a
        change (U (n+1)*J (n+1)*U (n+1)) *ᵥ e = D (n+1) *ᵥ e at hh
        rw [←mulVec_mulVec,←mulVec_mulVec,he] at hh
        exact hh
      have hy : D (n+1) *ᵥ (S *ᵥ e) = S *ᵥ e := by
        have hh := congrArg (fun M => M *ᵥ e) c
        change (D (n+1)*J (n+1)*U (n+1)) *ᵥ e = _ at hh
        rw [←mulVec_mulVec,←mulVec_mulVec,he] at hh
        exact hh
      unfold A w
      rw [add_mulVec,mulVec_sub,mulVec_sub,hx,hy,he]
      abel
    have hw₀ : w ≠ 0 := by
      intro h
      have he' := (sub_eq_zero.mp h).symm
      have hh := hs e
      rw [he',he'] at hh
      have h0 := congrFun hh 0
      norm_num [e] at h0
    have hy : Module.End.eigenspace A.toLin' 1 = Submodule.span ℚ {w} := by
      ext v
      rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,one_smul,
        Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hx := h₁ v
        rw [hv] at hx
        have hu : U (n+1) *ᵥ (v+S *ᵥ v) = v+S *ᵥ v := by
          unfold A at hv
          rw [add_mulVec] at hv
          rw [mulVec_add,hx,←add_assoc,hv]
        let d := (v+S *ᵥ v) 0
        have hd : v+S *ᵥ v = d • e := by
          funext i
          by_cases hi : i = 0
          · subst i; simp [e,d]
          · rw [fixed_pascal _ (fun _ _ => rfl) _ hu i hi]
            simp [e,hi]
        have hh := congrArg (fun x => x - S *ᵥ x) hd
        change v + S *ᵥ v - S *ᵥ (v + S *ᵥ v) = d • e - S *ᵥ (d • e) at hh
        rw [mulVec_add,hs,mulVec_smul] at hh
        refine ⟨d/2,?_⟩
        unfold w
        linear_combination (norm := module) (-1/2:ℚ) • hh
      · rintro ⟨d,rfl⟩
        rw [mulVec_smul,hw]
    rw [hy,finrank_span_singleton hw₀]
  · have hb : Module.End.eigenspace A.toLin' (-1) = ⊥ := by
      ext v
      rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,neg_one_smul,Submodule.mem_bot]
      constructor
      · intro hv
        have hx := h₁ v
        rw [hv,mulVec_neg,mulVec_neg] at hx
        have hu : U (n+1) *ᵥ (v-S *ᵥ v) = -(v-S *ᵥ v) := by
          unfold A at hv
          rw [add_mulVec] at hv
          rw [mulVec_sub,sub_eq_add_neg,hx,←add_assoc,hv]
          abel
        have he := sub_eq_zero.mp (no_negative_pascal _ (fun _ _ => rfl) _ hu)
        have hh := hs v
        rw [←he,←he] at hh
        linear_combination (norm := module) (1/2:ℚ) • hh
      · rintro rfl
        simp
    rw [hb]
    simp

lemma ballot_telescope (m n : ℕ) (h : 2*n ≤ m) :
    (∑ j ∈ Finset.range (n+1), (m.choose j - m.choose (m+1-j))) = m.choose n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have ht := ballot_ge m (k+1) (by omega)
    rw [Nat.succ_sub_succ_eq_sub,Nat.choose_symm (show k ≤ m by omega)] at ht ⊢
    omega

/-- The root 1 in odd ranks has the central binomial multiplicity.
    In these ranks -1 is never a root. -/
theorem multiplicity_odd_signs (n : ℕ) :
    rootMultiplicity (1:ℚ) (M (2*n+1)).charpoly = (2*n+1).choose n ∧
    rootMultiplicity (-1:ℚ) (M (2*n+1)).charpoly = 0 := by
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have ht (t : ℚ) (m : ℕ) (h : ∀ k : ℕ, rootMultiplicity t (Q (2*k+1+1)) = m) :
      rootMultiplicity t (M (2*n+1)).charpoly = (2*n+1).choose n * m := by
    rw [pascal_root_order Q (fun _ => rfl),←ballot_telescope _ n (by omega),Finset.sum_mul]
    have he : Finset.range (n+1) ⊆ Finset.range (2*n+1+1) :=
      Finset.range_mono (by omega)
    refine Eq.trans (Finset.sum_subset he ?_).symm ?_
    · intro j _ hj
      have h₁ : Q 0 = 1 := Matrix.charpoly_isEmpty
      have h₂ : n+1 ≤ j := not_lt.mp (fun h => hj (Finset.mem_range.mpr h))
      simp [show 2*n+1+1-2*j = 0 by omega,h₁]
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show 2*n+1+1-2*j = 2*(n-j)+1+1 by omega,h]
  have ho (k : ℕ) := odd_block_signs (2*k+1) ⟨k,rfl⟩
  exact ⟨by simpa using ht 1 1 (fun k => (ho k).1),
    by simpa using ht (-1) 0 (fun k => (ho k).2)⟩

/-- Even Pascal blocks. Discard 1 and -1, both present in degree 4. -/
def H1 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 →
    let P := (Matrix.of fun i k : Fin (d+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    ((normalizedFactors P).toFinset \ {X - Polynomial.C 1, X - Polynomial.C (-1)}).card ≤ 2

/-- Odd Pascal blocks. Discard 1 and 0, both present in degree 3. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → d % 2 = 1 →
    let P := (Matrix.of fun i k : Fin (d+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    ((normalizedFactors P).toFinset \ {X - Polynomial.C 1, X}).card ≤ 2

open UniqueFactorizationMonoid

lemma old_exceptional (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (hn : 3 ≤ n) :
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if (n+2) % 2 = 0 then X - Polynomial.C (-1) else X}
    E ⊆ (normalizedFactors (M n).charpoly).toFinset := by
  intro E
  obtain ⟨_,_,_,p₃,p₄⟩ := initial_factors P hp
  intro f hf
  apply Multiset.mem_toFinset.mpr
  apply (pascal_support P hp n f).mpr
  by_cases ht : (n+2) % 2 = 0
  · refine ⟨4, by omega, by omega, Multiset.mem_toFinset.mp ?_⟩
    rw [p₄]
    simp only [E, if_pos ht, Finset.mem_insert, Finset.mem_singleton] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨3, by omega, by omega, Multiset.mem_toFinset.mp ?_⟩
    rw [p₃]
    simp only [E, if_neg ht, Finset.mem_insert, Finset.mem_singleton] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

lemma exact_layer
    (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (hn : 3 ≤ n) (h : if (n+2)%2 = 0 then H1 else H2) :
    let G := (normalizedFactors (M n).charpoly).toFinset
    let F := (normalizedFactors (P (n+2))).toFinset
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if (n+2) % 2 = 0 then X - Polynomial.C (-1) else X}
    (normalizedFactors (M (n+2)).charpoly).toFinset.card = G.card + 2 ∧
      F \ G = F \ E := by
  let E : Finset ℚ[X] := {X - Polynomial.C 1,
    if (n+2) % 2 = 0 then X - Polynomial.C (-1) else X}
  let F := (normalizedFactors (P (n+2))).toFinset
  let G := (normalizedFactors (M n).charpoly).toFinset
  have hnew : (F \ E).card ≤ 2 := by
    unfold F
    rw [hp]
    by_cases ht : (n+2) % 2 = 0
    · rw [if_pos ht] at h
      simp only [E,if_pos ht]
      exact h (n+2) (by omega) ht
    · rw [if_neg ht] at h
      simp only [E,if_neg ht]
      exact h (n+2) (by omega) (by omega)
  have hold : E ⊆ G := old_exceptional P hp n hn

  have hsub : F \ G ⊆ F \ E := by
    intro f hf
    obtain ⟨hf,hg⟩ := Finset.mem_sdiff.mp hf
    exact Finset.mem_sdiff.mpr ⟨hf,fun he => hg (hold he)⟩
  obtain ⟨h₁,h₂⟩ := layer_size P hp n hn
  have heq := Finset.eq_of_subset_of_card_le hsub (hnew.trans h₂)
  refine ⟨?_,heq⟩
  rw [h₁,le_antisymm ((Finset.card_le_card hsub).trans hnew) h₂]

/-- Separation follows from the local bound. A collision other than one
    of the exceptional factors would leave space for fewer than two new ones. -/
theorem separation_of_bound :
  ∀ d e : ℕ, 5 ≤ d → e < d → d % 2 = e % 2 →
    (if d%2 = 0 then H1 else H2) →
    let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if d % 2 = 0 then X - Polynomial.C (-1) else X}
    (normalizedFactors (P d)).toFinset ∩ (normalizedFactors (P e)).toFinset ⊆ E := by
  intro d e hd he hp h
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  dsimp only
  intro f hf
  obtain ⟨hF,hf⟩ := Finset.mem_inter.mp hf
  have hg : f ∈ (normalizedFactors (M n).charpoly).toFinset := by
    rw [Multiset.mem_toFinset,pascal_support P (fun _ => rfl)]
    exact ⟨e,by omega,by omega,Multiset.mem_toFinset.mp hf⟩
  have hne : f ∉ (normalizedFactors (P (n+2))).toFinset \
      (normalizedFactors (M n).charpoly).toFinset :=
    fun hy => (Finset.mem_sdiff.mp hy).2 hg
  rw [(exact_layer P (fun _ => rfl) n (by omega) h).2] at hne
  by_contra hb
  exact hne (Finset.mem_sdiff.mpr ⟨hF,hb⟩)

section MorePowers
open UniqueFactorizationMonoid

/-- A fresh factor at degree m propagates with the corresponding ballot
    coefficient if the local bound holds. Only the small layers need checking. -/
theorem transported_power (P : ℕ → ℚ[X])
    (hp : ∀ d, P d = (Matrix.of fun i k : Fin (d+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (m j : ℕ) (h : if m%2 = 0 then H1 else H2)
    (f : ℚ[X]) (hf : f ∈ normalizedFactors (P m))
    (hsmall : ∀ d < 5, m < d → m%2 = d%2 → f ∉ normalizedFactors (P d))
    (he : f ∉ ({X - Polynomial.C 1, if m%2 = 0 then X - Polynomial.C (-1) else X} : Finset ℚ[X]))
    (hnew : ∀ d < m, m%2 = d%2 → f ∉ normalizedFactors (P d)) :
    (normalizedFactors (M (m+2*j)).charpoly).count f =
       ((m+2*j).choose j - (m+2*j).choose (m+2*j+1-j)) *
          (normalizedFactors (M m).charpoly).count f := by
  rw [first_factor_power P hp m f hnew]
  have hu (d : ℕ) (_ : d ≤ m+2*j) (hd : (m+2*j)%2 = d%2) (hne : d ≠ m+2*j-2*j) :
      f ∉ normalizedFactors (P d) := by
    have hpar : d%2 = m%2 := by omega
    by_cases hlt : d < m
    · exact hnew d hlt hpar.symm
    by_cases hlow : d < 5
    · exact hsmall d hlow (by omega) hpar.symm
    intro hc
    have hh : if d%2 = 0 then H1 else H2 := by rw [hpar]; exact h
    rw [hp] at hc hf
    have ht := separation_of_bound d m (by omega) (by omega) hpar hh
       (Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hc,Multiset.mem_toFinset.mpr hf⟩)
    rw [hpar] at ht
    exact he ht
  simpa using isolated_factor P hp (m+2*j) j (by omega) f hu

lemma ballot_quadratic (j : ℕ) :
    (j+3)*((2+2*j).choose j - (2+2*j).choose (2+2*j+1-j)) =
      3*(2+2*j).choose j := by
  cases j with
  | zero => decide
  | succ j =>
    let m := 2+2*(j+1)
    have h := ballot_ge m (j+1) (by omega)
    have hh := Nat.choose_succ_right_eq m j
    rw [show m-j = j+4 by omega] at hh
    change (j+1+3)*(m.choose (j+1)-m.choose (m+1-(j+1)))=3*m.choose (j+1)
    rw [Nat.succ_sub_succ_eq_sub,Nat.choose_symm (show j ≤ m by omega)] at h ⊢
    rw [Nat.mul_sub,show j+1+3 = j+4 by omega,mul_comm _ (m.choose j),←hh]
    exact Nat.sub_eq_of_eq_add (by ring)

/-- The quadratic specifically mentioned by Mare has multiplicity at least
    A000245(j+1) at rank 2+2j. The even bound alone suffices for equality.
    The formula is cleared of denominators. See https://oeis.org/A000245. -/
theorem quadratic_multiplicity (j : ℕ) :
    let f := X^2-Polynomial.C (5:ℚ)*X+Polynomial.C 2
    let k := (normalizedFactors (M (2+2*j)).charpoly).count f
    3*(2+2*j).choose j ≤ (j+3)*k ∧
      (H1 → (j+3)*k = 3*(2+2*j).choose j) := by
  let f := X^2-Polynomial.C (5:ℚ)*X+Polynomial.C 2
  let Q := fun d : ℕ => (Matrix.of fun i k : Fin d =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  let P := fun d => Q (d+1)
  have hns : ¬ IsSquare 17 := by
    rintro ⟨n,h⟩
    by_cases g : n ≤ 4 <;> nlinarith
  have h₀ : f ≠ X - Polynomial.C 2 := by
    intro h; have := congrArg (eval (0:ℚ)) h; norm_num [f] at this
  have h₁ : f ≠ X - Polynomial.C 1 := by
    intro h; have := congrArg (eval (0:ℚ)) h; norm_num [f] at this
  have h₂ : f ≠ X - Polynomial.C (-1) := by
    intro h; have := congrArg (eval (0:ℚ)) h; norm_num [f] at this
  have h₃ : f ≠ X ^ 2 - Polynomial.C 11 * X + Polynomial.C 2 := by
    intro h; have := congrArg (eval (1:ℚ)) h; norm_num [f] at this
  simp at h₁ h₂
  have hf : (normalizedFactors (P 2)).count f = 1 := by
    rw [pascal_two P (fun _ => rfl), normalizedFactors_mul (X_sub_C_ne_zero _)
      (quadratic_seed 5 17 (by norm_num) hns).1.ne_zero,
      linear_factors,quadratic_factors 5 17 (by norm_num) hns, Multiset.count_add]
    simp [h₁,show X^2-Polynomial.C (5:ℚ)*X+Polynomial.C 2=f by rfl]
  have hnew (d : ℕ) (hd : d < 2) (he : 2%2=d%2) : f ∉ normalizedFactors (P d) := by
    obtain rfl : d = 0 := by omega
    rw [pascal_zero P (fun _ => rfl),linear_factors]
    simpa using h₀
  have hsmall (d : ℕ) (hd : d < 5) (hl : 2 < d) (he : 2%2=d%2) :
      f ∉ normalizedFactors (P d) := by
    obtain rfl : d = 4 := by omega
    rw [← Multiset.mem_toFinset,(initial_factors P (fun _ => rfl)).2.2.2.2]
    simp [h₁,h₂,h₃]
  dsimp only
  constructor
  · rw [← ballot_quadratic]
    apply Nat.mul_le_mul_left
    rw [pascal_factor_count Q (fun _ => rfl)]
    have hm : (normalizedFactors (Q (2+2*j+1-2*j))).count f = 1 := by
      rw [show 2+2*j+1-2*j=2+1 by omega]; exact hf
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
        ((2+2*j).choose i-(2+2*j).choose (2+2*j+1-i)) *
        (normalizedFactors (Q (2+2*j+1-2*i))).count f)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show j < 2+2*j+1 by omega)))
    rw [hm,mul_one]
  · intro h
    have hc := transported_power P (fun _ => rfl) 2 j (by simpa using h) f
      (Multiset.count_pos.mp (by omega)) hsmall (by simp [h₁,h₂]) hnew
    rw [first_factor_power P (fun _ => rfl) 2 f hnew,hf,mul_one] at hc
    rw [hc,ballot_quadratic]

end MorePowers

section Classification
open UniqueFactorizationMonoid
variable (P : ℕ → ℚ[X])
  (hp : ∀ d, P d = (Matrix.of fun i k : Fin (d+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)

include hp in
lemma residual_small (d : ℕ) (hd : d ≤ 4) (f : ℚ[X]) (hf : f ∈ normalizedFactors (P d))
    (h₀ : f ≠ X) (h₁ : f ≠ X - Polynomial.C 1) (h₂ : f ≠ X - Polynomial.C (-1)) :
    (normalizedFactors (P d)).count f = 1 ∧
    eval (2:ℚ) f = if d=0 then 0 else if d=1 then -1 else if d=2 then -4 else
      if d=3 then -5 else -16 := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := initial_multisets P hp
  have hh := Multiset.count_pos.mpr hf
  interval_cases d <;>
    simp only [p₀,p₁,p₂,p₃,p₄,Multiset.count_add,Multiset.count_nsmul,
      Multiset.count_singleton,if_neg h₀,if_neg h₁,if_neg h₂] at hh ⊢ <;>
    (split at hh <;> first | omega | subst f; norm_num)

include hp in
lemma residual_large (n : ℕ) (hn : 3 ≤ n) (h : if (n+2)%2 = 0 then H1 else H2)
    (f : ℚ[X]) (hf : f ∈ normalizedFactors (P (n+2)))
    (he : f ∉ ({X - Polynomial.C 1, if (n+2)%2 = 0 then X - Polynomial.C (-1) else X} :
      Finset ℚ[X])) :
    (normalizedFactors (M (n+2)).charpoly).count f = 1 ∧
      ∀ d < n+2, (n+2)%2 = d%2 → f ∉ normalizedFactors (P d) := by
  let S := fun k => (normalizedFactors (M k).charpoly).toFinset
  have hnew : f ∈ S (n+2) \ S n := by
    unfold S
    rw [support_step P hp,Finset.union_sdiff_right,(exact_layer P hp n hn h).2]
    exact Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hf,he⟩
  constructor
  · obtain ⟨p,q,hpq,hp',hq',hc,hd⟩ := two_new_simple_factors n hn
    have hcard : (S (n+2) \ S n).card = 2 := by
      unfold S
      rw [support_step P hp,Finset.union_sdiff_right]
      have h₁ := (exact_layer P hp n hn h).1
      have h₂ := (layer_size P hp n hn).1
      omega
    have hsub : ({p,q} : Finset ℚ[X]) ⊆ S (n+2) \ S n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hp'
      · exact Finset.mem_singleton.mp hx ▸ hq'
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard,hpq])
    rw [← heq,Finset.mem_insert,Finset.mem_singleton] at hnew
    rcases hnew with rfl|rfl
    · exact hc
    · exact hd
  · intro d hd hpar hfd
    exact (Finset.mem_sdiff.mp hnew).2 (Multiset.mem_toFinset.mpr
      ((pascal_support P hp n f).mpr ⟨d,by omega,by omega,hfd⟩))

include hp in
lemma residue_ballot (m j : ℕ) (h : if m%2 = 0 then H1 else H2)
    (f : ℚ[X]) (hf : f ∈ normalizedFactors (P m))
    (h₀ : f ≠ X) (h₁ : f ≠ X - Polynomial.C 1) (h₂ : f ≠ X - Polynomial.C (-1)) :
    (normalizedFactors (M (m+2*j)).charpoly).count f =
      (m+2*j).choose j - (m+2*j).choose (m+2*j+1-j) := by
  have he : f ∉ ({X - Polynomial.C 1, if m%2 = 0 then X - Polynomial.C (-1) else X} :
      Finset ℚ[X]) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    split <;> tauto
  have hsmall (d : ℕ) (hd : d < 5) (hm : m ≤ 4) (hne : d ≠ m) :
      f ∉ normalizedFactors (P d) := by
    intro hfd
    have hx := (residual_small P hp d (by omega) f hfd h₀ h₁ h₂).2
    have hy := (residual_small P hp m hm f hf h₀ h₁ h₂).2
    rw [hx] at hy
    split_ifs at hy <;> first | omega | norm_num at hy
  have h₃ : (normalizedFactors (M m).charpoly).count f = 1 ∧
      ∀ d < m, m%2 = d%2 → f ∉ normalizedFactors (P d) := by
    by_cases hm : m ≤ 4
    · have hnew (d : ℕ) (hd : d < m) (_ : m%2=d%2) :=
        hsmall d (by omega) hm (by omega)
      rw [first_factor_power P hp m f hnew]
      exact ⟨(residual_small P hp m hm f hf h₀ h₁ h₂).1,hnew⟩
    · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
      exact residual_large P hp n (by omega) h f hf he
  rw [transported_power P hp m j h f hf
      (fun d hd hm _ => hsmall d hd (by omega) (by omega)) he h₃.2,h₃.1,mul_one]

end Classification

lemma residual_exists (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (m : ℕ) :
    ∃ f ∈ normalizedFactors (P m), f ≠ X ∧ f ≠ X - Polynomial.C 1 ∧ f ≠ X - Polynomial.C (-1) := by
  by_cases hm : m ≤ 4
  · have hx (f : ℚ[X]) (hf : eval 2 f ≤ 0) :
        f ≠ X ∧ f ≠ X - Polynomial.C 1 ∧ f ≠ X - Polynomial.C (-1) := by
      refine ⟨?_,?_,?_⟩ <;> intro h <;> rw [h] at hf <;> norm_num at hf
    obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := initial_factors P hp
    interval_cases m
    · exact ⟨X - Polynomial.C 2,Multiset.mem_toFinset.mp (by rw [p₀];simp),hx _ (by norm_num)⟩
    · exact ⟨X - Polynomial.C 3,Multiset.mem_toFinset.mp (by rw [p₁];simp),hx _ (by norm_num)⟩
    · exact ⟨X^2-Polynomial.C 5*X+Polynomial.C 2,
        Multiset.mem_toFinset.mp (by rw [p₂];simp),hx _ (by norm_num)⟩
    · exact ⟨X - Polynomial.C 7,Multiset.mem_toFinset.mp (by rw [p₃];simp),hx _ (by norm_num)⟩
    · exact ⟨X^2-Polynomial.C 11*X+Polynomial.C 2,
        Multiset.mem_toFinset.mp (by rw [p₄];simp),hx _ (by norm_num)⟩
  · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
    have hc := (layer_size P hp n (by omega)).2
    obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp hc
    have hx (p : ℚ[X]) (h : p ∈ (normalizedFactors (P (n+2))).toFinset \
        (normalizedFactors (M n).charpoly).toFinset) :
        p ∈ normalizedFactors (P (n+2)) ∧ p ≠ X - Polynomial.C 1 ∧
        p ≠ (if (n+2)%2 = 0 then X - Polynomial.C (-1) else X) := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp h
      have h₀ := old_exceptional P hp n (by omega)
      exact ⟨Multiset.mem_toFinset.mp h,fun h => h' (h₀ (Finset.mem_insert.mpr (Or.inl h))),
        fun h => h' (h₀ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))⟩
    obtain ⟨hf,ha,hb⟩ := hx f hf
    obtain ⟨hg,ha',hb'⟩ := hx g hg
    by_cases h : (n+2)%2 = 0
    · rw [if_pos h] at hb hb'
      by_cases h₁ : f = X
      · exact ⟨g,hg,fun h₂ => hne (h₁.trans h₂.symm),ha',hb'⟩
      · exact ⟨f,hf,h₁,ha,hb⟩
    · rw [if_neg h] at hb hb'
      by_cases h₁ : f = X - Polynomial.C (-1)
      · exact ⟨g,hg,hb',ha',fun h₂ => hne (h₁.trans h₂.symm)⟩
      · exact ⟨f,hf,hb,ha,h₁⟩

/-- Under the single-block upper bound for this parity the remaining
    multiplicities are precisely the ballot numbers. Both directions
    concern factors other than X and X±1. -/
theorem remaining_multiplicities (n k : ℕ) (h : if n%2=0 then H1 else H2) :
    (∃ f ∈ normalizedFactors (M n).charpoly,
      f ≠ X ∧ f ≠ X - Polynomial.C 1 ∧ f ≠ X - Polynomial.C (-1) ∧
      (normalizedFactors (M n).charpoly).count f = k) ↔
    ∃ j : ℕ, 2*j ≤ n ∧ n.choose j - n.choose (n+1-j) = k := by
  let P := fun d : ℕ => (Matrix.of fun i k : Fin (d+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  constructor
  · rintro ⟨f,hf,h₀,h₁,h₂,rfl⟩
    obtain ⟨m,hm,hp,hfP⟩ := (pascal_support P (fun _ => rfl) n f).mp hf
    obtain ⟨j,rfl⟩ : ∃ j, n = m+2*j := ⟨(n-m)/2,by omega⟩
    rw [hp] at h
    exact ⟨j,by omega,(residue_ballot P (fun _ => rfl) m j h f hfP h₀ h₁ h₂).symm⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2*j := ⟨n-2*j,by omega⟩
    obtain ⟨f,hf,h₀,h₁,h₂⟩ := residual_exists P (fun _ => rfl) m
    have ht := (pascal_support P (fun _ => rfl) (m+2*j) f).mpr ⟨m,by omega,by omega,hf⟩
    rw [show (m+2*j)%2 = m%2 by omega] at h
    exact ⟨f,ht,h₀,h₁,h₂,residue_ballot P (fun _ => rfl) m j h f hf h₀ h₁ h₂⟩

/-- Separation alone suffices for Question 3, even without an irreducibility
    count for the residual polynomials. -/
theorem multiplicity_three_of_separation (h :
  ∀ d e : ℕ, 5 ≤ d → e < d → d % 2 = e % 2 → d % 2 = 1 →
    let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if d % 2 = 0 then X - Polynomial.C (-1) else X}
    (normalizedFactors (P d)).toFinset ∩ (normalizedFactors (P e)).toFinset ⊆ E) (n : ℕ) :
    rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly = catalan (n+1) := by
  suffices t : ∀ n : ℕ, rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly = catalan (n+1) from t n
  apply multiplicity_three_iff.mpr
  intro a ha hz
  let P := fun d : ℕ => (Matrix.of fun i k : Fin (d+1) =>
     (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have hf (d : ℕ) (hroot : (P d).IsRoot 3) :
      X - Polynomial.C 3 ∈ (normalizedFactors (P d)).toFinset := by
    rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' (Matrix.charpoly_monic _).ne_zero]
    exact ⟨irreducible_X_sub_C _, (monic_X_sub_C _).normalize_eq_self,
      dvd_iff_isRoot.mpr hroot⟩
  have h₁ : (P 1).IsRoot 3 := by
    rw [pascal_one P (fun _ => rfl)]
    simp [Polynomial.IsRoot]
  have hb := h (4*a+1) 1 (by omega) (by omega) (by omega) (by omega)
    (Finset.mem_inter.mpr ⟨hf _ hz,hf _ h₁⟩)
  simp only [show (4*a+1)%2 ≠ 0 by omega, if_false, Finset.mem_insert,
    Finset.mem_singleton] at hb
  rcases hb with hx|hx <;> have t := congrArg (eval (3:ℚ)) hx <;> norm_num at t

theorem multiplicity_three_of_odd_bound (h : H2) (n : ℕ) :
    rootMultiplicity (3:ℚ) (M (2*n+1)).charpoly = catalan (n+1) :=
  multiplicity_three_of_separation (fun d e hd he hp ho =>
    separation_of_bound d e hd he hp (by rw [if_neg (by omega)]; exact h)) n

theorem main : H1 → H2 → type_of% @OMA.S_mo_369515.main := by
  intro h₁ h₂ n _
  let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
    (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
  have all (j : ℕ) : (normalizedFactors (M j).charpoly).toFinset.card = j + 1 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j ≤ 4
      · exact small_seed_counts P (fun _ => rfl) j hj
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
      have h : if (k+2)%2 = 0 then H1 else H2 := by split <;> assumption
      rw [(exact_layer P (fun _ => rfl) k (by omega) h).1, ih k (by omega)]
  exact all n

end OMA.R_mo_369515_R3
