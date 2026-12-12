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

The reduction isolates factorization of one (d+1)-square rational matrix
and collisions between two such matrices. It includes the base degrees
0 to 4 and proves that the two exceptional factors allowed in each parity
already occur in the appropriate earlier layers.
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
lemma boolean_reindex (n : ℕ) :
    ∃ e : (Finset (Fin n) ⊕ Finset (Fin n)) ≃ Finset (Fin (n+1)),
      reindex e.symm e.symm (C (n+1)) = fromBlocks (C n) (C n) 0 (C n) := by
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
  refine ⟨e, ?_⟩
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
  · rw [pascal_zero P hp, linear_factors, Multiset.toFinset_singleton]
  · rw [pascal_one P hp, normalizedFactors_mul h₁ (X_sub_C_ne_zero _), linear_factors,
      linear_factors]
    simp
  · rw [pascal_two P hp, normalizedFactors_mul h₁ hj, linear_factors,
      quadratic_factors _ 17 (by norm_num) ns₁]
    simp
  · rw [pascal_three P hp, normalizedFactors_mul
      (mul_ne_zero (pow_ne_zero 2 X_ne_zero) h₁) (X_sub_C_ne_zero _),
      normalizedFactors_mul (pow_ne_zero 2 X_ne_zero) h₁,
      normalizedFactors_pow, hr, linear_factors, linear_factors]
    ext x
    simp
  · rw [pascal_four P hp, normalizedFactors_mul (mul_ne_zero h₁ (pow_ne_zero 2 hm)) hk,
      normalizedFactors_mul h₁ (pow_ne_zero 2 hm), normalizedFactors_pow,
      linear_factors, linear_factors, quadratic_factors _ 113 (by norm_num) ns₂]
    ext x
    simp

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

/-- A degree d Pascal block contributes two distinct irreducibles after discarding
    the exceptional linear factors that occur in earlier blocks. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    let P := (Matrix.of fun i k : Fin (d+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if d % 2 = 0 then X - Polynomial.C (-1) else X}
    ((normalizedFactors P).toFinset \ E).card = 2

/-- Two different block degrees of like parity can only share the indicated
    linear factors. The second degree includes the small initial blocks. -/
def H2 : Prop :=
  ∀ d e : ℕ, 5 ≤ d → e < d → d % 2 = e % 2 →
    let P := fun a : ℕ => (Matrix.of fun i k : Fin (a+1) =>
      (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly
    let E : Finset ℚ[X] := {X - Polynomial.C 1,
      if d % 2 = 0 then X - Polynomial.C (-1) else X}
    (normalizedFactors (P d)).toFinset ∩ (normalizedFactors (P e)).toFinset ⊆ E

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

lemma count_step (h₁ : H1) (h₂ : H2)
    (P : ℕ → ℚ[X])
    (hp : ∀ n, P n = (Matrix.of fun i k : Fin (n+1) =>
       (Nat.choose k.val i.val : ℚ) + Nat.choose k.rev.val i.rev.val).charpoly)
    (n : ℕ) (hn : 3 ≤ n) :
    (normalizedFactors (M (n+2)).charpoly).toFinset.card =
      (normalizedFactors (M n).charpoly).toFinset.card + 2 := by
  let E : Finset ℚ[X] := {X - Polynomial.C 1,
    if (n+2) % 2 = 0 then X - Polynomial.C (-1) else X}
  let F := (normalizedFactors (P (n+2))).toFinset
  let G := (normalizedFactors (M n).charpoly).toFinset
  have hnew : (F \ E).card = 2 := by
    unfold F
    rw [hp]
    exact h₁ (n+2) (by omega)
  have hcommon : F ∩ G ⊆ E := by
    intro f hf
    obtain ⟨hf,hg⟩ := Finset.mem_inter.mp hf
    obtain ⟨d,hd,hpar,hfd⟩ := (pascal_support P hp n f).mp (Multiset.mem_toFinset.mp hg)
    have hi : f ∈ F ∩ (normalizedFactors (P d)).toFinset :=
      Finset.mem_inter.mpr ⟨hf,Multiset.mem_toFinset.mpr hfd⟩
    unfold F at hi
    rw [hp,hp] at hi
    exact h₂ (n+2) d (by omega) (by omega) (by omega) hi
  have hold : E ⊆ G := by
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
  have heq : F \ G = F \ E := by
    ext f
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, fun e => h.2 (hold e)⟩,
       fun h => ⟨h.1, fun g => h.2 (hcommon (Finset.mem_inter.mpr ⟨h.1,g⟩))⟩⟩
  rw [support_step P hp]
  change (F ∪ G).card = G.card + 2
  rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint (by exact Finset.disjoint_sdiff), heq, hnew]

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
      rw [count_step h₁ h₂ P (fun _ => rfl) k (by omega), ih k (by omega)]
  exact all n

end OMA.R_mo_369515_R3
