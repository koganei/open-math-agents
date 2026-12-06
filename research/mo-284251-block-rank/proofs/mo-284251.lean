import OMAStatements.S_mo_284251

namespace BlockPascalProof
open OMA.S_mo_284251
open LinearMap Module Finset
open scoped BigOperators

section General
variable {K S C R : Type*} [Field K] [AddCommGroup S] [Module K S] [Fintype C] [Fintype R]
noncomputable def state (b : C → ℕ) (e : C → S) : ℕ → (C→K) →ₗ[K] S
  | 0 => 0
  | a+1 => state b e a + columnMap b e a

noncomputable def compatible (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K) :
    ℕ → Submodule K (C→K)
  | 0 => ⊤
  | a+1 => compatible b r e f a ⊓ LinearMap.ker ((observe r f a).comp (state b e (a+1)))

lemma column_apply (b : C → ℕ) (e : C → S) (a : ℕ) (x : C→K) :
    columnMap b e a x = ∑ c, if b c=a then x c • e c else 0 := by
  classical
  simp only [columnMap,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> rfl

lemma state_apply (b : C → ℕ) (e : C → S) (a : ℕ) (x : C→K) :
    state b e a x = ∑ c, if b c<a then x c • e c else 0 := by
  induction a with
  | zero => simp [state]
  | succ a ih =>
    rw [state,LinearMap.add_apply,ih,column_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp_all <;> omega

lemma state_congr (b : C → ℕ) (e : C → S) {a : ℕ} {x y : C→K}
    (h : ∀ c, b c < a → x c = y c) : state b e a x = state b e a y := by
  rw [state_apply,state_apply]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h' <;> simp [*]

omit [Fintype R] in
lemma compatible_congr (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K)
    {a : ℕ} {x y : C→K} (h : ∀ c, b c<a → x c=y c) :
    x∈compatible b r e f a ↔ y∈compatible b r e f a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (_ ∧ observe r f a (state b e (a+1) x)=0) ↔ (_ ∧ observe r f a (state b e (a+1) y)=0)
    rw [state_congr b e h]
    exact and_congr_left' (ih (fun c hc => h c (by omega)))

lemma attainable (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K) (a : ℕ) :
    (compatible b r e f a).map (state b e (a+1)) =
    (compatible b r e f a).map (state b e a) ⊔ (columnMap (K:=K) b e a).range := by
  classical
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  · intro h
    obtain ⟨v,⟨x,hx,rfl⟩,u,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    let w := fun c => if b c=a then y c else x c
    have old : ∀ c, b c<a → w c=x c := fun c hc => if_neg (Nat.ne_of_lt hc)
    have fresh : columnMap b e a w=columnMap b e a y := by
      rw [column_apply,column_apply]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs with h <;> simp [w,h]
    exact ⟨w,(compatible_congr b r e f old).mpr hx,by rw [state,LinearMap.add_apply,state_congr b e old,fresh]⟩

lemma dim_map_inf_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    [FiniteDimensional K A] (V : Submodule K A) (F : A →ₗ[K] B) :
    finrank K (V.map F) + finrank K (V ⊓ F.ker : Submodule K A) = finrank K V := by
  have h := (F.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  have eq := (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ F.ker ≤ V)).finrank_eq
  rw [Submodule.comap_inf,Submodule.comap_subtype_self,top_inf_eq] at eq
  rwa [←eq]

lemma state_after {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module K A] [Module K B] [Module K D] (V : Submodule K A) (G : A →ₗ[K] B) (F : B →ₗ[K] D) :
    (V ⊓ (F.comp G).ker).map G = V.map G ⊓ F.ker := by
  ext z
  exact ⟨fun ⟨x,⟨hx,ht⟩,he⟩ => ⟨⟨x,hx,he⟩,he ▸ ht⟩,
    fun ⟨⟨x,hx,he⟩,ht⟩ => ⟨x,⟨hx,by change F (G x)=0;rw [he];exact ht⟩,he⟩⟩

theorem scan_invariant (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K) (a : ℕ) :
    (scan b r e f a).2 = (compatible b r e f a).map (state b e a) ∧
    (scan b r e f a).1 + finrank K (compatible b r e f a) = finrank K (C→K) := by
  induction a with
  | zero =>
    constructor
    · simp [scan,state,compatible]
    · exact (Nat.zero_add _).trans (finrank_top K (C→K))
  | succ a ih =>
    let V := compatible b r e f a
    let G := state (K:=K) b e (a+1)
    let F := observe r f a
    have W : (scan b r e f a).2 ⊔ (columnMap (K:=K) b e a).range = V.map G := by
      rw [ih.1,attainable]
    constructor
    · change _ ⊓ F.ker = (V ⊓ (F.comp G).ker).map G
      rw [state_after,W]
    · have mapEq : ((scan b r e f a).2 ⊔ (columnMap (K:=K) b e a).range).map F = V.map (F.comp G) := by
        rw [W,Submodule.map_comp]
      have hdim := congrArg (fun P : Submodule K (R→K) => finrank K P) mapEq
      have step := dim_map_inf_ker V (F.comp G)
      change (scan b r e f a).1 + finrank K (((scan b r e f a).2 ⊔ (columnMap (K:=K) b e a).range).map F) + finrank K (V ⊓ (F.comp G).ker : Submodule K (C→K)) = _
      exact (by rw [hdim,Nat.add_assoc,step];exact ih.2)
end General

section MatrixPart
open LinearMap Module Finset
open scoped BigOperators
variable {K S C R : Type*} [Field K] [AddCommGroup S] [Module K S]
variable [Fintype C] [Fintype R]

omit [Fintype R] in
lemma zero_observe (r : R → ℕ) (f : R → S →ₗ[K] K) (s : S) (a : ℕ) :
    observe r f a s=0 ↔ ∀ i, r i=a → f i s=0 := by
  constructor
  · intro h i hi
    simpa [observe,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : r i=a <;> simp [observe,hi,h]

lemma compatible_iff (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K)
    (a : ℕ) (x : C→K) : x∈compatible b r e f a ↔ ∀ i, r i<a → f i (state b e (r i+1) x)=0 := by
  induction a with
  | zero => simp [compatible]
  | succ a ih =>
    change (x∈compatible b r e f a ∧ observe r f a (state b e (a+1) x)=0) ↔ _
    rw [ih,zero_observe]
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact h1 i h
      · simpa only [h] using h2 i h
    · intro h
      exact ⟨fun i hi => h i (by omega), fun i hi => by simpa [hi] using h i (by omega)⟩

omit [Fintype R] in
lemma entry_observation (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K)
    (x : C→K) (i : R) :
    (blockMatrix b r e f).mulVec x i = f i (state b e (r i+1) x) := by
  classical
  rw [state_apply,map_sum]
  change (∑ j, (if b j≤r i then f i (e j) else 0)*x j)=_
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b j≤r i <;> simp [h,map_smul,mul_comm]

theorem matrix_rank_scan (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K)
    (blocks : ℕ) (cover : ∀ i, r i<blocks) :
    (blockMatrix b r e f).rank = (scan b r e f blocks).1 := by
  classical
  have hker : (blockMatrix b r e f).mulVecLin.ker = compatible b r e f blocks := by
    ext x
    rw [compatible_iff]
    change (blockMatrix b r e f).mulVec x=0 ↔ _
    constructor
    · intro h i _
      rw [←entry_observation]
      exact congrFun h i
    · intro h
      funext i
      exact (entry_observation b r e f x i).trans (h i (cover i))
  have hdim := (blockMatrix b r e f).mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hdim
  exact Nat.add_right_cancel (hdim.trans (scan_invariant b r e f blocks).2.symm)
end MatrixPart

section PascalPart
lemma degree_le {n m : ℕ} (hm : m≤n) (v : Cell n m) : degree v≤n := by
  have h := v.1.isLt;have h' := v.2.isLt
  dsimp [degree,block,localIndex];omega

lemma display_factor {n m : ℕ} (hm : m≤n) (u v : Cell n m) :
    displayEntry u v = if block v≤block u then displayRow u (displayColumn v) else 0 := by
  classical
  by_cases hb : block v≤block u
  · rw [if_pos hb]
    let d : Fin (n+1) := ⟨degree v,by have := degree_le hm v;omega⟩
    have eq : displayRow u (displayColumn v) =
        (if block u≤degree v then (Nat.choose (localIndex u) (degree v-block u) : ℚ) else 0) := by
      simp only [displayRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
      rw [Finset.sum_eq_single d]
      · simp [d,displayColumn]
      · intro j _ hj
        have h : j.val≠degree v := fun e => hj (Fin.ext e)
        simp [displayColumn,h]
      · simp
    rw [eq]
    unfold displayEntry degree
    by_cases h : block u-block v≤localIndex v
    · rw [if_pos ⟨hb,h⟩,if_pos (by omega)]
      congr 2;omega
    · rw [if_neg (by simp [h]),if_neg (by omega)]
  · simp [displayEntry,hb]

lemma printed_factor {n m : ℕ} (u v : Cell n m) :
    printedEntry u v = if block v≤block u then printedRow u (printedColumn v) else 0 := by
  have h := u.1.isLt
  change block u < m+1 at h
  by_cases hb : block v≤block u
  · rw [if_pos hb]
    change (if _ ∧ _ then _ else 0) = if m ≤ m+localIndex u-block u+block v then _ else 0
    by_cases hj : block u-block v ≤ localIndex u
    · rw [if_pos ⟨hb,hj⟩,if_pos (by omega)]
      congr 2;dsimp only [Fin.val_mk];omega
    · rw [if_neg (by simp [hj]),if_neg (by omega)]
  · simp [printedEntry,hb]

variable {C R : Type*} [Fintype C] [Fintype R]

theorem display_rank {n m : ℕ} (hm : m≤n) (u : R → Cell n m) (v : C → Cell n m) :
    (Matrix.of (fun i j => displayEntry (u i) (v j))).rank =
      (scan (block ∘ v) (block ∘ u) (displayColumn ∘ v) (displayRow ∘ u) (m+1)).1 := by
  have eq : Matrix.of (fun i j => displayEntry (u i) (v j)) =
      blockMatrix (block ∘ v) (block ∘ u) (displayColumn ∘ v) (displayRow ∘ u) := by
    ext i j;exact display_factor hm (u i) (v j)
  rw [eq]
  exact matrix_rank_scan _ _ _ _ _ (fun i => (u i).1.isLt)

theorem printed_rank {n m : ℕ} (u : R → Cell n m) (v : C → Cell n m) :
    (Matrix.of (fun i j => printedEntry (u i) (v j))).rank =
      (scan (block ∘ v) (block ∘ u) (printedColumn ∘ v) (printedRow ∘ u) (m+1)).1 := by
  have eq : Matrix.of (fun i j => printedEntry (u i) (v j)) =
      blockMatrix (block ∘ v) (block ∘ u) (printedColumn ∘ v) (printedRow ∘ u) := by
    ext i j;exact printed_factor (u i) (v j)
  rw [eq]
  exact matrix_rank_scan _ _ _ _ _ (fun i => (u i).1.isLt)
end PascalPart

section CutPart
open Module Matrix Finset
open scoped BigOperators
variable {K C R Z : Type*} [Field K] [Fintype C] [Fintype R] [Fintype Z]

omit [Fintype R] in
lemma rank_add_bound (A B : Matrix R C K) : (A+B).rank ≤ A.rank+B.rank := by
  have inc : (A+B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,(Matrix.add_mulVec A B x).symm⟩
  have first := Submodule.finrank_mono inc
  have second := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  change finrank K (A+B).mulVecLin.range ≤ finrank K A.mulVecLin.range+finrank K B.mulVecLin.range
  omega

/-- Removing a set of rows and columns costs at most their total size.
If the remaining rectangular block factors through Z, it costs at most |Z|. -/
theorem cut_rank (A : Matrix R C K) (early : Finset R) (late : Finset C)
    (L : Matrix R Z K) (P : Matrix Z C K)
    (cross : ∀ i∉early, ∀ j∉late, A i j=(L*P) i j) :
    A.rank ≤ early.card + late.card + Fintype.card Z := by
  classical
  let B := L*P
  let X : Matrix R C K := Matrix.of fun i j => if i∈early then A i j-B i j else 0
  let Y : Matrix R C K := Matrix.of fun i j => if i∉early ∧ j∈late then A i j-B i j else 0
  have eq : A=X+Y+B := by
    ext i j
    by_cases hi : i∈early <;> by_cases hj : j∈late <;> simp [X,Y,hi,hj,B,cross]
  have xrank := X.rank_le_card_of_support_subset early (by
    rw [Function.support_subset_iff'];intro i hi;change i∉early at hi;ext j;simp [X,hi,Matrix.row])
  have yrank := Y.transpose.rank_le_card_of_support_subset late (by
    rw [Function.support_subset_iff'];intro j hj;change j∉late at hj;ext i;simp [Y,hj,Matrix.row,Matrix.transpose_apply])
  rw [Matrix.rank_transpose] at yrank
  have brank : B.rank ≤ Fintype.card Z := (Matrix.rank_mul_le_left L P).trans L.rank_le_card_width
  calc A.rank = (X+Y+B).rank := congrArg Matrix.rank eq
       _ ≤ (X+Y).rank + B.rank := rank_add_bound _ _
       _ ≤ early.card+late.card+Fintype.card Z := by have := rank_add_bound X Y;omega

/-- Restrict the state basis to coordinates actually seen by both sides
of the cut. The unreduced block need only factor on crossing entries. -/
theorem active_cut (A : Matrix R C K) (early : Finset R) (late : Finset C)
    (U : Matrix R Z K) (V : Matrix Z C K) (active : Finset Z)
    (cross : ∀ i∉early, ∀ j∉late, A i j=(U*V) i j)
    (vanish : ∀ i∉early, ∀ j∉late, ∀ z∉active, U i z*V z j=0) :
    A.rank ≤ early.card+late.card+active.card := by
  classical
  let L := U.submatrix _root_.id (fun z : ↥active => z.val)
  let P := V.submatrix (fun z : ↥active => z.val) _root_.id
  have h : ∀ i∉early,∀ j∉late,A i j=(L*P) i j := by
    intro i hi j hj
    rw [cross i hi j hj,Matrix.mul_apply,Matrix.mul_apply]
    change (∑ z, U i z*V z j) = ∑ z : ↥active, U i z.val*V z.val j
    rw [Finset.sum_coe_sort active (fun z : Z => U i z * V z j)]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => vanish i hi j hj z hz)).symm
  simpa using cut_rank A early late L P h
end CutPart

section EstimatePart
open Matrix
variable {K C R Z : Type*} [Field K] [Fintype C] [Fintype R] [Fintype Z]
lemma dual_expansion (f : R → (Z→K) →ₗ[K] K) (i : R) (v : Z→K) :
    f i v = ∑ z, rowCoeff f i z * v z := by
  classical
  have eq : (∑ z, v z • Pi.single z (1:K))=v := by
    ext d
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [←eq]
  simp [map_sum,map_smul,rowCoeff,mul_comm]

theorem rank_le_cutEstimate (b : C → ℕ) (r : R → ℕ) (e : C → Z→K)
    (f : R → (Z→K) →ₗ[K] K) (t : ℕ) :
    (blockMatrix b r e f).rank ≤ cutEstimate b r e f t := by
  classical
  let early := univ.filter (fun i => r i<t)
  let late := univ.filter (fun j => t≤b j)
  let active := univ.filter (fun z => (∃ i, t≤r i ∧ rowCoeff f i z≠0) ∧ (∃ j, b j<t ∧ e j z≠0))
  let U : Matrix R Z K := Matrix.of (rowCoeff f)
  let V : Matrix Z C K := Matrix.of fun z j => e j z
  apply active_cut (blockMatrix b r e f) early late U V active
  · intro i hi j hj
    have hi' : t≤r i := by simpa [early] using hi
    have hj' : b j<t := by simpa [late] using hj
    simp only [blockMatrix,Matrix.of_apply,if_pos (by omega : b j≤r i),Matrix.mul_apply]
    exact dual_expansion f i (e j)
  · intro i hi j hj z hz
    have hi' : t≤r i := by simpa [early] using hi
    have hj' : b j<t := by simpa [late] using hj
    change rowCoeff f i z * e j z=0
    by_contra! h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
    exact hz (by simp only [active,mem_filter,mem_univ,true_and];exact ⟨⟨i,hi',h1⟩,⟨j,hj',h2⟩⟩)
end EstimatePart

end BlockPascalProof

open OMA.S_mo_284251 BlockPascalProof

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  intro n m hm rows cols
  let u := fun i : ↥rows => i.val
  let v := fun j : ↥cols => j.val
  refine ⟨display_rank hm u v, printed_rank u v, ?_⟩
  intro t
  have display : Matrix.of (fun i j => displayEntry (u i) (v j)) =
      blockMatrix (block ∘ v) (block ∘ u) (displayColumn ∘ v) (displayRow ∘ u) := by
    ext i j;exact display_factor hm (u i) (v j)
  have printed : Matrix.of (fun i j => printedEntry (u i) (v j)) =
      blockMatrix (block ∘ v) (block ∘ u) (printedColumn ∘ v) (printedRow ∘ u) := by
    ext i j;exact printed_factor (u i) (v j)
  exact ⟨display ▸ rank_le_cutEstimate _ _ _ _ t,printed ▸ rank_le_cutEstimate _ _ _ _ t⟩
