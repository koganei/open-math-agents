import Stage
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.rows (B : Board m n u) (use : Fin m → Bool) : Fin (m+1) → Fin n → Fin n :=
  Fin.induction id (fun i old => B.choose use old i)

@[simp] theorem rows_zero (B : Board m n u) (use : Fin m → Bool) :
    B.rows use 0=id := rfl
theorem rows_succ (B : Board m n u) (use : Fin m → Bool) (i : Fin m) (j : Fin n) :
    B.rows use i.succ j = B.rows use i.castSucc (B.wireMap i (use i) j) := by
  cases h:use i <;> simp [Board.rows,Board.choose,Board.wireMap,h]

def Board.stageState (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (k : Fin (m+1)) : Slot m n → Slot m n
  | .inl (l,j) => if l.val < k.val then B.goal π (fun i => !(use i)) (reg l j)
      else if l=k then reg 0 (B.rows use k j) else reg l j
  | .inr (i,s) => if i.val < k.val then B.goal π (fun i => !(use i)) (clean i s) else clean i s

theorem prefix_zero (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool) :
    B.stageState π use 0=id := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,s⟩
  · by_cases h:k=0 <;> simp [Board.stageState,h,reg]
  simp [Board.stageState,clean]

theorem prefix_last (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reaches : B.rows use (Fin.last m) = (π : Fin n → Fin n)) :
    B.stageState π use (Fin.last m) = B.goal π (fun i => !(use i)) := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,s⟩
  · by_cases h:k=Fin.last m
    · subst k; change B.stageState π use (Fin.last m) (reg (Fin.last m) j)=B.goal π _ (reg (Fin.last m) j)
      rw [goal_last]
      simp [Board.stageState,reg,reaches]
    have lt : k.val < (Fin.last m).val := by have := k.isLt; simp [Fin.ext_iff] at h ⊢; omega
    simp only [Board.stageState,lt,if_true,reg]
  simp [Board.stageState,clean,i.isLt]

variable (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
theorem prefix_up (i : Fin m) (j : Fin n) :
    B.stageState π use i.castSucc (up i j) = reg 0 (B.rows use i.castSucc j) := by
  simp [Board.stageState,up,reg]
theorem prefix_down (i : Fin m) (j : Fin n) :
    B.stageState π use i.castSucc (down i j) = down i j := by
  simp [Board.stageState,down,reg,Fin.ext_iff]
theorem prefix_fresh (i : Fin m) (s : Bool) :
    B.stageState π use i.castSucc (clean i s) = clean i s := by simp [Board.stageState,clean]
theorem prefix_up_done (i : Fin m) (j : Fin n) :
    B.stageState π use i.succ (up i j)=
      if j=B.a i then clean i false else if j=B.b i then clean i true else down i j := by
  change (if i.castSucc.val < i.succ.val then B.goal π (fun i => !(use i)) (reg i.castSucc j)
    else if i.castSucc=i.succ then _ else _) = _
  simp
theorem prefix_down_done (i : Fin m) (j : Fin n) :
    B.stageState π use i.succ (down i j) = reg 0 (B.rows use i.succ j) := by simp [Board.stageState,down,reg]
theorem prefix_clean_done (i : Fin m) (b : Bool) :
    B.stageState π use i.succ (clean i b) = down i (B.wire i (b ^^ !(use i))) := by
  change (if i.val < i.succ.val then B.goal π (fun i => !(use i)) (clean i b) else _) = _
  simp

theorem prefix_stage (i : Fin m) :
    run (B.stageState π use i.castSucc) (B.stage i (use i)) = B.stageState π use i.succ := by
  funext v
  rcases v with ⟨k,j⟩|⟨k,b⟩
  · by_cases h:k=i.castSucc
    · subst k
      change run _ _ (up i j)=B.stageState π use i.succ (up i j)
      rw [prefix_up_done]
      by_cases ha:j=B.a i
      · subst j
        rw [show B.a i=B.wire i false from rfl,stage_up_pin,prefix_fresh]
        simp [Board.wire]
      by_cases hb:j=B.b i
      · subst j
        rw [show B.b i=B.wire i true from rfl,stage_up_pin,prefix_fresh]
        simp [Board.wire,ha]
      rw [stage_up_free _ _ _ _ _ ha hb,prefix_down]
      simp [ha,hb]
    by_cases g:k=i.succ
    · subst k
      change run _ _ (down i j)=B.stageState π use i.succ (down i j)
      rw [stage_down,prefix_up,prefix_down_done,rows_succ]
    have W (z : Fin n) : reg k j ≠ up i z ∧ reg k j ≠ down i z := by simp [up,down,h,g]
    change run _ _ (reg k j)=_
    rw [stage_fixed _ _ _ _ _ W (fun _ => reg_ne_clean _ _ _ _)]
    have hv : k.val≠i.val := by simpa [Fin.ext_iff] using h
    simp [Board.stageState,reg,h,g,show k.val ≤ i.val ↔ k.val < i.val by omega]
  · by_cases h:k=i
    · subst k
      change run _ _ (clean i b)=B.stageState π use i.succ (clean i b)
      rw [stage_clean,prefix_down,prefix_clean_done]
    change run _ _ (clean k b)=_
    rw [stage_fixed _ _ _ _ _ (fun _ => ⟨clean_ne_reg _ _ _ _,clean_ne_reg _ _ _ _⟩)
      (fun _ => by simp [h])]
    simp [Board.stageState,clean,show k ≤ i ↔ k < i from ⟨fun hi => lt_of_le_of_ne hi h,le_of_lt⟩]

end OrderedSwaps.Network
