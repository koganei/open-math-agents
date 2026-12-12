import ThreeAction
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def load3 : Slot m n → Cell m n
  | .inl (k,j) => Fin.cases (Sum.inl (reg 0 j)) (fun i => mid i j) k
  | .inr (i,b) => port3 i b

@[simp] theorem load_first (j : Fin n) :
    load3 (reg (0 : Fin (m+1)) j)=Sum.inl (reg 0 j) := by simp [load3,reg]
@[simp] theorem load_next (i : Fin m) (j : Fin n) : load3 (down i j)=mid i j := by
  simp [load3,down,reg]
@[simp] theorem load_port (i : Fin m) (b : Bool) : load3 (clean i b)=port3 (n:=n) i b := rfl

def grow (k : Fin (m+1)) (s : Slot m n → Slot m n) : Cell m n → Cell m n
  | .inl (.inl (l,j)) => if l.val ≤ k.val then load3 (s (reg l j)) else Sum.inl (reg l j)
  | .inl (.inr (i,b)) => load3 (s (clean i b))
  | .inr (i,j) => if i.val < k.val then bot i j else load3 (s (down i j))

def expand3 (s : Slot m n → Slot m n) : Cell m n → Cell m n
  | .inl v => load3 (s v)
  | .inr (i,j) => bot i j

theorem grow_init : grow (0 : Fin (m+1)) id = (id : Cell m n → _) := by
  funext v
  rcases v with (⟨k,j⟩|⟨i,b⟩)|⟨i,j⟩
  · by_cases z:k=0
    · subst k; simp [grow,reg,load3]
    simp [grow,reg,z]
  · rfl
  · simp [grow]
theorem grow_end (s : Slot m n → Slot m n) : grow (Fin.last m) s=expand3 s := by
  funext v
  rcases v with (⟨k,j⟩|⟨i,b⟩)|⟨i,j⟩
  · simp [grow,expand3,reg,show k.val ≤ m by omega]
  · rfl
  · simp [grow,expand3,i.isLt,bot,down,reg]

theorem grow_stage (B : Board m n u) (i : Fin m) (t : Bool) (s : Slot m n → Slot m n) :
    run (grow i.castSucc s) (B.stage3 i t)=grow i.succ (run s (B.stage i t)) := by
  have hi (j : Fin n) : grow i.castSucc s (top i j)=load3 (s (up i j)) := by simp [grow,top,up,reg]
  have hm (j : Fin n) : grow i.castSucc s (mid i j)=load3 (s (down i j)) := by simp [grow]
  have hd (j : Fin n) : grow i.castSucc s (bot i j)=bot i j := by simp [grow,bot,down,reg]
  funext v
  rcases v with (⟨k,j⟩|⟨k,b⟩)|⟨k,j⟩
  · change run _ _ (Sum.inl (reg k j)) = if k.val ≤ i.succ.val then load3 (run _ _ (reg k j)) else _
    by_cases a:k=i.castSucc
    · subst k
      rw [if_pos (by simp)]
      by_cases ha:j=B.a i
      · subst j
        rw [show B.a i=B.wire i false from rfl,stage3_pin,stage_up_pin]; rfl
      by_cases hb:j=B.b i
      · subst j
        rw [show B.b i=B.wire i true from rfl,stage3_pin,stage_up_pin]; rfl
      rw [stage3_free B i t _ _ ha hb,hm,stage_up_free B i t _ _ ha hb]
    by_cases d:k=i.succ
    · subst k
      rw [if_pos le_rfl,stage3_bot,hi,stage_down]
    have r (x : Fin n) : reg k j≠up i x ∧ reg k j≠down i x := by simp [up,down,a,d]
    rw [stage3_away B i t _ (Sum.inl (reg k j)) (fun x => by simp [top,bot,up,down,a,d])
          (fun _ => Sum.inl_ne_inr) (fun _ h => Sum.inl_ne_inr (Sum.inl.inj h)),
        stage_fixed _ _ _ _ _ r (fun _ => reg_ne_clean _ _ _ _)]
    have ne : k.val≠i.val+1 := by simpa [Fin.ext_iff] using d
    simp [grow,reg,show k.val ≤ i.val+1 ↔ k.val ≤ i.val by omega]
  · change run _ _ (port3 k b) = load3 (run _ _ (clean k b))
    by_cases h:k=i
    · subst k; rw [stage3_port,hm,stage_clean]
    rw [stage3_away _ _ _ _ _ (fun x => by simp [top,bot,up,down])
        (fun _ => Sum.inl_ne_inr) (fun _ => by simp [port3,h]),
        stage_fixed _ _ _ _ _ (fun _ => ⟨clean_ne_reg _ _ _ _,clean_ne_reg _ _ _ _⟩)
        (fun _ => by simp [h])]
    rfl
  · change run _ _ (mid k j) = if k.val < i.succ.val then bot k j else load3 (run _ _ (down k j))
    by_cases h:k=i
    · subst k; rw [stage3_mid,hd,if_pos (by simp)]
    rw [stage3_away _ _ _ _ _ (fun _ => ⟨Sum.inr_ne_inl,Sum.inr_ne_inl⟩)
      (fun _ => by simp [mid,h]) (fun _ => Sum.inr_ne_inl)]
    by_cases lt:k.val < i.val
    · simp [grow,lt,show k.val ≤ i.val from le_of_lt lt]
    have gt : i.val < k.val := by simp [Fin.ext_iff] at h; omega
    have neq : k.succ≠i.castSucc := by simp [Fin.ext_iff]; omega
    rw [stage_fixed _ _ _ _ _ (fun _ => by simp [up,down,neq,h]) (fun _ => reg_ne_clean _ _ _ _)]
    simp [grow,lt,not_le.mpr gt]

def Board.stages3 (B : Board m n u) (use : Fin m → Bool) :=
  (List.finRange m).flatMap fun i => B.stage3 i (use i)

theorem run_stages3 (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reaches : (List.finRange m).foldl (B.choose use) id = (π : Fin n → Fin n)) :
    run id (B.stages3 use) = expand3 (B.goal π (fun i => !(use i))) := by
  have rs (i : Fin m) : B.rows use i.succ = B.choose use (B.rows use i.castSucc) i := by
    funext j
    rw [rows_succ]
    cases h:use i <;> simp [Board.choose,Board.wireMap,h]
  have last : B.rows use (Fin.last m) = (π : Fin n → Fin n) :=
    (fold_steps (B.rows use) (B.choose use) rs).symm.trans reaches
  have stages := fold_steps (fun k => grow k (B.stageState π use k))
    (fun s i => run s (B.stage3 i (use i))) (fun i => by rw [grow_stage,prefix_stage])
  simpa only [Board.stages3,flat_run,prefix_zero,grow_init,prefix_last _ _ _ last,grow_end] using stages

end OrderedSwaps.Network
