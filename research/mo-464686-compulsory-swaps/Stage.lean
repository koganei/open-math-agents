import StageEdges
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.wireMap (B : Board m n u) (i : Fin m) (take : Bool) (j : Fin n) :=
  if take then Equiv.swap (B.a i) (B.b i) j else j

def Board.trunk (B : Board m n u) (i : Fin m) (take : Bool) :=
  if take then B.switchEdge i :: linksOf i else linksOf i ++ [B.switchEdge i]
def Board.stage (B : Board m n u) (i : Fin m) (take : Bool) :=
  B.trunk i take ++ B.bridgeEdges i

theorem trunk_up (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.trunk i take) (up i j)=s (down i (B.wireMap i (!take) j)) := by
  cases take
  · simp only [Board.trunk,Bool.false_eq_true,if_false,run_append,run_cons,run_nil,Bool.not_false,Board.wireMap,if_true]
    rw [switch_up,links_up]
  · simp only [Board.trunk,if_true,run_cons,Bool.not_true,Board.wireMap,Bool.false_eq_true,if_false]
    rw [links_up]
    exact step_fixed _ (down_ne_up i _ _) (down_ne_up i _ _)

theorem trunk_down (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.trunk i take) (down i j)=s (up i (B.wireMap i take j)) := by
  cases take
  · simp only [Board.trunk,Bool.false_eq_true,if_false,run_append,run_cons,run_nil,Board.wireMap]
    rw [show step (run s (linksOf i)) (B.switchEdge i) (down i j)=run s (linksOf i) (down i j) from
      step_fixed _ (down_ne_up i _ _) (down_ne_up i _ _),links_down]
  · simp only [Board.trunk,if_true,run_cons,Board.wireMap]
    rw [links_down,switch_up]

theorem trunk_fixed (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (v : Slot m n)
    (out : ∀ j, v≠up i j ∧ v≠down i j) : run s (B.trunk i take) v=s v := by
  have fix (z : Slot m n → Slot m n) : step z (B.switchEdge i) v=z v :=
    step_fixed _ (out _).1 (out _).1
  cases take <;> simp [Board.trunk,run_append,fix,links_fixed _ _ _ out]

theorem stage_up_pin (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (b : Bool) :
    run s (B.stage i take) (up i (B.wire i b)) = s (clean i b) := by
  rw [Board.stage,run_append,bridges_up,trunk_fixed]
  intro j
  exact ⟨clean_ne_reg _ _ _ _,clean_ne_reg _ _ _ _⟩

theorem stage_up_free (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n)
    (ha : j≠B.a i) (hb : j≠B.b i) : run s (B.stage i take) (up i j)=s (down i j) := by
  rw [Board.stage,run_append,bridges_fixed,trunk_up]
  · cases take <;> simp [Board.wireMap,Equiv.swap_apply_of_ne_of_ne ha hb]
  intro b
  cases b <;> simp [Board.wire,up,ha,hb]

theorem stage_down (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.stage i take) (down i j)=s (up i (B.wireMap i take j)) := by
  rw [Board.stage,run_append,bridges_fixed,trunk_down]
  intro b
  exact ⟨down_ne_up i _ _,reg_ne_clean _ _ _ _⟩

theorem stage_clean (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (b : Bool) :
    run s (B.stage i take) (clean i b)=s (down i (B.wire i (b ^^ !take))) := by
  rw [Board.stage,run_append,bridges_clean,trunk_up]
  cases b <;> cases take <;> simp [Board.wireMap,Board.wire]

theorem stage_fixed (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (v : Slot m n)
    (W : ∀ j, v≠up i j ∧ v≠down i j) (C : ∀ b, v≠clean i b) : run s (B.stage i take) v=s v := by
  rw [Board.stage,run_append,bridges_fixed,trunk_fixed _ _ _ _ _ W]
  exact fun b => ⟨(W _).1,C b⟩

end OrderedSwaps.Network
