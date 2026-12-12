import SwapCorrect

/-! To reduce the degree to three, split the sending row into two rows.
Place the switch in the second row, keeping the cleanup links in the first. -/
namespace OrderedSwaps.Network
variable {m n u : ℕ}
abbrev Cell (m n : ℕ) := Slot m n ⊕ (Fin m × Fin n)
abbrev mid (i : Fin m) (j : Fin n) : Cell m n := Sum.inr (i,j)
abbrev top (i : Fin m) (j : Fin n) : Cell m n := Sum.inl (up i j)
abbrev bot (i : Fin m) (j : Fin n) : Cell m n := Sum.inl (down i j)
abbrev port3 (i : Fin m) (b : Bool) : Cell m n := Sum.inl (clean i b)

def firstLinks (i : Fin m) : List (Cell m n × Cell m n) :=
  matched (top i) (mid i) (List.finRange n)
def lastLinks (i : Fin m) : List (Cell m n × Cell m n) :=
  matched (mid i) (bot i) (List.finRange n)
def Board.bar (B : Board m n u) (i : Fin m) := (mid i (B.a i),mid i (B.b i))
def Board.spurs (B : Board m n u) (i : Fin m) :=
  matched (fun b => top i (B.wire i b)) (port3 i) [false,true]
def Board.pick (B : Board m n u) (i : Fin m) (take : Bool) :=
  if take then firstLinks i ++ [B.bar i] else B.bar i :: firstLinks i
def Board.stage3 (B : Board m n u) (i : Fin m) (take : Bool) :=
  B.pick i take ++ lastLinks i ++ B.spurs i

theorem top_inj (i : Fin m) : Function.Injective (top (n:=n) i) := by
  intro j k h; simpa [top,up] using h
theorem bot_inj (i : Fin m) : Function.Injective (bot (n:=n) i) := by
  intro j k h; simpa [bot,down] using h
theorem mid_inj (i : Fin m) : Function.Injective (mid (n:=n) i) := by
  intro j k h; simpa [mid] using h
theorem spur_inj (B : Board m n u) (i : Fin m) :
    Function.Injective (fun b => top i (B.wire i b)) := (top_inj i).comp (wire_inj B i)
theorem port_inj (i : Fin m) : Function.Injective (port3 (n:=n) i) := by
  intro j k h; simpa [port3] using h

variable (B : Board m n u) (i : Fin m) (t : Bool) (s : Cell m n → Cell m n)
theorem first_top (j : Fin n) : run s (firstLinks i) (top i j)=s (mid i j) :=
  matched_left s (top_inj i) (mid_inj i) (fun _ _ => Sum.inl_ne_inr)
    _ (List.nodup_finRange _) j (List.mem_finRange _)
theorem first_mid (j : Fin n) : run s (firstLinks i) (mid i j)=s (top i j) :=
  matched_right s (top_inj i) (mid_inj i) (fun _ _ => Sum.inl_ne_inr)
    _ (List.nodup_finRange _) j (List.mem_finRange _)
theorem last_mid (j : Fin n) : run s (lastLinks i) (mid i j)=s (bot i j) :=
  matched_left s (mid_inj i) (bot_inj i) (fun _ _ => Sum.inr_ne_inl)
    _ (List.nodup_finRange _) j (List.mem_finRange _)
theorem last_bot (j : Fin n) : run s (lastLinks i) (bot i j)=s (mid i j) :=
  matched_right s (mid_inj i) (bot_inj i) (fun _ _ => Sum.inr_ne_inl)
    _ (List.nodup_finRange _) j (List.mem_finRange _)
theorem spur_top (b : Bool) : run s (B.spurs i) (top i (B.wire i b))=s (port3 i b) :=
  matched_left s (spur_inj B i) (port_inj i) (fun _ _ => Sum.inl_ne_inr ∘ Sum.inl.inj)
    [false,true] (by decide) b (by cases b <;> simp)
theorem spur_port (b : Bool) : run s (B.spurs i) (port3 i b)=s (top i (B.wire i b)) :=
  matched_right s (spur_inj B i) (port_inj i) (fun _ _ => Sum.inl_ne_inr ∘ Sum.inl.inj)
    [false,true] (by decide) b (by cases b <;> simp)

theorem mid_bar (j : Fin n) :
    step s (B.bar i) (mid i j)=s (mid i (Equiv.swap (B.a i) (B.b i) j)) := by
  let E : Fin n ↪ Cell m n := ⟨mid i,mid_inj i⟩
  exact congrArg s (embed_swap E (B.a i) (B.b i) j)
theorem pick_mid (j : Fin n) :
    run s (B.pick i t) (mid i j)=s (top i (B.wireMap i t j)) := by
  cases t
  · simp only [Board.pick,Bool.false_eq_true,ite_false,run_cons,first_mid,Board.wireMap]
    exact step_fixed _ Sum.inl_ne_inr Sum.inl_ne_inr
  · simp only [Board.pick,ite_true,run_append,run_cons,run_nil,mid_bar,first_mid,Board.wireMap]
theorem pick_top (j : Fin n) :
    run s (B.pick i t) (top i j)=s (mid i (B.wireMap i (!t) j)) := by
  cases t
  · simp only [Board.pick,Bool.false_eq_true,ite_false,run_cons,first_top,mid_bar,Bool.not_false,Board.wireMap,ite_true]
  · simp only [Board.pick,ite_true,run_append,run_cons,run_nil,Bool.not_true,Bool.false_eq_true,ite_false,Board.wireMap]
    exact (step_fixed _ Sum.inl_ne_inr Sum.inl_ne_inr).trans (first_top i s j)

end OrderedSwaps.Network
