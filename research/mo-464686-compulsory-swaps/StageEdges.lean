import Matching
namespace OrderedSwaps.Network
variable {m n u : ℕ}

abbrev up (i : Fin m) (j : Fin n) : Slot m n := reg i.castSucc j
abbrev down (i : Fin m) (j : Fin n) : Slot m n := reg i.succ j
@[simp] theorem reg_eq (i k : Fin (m+1)) (j s : Fin n) : reg i j = reg k s ↔ i=k ∧ j=s := by simp [reg]
@[simp] theorem clean_eq (i k : Fin m) (s t : Bool) : (clean i s : Slot m n)=clean k t ↔ i=k ∧ s=t := by simp [clean]
@[simp] theorem reg_ne_clean (i : Fin (m+1)) (j : Fin n) (k : Fin m) (s : Bool) :
    reg i j ≠ clean k s := by simp [reg,clean]
@[simp] theorem clean_ne_reg (i : Fin (m+1)) (j : Fin n) (k : Fin m) (s : Bool) :
    clean k s ≠ reg i j := Ne.symm (reg_ne_clean i j k s)
@[simp] theorem up_ne_down (i : Fin m) (j k : Fin n) : up i j ≠ down i k := by
  simp [up,down,Fin.ext_iff]
@[simp] theorem down_ne_up (i : Fin m) (j k : Fin n) : down i k ≠ up i j := Ne.symm (up_ne_down i j k)

def linksOf (i : Fin m) : List (Slot m n × Slot m n) := matched (up i) (down i) (List.finRange n)
theorem links_up (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    run s (linksOf i) (up i j)=s (down i j) := by
  apply matched_left (a:=up i) (b:=down i)
  · intro x y e; simpa [up] using e
  · intro x y e; simpa [down] using e
  · exact up_ne_down i
  · exact List.nodup_finRange _
  exact List.mem_finRange _
theorem links_down (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    run s (linksOf i) (down i j)=s (up i j) := by
  apply matched_right (a:=up i) (b:=down i)
  · intro x y e; simpa [up] using e
  · intro x y e; simpa [down] using e
  · exact up_ne_down i
  · exact List.nodup_finRange _
  exact List.mem_finRange _
theorem links_fixed (s : Slot m n → Slot m n) (i : Fin m) (v : Slot m n)
    (outside : ∀ j, v≠up i j ∧ v≠down i j) : run s (linksOf i) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact outside j

def Board.switchEdge (B : Board m n u) (i : Fin m) : Slot m n × Slot m n := (up i (B.a i),up i (B.b i))
def Board.bridgeEdges (B : Board m n u) (i : Fin m) : List (Slot m n × Slot m n) :=
  matched (fun t => up i (B.wire i t)) (clean i) [false,true]

theorem wire_inj (B : Board m n u) (i : Fin m) : Function.Injective (B.wire i) := by
  intro b c
  cases b <;> cases c <;> simp [Board.wire,B.distinct i,Ne.symm (B.distinct i)]
theorem bridges_up (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (t : Bool) :
    run s (B.bridgeEdges i) (up i (B.wire i t)) = s (clean i t) := by
  apply matched_left (a:=fun b => up i (B.wire i b)) (b:=clean i)
  · intro x y e
    exact wire_inj B i (by simpa [up] using e)
  · intro x y e; simpa using e
  · intro x y; exact reg_ne_clean i.castSucc (B.wire i x) i y 
  · decide
  cases t <;> simp
theorem bridges_clean (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (t : Bool) :
    run s (B.bridgeEdges i) (clean i t) = s (up i (B.wire i t)) := by
  apply matched_right (a:=fun b => up i (B.wire i b)) (b:=clean i)
  · intro x y e
    exact wire_inj B i (by simpa [up] using e)
  · intro x y e; simpa using e
  · intro x y; exact reg_ne_clean i.castSucc (B.wire i x) i y
  · decide
  cases t <;> simp
theorem bridges_fixed (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (v : Slot m n)
    (outside : ∀ b, v≠up i (B.wire i b) ∧ v≠clean i b) : run s (B.bridgeEdges i) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact outside j

theorem switch_up (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    step s (B.switchEdge i) (up i j)=s (up i (Equiv.swap (B.a i) (B.b i) j)) := by
  by_cases ha : j=B.a i
  · subst j; simp [Board.switchEdge]
  by_cases hb : j=B.b i
  · subst j; simp [Board.switchEdge]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact step_fixed _ (by simpa [up] using ha) (by simpa [up] using hb)

end OrderedSwaps.Network
