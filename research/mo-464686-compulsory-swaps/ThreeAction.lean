import ThreeStage
namespace OrderedSwaps.Network
variable {m n u : ℕ} (B : Board m n u) (i : Fin m) (t : Bool) (s : Cell m n → Cell m n)

theorem pick_away (v : Cell m n) (out : ∀ j, v≠top i j ∧ v≠mid i j) :
    run s (B.pick i t) v=s v := by
  have h : run s (firstLinks i) v=s v := by
    apply run_fixed
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact out j
  have f (z : Cell m n → Cell m n) : step z (B.bar i) v=z v := step_fixed _ (out _).2 (out _).2
  cases t
  · rw [Board.pick,if_neg (by decide),run_cons]
    refine (run_fixed _ _ _ ?_).trans (f s)
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact out j
  · simp [Board.pick,run_append,h,f]

theorem last_away (v : Cell m n) (out : ∀ j, v≠mid i j ∧ v≠bot i j) :
    run s (lastLinks i) v=s v := by
  apply run_fixed
  intro p hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  exact out j
theorem spur_away (v : Cell m n) (out : ∀ b, v≠top i (B.wire i b) ∧ v≠port3 i b) :
    run s (B.spurs i) v=s v := by
  apply run_fixed
  intro p hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
  exact out b

theorem stage3_mid (j : Fin n) : run s (B.stage3 i t) (mid i j) = s (bot i j) := by
  rw [Board.stage3,run_append,run_append,spur_away,last_mid,pick_away]
  · exact fun k => ⟨fun h => down_ne_up i k j (Sum.inl.inj h),Sum.inl_ne_inr⟩
  exact fun _ => ⟨Sum.inr_ne_inl,Sum.inr_ne_inl⟩
theorem stage3_bot (j : Fin n) : run s (B.stage3 i t) (bot i j) = s (top i (B.wireMap i t j)) := by
  rw [Board.stage3,run_append,run_append,spur_away,last_bot,pick_mid]
  exact fun b => ⟨fun h => down_ne_up i _ _ (Sum.inl.inj h),fun h => Sum.inl_ne_inr (Sum.inl.inj h)⟩
theorem stage3_port (b : Bool) : run s (B.stage3 i t) (port3 i b) = s (mid i (B.wire i (b ^^ !t))) := by
  rw [Board.stage3,run_append,run_append,spur_port,last_away,pick_top]
  · cases b <;> cases t <;> simp [Board.wireMap,Board.wire]
  exact fun _ => ⟨Sum.inl_ne_inr,fun h => up_ne_down i _ _ (Sum.inl.inj h)⟩
theorem stage3_pin (b : Bool) : run s (B.stage3 i t) (top i (B.wire i b))=s (port3 i b) := by
  rw [Board.stage3,run_append,run_append,spur_top,last_away,pick_away]
  · exact fun _ => ⟨fun h => Sum.inr_ne_inl (Sum.inl.inj h),Sum.inl_ne_inr⟩
  exact fun _ => ⟨Sum.inl_ne_inr,fun h => Sum.inr_ne_inl (Sum.inl.inj h)⟩
theorem stage3_free (j : Fin n) (ha : j≠B.a i) (hb : j≠B.b i) :
    run s (B.stage3 i t) (top i j)=s (mid i j) := by
  rw [Board.stage3,run_append,run_append,spur_away,last_away,pick_top]
  · cases t <;> simp [Board.wireMap,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact fun _ => ⟨Sum.inl_ne_inr,fun h => up_ne_down i _ _ (Sum.inl.inj h)⟩
  intro b
  cases b <;> simp [top,up,port3,Board.wire,ha,hb]
theorem stage3_away (v : Cell m n)
    (r : ∀ j, v≠top i j ∧ v≠bot i j) (x : ∀ j, v≠mid i j) (p : ∀ b,v≠port3 i b) :
    run s (B.stage3 i t) v=s v := by
  rw [Board.stage3,run_append,run_append,spur_away,last_away,pick_away]
  · exact fun j => ⟨(r j).1,x j⟩
  · exact fun j => ⟨x j,(r j).2⟩
  exact fun b => ⟨(r _).1,p b⟩

end OrderedSwaps.Network
