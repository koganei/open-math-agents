import ThreeIff
namespace OrderedSwaps.Network

def side {V : Type} (p : V × V) (s : Bool) := if s then p.2 else p.1

def paint (j : Fin 4) : Option Bool := some (decide (j.val < 2))
theorem paint_ne (j : Fin 4) : paint j ≠ none := by decide +revert

theorem quad_unique (i j : Fin 4) (s t : Bool)
    (one : side (cycleAt i) s=side (cycleAt j) t)
    (two : side (cycleAt i) (!s)=side (cycleAt j) (!t) ∨ paint i=paint j) :
    i=j ∧ s=t := by decide +revert

variable {m n u : ℕ}
theorem pair_eq (i j : Fin m) (p q : Quad) :
    pairClean i p=pairClean j q ↔ i=j ∧ p=q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [pairClean,Prod.mk.injEq,copy_eq]
  tauto

def auxPaint (j : Fin (m*4)) := paint (finProdFinEquiv.symm j : Fin m × Fin 4).2
theorem aux_ne (j : Fin (m*4)) : auxPaint j ≠ none := paint_ne _

theorem aux_unique (i j : Fin (m*4)) (s t : Bool)
    (one : side (cyclePair i) s=side (cyclePair j) t)
    (two : side (cyclePair i) (!s)=side (cyclePair j) (!t) ∨ auxPaint i=auxPaint j) :
    i=j ∧ s=t := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=m) (n:=4)).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := (finProdFinEquiv (m:=m) (n:=4)).surjective j
  have aux_eq (x : Fin m) (y : Fin 4) (z : Bool) :
      side (cyclePair (finProdFinEquiv (x,y))) z=pairClean x (side (cycleAt y) z) := by
    cases z <;> simp [side,cyclePair]
  simp only [aux_eq,pair_eq,auxPaint,Equiv.symm_apply_apply] at one two
  obtain ⟨rfl,eq⟩ := one
  obtain ⟨rfl,rfl⟩ := quad_unique b d s t eq (two.imp_left And.right)
  exact ⟨rfl,rfl⟩

def tag : Index3 (m+m) n (m*4) → Bool → Option Bool
  | .inl _,_ => some false
  | .inr (.inl _),_ => some true
  | .inr (.inr (.inl _)),_ => none
  | .inr (.inr (.inr (.inl _))),_ => none
  | .inr (.inr (.inr (.inr j))),_ => auxPaint j

set_option maxHeartbeats 1000000 in
theorem local_unique (G : Board m n u) (i j : Index3 (m+m) (n+n) (m*4)) (s t : Bool)
    (one : side (G.twins.edge3 i) s=side (G.twins.edge3 j) t)
    (two : side (G.twins.edge3 i) (!s)=side (G.twins.edge3 j) (!t) ∨ tag i s=tag j t) :
    i=j ∧ s=t := by
  have wire (a : Fin (m+m)) (b c : Bool) : G.twins.wire a b=G.twins.wire a c ↔ b=c :=
    (wire_inj _ _).eq_iff
  have neq (a : Fin (m+m)) := G.twins.distinct a
  have opp (a : Fin (m+m)) := (neq a).symm
  rcases i with (⟨p,q⟩|⟨a,b⟩|a|⟨a,b⟩|a) <;> rcases j with (⟨r,z⟩|⟨c,d⟩|c|⟨c,d⟩|c)
  rotate_left 24
  · have ax (r : Fin (m*4)) (z : Bool) :
        side (G.twins.edge3 (.inr (aux r))) z=Sum.inl (Sum.inr (side (cyclePair r) z)) := by cases z <;> rfl
    simp only [aux] at ax
    simp only [tag,ax,Sum.inl.injEq,Sum.inr.injEq] at one two
    exact (aux_unique a c s t one two).imp_left (congrArg fun e => Sum.inr (aux e))
  all_goals
    cases s <;> cases t <;>
      simp only [side,Bool.not_false,Bool.not_true,tag,Board.edge3,Board.bar,top,bot,port3,mid,up,down,reg,clean,ite_true,
        Bool.false_eq_true,ite_false,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at one two ⊢
  all_goals grind [aux_ne]
end OrderedSwaps.Network
