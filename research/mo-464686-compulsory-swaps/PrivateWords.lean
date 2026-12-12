import PrivateLift
import ThreeLayout

namespace OrderedSwaps.Private
open OrderedSwaps.Blocks OrderedSwaps.Words OrderedSwaps.Cost OMA.S_mo_464686

def Bi (ps : List (ℕ × ℕ)) : Prop := ∃ color : ℕ → Bool, ∀ p∈ps, color p.1 ≠ color p.2
theorem ne_of_bi {ps : List (ℕ × ℕ)} (h : Bi ps) (p : ℕ × ℕ) (hp : p∈ps) : p.1 ≠ p.2 := by
  obtain ⟨f,hf⟩ := h
  exact fun eq => hf p hp (congrArg f eq)

def extendedTarget (g : Layout) := g.last ++ (List.range g.m).map (g.n+·)
def group3 (g : Layout) (i : ℕ) :=
  [((g.pair i).1,g.n+i),((g.pair i).2,g.n+i),((g.pair i).1,g.n+i)]
def extendedMoves (g : Layout) := (List.range g.m).flatMap (group3 g)
abbrev switches (s : Input) (i : Fin s.moves.length) : Move (Fin s.target.length) :=
  (s.board.a i,s.board.b i)

theorem old_optional (s : Input) :
    optionalReach s.target s.moves ↔ ∃ ys, ys.Sublist ((List.finRange _).map (switches s)) ∧ action ys=s.tgt := by
  have h := Numbered.optional_table (Equiv.refl _) s.tgt ((List.finRange _).map (switches s))
  rw [List.map_map] at h
  have t : Numbered.table (Equiv.refl _) s.tgt=s.target := target_eq s
  have x : (List.finRange _).map (Numbered.pairCode (Equiv.refl _) ∘ switches s)=s.moves := moves_eq s
  rwa [t,x] at h

theorem target_word (s : Input) :
    Numbered.table finSumFinEquiv (liftPerm (I:=Fin s.moves.length) s.tgt)=extendedTarget (plan s) := by
  rw [Numbered.table,List.ofFn_add,extendedTarget,plan,Layout.last_eq]
  have left (i : Fin s.target.length) :
      finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right _ s.moves.length) i) =
        (Sum.inl i : Fin s.target.length ⊕ Fin s.moves.length) := finSumFinEquiv.symm_apply_apply (.inl i)
  have right (j : Fin s.moves.length) :
      finSumFinEquiv.symm (Fin.natAdd s.target.length j) =
        (Sum.inr j : Fin s.target.length ⊕ Fin s.moves.length) := finSumFinEquiv.symm_apply_apply (.inr j)
  simp only [left,right]
  apply congrArg₂ List.append
  · change List.ofFn (fun j => (s.tgt j).val) = _
    simp [Input.tgt]
  change List.ofFn (fun j : Fin s.moves.length => s.target.length+j.val) =
    (List.range s.moves.length).map (s.target.length+·)
  rw [ordered_map,List.ofFn_eq_map]

theorem group_eq (s : Input) (i : Fin s.moves.length) :
    (triple i (switches s i)).map (Numbered.pairCode finSumFinEquiv) = group3 (plan s) i.val := by
  simp [triple,edge,Numbered.pairCode,group3,plan,fromLists,Input.board,i.isLt]

theorem moves_word (s : Input) :
    (route (switches s) (List.finRange _)).map (Numbered.pairCode finSumFinEquiv) =
      extendedMoves (plan s) := by
  rw [route,List.map_flatMap,extendedMoves,ordered_flat]
  change _=(List.finRange s.moves.length).flatMap (fun i => group3 (plan s) i.val)
  simp only [group_eq]

theorem source_bi (s : Input) : Bi (extendedMoves (plan s)) := by
  refine ⟨fun i => decide (i < s.target.length),?_⟩
  intro p hp
  rw [←moves_word] at hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
  simp [triple] at h
  rcases h with rfl|rfl|rfl <;> simp [edge,Numbered.pairCode]

theorem extend_valid (s : Input) : WellFormed (extendedTarget (plan s)) (extendedMoves (plan s)) := by
  rw [←target_word,←moves_word]
  exact Numbered.table_valid _ _ (Equiv.bijective _) _

theorem extend_correct (s : Input) :
    optionalReach s.target s.moves ↔ optionalReach (extendedTarget (plan s)) (extendedMoves (plan s)) := by
  rw [old_optional,←target_word,←moves_word]
  exact (equivalence (switches s) s.board.distinct _ (List.nodup_finRange _) s.tgt).symm.trans
    (Numbered.optional_table _ _ _).symm

end OrderedSwaps.Private
