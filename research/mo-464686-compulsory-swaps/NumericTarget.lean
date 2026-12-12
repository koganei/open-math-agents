import GateArrays
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

abbrev K (s : Input) := s.moves.length+s.moves.length
abbrev W (s : Input) := s.target.length+s.target.length
abbrev D (s : Input) := s.board.doubled
abbrev label (s : Input) := number (K s) (W s)
abbrev goal (s : Input) := (D s).goal (samePermutation s.tgt) (fun _ => false)
def pos (s : Input) (i j : ℕ) := W s*i+j
def port (s : Input) (i b : ℕ) := pos s (K s+1) 0+2*i+b
def pin (s : Input) (i : ℕ) := ((gateList s)[i]?).getD (0,0)
def oldAt (s : Input) (i j : ℕ) :=
  if j=(pin s i).1 then port s i 0 else if j=(pin s i).2 then port s i 1 else pos s (i+1) j

theorem reg_pos (s : Input) (k : Fin (K s+1)) (j : Fin (W s)) :
    ((label s) (reg k j)).val=pos s k.val j.val := reg_number k j
theorem clean_port (s : Input) (i : Fin (K s)) (b : Bool) :
    ((label s) (clean i b)).val=port s i.val b.toNat := by
  rw [clean_number]; simp [port,pos,Nat.mul_comm]
theorem p_at (s : Input) (i : Fin (K s)) : pin s i.val=(((D s).a i).val,((D s).b i).val) := gate_at s i

theorem old_slot (s : Input) (i : Fin (K s)) (j : Fin (W s)) :
    ((label s) (goal s (reg i.castSucc j))).val=oldAt s i.val j.val := by
  rw [goal,goal_early,oldAt,p_at]
  by_cases ha:j=(D s).a i
  · subst j; simp [clean_port]
  by_cases hb:j=(D s).b i
  · subst j; simp [ha,mt Fin.ext ha,clean_port]
  simp [ha,hb,mt Fin.ext ha,mt Fin.ext hb,reg_pos]
theorem last_slot (s : Input) (j : Fin (W s)) :
    ((label s) (goal s (reg (Fin.last _) j))).val=((samePermutation s.tgt) j).val := by
  rw [goal,goal_last,reg_pos]; simp [pos]
theorem parked_slot (s : Input) (i : Fin (K s)) (b : Bool) :
    ((label s) (goal s (clean i b))).val=pos s (i.val+1) (if b then (pin s i.val).2 else (pin s i.val).1) := by
  rw [goal,goal_clean,reg_pos,p_at]
  cases b <;> rfl

theorem numeric_target (s : Input) :
    table (label s) (goal s)=(written s.target s.moves).1 := by
  change List.ofFn ((fun v => ((label s) (goal s v)).val) ∘ (number (K s) (W s)).symm)=_
  rw [enumerate_slots]
  change _ =
    (List.range (K s)).flatMap (fun i => (List.range (W s)).map (oldAt s i)) ++
      (s.target++s.target.map (s.target.length+·)) ++
      (List.range (K s)).flatMap (fun i => [pos s (i+1) (pin s i).1,pos s (i+1) (pin s i).2])
  simp_rw [old_slot,last_slot,parked_slot]
  rw [←final_array s,List.ofFn_eq_map]
  simp only [ordered_flat,ordered_map,Bool.false_eq_true,if_false,if_true]

end OrderedSwaps.Words
