import Enumeration
namespace OrderedSwaps.Words
open OrderedSwaps.Network
variable {k : ℕ} {A : Type}

theorem array_halves (f : Fin (k+k) → A) :
    List.ofFn f=List.ofFn (fun i => f (copy false i)) ++ List.ofFn (fun i => f (copy true i)) := by
  rw [List.ofFn_add]
  rfl

def gateList (s : Input) := s.moves ++ s.moves.map (fun p => (s.target.length+p.1,s.target.length+p.2))

theorem gate_array (s : Input) : List.ofFn (fun i =>
    ((s.board.doubled.a i).val,(s.board.doubled.b i).val))=gateList s := by
  rw [array_halves]
  change List.ofFn (fun i => ((pairedWire s.board.a (copy false i)).val,(pairedWire s.board.b (copy false i)).val)) ++
    List.ofFn (fun i => ((pairedWire s.board.a (copy true i)).val,(pairedWire s.board.b (copy true i)).val))=_
  simp_rw [pairedWire_copy]
  let shift (p : ℕ × ℕ) := (s.target.length+p.1,s.target.length+p.2)
  have base : List.ofFn (fun i => ((s.board.a i).val,(s.board.b i).val)) = s.moves := by
    rw [List.ofFn_eq_map,moves_eq s]
  change List.ofFn _ ++ List.ofFn (fun i => shift ((s.board.a i).val,(s.board.b i).val)) = s.moves ++ s.moves.map shift
  apply congrArg₂ List.append base
  exact (List.map_ofFn ..).symm.trans (congrArg (List.map shift) base)

theorem gate_at (s : Input) (i : Fin (s.moves.length+s.moves.length)) :
    ((gateList s)[i.val]?).getD (0,0)=((s.board.doubled.a i).val,(s.board.doubled.b i).val) := by
  rw [←gate_array s,List.getElem?_eq_getElem (by simp)]
  simp

theorem final_array (s : Input) :
    List.ofFn (fun j => ((samePermutation s.tgt) j).val) =
      s.target ++ s.target.map (s.target.length+·) := by
  rw [array_halves]
  simp_rw [samePermutation_copy]
  have base : List.ofFn (fun j => (s.tgt j).val)=s.target := by simp [Input.tgt]
  change List.ofFn (fun j => (s.tgt j).val) ++ List.ofFn (fun j => s.target.length+(s.tgt j).val) = _
  apply congrArg₂ List.append base
  exact (List.map_ofFn ..).symm.trans (congrArg (List.map (s.target.length+·)) base)

end OrderedSwaps.Words
