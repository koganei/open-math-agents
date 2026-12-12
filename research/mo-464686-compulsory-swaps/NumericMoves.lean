import NumericTarget
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

def layerMoves (s : Input) (i : ℕ) :=
  ((List.range (W s)).map (fun j => (pos s i j,pos s (i+1) j))) ++
    [(pos s i (pin s i).1,pos s i (pin s i).2),(pos s i (pin s i).1,port s i 0),(pos s i (pin s i).2,port s i 1)]
def cleanupMoves (s : Input) (i : ℕ) :=
  let x := port s i 0
  let c := (x,port s (s.moves.length+i) 0)
  let b := (x,port s i 1)
  let d := (x,port s (s.moves.length+i) 1)
  [c,c,b,b,d,d]

theorem stage_serialized (s : Input) (i : Fin (K s)) :
    ((D s).stage i false).map (pairCode (label s))=layerMoves s i.val := by
  simp [layerMoves,Board.stage,Board.trunk,Board.switchEdge,Board.bridgeEdges,linksOf,matched,
    up,down,Board.wire,List.map_map,Function.comp_def,pairCode,reg_pos,clean_port,p_at,ordered_map]

theorem corr_index (s : Input) (i : Fin s.moves.length) (j : Fin 6) :
    (D s).edge (aux (finProdFinEquiv (i,j))) = mapEdge (pairSlot (W s) i) (corrSix j) := by
  simp [D,Board.doubled,Board.edge,aux,corrPair,mapEdge,pairSlot]
  exact ⟨rfl,rfl⟩

theorem quad_num (s : Input) (i : Fin s.moves.length) (a b : Bool) :
    ((label s) (pairSlot (W s) i (a,b))).val = port s (if a then s.moves.length+i.val else i.val) b.toNat := by
  change ((label s) (clean (copy a i) b)).val=_
  rw [clean_port]
  cases a <;> rfl

theorem cleanup_serialized (s : Input) (i : Fin s.moves.length) :
    (List.finRange 6).map (fun j => pairCode (label s) (mapEdge (pairSlot (W s) i) (corrSix j)))=cleanupMoves s i.val := by
  rw [←List.ofFn_eq_map]
  let f := fun p => pairCode (label s) (mapEdge (pairSlot (W s) i) p)
  change List.ofFn (f ∘ corrSix)=_
  rw [←List.map_ofFn,corrSix_list]
  simp [f,correctionEdges,cleanupMoves,pairCode,mapEdge,quad_num]

theorem numeric_moves (s : Input) : (D s).raw.map (pairCode (label s))=(written s.target s.moves).2 := by
  rw [Board.raw,List.map_append,Board.stages,List.map_flatMap,Board.extras,List.map_ofFn,enumerated_grid]
  change _ = (List.range (K s)).flatMap (layerMoves s) ++ (List.range s.moves.length).flatMap (cleanupMoves s)
  simp only [Function.comp_apply,corr_index,stage_serialized,cleanup_serialized,ordered_flat]

end OrderedSwaps.Words
