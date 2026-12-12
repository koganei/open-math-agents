import ThreeLayout
namespace OrderedSwaps.Words
open OrderedSwaps.Network OrderedSwaps.Cost OMA.S_mo_464686

theorem old3 (s : Input) (i : Fin (K s)) (j : Fin (W s)) :
    (num s (finish3 s (Sum.inl (reg i.castSucc j)))).val=(plan s).prev i.val j.val := by
  change (num s (load3 ((G3 s).crossGoal _ (reg i.castSucc j)))).val=_
  rw [cross_reg,goal_early,Layout.prev,plan_at]
  have h : load3 (reg i.succ j) = mid i j := load_next i j
  by_cases ha:j=(G3 s).a i
  · subst j; simp [yc]
  by_cases hb:j=(G3 s).b i
  · subst j; simp [ha,mt Fin.ext ha,yc]
  simp [ha,hb,mt Fin.ext ha,mt Fin.ext hb,h,ym]

theorem end3 (s : Input) (j : Fin (W s)) :
    (num s (finish3 s (Sum.inl (reg (Fin.last _) j)))).val=((samePermutation s.tgt) j).val := by
  change (num s (load3 ((G3 s).crossGoal _ (reg (Fin.last _) j)))).val=_
  rw [cross_reg,goal_last,load_first,yr]
  simp [Layout.pos]

theorem ports3 (s : Input) (i : Fin (K s)) :
    [(num s (finish3 s (Sum.inl (clean i false)))).val,
     (num s (finish3 s (Sum.inl (clean i true)))).val]=(plan s).atPort i.val := by
  change [(num s (load3 ((G3 s).crossGoal (samePermutation s.tgt) (clean i false)))).val,
    (num s (load3 ((G3 s).crossGoal (samePermutation s.tgt) (clean i true)))).val]=_
  rw [cross_clean,cross_clean,Layout.atPort,other_at,plan_at]
  exact congrArg₂ List.cons (ym s _ _) (congrArg (fun x => [x]) (ym s _ _))

theorem delay3 (s : Input) (i : Fin (K s)) (j : Fin (W s)) :
    (num s (finish3 s (mid i j))).val=(plan s).pos (i.val+1) j.val := yr s i.succ j

theorem target3_eq (s : Input) :
    table (num s) (finish3 s)=(plan s).target3 := by
  change List.ofFn ((fun v => (num s (finish3 s v)).val) ∘ (address (K s) (W s)).symm)=_
  rw [enum3,enumerate_slots,Layout.target3]
  unfold Layout.line Layout.atMiddle
  simp only [Function.comp_apply,old3,end3,ports3,delay3]
  have final : (plan s).last ++ (plan s).last.map ((plan s).n+·)=
      List.ofFn (fun j => ((samePermutation s.tgt) j).val) := by
    rw [final_array,plan,Layout.last_eq]; rfl
  rw [final,List.ofFn_eq_map]
  change _ = (List.range (K s)).flatMap (fun i => (List.range (W s)).map ((plan s).prev i)) ++ _ ++
    (List.range (K s)).flatMap (plan s).atPort ++
    (List.range (K s)).flatMap (fun i => (List.range (W s)).map ((plan s).pos (i+1)))
  simp only [ordered_flat,ordered_map]

theorem stage3_eq (s : Input) (i : Fin (K s)) :
    ((G3 s).stage3 i false).map (pairCode (num s))=(plan s).layer3 i.val := by
  simp only [Layout.layer3,Layout.first,Layout.second,Layout.a,Layout.b,plan_at,
    Board.stage3,Board.pick,Bool.false_eq_true,ite_false,firstLinks,lastLinks,
    Board.spurs,Board.bar,matched,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,top,bot,up,down,port3,pairCode,ym,yr,yc,Board.wire,ite_true,Fin.val_succ,
    Fin.val_castSucc,ordered_map]
  rfl

theorem aux3_eq (s : Input) (i : Fin s.moves.length) :
    (List.finRange 4).map (fun j =>
      pairCode (num s) ((G3 s).edge3 (.inr (aux (finProdFinEquiv (i,j)))))) =
      (plan s).ring4 i.val := by
  have one (j : Fin 4) :
      (G3 s).edge3 (.inr (aux (finProdFinEquiv (i,j)))) =
      mapEdge (outsideEmb (K s) (W s)) (mapEdge (pairSlot (W s) i) (cycleAt j)) := by
    simp [G3,Board.twins,Board.edge3,aux,cyclePair,mapEdge,pairSlot,outsideEmb]
    exact ⟨rfl,rfl⟩
  have quad (a b : Bool) :
      (num s (outsideEmb (K s) (W s) (pairSlot (W s) i (a,b)))).val =
      (plan s).port (if a then (plan s).m+i.val else i.val) b.toNat := by
    change (num s (.inl (clean (copy a i) b))).val=_
    rw [yc]
    cases a <;> rfl
  simp_rw [one]
  rw [←List.ofFn_eq_map]
  let f := fun p => pairCode (num s) (mapEdge (outsideEmb (K s) (W s)) (mapEdge (pairSlot (W s) i) p))
  change List.ofFn (f ∘ cycleAt)=_
  rw [←List.map_ofFn,cycleAt_list]
  simp [f,cycleEdges,pairCode,mapEdge,quad,Layout.ring4]

theorem moves3_eq (s : Input) :
    (G3 s).raw3.map (pairCode (num s))=(plan s).moves3 := by
  rw [Board.raw3,List.map_append,Board.stages3,List.map_flatMap,Board.extras3,List.map_ofFn,enumerated_grid]
  change _ = (List.range (K s)).flatMap (plan s).layer3 ++ (List.range s.moves.length).flatMap (plan s).ring4
  simp only [Function.comp_apply,stage3_eq,aux3_eq,ordered_flat]

theorem correct3 (s : Input) :
    optionalReach s.target s.moves ↔ swapLanguage (encodeInstance (plan s).target3 (plan s).moves3) := by
  rw [←target3_eq,←moves3_eq,compiled_iff _ _ (cross_bij _ _),source_typed]
  exact typed3 _ _

end OrderedSwaps.Words
