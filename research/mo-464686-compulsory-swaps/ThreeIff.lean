import ThreeCycle
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def outsideEmb (m n : ℕ) : Slot m n ↪ Cell m n := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
theorem expanded_run (s : Slot m n → Slot m n) (xs : List (Slot m n × Slot m n)) :
    run (expand3 s) (xs.map (mapEdge (outsideEmb m n))) = expand3 (run s xs) := by
  funext v
  rcases v with v|⟨i,j⟩
  · change run _ _ (outsideEmb m n v)=_
    rw [run_embed]
    have h := congrFun (run_comp s id xs) v
    rw [Function.comp_id] at h
    exact congrArg load3 h.symm
  exact run_outside _ _ _ _ (fun _ => Sum.inr_ne_inl)

theorem no_bot (v : Slot m n) (i : Fin m) (j : Fin n) : load3 v ≠ bot i j := by
  rcases v with ⟨k,l⟩|⟨k,b⟩
  · induction k using Fin.cases with
    | zero => simp [load3,reg,bot,down,Fin.ext_iff]
    | succ => simp [load3,reg,mid,bot]
  exact fun h => Sum.inr_ne_inl (Sum.inl.inj h)

theorem expand_bij (s : Slot m n → Slot m n) (e : Function.Bijective s) : Function.Bijective (expand3 s) := by
  apply Finite.injective_iff_bijective.mp
  have inj : Function.Injective (@load3 m n) := Function.LeftInverse.injective token_load
  rintro (v|⟨i,j⟩) (w|⟨k,l⟩) h
  · exact congrArg Sum.inl (e.1 (inj h))
  · exact (no_bot (s v) k l h).elim
  · exact (no_bot (s w) i j h.symm).elim
  · simpa [expand3,bot,down] using h

theorem cross_bij (B : Board (m+m) n u) (π : Equiv.Perm (Fin n)) :
    Function.Bijective (expand3 (B.crossGoal π)) := by
  have h := goal_perm B π (fun _ => false)
  exact expand_bij _ (Function.Bijective.comp ⟨h.1.injective,h.2.surjective⟩ (relocate n).bijective)

theorem cross_route (B : Board (m+m) n u) (π : Equiv.Perm (Fin n))
    (R : Routing B id (B.crossGoal π)) : DataRoute R data := by
  have filled : stock cleanup B.marked (B.crossGoal π) - stock cleanup B.marked id = 2*((m+m:ℕ):ℤ) := by
    simp [cleanup_stock]; ring
  have noData : stock cleanup data (B.crossGoal π) = stock cleanup (@data (m+m) n) id := by simp [cleanup_stock]
  have free := bridges_free R data B.marked data_binary (marked_binary B) (disjoint_marks B) filled noData
  have delivered (c : Fin (m+m)) : stock (upper c) data (B.crossGoal π) - stock (upper c) (@data (m+m) n) id = (n:ℤ) := by
    rw [threshold_stock c (Fin.last _) _ (fun k j => by simp [goal_data]),threshold_stock c 0 id (fun k j => data_reg k j)]
    simp [c.isLt]
  refine ⟨free,forwards R data data_binary free delivered,fun j => data_initial j,?_,?_,?_⟩
  · intro j; simp
  · intro k j h; simp [ind,h]
  · intro k j h; simp [goal_data,ind,h]

theorem cross_extract (B : Board (m+m) n u) (π : Equiv.Perm (Fin n))
    (R : Routing B id (B.crossGoal π)) : B.optional π := by
  classical
  have d := cross_route B π R
  let use (i : Fin (m+m)) := decide (R.after i.castSucc ≠ R.before i.castSucc)
  have one (i : Fin (m+m)) : R.before i.succ = B.choose use (R.before i.castSucc) i := by
    have boundary : R.before i.succ=R.after i.castSucc := by simp
    rw [boundary]
    by_cases skip : R.after i.castSucc=R.before i.castSucc
    · have no : use i=false := decide_eq_false (not_ne_iff.mpr skip)
      simpa only [Board.choose,no,Bool.false_eq_true,if_false] using skip
    have yes : use i=true := decide_eq_true skip
    simpa only [Board.choose,yes,if_true] using (switch_or_skip d i).resolve_left skip
  have walk := fold_steps R.before (B.choose use) one
  rw [final_wires d,before_zero,after_last] at walk
  change (List.finRange (m+m)).foldl (B.choose use) (reg 0 ∘ id) = _ at walk
  rw [map_schedule] at walk
  refine ⟨use,?_⟩
  funext j
  have e := congrFun walk j
  change reg 0 (List.foldl (B.choose use) id (List.finRange (m+m)) j) = B.goal π (fun _ => false) (reg (Fin.last (m+m)) j) at e
  rw [goal_last] at e
  simpa [reg] using e

theorem typed3 (G : Board m n u) (π : Equiv.Perm (Fin n)) :
    G.optional π ↔ ∃ xs, xs.Perm G.twins.raw3 ∧
      run id xs = expand3 (G.twins.crossGoal (samePermutation π)) := by
  constructor
  · rintro ⟨use,reach⟩
    let active := G.twins.stages3 (dupUse use)
    let finish := (cycles3 (n+n) use (List.finRange m)).map (mapEdge (outsideEmb (m+m) (n+n)))
    have per : finish.Perm G.twins.extras3 := by
      have p := (cycles3_legal G use).map (mapEdge (outsideEmb (m+m) (n+n)))
      rw [Board.extras,List.map_ofFn] at p
      exact p
    refine ⟨active++finish,?_,?_⟩
    · exact ((List.Perm.refl active).append per).trans
        ((inventory3 G.twins (dupUse use)).trans (inventory3 G.twins (fun _ => false)).symm)
    rw [run_append]
    unfold active finish
    rw [run_stages3 G.twins (samePermutation π) _ (duplicates_reach G π use reach),expanded_run,cycled]
  · rintro ⟨xs,perm,fin⟩
    obtain ⟨r⟩ := compress G.twins _ _ (perm.trans (inventory3 G.twins (fun _ => false))) fin
    exact duplicates_reflect G π (cross_extract G.twins _ r)
end OrderedSwaps.Network
