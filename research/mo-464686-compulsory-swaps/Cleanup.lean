import OptionalCopies
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def corrections (n : ℕ) (use : Fin m → Bool) (xs : List (Fin m)) :=
  xs.flatMap (fun i => (correctionEdges (!(use i))).map (mapEdge (pairSlot n i)))

theorem slot_group_inj {i j : Fin m} {p q : Quad} (h : pairSlot n i p=pairSlot n j q) : i=j := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change (Sum.inr (pairClean i (a,b)) : Slot _ n)=Sum.inr (pairClean j (c,d)) at h
  exact (copy_eq _ _ _ _ |>.mp (congrArg Prod.fst (Sum.inr.inj h))).2

theorem groups_fixed (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (xs : List (Fin m))
    (v : Slot (m+m) n) (outside : ∀ i ∈ xs, ∀ z, v≠pairSlot n i z) :
    run s (corrections n use xs) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨outside _ hi _,outside _ hi _⟩

theorem grouped_action (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (i : Fin m) (q : Quad) :
    run s (corrections n use (List.finRange m)) (pairSlot n i q) =
      s (pairSlot n i (q.1,q.2 ^^ !(use i))) := by
  obtain ⟨ps,qs,eq⟩ := List.append_of_mem (List.mem_finRange i)
  have unique := List.nodup_finRange m
  rw [eq] at unique
  have pr := List.nodup_append.mp unique
  have pi : i∉ps := fun h => pr.2.2 _ h _ List.mem_cons_self rfl
  have qi : i∉qs := (List.nodup_cons.mp pr.2.1).1
  have fixed (xs : List (Fin m)) (h : i∉xs) (z : Quad) (state : Slot (m+m) n → Slot (m+m) n) :
      run state (corrections n use xs) (pairSlot n i z) = state (pairSlot n i z) :=
    groups_fixed _ _ _ _ fun j hj t e => h (slot_group_inj e ▸ hj)
  rw [eq]
  change run s ((ps++i::qs).flatMap _) _ = _
  rw [List.flatMap_append,List.flatMap_cons,run_append,run_append]
  change run _ (corrections n use qs) (pairSlot n i q)=_
  rw [fixed _ qi,run_embed,correction_action]
  exact fixed _ pi _ _

theorem corrections_legal (G : Board m n u) (use : Fin m → Bool) :
    (corrections (n+n) use (List.finRange m)).Perm G.doubled.extras := by
  apply equal_inventory
  intro f
  rw [corrections,weigh_flat,weigh_finRange,Board.extras,weigh_ofFn]
  have per (i : Fin m) : weigh f ((correctionEdges (!(use i))).map (mapEdge (pairSlot (n+n) i))) =
      ∑ j : Fin 6, f (mapEdge (pairSlot (n+n) i) (corrSix j)) := by
    rw [weigh_map]
    have e := ((correction_perm (!(use i))).map (f ∘ mapEdge (pairSlot (n+n) i))).sum_eq
    change weigh _ _ = weigh _ _ at e
    rw [e,←corrSix_list,weigh_ofFn]
    rfl
  simp_rw [per]
  let F (p : Fin m × Fin 6) := f (mapEdge (pairSlot (n+n) p.1) (corrSix p.2))
  change (∑ i, ∑ j, F (i,j)) = ∑ r : Fin (m*6), F (finProdFinEquiv.symm r)
  rw [←Fintype.sum_prod_type]
  exact (Equiv.sum_comp finProdFinEquiv.symm F).symm

theorem corrected (G : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool) :
    run (G.doubled.goal (samePermutation π) (fun i => !(dupUse use i)))
      (corrections (n+n) use (List.finRange m)) = G.doubled.goal (samePermutation π) (fun _ => false) := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,b⟩
  · rw [groups_fixed _ _ _ _ (fun _ _ _ => Sum.inl_ne_inr)]
    induction k using Fin.lastCases with
    | last => change G.doubled.goal _ _ (reg (Fin.last _) j)=G.doubled.goal _ _ (reg (Fin.last _) j); simp
    | cast k => change G.doubled.goal _ _ (reg k.castSucc j)=G.doubled.goal _ _ (reg k.castSucc j); simp
  obtain ⟨⟨t,i⟩,rfl⟩ := (half m).surjective i
  change run _ _ (pairSlot (n+n) i (t,b)) = G.doubled.goal _ _ (clean (copy t i) b)
  rw [grouped_action]
  change G.doubled.goal _ _ (clean (copy t i) (b ^^ !(use i))) = _
  simp only [goal_clean,dupUse_copy,Bool.xor_false,Bool.xor_assoc,Bool.xor_self]

/-- Doubling the optional source gives an unconditional exact reduction. Each
stage only needs a local correction on its two copies, with six compulsory swaps.
The target cleanup labels are fixed independently of a source witness. -/
theorem typed_reduction (G : Board m n u) (π : Equiv.Perm (Fin n)) :
    G.optional π ↔ ∃ xs, xs.Perm G.doubled.raw ∧
      run id xs = G.doubled.goal (samePermutation π) (fun _ => false) := by
  constructor
  · rintro ⟨use,reach⟩
    let active := G.doubled.stages (dupUse use)
    let cleanupWord := corrections (n+n) use (List.finRange m)
    refine ⟨active++cleanupWord,?_,?_⟩
    · exact ((List.Perm.refl active).append (corrections_legal G use)).trans
        ((stage_inventory G.doubled (dupUse use)).trans (stage_inventory G.doubled (fun _ => false)).symm)
    rw [run_append]
    change run (run id (G.doubled.stages (dupUse use))) _ = _
    rw [run_stages _ _ _ (duplicates_reach G π use reach)]
    exact corrected G π use
  · rintro ⟨xs,perm,fin⟩
    exact duplicates_reflect G π (extract_optional _ _ _ _ (perm.trans (stage_inventory _ _)) fin)

end OrderedSwaps.Network
