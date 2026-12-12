import ThreeEdges
namespace OrderedSwaps.Network
variable {m n u : ℕ}

/-- The four cleanup vertices form a cycle. Its two schedules exchange
the two copies, differing only by whether both pairs are reversed. -/
def cycleEdges (take : Bool) : List (Quad × Quad) :=
  let a : Quad := (false,false)
  let b : Quad := (false,true)
  let c : Quad := (true,false)
  let d : Quad := (true,true)
  if take then [(c,d),(d,a),(b,c),(a,b)] else [(d,a),(b,c),(c,d),(a,b)]

theorem cycle_perm (take : Bool) : (cycleEdges take).Perm (cycleEdges false) := by
  cases take <;> decide
theorem cycle_action (take : Bool) (v : Quad) :
    run id (cycleEdges take) v = (!v.1,v.2 ^^ take) := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> cases take <;> decide

def cycleAt (j : Fin 4) : Quad × Quad := (cycleEdges false)[j.val]'(by decide +revert)
theorem cycleAt_list : List.ofFn cycleAt=cycleEdges false := by decide
def cyclePair (v : Fin (m*4)) : Clean (m+m) × Clean (m+m) :=
  let p := finProdFinEquiv.symm v
  let e := cycleAt p.2
  (pairClean p.1 e.1,pairClean p.1 e.2)

def Board.twins (G : Board m n u) : Board (m+m) (n+n) (m*4) where
  a := G.doubled.a
  b := G.doubled.b
  distinct := G.doubled.distinct
  correction := cyclePair

def mate (i : Fin (m+m)) : Fin (m+m) :=
  let p := (half m).symm i
  copy (!p.1) p.2
@[simp] theorem mate_copy (s : Bool) (i : Fin m) : mate (copy s i)=copy (!s) i := by
  simp [mate,copy]
@[simp] theorem mate_mate (i : Fin (m+m)) : mate (mate i)=i := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (half m).surjective i
  change mate (mate (copy b j))=copy b j
  simp

def relocate (n : ℕ) : Equiv.Perm (Slot (m+m) n) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.mk mate mate mate_mate mate_mate) (Equiv.refl _))

def Board.crossGoal (B : Board (m+m) n u) (π : Equiv.Perm (Fin n)) :=
  B.goal π (fun _ => false) ∘ relocate n

@[simp] theorem cross_reg (B : Board (m+m) n u) (π : Equiv.Perm (Fin n))
    (k : Fin (m+m+1)) (j : Fin n) :
    B.crossGoal π (reg k j)=B.goal π (fun _ => false) (reg k j) := rfl
@[simp] theorem cross_clean (B : Board (m+m) n u) (π : Equiv.Perm (Fin n))
    (i : Fin (m+m)) (b : Bool) :
    B.crossGoal π (clean i b)=reg (mate i).succ (B.wire (mate i) b) := by
  change B.goal π (fun _ => false) (clean (mate i) b)=_
  simp

def cycles3 (n : ℕ) (use : Fin m → Bool) (xs : List (Fin m)) :=
  xs.flatMap (fun i => (cycleEdges (!(use i))).map (mapEdge (pairSlot n i)))

theorem cycles_fixed (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (xs : List (Fin m))
    (v : Slot (m+m) n) (outside : ∀ i ∈ xs, ∀ z, v≠pairSlot n i z) :
    run s (cycles3 n use xs) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨outside _ hi _,outside _ hi _⟩

theorem cycles_action (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (i : Fin m) (q : Quad) :
    run s (cycles3 n use (List.finRange m)) (pairSlot n i q) =
      s (pairSlot n i (!q.1,q.2 ^^ !(use i))) := by
  obtain ⟨ps,qs,eq⟩ := List.append_of_mem (List.mem_finRange i)
  have unique := List.nodup_finRange m
  rw [eq] at unique
  have pr := List.nodup_append.mp unique
  have pi : i∉ps := fun h => pr.2.2 _ h _ List.mem_cons_self rfl
  have qi : i∉qs := (List.nodup_cons.mp pr.2.1).1
  have fixed (xs : List (Fin m)) (h : i∉xs) (z : Quad) (state : Slot (m+m) n → Slot (m+m) n) :
      run state (cycles3 n use xs) (pairSlot n i z) = state (pairSlot n i z) :=
    cycles_fixed _ _ _ _ fun j hj t e => h (slot_group_inj e ▸ hj)
  rw [eq]
  change run s ((ps++i::qs).flatMap _) _ = _
  rw [List.flatMap_append,List.flatMap_cons,run_append,run_append]
  change run _ (cycles3 n use qs) (pairSlot n i q)=_
  rw [fixed _ qi,run_embed,cycle_action]
  exact fixed _ pi _ _

theorem cycles3_legal (G : Board m n u) (use : Fin m → Bool) :
    (cycles3 (n+n) use (List.finRange m)).Perm G.twins.extras := by
  apply equal_inventory
  intro f
  rw [cycles3,weigh_flat,weigh_finRange,Board.extras,weigh_ofFn]
  have per (i : Fin m) : weigh f ((cycleEdges (!(use i))).map (mapEdge (pairSlot (n+n) i))) =
      ∑ j : Fin 4, f (mapEdge (pairSlot (n+n) i) (cycleAt j)) := by
    rw [weigh_map]
    have e := ((cycle_perm (!(use i))).map (f ∘ mapEdge (pairSlot (n+n) i))).sum_eq
    change weigh _ _ = weigh _ _ at e
    rw [e,←cycleAt_list,weigh_ofFn]
    rfl
  simp_rw [per]
  let F (p : Fin m × Fin 4) := f (mapEdge (pairSlot (n+n) p.1) (cycleAt p.2))
  change (∑ i, ∑ j, F (i,j)) = ∑ r : Fin (m*4), F (finProdFinEquiv.symm r)
  rw [←Fintype.sum_prod_type]
  exact (Equiv.sum_comp finProdFinEquiv.symm F).symm

theorem cycled (G : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool) :
    run (G.twins.goal (samePermutation π) (fun i => !(dupUse use i)))
      (cycles3 (n+n) use (List.finRange m)) = G.twins.crossGoal (samePermutation π) := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,b⟩
  · rw [cycles_fixed _ _ _ _ (fun _ _ _ => Sum.inl_ne_inr)]
    induction k using Fin.lastCases with
    | last => change G.twins.goal _ _ (reg (Fin.last _) j)=G.twins.crossGoal _ (reg (Fin.last _) j); simp
    | cast k => change G.twins.goal _ _ (reg k.castSucc j)=G.twins.crossGoal _ (reg k.castSucc j); simp
  obtain ⟨⟨t,i⟩,rfl⟩ := (half m).surjective i
  change run _ _ (pairSlot (n+n) i (t,b)) = G.twins.crossGoal _ (clean (copy t i) b)
  rw [cycles_action]
  change G.twins.goal _ _ (clean (copy (!t) i) (b ^^ !(use i))) = _
  simp only [cross_clean,mate_copy,goal_clean,dupUse_copy,Bool.xor_false,Bool.xor_assoc,Bool.xor_self]

end OrderedSwaps.Network
