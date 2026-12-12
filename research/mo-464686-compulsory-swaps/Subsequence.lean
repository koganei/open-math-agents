import RawSource
namespace OrderedSwaps.Words
open OMA.S_mo_464686 Network
variable {I : Type} [DecidableEq I]

theorem filter_to_sublist {xs ys : List I} (h : ys.Sublist xs) (unique : xs.Nodup) :
    xs.filter (fun i => decide (i∈ys))=ys := by
  induction h with
  | slnil => rfl
  | @cons l r x sub ih =>
    have xr := (List.nodup_cons.mp unique).1
    have xl : x∉l := fun hh => xr (sub.subset hh)
    simpa [List.filter_cons,xl] using ih (List.nodup_cons.mp unique).2
  | @cons_cons l r x sub ih =>
    have xr := (List.nodup_cons.mp unique).1
    simp only [List.filter_cons,List.mem_cons_self,decide_true,ite_true,List.cons.injEq,true_and]
    calc
      _ = r.filter (fun i => decide (i∈l)) := by
        apply List.filter_congr
        intro y hy
        have ne : y≠x := fun eq => xr (eq ▸ hy)
        simp [ne]
      _ = _ := ih (List.nodup_cons.mp unique).2

def optionalReach (t : List ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t

def source (w : Word) : Prop := ∃ t ps, w=encodeInstance t ps ∧ WellFormed t ps ∧
  (∀ p ∈ ps, p.1≠p.2) ∧ optionalReach t ps

theorem moves_eq (s : Input) :
    (List.finRange s.moves.length).map (fun i => ((s.board.a i).val,(s.board.b i).val)) = s.moves := by
  rw [←List.ofFn_eq_map]
  simp [Input.board]

theorem target_eq (s : Input) : table (Equiv.refl _) s.tgt=s.target := by
  simp [table,Input.tgt]

theorem optional_fold (s : Input) (use : Fin s.moves.length → Bool) (xs : List (Fin s.moves.length))
    (r : Fin s.target.length → Fin s.target.length) :
    (((xs.filter use).map fun i => ((s.board.a i).val,(s.board.b i).val)).foldl applySwap (table (Equiv.refl _) r))
      = table (Equiv.refl _) (xs.foldl (s.board.choose use) r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih =>
    cases cut:use i
    · simp [cut,Board.choose,ih]
    simp only [List.filter_cons,cut,if_true,List.map_cons,List.foldl_cons]
    change List.foldl applySwap (applySwap (table (Equiv.refl _) r) (pairCode (Equiv.refl _) (s.board.a i,s.board.b i))) _ = _
    rw [table_step,ih]
    simp [Board.choose,cut,step]

theorem source_typed (s : Input) : optionalReach s.target s.moves ↔ s.board.optional s.tgt := by
  constructor
  · rintro ⟨order,sub,fin⟩
    rw [←moves_eq s,List.sublist_map_iff] at sub
    obtain ⟨ys,sy,rfl⟩ := sub
    let use (i : Fin s.moves.length) := decide (i∈ys)
    have fil : (List.finRange s.moves.length).filter use=ys := filter_to_sublist sy (List.nodup_finRange _)
    refine ⟨use,table_inj (Equiv.refl _) ?_⟩
    rw [←optional_fold,fil,table_id,target_eq]
    exact fin
  · rintro ⟨use,reach⟩
    let js := (List.finRange s.moves.length).filter use
    refine ⟨js.map (fun i => ((s.board.a i).val,(s.board.b i).val)),?_,?_⟩
    · conv_rhs => rw [←moves_eq s]
      exact List.filter_sublist.map _
    rw [←table_id (Equiv.refl (Fin s.target.length))]
    exact (optional_fold _ _ _ _).trans (by rw [reach,target_eq])

theorem source_exact (w : Word) : source w ↔ optionalLanguage w := by
  constructor
  · rintro ⟨t,ps,rfl,⟨perm,legal⟩,ne,reach⟩
    let s : Input := ⟨t,ps,perm,fun p h => ⟨(legal p h).1,(legal p h).2,ne p h⟩⟩
    exact ⟨s,parse_valid s,(source_typed s).mp reach⟩
  · rintro ⟨s,h,reach⟩
    exact ⟨s.target,s.moves,(parse_roundtrip _ _ h).symm,⟨s.perm,fun p hp => ⟨(s.legal p hp).1,(s.legal p hp).2.1⟩⟩,
      fun p hp => (s.legal p hp).2.2,(source_typed s).mpr reach⟩

theorem arbitrary_word (w : Word) : source w ↔ swapLanguage (compile w) :=
  (source_exact w).trans (compile_exact w)

end OrderedSwaps.Words
