import NumberNetworks
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Ports OrderedSwaps.Numbered OrderedSwaps.Blocks

theorem band_ne (w : Word) (k : ℕ) (p : ℕ × ℕ) (h : p∈band w k) : p.1≠p.2 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact (of_decide_eq_true (List.mem_filter.mp hy).2).1

theorem target_list {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) :
    (List.range (stubs (encode n T))).map (targetAt (encode n T))=
      table finProdFinEquiv (wirePerm (family T reg ok true) (family T reg ok false) (fun _ => Equiv.refl _)) := by
  rw [show stubs (encode n T)=n*n by simp [stubs,dimension_eq],←all_numbers (@finProdFinEquiv n n)]
  simp only [List.map_map,Function.comp_def,target_at T reg ok]
  simp only [all,table,List.ofFn_eq_map,List.map_map,Function.comp_def]

theorem correct {n} (T : Grid n) (reg : cubic T) :
    ∃ t ps,write (encode n T)=encodeInstance t ps ∧ WellFormed t ps ∧
      (∀ p∈ps,p.1≠p.2) ∧ (possible T ↔ optional t ps) := by
  by_cases ok : allRows (encode n T)=true
  · let e := @finProdFinEquiv n n
    let p := family T reg ok true
    let q := family T reg ok false
    let prog := program (all e) (p.bucket fun x => (pins T x).isNone) (q.bucket fun _ => true) q.color
    let σ := wirePerm p q (fun _ => Equiv.refl _)
    refine ⟨table e σ,prog.map (pairCode e),?_,table_valid e σ σ.bijective prog,?_,?_⟩
    · have act : prog.map (pairCode e)=_ := bands T reg ok
      rw [write,output,if_pos ok,act]
      exact congrArg (fun t => encodeInstance t _) (target_list T reg ok)
    · have act : prog.map (pairCode e)=_ := bands T reg ok
      rw [act]
      intro a h
      rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact band_ne _ _ _ h
        · exact band_ne _ _ _ h
      · exact band_ne _ _ _ h
    · rw [optional_table]
      exact (grid_iff T reg ok).trans (program_iff (all e) (full e) p q _ (seed_ok T reg ok)).symm
  · refine ⟨[1,0],[],by simp [write,output,ok],⟨?_,by simp⟩,by simp,?_⟩
    · exact List.Perm.swap 0 1 []
    · have no : ¬possible T := fun h => ok (success T reg h)
      simp [no,Numbered.optional,show List.range 2=[0,1] from rfl]
end OrderedSwaps.Table
