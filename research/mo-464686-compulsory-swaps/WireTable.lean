import Cleanup
import ParseWords
namespace OrderedSwaps.Words
open OMA.S_mo_464686
variable {V : Type} {N : ℕ}

def table (e : V ≃ Fin N) (s : V → V) := List.ofFn fun i => (e (s (e.symm i))).val
def pairCode (e : V ≃ Fin N) (p : V × V) : ℕ × ℕ := ((e p.1).val,(e p.2).val)

@[simp] theorem table_length (e : V ≃ Fin N) (s : V → V) : (table e s).length=N := by simp [table]
theorem table_inj (e : V ≃ Fin N) : Function.Injective (table e) := by
  intro s t h
  have eq := List.ofFn_injective h
  funext v
  have atv := congrFun eq (e v)
  apply e.injective
  apply Fin.ext
  simpa using atv
theorem table_id (e : V ≃ Fin N) : table e id=List.range N := by
  apply List.ext_getElem
  · simp
  intro k h g
  simp [table]
theorem table_at (e : V ≃ Fin N) (s : V → V) (v : V) :
    (table e s)[(e v).val]? = some (e (s v)).val := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp [table]

variable [DecidableEq V]
theorem table_step (e : V ≃ Fin N) (s : V → V) (a b : V) :
    applySwap (table e s) (pairCode e (a,b))=table e (step s (a,b)) := by
  simp only [applySwap,pairCode,table_at,Option.getD_some]
  apply List.ext_getElem
  · simp
  intro k h g
  have hk : k<N := by simpa using g
  let v := e.symm ⟨k,hk⟩
  have ev : (e v).val=k := by simp [v]
  have read (s : V → V) (h' : k<(table e s).length) : (table e s)[k] = (e (s v)).val := by simp [table,v]
  rw [List.getElem_set]
  by_cases vb:v=b
  · subst b
    simp [ev,read,step_right]
  have nb : (e b).val≠k := by
    intro eq
    exact vb (e.injective (Fin.ext (ev.trans eq.symm)))
  simp only [nb,ite_false]
  rw [List.getElem_set]
  by_cases va:v=a
  · subst a
    simp [ev,read,step_left]
  have na : (e a).val≠k := by
    intro eq
    exact va (e.injective (Fin.ext (ev.trans eq.symm)))
  simp [na,read,step_fixed s va vb]

theorem table_fold (e : V ≃ Fin N) (s : V → V) (ps : List (V × V)) :
    (ps.map (pairCode e)).foldl applySwap (table e s)=table e (run s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,List.foldl_cons,table_step,run_cons,ih]

omit [DecidableEq V] in
theorem table_valid (e : V ≃ Fin N) (s : V → V) (bij : Function.Bijective s) (ps : List (V × V)) :
    WellFormed (table e s) (ps.map (pairCode e)) := by
  classical
  let σ : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.ofBijective s bij).trans e)
  constructor
  · rw [table_length,←table_id e]
    have h := (σ.map_finRange_perm).map Fin.val
    simpa [table,List.ofFn_eq_map,List.map_map,Function.comp_def,σ] using h
  intro p hp
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨by simp [pairCode],by simp [pairCode]⟩

theorem compiled_iff (e : V ≃ Fin N) (s : V → V) (bij : Function.Bijective s) (ps : List (V × V)) :
    swapLanguage (encodeInstance (table e s) (ps.map (pairCode e))) ↔
      ∃ xs, xs.Perm ps ∧ run id xs=s := by
  rw [language_encode,and_iff_right (table_valid e s bij ps)]
  constructor
  · rintro ⟨order,perm,done_⟩
    have rel := congrFun (congrFun (List.eq_map_comp_perm (pairCode e)) order) ps
    obtain ⟨xs,rfl,p⟩ := rel.symm ▸ perm
    refine ⟨xs,p,table_inj e ?_⟩
    rwa [table_length,←table_id e,table_fold] at done_
  · rintro ⟨xs,p,eq⟩
    exact ⟨xs.map (pairCode e),p.map _,by rw [table_length,←table_id e,table_fold,eq]⟩

end OrderedSwaps.Words
