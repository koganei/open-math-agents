import BlockSwitches
import OMAStatements.S_mo_464686

/-! The numbered-wire and table lemmas are shared with the compulsory-swap
correctness proof. Here the witnesses are fixed-order subsequences. -/
namespace OrderedSwaps.Numbered
open OMA.S_mo_464686 OrderedSwaps.Blocks
variable {V : Type} [DecidableEq V]
def step (s : V → V) (e : V × V) : V → V := s ∘ Equiv.swap e.1 e.2

def run (s : V → V) (xs : List (V × V)) := xs.foldl step s

@[simp] theorem run_nil (s : V → V) : run s [] = s := rfl
@[simp] theorem run_cons (s : V → V) (e : V × V) (xs : List (V × V)) :
    run s (e::xs) = run (step s e) xs := rfl
theorem run_append (s : V → V) (xs ys : List (V × V)) :
    run s (xs++ys) = run (run s xs) ys := List.foldl_append
@[simp] theorem step_left (s : V → V) (a b : V) : step s (a,b) a = s b := by simp [step]
@[simp] theorem step_right (s : V → V) (a b : V) : step s (a,b) b = s a := by simp [step]
theorem step_fixed (s : V → V) {a b v : V} (ha : v≠a) (hb : v≠b) : step s (a,b) v = s v := by
  simp [step,Equiv.swap_apply_of_ne_of_ne ha hb]
end OrderedSwaps.Numbered

namespace OrderedSwaps.Numbered
open OMA.S_mo_464686 OrderedSwaps.Blocks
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

theorem run_action (s : V → V) (xs : List (Move V)) : run s xs = s ∘ action xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons,ih]
    rfl

def optional (t : List ℕ) (raw : List (ℕ × ℕ)) :=
  ∃ xs : List (ℕ × ℕ),xs.Sublist raw ∧ xs.foldl applySwap (List.range t.length)=t

theorem optional_table (e : V ≃ Fin N) (p : Equiv.Perm V) (ps : List (Move V)) :
    optional (table e p) (ps.map (pairCode e)) ↔ ∃ xs : List (Move V),xs.Sublist ps ∧ action xs=p := by
  unfold optional
  rw [table_length,←table_id e]
  constructor
  · rintro ⟨xs,h,done_⟩
    obtain ⟨ys,sub,rfl⟩ := List.sublist_map_iff.mp h
    refine ⟨ys,sub,?_⟩
    rw [table_fold,run_action] at done_
    exact Equiv.ext (congrFun (table_inj e done_))
  · rintro ⟨xs,h,act⟩
    refine ⟨xs.map (pairCode e),h.map _,?_⟩
    rw [table_fold,run_action,act]
    rfl

def all (e : V ≃ Fin N) := (List.finRange N).map e.symm
omit [DecidableEq V] in
theorem full (e : V ≃ Fin N) (x : V) : x∈all e := List.mem_map.mpr ⟨e x,List.mem_finRange _,e.symm_apply_apply x⟩
omit [DecidableEq V] in
theorem all_numbers (e : V ≃ Fin N) : (all e).map (fun x => (e x).val)=List.range N := by
  simp [all,List.map_map,Function.comp_def]
end OrderedSwaps.Numbered
