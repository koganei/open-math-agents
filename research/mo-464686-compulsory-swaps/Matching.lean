import Sound
namespace OrderedSwaps
variable {V : Type} [DecidableEq V]
@[simp] theorem run_nil (s : V → V) : run s [] = s := rfl
@[simp] theorem run_cons (s : V → V) (e : V × V) (xs : List (V × V)) :
    run s (e::xs) = run (step s e) xs := rfl
theorem run_append (s : V → V) (xs ys : List (V × V)) :
    run s (xs++ys) = run (run s xs) ys := List.foldl_append
@[simp] theorem step_left (s : V → V) (a b : V) : step s (a,b) a = s b := by simp [step]
@[simp] theorem step_right (s : V → V) (a b : V) : step s (a,b) b = s a := by simp [step]
theorem step_fixed (s : V → V) {a b v : V} (ha : v≠a) (hb : v≠b) : step s (a,b) v = s v := by
  simp [step,Equiv.swap_apply_of_ne_of_ne ha hb]
theorem run_fixed (s : V → V) (xs : List (V × V)) (v : V)
    (all : ∀ p ∈ xs, v≠p.1 ∧ v≠p.2) : run s xs v=s v := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    rw [run_cons,ih _ (fun p h => all _ (List.mem_cons_of_mem _ h))]
    exact step_fixed _ (all _ List.mem_cons_self).1 (all _ List.mem_cons_self).2

variable {I : Type}
def matched (a b : I → V) (js : List I) := js.map (fun j => (a j,b j))

theorem matched_left (s : V → V) {a b : I → V} (ha : Function.Injective a)
    (hb : Function.Injective b) (dis : ∀ i j, a i≠b j) (js : List I) (unique : js.Nodup)
    (j : I) (mem : j∈js) : run s (matched a b js) (a j) = s (b j) := by
  obtain ⟨ps,qs,eq⟩ := List.append_of_mem mem
  subst js
  have pr := (List.nodup_append.mp unique)
  have pj : j∉ps := fun hj => pr.2.2 _ hj _ List.mem_cons_self rfl
  have qj : j∉qs := (List.nodup_cons.mp pr.2.1).1
  simp only [matched,List.map_append,List.map_cons,run_append,run_cons]
  rw [run_fixed _ _ _ (by
    intro p h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨fun e => qj ((ha e).symm ▸ hi),dis j i⟩)]
  rw [step_left]
  apply run_fixed
  intro p h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨Ne.symm (dis i j),fun e => pj ((hb e).symm ▸ hi)⟩

theorem matched_symm (s : V → V) (a b : I → V) (js : List I) :
    run s (matched a b js) = run s (matched b a js) := by
  induction js generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [matched,List.map_cons,run_cons]
    change run (step s (a i,b i)) (matched a b is) = run (step s (b i,a i)) (matched b a is)
    rw [ih]
    simp [step,Equiv.swap_comm (a i) (b i)]

theorem matched_right (s : V → V) {a b : I → V} (ha : Function.Injective a)
    (hb : Function.Injective b) (dis : ∀ i j, a i≠b j) (js : List I) (unique : js.Nodup)
    (j : I) (mem : j∈js) : run s (matched a b js) (b j) = s (a j) := by
  rw [matched_symm]
  exact matched_left s hb ha (fun i k => Ne.symm (dis k i)) js unique j mem

end OrderedSwaps
