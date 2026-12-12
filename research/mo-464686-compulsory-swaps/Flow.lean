import Mathlib

/-! Conservation of labeled tokens in a trace of compulsory swaps.
The layer construction and saturation argument are due to @flash631. -/
namespace OrderedSwaps
variable {V : Type} [DecidableEq V]

structure Event (V : Type) where
  left : V
  right : V
  initialLeft : V
  initialRight : V
  deriving DecidableEq

def step (s : V → V) (e : V × V) : V → V := s ∘ Equiv.swap e.1 e.2

def trace (s : V → V) : List (V × V) → List (Event V)
  | [] => []
  | (a,b)::xs => ⟨a,b,s a,s b⟩ :: trace (step s (a,b)) xs

def run (s : V → V) (xs : List (V × V)) := xs.foldl step s

def Event.edge (e : Event V) : V × V := (e.left,e.right)

theorem trace_edges (s : V → V) (xs : List (V × V)) :
    (trace s xs).map Event.edge = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => cases e; simp [trace,Event.edge,ih]

def Event.flux (region mark : V → ℤ) (e : Event V) : ℤ :=
  (region e.right - region e.left) * (mark e.initialLeft - mark e.initialRight)

def stock [Fintype V] (region mark : V → ℤ) (s : V → V) : ℤ :=
  ∑ v, region v * mark (s v)

theorem stock_step [Fintype V] (region mark : V → ℤ) (s : V → V) (a b : V) :
    stock region mark (step s (a,b)) - stock region mark s =
      Event.flux region mark ⟨a,b,s a,s b⟩ := by
  classical
  by_cases hab : a=b
  · subst b; simp [stock,step,Event.flux]
  rw [stock,stock,← Finset.sum_sub_distrib]
  have point (v : V) :
      region v * mark (step s (a,b) v) - region v * mark (s v) =
      (if v=a then region a * (mark (s b)-mark (s a)) else 0) +
      (if v=b then region b * (mark (s a)-mark (s b)) else 0) := by
    by_cases ha : v=a
    · subst v; simp [step,hab]; ring
    by_cases hb : v=b
    · subst v; simp [step,Ne.symm hab]; ring
    simp [step,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  simp [Event.flux]
  ring

theorem flux_sum [Fintype V] (region mark : V → ℤ) (s : V → V) (xs : List (V × V)) :
    ((trace s xs).map (Event.flux region mark)).sum =
      stock region mark (run s xs) - stock region mark s := by
  induction xs generalizing s with
  | nil => simp [trace,run]
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    simp only [trace,List.map_cons,List.sum_cons,run,List.foldl_cons]
    rw [ih,←stock_step]
    simp only [run]
    omega

theorem pointwise_of_sum_eq {E : Type} (xs : List E) (f g : E → ℤ)
    (le : ∀ e ∈ xs, f e ≤ g e) (eq : (xs.map f).sum = (xs.map g).sum) :
    ∀ e ∈ xs, f e = g e := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have rest : ∀ e ∈ xs, f e ≤ g e := fun _ h => le _ (List.mem_cons_of_mem _ h)
    have ha := le a List.mem_cons_self
    have hsum : (xs.map f).sum ≤ (xs.map g).sum := by
      clear eq ih ha le
      induction xs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (rest b List.mem_cons_self) (ih (fun _ h => rest _ (List.mem_cons_of_mem _ h)))
    simp only [List.map_cons,List.sum_cons] at eq
    have he : f a=g a := by omega
    intro e h
    rcases List.mem_cons.mp h with rfl|hm
    · exact he
    exact ih rest (by omega) _ hm

end OrderedSwaps
