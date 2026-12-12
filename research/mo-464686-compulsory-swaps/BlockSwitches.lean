import Mathlib
namespace OrderedSwaps.Blocks
variable {V G : Type} [DecidableEq V] [DecidableEq G]
abbrev Move (V : Type) := V × V

def action : List (Move V) → Equiv.Perm V
  | [] => Equiv.refl _
  | p::ps => (action ps).trans (Equiv.swap p.1 p.2)

theorem act_append (xs ys : List (Move V)) (v : V) :
    action (xs++ys) v=action xs (action ys v) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => exact congrArg (Equiv.swap p.1 p.2) ih

def row (all : List V) (g : V → G) (x : V) :=
  (all.filter (fun y => decide (x≠y ∧ g x=g y))).map (fun y => (x,y))
def network (all : List V) (g : V → G) (rows : List V) := rows.flatMap (row all g)
def keeps (g : V → G) (p : Equiv.Perm V) := ∀ x,g (p x)=g x

theorem row_mem (all : List V) (g : V → G) (x y : V) (hy : y∈all) (ne : x≠y) (same : g x=g y) :
    (x,y)∈row all g x := by simp [row,hy,ne,same]

theorem permitted (all rows : List V) (g : V → G) (p : Move V) (hp : p∈network all g rows) :
    p.1≠p.2 ∧ g p.1=g p.2 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.mem_filter.mp hy).2

omit [DecidableEq G] in
theorem swap_keeps (g : V → G) (a b : V) (h : g a=g b) : keeps g (Equiv.swap a b) := by
  intro x
  by_cases ha:x=a
  · subst x; simpa using h.symm
  by_cases hb:x=b
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq G] in
theorem action_keeps (g : V → G) (xs : List (Move V)) (ok : ∀ p∈xs,g p.1=g p.2) : keeps g (action xs) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons p xs ih =>
    intro v
    exact (swap_keeps g _ _ (ok p (by simp)) (action xs v)).trans
      (ih (fun q h => ok q (List.mem_cons_of_mem _ h)) v)

theorem realize (all : List V) (full : ∀ z,z∈all) (g : V → G) (rows : List V) (p : Equiv.Perm V)
    (hp : keeps g p) (fixed : ∀ z,z∉rows → p z=z) :
    ∃ xs : List (Move V),xs.Sublist (network all g rows) ∧ action xs=p := by
  induction rows generalizing p with
  | nil => exact ⟨[],List.Sublist.refl _,Equiv.ext fun z => (fixed z (by simp)).symm⟩
  | cons x tail ih =>
    by_cases hx:p x=x
    · have prev : ∀ z,z∉tail → p z=z := by
        intro z hz
        by_cases eq:z=x
        · simpa [eq] using hx
        exact fixed z (by simp [eq,hz])
      obtain ⟨xs,sub,act⟩ := ih p hp prev
      exact ⟨xs,List.sublist_append_of_sublist_right sub,act⟩
    let s := Equiv.swap x (p x)
    let q := p.trans s
    have stable := swap_keeps g x (p x) (hp x).symm
    have pres : keeps g q := fun z => (stable (p z)).trans (hp z)
    have prev : ∀ z,z∉tail → q z=z := by
      intro z hz
      by_cases eq:z=x
      · subst z; simp [q,s]
      have unchanged := fixed z (by simp [eq,hz])
      have other : z≠p x := fun same => eq (p.injective (unchanged.trans same))
      simp [q,s,unchanged,Equiv.swap_apply_of_ne_of_ne eq other]
    obtain ⟨xs,sub,act⟩ := ih q pres prev
    have first : [(x,p x)].Sublist (row all g x) :=
      List.singleton_sublist.mpr (row_mem all g x (p x) (full _) (Ne.symm hx) (hp x).symm)
    refine ⟨(x,p x)::xs,first.append sub,?_⟩
    apply Equiv.ext
    intro z
    change s (action xs z)=p z
    rw [act]
    exact Equiv.swap_apply_self _ _ _

theorem complete_network (all : List V) (full : ∀ z,z∈all) (g : V → G) (p : Equiv.Perm V) :
    (∃ xs : List (Move V),xs.Sublist (network all g all) ∧ action xs=p) ↔ keeps g p := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact action_keeps g xs (fun q hq => (permitted _ _ _ _ (h.subset hq)).2)
  · intro hp
    exact realize all full g all p hp (fun v missing => False.elim (missing (full v)))

end OrderedSwaps.Blocks

