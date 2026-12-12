import Private
namespace OrderedSwaps.Private
open OrderedSwaps.Blocks

variable {V I : Type} [DecidableEq V] [DecidableEq I]
def route (p : I → Move V) (is : List I) := is.flatMap fun i => triple i (p i)

theorem fix_private (p : I → Move V) (is : List I) (i : I) (away : i∉is)
    {xs : List (Move (V ⊕ I))} (sub : xs.Sublist (route p is)) :
    action xs (.inr i)=.inr i := by
  have avoid : ∀ e ∈ xs, (.inr i : V ⊕ I) ≠ e.1 ∧ (.inr i : V ⊕ I) ≠ e.2 := by
    intro e h
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp (sub.subset h)
    have ne : i≠j := fun a => away (a.symm ▸ hj)
    simp [triple] at mem
    rcases mem with rfl|rfl|rfl <;> simp [edge,ne]
  clear sub
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have h := avoid e List.mem_cons_self
    change Equiv.swap e.1 e.2 (action es _) = _
    rw [ih (fun d hd => avoid d (List.mem_cons_of_mem e hd))]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

theorem join (a b : List (Move (V ⊕ I))) (x y : List (Move V))
    (f : action a=liftPerm (action x)) (g : action b=liftPerm (action y)) :
    action (a++b)=liftPerm (action (x++y)) := by
  ext v
  rw [act_append,f,g]
  cases v <;> simp [liftPerm,act_append]

theorem recover (p : I → Move V) (legal : ∀ i,(p i).1≠(p i).2) (is : List I) (distinct : is.Nodup)
    (xs : List (Move (V ⊕ I))) (sub : xs.Sublist (route p is))
    (fix : ∀ i,action xs (.inr i)=.inr i) :
    ∃ ys, ys.Sublist (is.map p) ∧ action xs=liftPerm (action ys) := by
  induction is generalizing xs with
  | nil =>
    have eq : xs=[] := List.sublist_nil.mp sub
    subst xs
    refine ⟨[],List.nil_sublist _,?_⟩
    ext v; cases v <;> rfl
  | cons i is ih =>
    obtain ⟨away,unique⟩ := List.nodup_cons.mp distinct
    obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.mp sub
    have localFix := fix i
    rw [act_append,fix_private p is i away sb] at localFix
    obtain ⟨x,sx,fx⟩ := triple_choice i _ (legal i) a sa localFix
    have fixed (j : I) : action b (.inr j)=.inr j := by
      apply (action a).injective
      rw [←act_append,fix,fx]
      rfl
    obtain ⟨y,sy,fy⟩ := ih unique b sb fixed
    exact ⟨x++y,sx.append sy,join a b x y fx fy⟩

theorem realize (p : I → Move V) (legal : ∀ i,(p i).1≠(p i).2) (is : List I)
    (ys : List (Move V)) (sub : ys.Sublist (is.map p)) :
    ∃ xs, xs.Sublist (route p is) ∧ action xs=liftPerm (action ys) := by
  induction is generalizing ys with
  | nil =>
    have eq : ys=[] := List.sublist_nil.mp sub
    subst ys
    refine ⟨[],List.nil_sublist _,?_⟩
    ext v; cases v <;> rfl
  | cons i is ih =>
    rw [List.map_cons,List.sublist_cons_iff] at sub
    rw [route,List.flatMap_cons]
    rcases sub with h|⟨l,rfl,h⟩
    · obtain ⟨xs,sx,fx⟩ := ih ys h
      exact ⟨xs,(List.nil_sublist _).append sx,fx⟩
    obtain ⟨xs,sx,fx⟩ := ih l h
    exact ⟨triple i (p i)++xs,(List.Sublist.refl _).append sx,
      join _ _ _ _ (triple_action i _ (legal i)) fx⟩

theorem equivalence (p : I → Move V) (legal : ∀ i,(p i).1≠(p i).2) (is : List I) (unique : is.Nodup)
    (q : Equiv.Perm V) :
    (∃ xs, xs.Sublist (route p is) ∧ action xs=liftPerm q) ↔
    (∃ ys, ys.Sublist (is.map p) ∧ action ys=q) := by
  constructor
  · rintro ⟨xs,h,e⟩
    obtain ⟨ys,sub,act⟩ := recover p legal is unique xs h (fun _ => by rw [e]; rfl)
    exact ⟨ys,sub,lift_inj (act.symm.trans e)⟩
  rintro ⟨ys,h,rfl⟩
  exact realize p legal is ys h

end OrderedSwaps.Private
