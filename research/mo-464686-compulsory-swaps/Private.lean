import Conclusion
namespace OrderedSwaps.Private
open OrderedSwaps.Blocks

variable {V I : Type} [DecidableEq V] [DecidableEq I]
def liftPerm (p : Equiv.Perm V) : Equiv.Perm (V ⊕ I) := Equiv.sumCongr p (Equiv.refl _)
def edge (i : I) (v : V) : Move (V ⊕ I) := (.inl v,.inr i)
def triple (i : I) (p : Move V) := [edge i p.1,edge i p.2,edge i p.1]

omit [DecidableEq V] [DecidableEq I] in
theorem lift_inj : Function.Injective (@liftPerm V I) := by
  intro p q h
  ext v
  exact Sum.inl.inj (DFunLike.congr_fun h (.inl v))

theorem triple_action (i : I) (p : Move V) (h : p.1≠p.2) :
    action (triple i p) = liftPerm (I:=I) (action [p]) := by
  obtain ⟨a,b⟩ := p
  change a≠b at h
  ext x
  rcases x with v|j
  · by_cases hv:v=a
    · subst v; simp [action,triple,liftPerm,edge,Equiv.swap_apply_def,Ne.symm h]
    by_cases hw:v=b
    · subst v; simp [action,triple,liftPerm,edge,Equiv.swap_apply_def,hv]
    simp [action,triple,liftPerm,edge,Equiv.swap_apply_def,hv,hw]
  · by_cases hij:j=i
    · subst j
      simp [action,triple,liftPerm,edge,Equiv.swap_apply_def,h]
    simp [action,triple,liftPerm,edge,Equiv.swap_apply_def,hij]

theorem triple_choice (i : I) (p : Move V) (h : p.1≠p.2)
    (xs : List (Move (V ⊕ I))) (sub : xs.Sublist (triple i p))
    (fix : action xs (.inr i) = .inr i) :
    ∃ ys : List (Move V), ys.Sublist [p] ∧ action xs = liftPerm (action ys) := by
  obtain ⟨a,b⟩ := p
  change a≠b at h
  have choices : xs=[] ∨ xs=[edge i a] ∨ xs=[edge i b] ∨ xs=[edge i a,edge i b] ∨
      xs=[edge i b,edge i a] ∨ xs=[edge i a,edge i a] ∨ xs=triple i (a,b) := by
    have s := List.mem_sublists.mpr sub
    simp [triple,List.sublists] at s
    unfold triple
    tauto
  have zero : action ([] : List (Move (V ⊕ I)))=liftPerm (action []) := by
    ext v; cases v <;> rfl
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],List.nil_sublist _,zero⟩
  · simp [action,edge] at fix
  · simp [action,edge] at fix
  · simp [action,edge,Equiv.swap_apply_def,Ne.symm h] at fix
  · simp [action,edge,Equiv.swap_apply_def,h] at fix
  · refine ⟨[],List.nil_sublist _,?_⟩
    rw [←zero]
    ext v; simp [action]
  · exact ⟨[(a,b)],List.Sublist.refl _,triple_action i (a,b) h⟩
end OrderedSwaps.Private
