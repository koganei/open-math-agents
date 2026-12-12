import BlockSwitches
namespace OrderedSwaps.Blocks
variable {V L R C : Type} [DecidableEq V] [DecidableEq L] [DecidableEq R] [DecidableEq C]
def program (all : List V) (left : V → L) (right : V → R) (color : V → C) :=
  (network all left all ++ network all right all) ++ network all color all

theorem factors (all : List V) (full : ∀ z,z∈all) (l : V → L) (r : V → R) (start finish : V → C)
    (target : Equiv.Perm V) (aligned : ∀ x,start (target x)=finish x) :
    (∃ xs : List (Move V),xs.Sublist (program all l r finish) ∧ action xs=target) ↔
      ∃ A B : Equiv.Perm V,keeps l A ∧ keeps r B ∧ ∀ x,start (A (B x))=finish x := by
  constructor
  · rintro ⟨xs,sub,done_⟩
    obtain ⟨ab,z,rfl,sab,sz⟩ := List.sublist_append_iff.mp sub
    obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.mp sab
    have K := (complete_network all full finish (action z)).mp ⟨z,sz,rfl⟩
    refine ⟨action a,action b,(complete_network all full l _).mp ⟨a,sa,rfl⟩,
      (complete_network all full r _).mp ⟨b,sb,rfl⟩,?_⟩
    intro x
    obtain ⟨v,rfl⟩ := (action z).surjective x
    have eq := congrArg (fun p : Equiv.Perm V => p v) done_
    change action ((a++b)++z) v=target v at eq
    rw [act_append,act_append] at eq
    rw [eq,aligned,K]
  · rintro ⟨A,B,ha,hb,eq⟩
    let mix := B.trans A
    let adjust := target.trans mix.symm
    have undoes (x : V) : A (B (adjust x))=target x := mix.apply_symm_apply _
    have same : keeps finish adjust := fun x => (eq (adjust x)).symm.trans ((congrArg start (undoes x)).trans (aligned x))
    obtain ⟨a,sa,aa⟩ := (complete_network all full l A).mpr ha
    obtain ⟨b,sb,bb⟩ := (complete_network all full r B).mpr hb
    obtain ⟨z,sz,zz⟩ := (complete_network all full finish adjust).mpr same
    refine ⟨(a++b)++z,(sa.append sb).append sz,?_⟩
    apply Equiv.ext
    intro x
    rw [act_append,act_append,aa,bb,zz]
    exact undoes x

end OrderedSwaps.Blocks

