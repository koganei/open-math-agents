import Ports
namespace OrderedSwaps.Ports
open OrderedSwaps.Blocks
variable {V I : Type} {live : V → Bool}

def Family.bucket (p : Family I live) (free : V → Bool) := groupKey (fun x => live x && free x) p.key
theorem preserves {p : Family I live} {free : V → Bool} {π : Equiv.Perm V} (ok : keeps (p.bucket free) π) (x : V) :
    live (π x)=live x ∧ p.key (π x)=p.key x ∧ (free x=false → π x=x) := by
  rcases group_same _ _ _ _ (ok x) with same|⟨a,b,key⟩
  · simp [same]
  · change (live (π x) && free (π x))=true at a
    change (live x && free x)=true at b
    simp only [Bool.and_eq_true] at a b
    obtain ⟨a,_⟩ := a
    obtain ⟨b,yes⟩ := b
    exact ⟨a.trans b.symm,key,fun no => by simp [yes] at no⟩

theorem inv_keeps {G : Type} (g : V → G) (π : Equiv.Perm V) (h : keeps g π) : keeps g π.symm := by
  intro x
  simpa only [Equiv.apply_symm_apply] using (h (π.symm x)).symm

theorem proper_after (p : Family I live) (free : V → Bool) (π : Equiv.Perm V) (ok : keeps (p.bucket free) π) :
    proper p (fun x => p.color (π x)) := by
  intro i a b eq
  have ha := preserves ok (p.place i a)
  have hb := preserves ok (p.place i b)
  have key := ha.2.1.trans ((p.owner i a).trans ((p.owner i b).symm.trans hb.2.1.symm))
  have same := π.injective (color_unique p (ha.1.trans (p.used _ _)) (hb.1.trans (p.used _ _)) key eq)
  simpa only [p.code] using congrArg p.color same

theorem route_keys (p : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :
    p.key (wirePerm p p σ x)=p.key x := by
  cases hx:live x <;> simp [wirePerm,route,hx,p.owner]

theorem routes_iff (p q : Family I live) (pins : V → Option (Fin 3)) (seed : honors pins p.color) :
    (∃ A B : Equiv.Perm V,keeps (p.bucket (fun x => (pins x).isNone)) A ∧
      keeps (q.bucket (fun _ => true)) B ∧ ∀ x,p.color (A (B x))=q.color x) ↔
    ∃ f : V → Fin 3,proper p f ∧ proper q f ∧ honors pins f := by
  constructor
  · rintro ⟨A,B,a,b,agree⟩
    let f := fun x => p.color (A x)
    refine ⟨f,proper_after _ _ _ a,?_,?_⟩
    · have eq : f=(fun x => q.color (B.symm x)) := funext fun x => by
        simpa only [f,Equiv.apply_symm_apply] using agree (B.symm x)
      rw [eq]
      exact proper_after _ _ _ (inv_keeps _ B b)
    · intro x c hx
      have fixed := (preserves a x).2.2 (by simp [hx])
      exact (congrArg p.color fixed).trans (seed x c hx)
  · rintro ⟨f,hp,hq,pinsOk⟩
    let A := wirePerm p p (liftColors p f hp)
    let B := wirePerm q q (fun i => (liftColors q f hq i).symm)
    refine ⟨A,B,group_preserved _ _ _ (route_keys _ _) ?_,group_preserved _ _ _ (route_keys _ _) ?_,?_⟩
    · intro x asleep
      cases hx:live x with
      | false => simp [A,wirePerm,route,hx]
      | true =>
        cases pin:pins x with
        | none => simp [hx,pin] at asleep
        | some k =>
          have col : f x=p.color x := (pinsOk x k pin).trans (seed x k pin).symm
          simp [A,wirePerm,route,hx,liftColors,p.inverse x hx,col]
    · intro x inactive
      have h : live x=false := by simpa using inactive
      simp [B,wirePerm,route,h]
    · intro x
      cases hx:live x with
      | false => simp [A,B,wirePerm,route,hx,p.unused x hx,q.unused x hx]
      | true =>
        have hB : live (B x)=true := by simp [B,wirePerm,route,hx,q.used]
        rw [show p.color (A (B x))=f (B x) from lift_color p f hp (B x) hB]
        let τ := liftColors q f hq (q.key x)
        have loc : B x=q.place (q.key x) (τ.symm (q.color x)) := by simp [B,wirePerm,route,hx,τ]
        rw [loc]
        exact τ.apply_symm_apply _

theorem program_iff [DecidableEq I] [DecidableEq V] (all : List V) (full : ∀ x,x∈all)
    (p q : Family I live) (pins : V → Option (Fin 3)) (seed : honors pins p.color) :
    (∃ xs : List (Move V),xs.Sublist (program all (p.bucket fun x => (pins x).isNone)
      (q.bucket fun _ => true) q.color) ∧ action xs=wirePerm p q (fun _ => Equiv.refl _)) ↔
    ∃ f : V → Fin 3,proper p f ∧ proper q f ∧ honors pins f :=
  (factors all full _ _ _ _ _ (aligned p q)).trans (routes_iff p q pins seed)
end OrderedSwaps.Ports

