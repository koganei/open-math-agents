import ThreeBlocks
namespace OrderedSwaps.Ports
open OrderedSwaps.Blocks
variable {V I : Type} {live : V → Bool}

structure Family (I : Type) (live : V → Bool) where
  key : V → I
  place : I → Fin 3 → V
  color : V → Fin 3
  used : ∀ i c,live (place i c)=true
  owner : ∀ i c,key (place i c)=i
  code : ∀ i c,color (place i c)=c
  inverse : ∀ x,live x=true → place (key x) (color x)=x
  unused : ∀ x,live x=false → color x=2

def route (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :=
  if live x then p.place (q.key x) (σ (q.key x) (q.color x)) else x

theorem route_inverse (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :
    route q p (fun i => (σ i).symm) (route p q σ x)=x := by
  cases h:live x with
  | false => simp [route,h]
  | true => simp [route,h,p.used,p.owner,p.code,q.inverse x h]

def wirePerm (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) : Equiv.Perm V where
  toFun := route p q σ
  invFun := route q p (fun i => (σ i).symm)
  left_inv := route_inverse p q σ
  right_inv := route_inverse q p (fun i => (σ i).symm)

theorem aligned (p q : Family I live) (x : V) :
    p.color (wirePerm p q (fun _ => Equiv.refl _) x)=q.color x := by
  cases h:live x with
  | false => simp [wirePerm,route,h,p.unused x h,q.unused x h]
  | true => simp [wirePerm,route,h,p.code]

def groupKey (gate : V → Bool) (owner : V → I) (x : V) : I ⊕ V :=
  if gate x then Sum.inl (owner x) else Sum.inr x

theorem group_same (gate : V → Bool) (owner : V → I) (x y : V)
    (eq : groupKey gate owner x=groupKey gate owner y) :
    x=y ∨ gate x=true ∧ gate y=true ∧ owner x=owner y := by
  cases hx:gate x <;> cases hy:gate y <;> simp_all [groupKey]

theorem group_preserved (gate : V → Bool) (owner : V → I) (p : Equiv.Perm V)
    (key : ∀ x,owner (p x)=owner x) (fixed : ∀ x,gate x=false → p x=x) : keeps (groupKey gate owner) p := by
  intro x
  cases hx:gate x with
  | false => rw [fixed x hx]
  | true =>
    cases hy:gate (p x) with
    | true => simp [groupKey,hx,hy,key]
    | false =>
      have same := p.injective (fixed (p x) hy)
      rw [same]

def proper (p : Family I live) (f : V → Fin 3) := ∀ i,Function.Injective (fun c => f (p.place i c))
def honors (pins : V → Option (Fin 3)) (f : V → Fin 3) := ∀ x c,pins x=some c → f x=c
def movable (live : V → Bool) (pins : V → Option (Fin 3)) (x : V) := live x && (pins x).isNone

theorem color_unique (p : Family I live) {x y : V} (hx : live x=true) (hy : live y=true)
    (key : p.key x=p.key y) (same : p.color x=p.color y) : x=y := by
  rw [←p.inverse x hx,←p.inverse y hy,key,same]

theorem color_proper (p : Family I live) : proper p p.color := by
  intro i c k h
  simpa only [p.code] using h

noncomputable def liftColors (p : Family I live) (f : V → Fin 3) (ok : proper p f) (i : I) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun c => f (p.place i c)) (Finite.injective_iff_bijective.mp (ok i))

theorem lift_color (p : Family I live) (f : V → Fin 3) (ok : proper p f) (x : V) (hx : live x=true) :
    p.color (wirePerm p p (liftColors p f ok) x)=f x := by
  simp only [wirePerm,Equiv.coe_fn_mk,route,hx,if_true,p.code,liftColors,Equiv.ofBijective_apply,p.inverse x hx]

end OrderedSwaps.Ports

