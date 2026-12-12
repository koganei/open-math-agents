import Subroutine
namespace PathExtension.Twin
open Turing TM2 StateTransition
variable (m n : FinTM2) (T L V : Type) (C : T → Type)

abbrev Key := m.K ⊕ (n.K ⊕ T)
abbrev Label := m.Λ ⊕ (n.Λ ⊕ L)
abbrev Mem := m.σ × n.σ × V
abbrev alphabet : Key m n T → Type
  | .inl k => m.Γ k
  | .inr (.inl k) => n.Γ k
  | .inr (.inr k) => C k
abbrev Cmd := TM2.Stmt (alphabet m n T C) (Label m n L) (Mem m n V)

def left (ret : L) : Subroutine.Link m (alphabet m n T C) (Label m n L) (Mem m n V) where
  key := Sum.inl
  symbol k := Equiv.refl (m.Γ k)
  entry := Sum.inl
  resume := .inr (.inr ret)
  read := Prod.fst
  set s w := (w,s.2)

def right (ret : L) : Subroutine.Link n (alphabet m n T C) (Label m n L) (Mem m n V) where
  key k := .inr (.inl k)
  symbol k := Equiv.refl (n.Γ k)
  entry k := .inr (.inl k)
  resume := .inr (.inr ret)
  read s := s.2.1
  set s w := (s.1,w,s.2.2)

def store (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    ∀ k,List (alphabet m n T C k)
  | .inl k => x k
  | .inr (.inl k) => y k
  | .inr (.inr t) => z t

variable [DecidableEq T]

theorem updateL (x y z) (k : m.K) (w : List (m.Γ k)) :
    Function.update (store m n T C x y z) (.inl k) w=store m n T C (Function.update x k w) y z := by
  funext i; rcases i with j|j
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj e)),store]
  · cases j <;> rfl

theorem updateR (x y z) (k : n.K) (w : List (n.Γ k)) :
    Function.update (store m n T C x y z) (.inr (.inl k)) w=store m n T C x (Function.update y k w) z := by
  funext i; rcases i with j|(j|t)
  · rfl
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))),store]
  · rfl

theorem updateT (x y z) (k : T) (w : List (C k)) :
    Function.update (store m n T C x y z) (.inr (.inr k)) w=store m n T C x y (Function.update z k w) := by
  funext i; rcases i with j|(j|t)
  · rfl
  · rfl
  · by_cases h : t=k
    · subst t; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inr.inj (Sum.inr.inj e))),store]

def leftFrame (ret : L) (nv : n.σ) (v : V) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (left m n T L V C ret) where
  mem s := (s,nv,v)
  stack x := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C s y z) (.inl j) (w.map id)=_
    rw [List.map_id]; exact updateL m n T C s y z j w

def rightFrame (ret : L) (mv : m.σ) (v : V) (x : ∀ k,List (m.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (right m n T L V C ret) where
  mem s := (mv,s,v)
  stack y := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C x s z) (.inr (.inl j)) (w.map id)=_
    rw [List.map_id]; exact updateR m n T C x s z j w

def program (retL retR : L) (outer : L → Cmd m n T L V C) : Label m n L → Cmd m n T L V C
  | .inl l => Subroutine.compile (left m n T L V C retL) (m.m l)
  | .inr (.inl r) => Subroutine.compile (right m n T L V C retR) (n.m r)
  | .inr (.inr t) => outer t

end PathExtension.Twin

