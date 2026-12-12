import PipelinePoly
namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

/-- Two buffers independently store reversed input and reversed left output. -/
abbrev Token : Bool → Type
  | false => A m
  | true => B m
abbrev Phase := (Bool × Bool) ⊕ ((Bool × Option (A m)) ⊕ ((Bool × Option (B m)) ⊕ Unit))
abbrev Work := Option (A m) × Option (B m)
abbrev Label := Twin.Label m n (Phase m)
abbrev Cmd := Twin.Cmd m n Bool (Phase m) (Work m) (Token m)
def take (output buffer : Bool) : Phase m := .inl (output,buffer)
def cin (buffer : Bool) (x : Option (A m)) : Phase m := .inr (.inl (buffer,x))
def cout (buffer : Bool) (x : Option (B m)) : Phase m := .inr (.inr (.inl (buffer,x)))
def switch : Phase m := .inr (.inr (.inr ()))
def label (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none,none)) (.goto (fun _ => l))

def outer (input : A m ≃ A n) (output : B m ≃ B n) : Phase m → Cmd m n
  | .inl (false,false) => .pop (.inl m.k₀) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m false s.2.2.1)))
  | .inl (false,true) => .pop (.inr (.inr false)) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m true s.2.2.1)))
  | .inl (true,false) => .pop (.inl m.k₁) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m false s.2.2.2)))
  | .inl (true,true) => .pop (.inr (.inr true)) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m true s.2.2.2)))
  | .inr (.inl (false,some x)) => .push (.inr (.inr false)) (fun _ => x) (jump m n (label m n (take m false false)))
  | .inr (.inl (false,none)) => jump m n (label m n (take m false true))
  | .inr (.inl (true,some x)) => .push (.inl m.k₀) (fun _ => x)
      (.push (.inr (.inl n.k₀)) (fun _ => input x) (jump m n (label m n (take m false true))))
  | .inr (.inl (true,none)) => jump m n (.inl m.main)
  | .inr (.inr (.inl (false,some y))) => .push (.inr (.inr true)) (fun _ => y) (jump m n (label m n (take m true false)))
  | .inr (.inr (.inl (false,none))) => jump m n (label m n (take m true true))
  | .inr (.inr (.inl (true,some y))) => .push (.inr (.inl n.k₁)) (fun _ => output y) (jump m n (label m n (take m true true)))
  | .inr (.inr (.inl (true,none))) => .halt
  | .inr (.inr (.inr ())) => jump m n (.inr (.inl n.main))

def program (input : A m ≃ A n) (output : B m ≃ B n) :=
  Twin.program m n Bool (Phase m) (Work m) (Token m) (switch m) (take m true false) (outer m n input output)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
local instance : Fintype (A m) := m.Γk₀Fin
variable [Fintype (B m)]

abbrev machine (input : A m ≃ A n) (output : B m ≃ B n) : FinTM2 where
  K := Twin.Key m n Bool
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Bool (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := label m n (take m false false)
  σ := Twin.Mem m n (Work m)
  initialState := (m.initialState,n.initialState,none,none)
  m := program m n input output

def buffers (x : List (A m)) (y : List (B m)) : ∀ k,List (Token m k)
  | false => x
  | true => y

def leftFrame (w : List (A n)) := Twin.leftFrame m n Bool (Phase m) (Work m) (Token m) (switch m)
  n.initialState (none,none) (onlyStack n n.k₀ w) (buffers m [] [])
def rightFrame (w : List (B m)) := Twin.rightFrame m n Bool (Phase m) (Work m) (Token m) (take m true false)
  m.initialState (none,none) (onlyStack m m.k₁ w) (buffers m [] [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k))
    (a : List (A m)) (b : List (B m)) : TM2.Cfg (Twin.alphabet m n Bool (Token m)) (Label m n) (Twin.Mem m n (Work m)) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Bool (Token m) x y (buffers m a b)⟩

def inputCfg (p : Phase m) (v : Option (A m)) (x y : List (A m)) (z : List (A n)) :=
  state m n (some (label m n p)) (v,none) (onlyStack m m.k₀ x) (onlyStack n n.k₀ z) y []
def outputCfg (p : Phase m) (v : Option (B m)) (x y : List (B m)) (z : List (B n)) :=
  state m n (some (label m n p)) (none,v) (onlyStack m m.k₁ x) (onlyStack n n.k₁ z) [] y

variable (input : A m ≃ A n) (output : B m ≃ B n)
theorem start (xs : List (A m)) : initList (machine m n input output) xs=inputCfg m n (take m false false) none xs [] [] := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,inputCfg,state,Twin.store,only_at]
    · simp [initList,inputCfg,state,Twin.store,onlyStack,emptyInner,h]
  · simp [inputCfg,state,Twin.store,only_empty,emptyInner,initList]
  · cases t <;> rfl

theorem call_right (w : List (B m)) (z : List (A n)) :
    (machine m n input output).step ((leftFrame m n z).lift (haltList m w))=
      some ((rightFrame m n w).lift (initList n z)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change (haltList m w).stk k=onlyStack m m.k₁ w k
    rw [halt_store]
  · change onlyStack n n.k₀ z j=(initList n z).stk j
    rw [init_store]
  · rfl

omit [Fintype (B m)] in
theorem return_right (w : List (B m)) (z : List (B n)) :
    (rightFrame m n w).lift (haltList n z)=outputCfg m n (take m true false) none w [] z := by
  unfold outputCfg
  rw [←halt_store n z]
  rfl

end PathExtension.Fork

