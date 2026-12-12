import Twin
import Frame
import StackGrowth
namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

abbrev Phase := (Bool ⊕ (Bool × Option (B m))) ⊕ Unit
abbrev Work := Option (B m)
abbrev Token (_ : Unit) := B m
abbrev Key := Twin.Key m n Unit
abbrev Label := Twin.Label m n (Phase m)
abbrev Mem := Twin.Mem m n (Work m)
abbrev Cmd := Twin.Cmd m n Unit (Phase m) (Work m) (Token m)

def take (second : Bool) : Phase m := .inl (.inl second)
def carry (second : Bool) (b : Option (B m)) : Phase m := .inl (.inr (second,b))
def stop : Phase m := .inr ()
def outerLabel (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none)) (.goto (fun _ => l))

def outer (wire : B m ≃ A n) : Phase m → Cmd m n
  | .inl (.inl false) => .pop (.inl m.k₁) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m false s.2.2)))
  | .inl (.inl true) => .pop (.inr (.inr ())) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m true s.2.2)))
  | .inl (.inr (false,some b)) => .push (.inr (.inr ())) (fun _ => b) (jump m n (outerLabel m n (take m false)))
  | .inl (.inr (true,some b)) => .push (.inr (.inl n.k₀)) (fun _ => wire b) (jump m n (outerLabel m n (take m true)))
  | .inl (.inr (false,none)) => jump m n (outerLabel m n (take m true))
  | .inl (.inr (true,none)) => jump m n (.inr (.inl n.main))
  | .inr () => .halt

def program (wire : B m ≃ A n) :=
  Twin.program m n Unit (Phase m) (Work m) (Token m) (take m false) (stop m) (outer m n wire)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
variable [Fintype (B m)]

abbrev machine (wire : B m ≃ A n) : FinTM2 where
  K := Key m n
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Unit (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := .inl m.main
  σ := Mem m n
  initialState := (m.initialState,n.initialState,none)
  m := program m n wire

def leftFrame := Twin.leftFrame m n Unit (Phase m) (Work m) (Token m) (take m false)
  n.initialState none (emptyInner n) (fun _ => [])
def rightFrame := Twin.rightFrame m n Unit (Phase m) (Work m) (Token m) (stop m)
  m.initialState none (emptyInner m) (fun _ => [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (b : List (B m)) :
    TM2.Cfg (Twin.alphabet m n Unit (Token m)) (Label m n) (Mem m n) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Unit (Token m) x y (fun _ => b)⟩

def middle (p : Phase m) (v : Work m) (x b : List (B m)) (y : List (A n)) :=
  state m n (some (outerLabel m n p)) v (onlyStack m m.k₁ x) (onlyStack n n.k₀ y) b

variable (wire : B m ≃ A n)
theorem start (xs : List (A m)) : initList (machine m n wire) xs=(leftFrame m n).lift (initList m xs) := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store]
    · simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store,h]
  · rfl
  · rfl

omit [Fintype (B m)] in
theorem after_left (w : List (B m)) : (leftFrame m n).lift (haltList m w)=middle m n (take m false) none w [] [] := by
  unfold middle
  rw [only_empty,←halt_store]
  rfl

omit [Fintype (B m)] in
theorem before_right (w : List (A n)) : state m n (some (.inr (.inl n.main))) none (emptyInner m)
    (onlyStack n n.k₀ w) []=(rightFrame m n).lift (initList n w) := by
  rw [←init_store]
  rfl

theorem after_right (w : List (B n)) :
    (machine m n wire).step ((rightFrame m n).lift (haltList n w))=some (haltList (machine m n wire) w) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right]
    · simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right,h]
  · rfl

end PathExtension.Pipeline

