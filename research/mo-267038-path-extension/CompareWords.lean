import StreamPoly
namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type)
inductive Tape | input | buffer | front | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.buffer,.front,.output},fun t => by cases t <;> decide⟩
abbrev alphabet : Tape → Type
  | .input => Option Y
  | .buffer | .front => Y
  | .output => Bool
abbrev Label := (Bool ⊕ Option (Option Y)) ⊕ (Option Y ⊕ (Bool ⊕ Bool))
abbrev Mem := Option (Option Y) × Option Y
abbrev Cmd := TM2.Stmt (alphabet Y) (Label Y) (Mem Y)

def scan : Label Y := .inl (.inl false)
def reverseLeft : Label Y := .inl (.inl true)
def save (x : Option (Option Y)) : Label Y := .inl (.inr x)
def move (x : Option Y) : Label Y := .inr (.inl x)
def compare (ok : Bool) : Label Y := .inr (.inr (.inl ok))
def cleanup (ok : Bool) : Label Y := .inr (.inr (.inr ok))
def jump (l : Label Y) : Cmd Y := .load (fun _ => (none,none)) (.goto (fun _ => l))

def program [DecidableEq Y] : Label Y → Cmd Y
  | .inl (.inl false) => .pop .input (fun _ x => (x,none)) (.goto (fun s => save Y s.1))
  | .inl (.inr (some (some x))) => .push .buffer (fun _ => x) (jump Y (scan Y))
  | .inl (.inr _) => jump Y (reverseLeft Y)
  | .inl (.inl true) => .pop .buffer (fun _ x => (none,x)) (.goto (fun s => move Y s.2))
  | .inr (.inl (some x)) => .push .front (fun _ => x) (jump Y (reverseLeft Y))
  | .inr (.inl none) => jump Y (compare Y true)
  | .inr (.inr (.inl ok)) =>
    .pop .input (fun _ x => (x,none)) (.pop .front (fun s y => (s.1,y))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => ok && decide (s.1.join=s.2)) (jump Y (compare Y true)) (jump Y (compare Y false)))
        (.branch (fun s => ok && s.2.isNone) (jump Y (cleanup Y true)) (jump Y (cleanup Y false)))))
  | .inr (.inr (.inr ok)) =>
    .pop .front (fun _ y => (none,y)) (.branch (fun s => s.2.isSome)
      (jump Y (cleanup Y false))
      (.push .output (fun _ => ok) (.load (fun _ => (none,none)) .halt)))

abbrev machine [Fintype Y] [DecidableEq Y] : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet Y
  Γk₀Fin := inferInstanceAs (Fintype (Option Y))
  Λ := Label Y
  main := scan Y
  σ := Mem Y
  initialState := (none,none)
  m := program Y

def cfg (l : Option (Label Y)) (v : Mem Y) (x : List (Option Y)) (b a : List Y) (o : List Bool := []) :
    TM2.Cfg (alphabet Y) (Label Y) (Mem Y) :=
  ⟨l,v,fun k => match k with | .input => x | .buffer => b | .front => a | .output => o⟩

def encoding (p : List Y × List Y) := p.1.map some ++ none :: p.2.map some

variable [Fintype Y] [DecidableEq Y]
theorem start (xs : List (Option Y)) : initList (machine Y) xs=cfg Y (some (scan Y)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem readLeft (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (scan Y)) (none,none) x b [])=some (cfg Y (some (save Y x.head?)) (x.head?,none) x.tail b []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem saveLeft (y : Y) (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some (some y)))) (some (some y),none) x b [])=
      some (cfg Y (some (scan Y)) (none,none) x (y::b) []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem separator (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some none))) (some none,none) x b [])=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b []) := rfl

theorem readBuffer (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)=
      some (cfg Y (some (move Y b.head?)) (none,b.head?) x b.tail a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem restore (y : Y) (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (move Y (some y))) (none,some y) x b a)=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b (y::a)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem beginTest (x : List (Option Y)) (a : List Y) :
    (machine Y).step (cfg Y (some (move Y none)) (none,none) x [] a)=
      some (cfg Y (some (compare Y true)) (none,none) x [] a) := rfl

theorem equalStep (y : Y) (ok : Bool) (x a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (some y::x.map some) [] a)=
      some (cfg Y (some (compare Y (ok && decide (some y=a.head?)))) (none,none) (x.map some) [] a.tail) := by
  cases h : ok && decide (some y=a.head?) <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,jump,h]
  all_goals intro k; cases k <;> rfl

theorem endTest (ok : Bool) (a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) [] [] a)=
      some (cfg Y (some (cleanup Y (ok && a.head?.isNone))) (none,none) [] [] a.tail) := by
  cases h : ok && a.head?.isNone <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,cleanup,jump,h]
  all_goals intro k; cases k <;> rfl

theorem discard (z : Y) (a : List Y) (ok : Bool) :
    (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] (z::a))=
      some (cfg Y (some (cleanup Y false)) (none,none) [] [] a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem accept (ok : Bool) : (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] [])=
    some (haltList (machine Y) [ok]) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

end PathExtension.CompareWords

