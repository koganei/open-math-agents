import Frame
namespace PathExtension.Stream

structure Spec (S X Y : Type) where
  initial : S
  action : S → X → List Y × S
  finish : S → List Y

def runFrom {S X Y : Type} (s : Spec S X Y) : S → List X → List Y
  | v,[] => s.finish v
  | v,x::xs => (s.action v x).1 ++ runFrom s (s.action v x).2 xs

def run {S X Y : Type} (s : Spec S X Y) := runFrom s s.initial

open Turing TM2 StateTransition
inductive Tape | input | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.archive,.output},fun k => by cases k <;> decide⟩

variable {S X Y : Type}
abbrev Label (S X Y : Type) := S ⊕ ((S × Option X) ⊕ (Unit ⊕ Option Y))
abbrev Mem (X Y : Type) := Option X × Option Y
abbrev alphabet (X Y : Type) : Tape → Type
  | .input => X
  | .archive | .output => Y

def scan (s : S) : Label S X Y := .inl s
def emit (s : S) (x : Option X) : Label S X Y := .inr (.inl (s,x))
def drain : Label S X Y := .inr (.inr (.inl ()))
def transfer (y : Option Y) : Label S X Y := .inr (.inr (.inr y))

abbrev Cmd (S X Y : Type) := TM2.Stmt (alphabet X Y) (Label S X Y) (Mem X Y)
def jump (l : Label S X Y) : Cmd S X Y := .load (fun _ => (none,none)) (.goto (fun _ => l))
def write : List Y → Cmd S X Y → Cmd S X Y
  | [],q => q
  | y::ys,q => .push .archive (fun _ => y) (write ys q)

def program (f : Spec S X Y) : Label S X Y → Cmd S X Y
  | .inl s => .pop .input (fun _ x => (x,none)) (.goto (fun v => emit s v.1))
  | .inr (.inl (s,none)) => write (f.finish s) (jump drain)
  | .inr (.inl (s,some x)) => write (f.action s x).1 (jump (scan (f.action s x).2))
  | .inr (.inr (.inl ())) => .pop .archive (fun _ y => (none,y)) (.goto (fun v => transfer v.2))
  | .inr (.inr (.inr (some y))) => .push .output (fun _ => y) (jump drain)
  | .inr (.inr (.inr none)) => .load (fun _ => (none,none)) .halt

abbrev machine [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet X Y
  Γk₀Fin := inferInstanceAs (Fintype X)
  Λ := Label S X Y
  main := scan f.initial
  σ := Mem X Y
  initialState := (none,none)
  m := program f

def store (x : List X) (a y : List Y) : ∀ k,List (alphabet X Y k)
  | .input => x
  | .archive => a
  | .output => y

def cfg (l : Option (Label S X Y)) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.Cfg (alphabet X Y) (Label S X Y) (Mem X Y) := ⟨l,v,store x a y⟩

theorem archive_update (x : List X) (a b y : List Y) :
    Function.update (store x a y) .archive b=store x b y := by
  funext k; cases k <;> rfl

theorem written (ys : List Y) (l : Label S X Y) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.stepAux (write ys (jump l)) v (store x a y)=cfg (some l) (none,none) x (ys.reverse++a) y := by
  induction ys generalizing a with
  | nil => rfl
  | cons z zs ih =>
    change TM2.stepAux (write zs (jump l)) v (Function.update (store x a y) .archive (z::a))=_
    rw [archive_update,ih]
    simp

variable [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)
theorem start (xs : List X) : initList (machine f) xs=cfg (some (scan f.initial)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem finished (ys : List Y) : cfg (S:=S) (X:=X) none (none,none) [] [] ys=haltList (machine f) ys := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem read_step (s : S) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (scan s)) (none,none) xs a [])=
      some (cfg (some (emit s xs.head?)) (xs.head?,none) xs.tail a []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem emit_step (s : S) (x : X) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (emit s (some x))) (some x,none) xs a [])=
      some (cfg (some (scan (f.action s x).2)) (none,none) xs ((f.action s x).1.reverse++a) []) :=
  congrArg some (written ..)

theorem end_step (s : S) (a : List Y) :
    (machine f).step (cfg (some (emit s none)) (none,none) [] a [])=
      some (cfg (some drain) (none,none) [] ((f.finish s).reverse++a) []) :=
  congrArg some (written ..)

theorem drain_step (a y : List Y) :
    (machine f).step (cfg (some drain) (none,none) [] a y)=
      some (cfg (some (transfer a.head?)) (none,a.head?) [] a.tail y) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem put_step (z : Y) (a y : List Y) :
    (machine f).step (cfg (some (transfer (some z))) (none,some z) [] a y)=
      some (cfg (some drain) (none,none) [] a (z::y)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem done_step (y : List Y) :
    (machine f).step (cfg (some (transfer none)) (none,none) [] [] y)=
      some (cfg none (none,none) [] [] y) := rfl

end PathExtension.Stream

