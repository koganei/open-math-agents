import Machine
namespace PathExtension.Frame
open Turing TM2 StateTransition OMA.S_mo_267038

/-- The certificate is the first field in the separator encoding used by CLRS-Lean. -/
def separated (p : List Bool × List Bool) : List (Option Bool) :=
  p.2.map some ++ [none] ++ p.1.map some

inductive Tape | input | marks | buffer | output deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.input,.marks,.buffer,.output}, by intro k; cases k <;> decide⟩

theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    (l : a.l=b.l) (v : a.var=b.var) (s : ∀ k, a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext s

namespace ToSeparator
open Tape
abbrev alphabet : Tape → Type
  | output => Option Bool
  | _ => Bool

abbrev Cmd := TM2.Stmt alphabet (Fin 5) (Option Bool)
def jump (i : Fin 5) : Cmd := .load (fun _ => none) (.goto (fun _ => i))
def prog (i : Fin 5) : Cmd := ![
  .pop input (fun _ x => x) (.branch (fun x => x.getD false) (.push marks (fun _ => true) (jump 0)) (jump 1)),
  .pop marks (fun _ x => x) (.branch Option.isSome
    (.pop input (fun _ x => x) (.push buffer (fun x => x.getD false) (jump 1))) (jump 2)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 2)) (.push output (fun _ => none) (jump 3))),
  .pop input (fun _ x => x) (.branch Option.isSome (.push buffer (fun x => x.getD false) (jump 3)) (jump 4)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 4)) (.load (fun _ => none) .halt))] i

abbrev machine : FinTM2 where
  K := Tape
  k₀ := input
  k₁ := output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

def cf (i : Option (Fin 5)) (xs cs rs : List Bool) (out : List (Option Bool)) : machine.Cfg :=
  ⟨i,none,fun | input => xs | marks => cs | buffer => rs | output => out⟩

theorem head_bit (xs cs : List Bool) : machine.step (cf (some 0) (true::xs) cs [] []) =
    some (cf (some 0) xs (true::cs) [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem head_end (xs cs : List Bool) : machine.step (cf (some 0) (false::xs) cs [] []) =
    some (cf (some 1) xs cs [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_x (b : Bool) (xs cs rs : List Bool) : machine.step (cf (some 1) (b::xs) (true::cs) rs []) =
    some (cf (some 1) xs cs (b::rs) []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_end (xs rs : List Bool) : machine.step (cf (some 1) xs [] rs []) =
    some (cf (some 2) xs [] rs []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_x (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] (b::rs) out) =
    some (cf (some 2) w [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem separator (w : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] [] out) =
    some (cf (some 3) w [] [] (none::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_w (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) (b::w) [] rs out) =
    some (cf (some 3) w [] (b::rs) out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch_w (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) [] [] rs out) =
    some (cf (some 4) [] [] rs out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_w (b : Bool) (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 4) [] [] (b::rs) out) =
    some (cf (some 4) [] [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem finish (out : List (Option Bool)) : machine.step (cf (some 4) [] [] [] out) =
    some (cf none [] [] [] out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

def header (n : ℕ) (xs cs : List Bool) : EvalsToInTime machine.step
    (cf (some 0) (List.replicate n true++false::xs) cs [] [])
    (some (cf (some 1) xs (List.replicate n true++cs) [] [])) (n+1) := by
  induction n generalizing cs with
  | zero => exact PairMachine.oneStep (head_end _ _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (head_bit _ cs) (ih (true::cs))

def stageX (x w rs : List Bool) : EvalsToInTime machine.step
    (cf (some 1) (x++w) (List.replicate x.length true) rs [])
    (some (cf (some 2) w [] (x.reverse++rs) [])) (x.length+1) := by
  induction x generalizing rs with
  | nil => exact PairMachine.oneStep (copy_end _ _)
  | cons b xs ih =>
    simpa [List.replicate_succ,List.append_assoc] using
      PairMachine.prepend (copy_x b (xs++w) _ rs) (ih (b::rs))

def emitX (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 2) w [] rs out) (some (cf (some 3) w [] [] (none::(rs.reverse.map some++out)))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (separator _ _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_x b w rs out) (ih (some b::out))

def stageW (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 3) w [] rs out) (some (cf (some 4) [] [] (w.reverse++rs) out)) (w.length+1) := by
  induction w generalizing rs with
  | nil => exact PairMachine.oneStep (switch_w _ _)
  | cons b w ih =>
    simpa [List.append_assoc] using PairMachine.prepend (copy_w b w rs out) (ih (b::rs))

def emitW (rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 4) [] [] rs out) (some (cf none [] [] [] (rs.reverse.map some++out))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (finish _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_w b rs out) (ih (some b::out))

def run (x w : List Bool) : TM2OutputsInTime machine (encodePair (x,w)) (some (separated (x,w)))
    (3*x.length+2*w.length+5) := by
  have a := header x.length (x++w) []
  have b := stageX x w []
  have c := emitX w x.reverse []
  have d := stageW w [] (none::x.map some)
  have e := emitW w.reverse (none::x.map some)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d e
  have ab := EvalsToInTime.trans _ _ _ _ _ _ a b
  have abc := EvalsToInTime.trans _ _ _ _ _ _ ab c
  have de := EvalsToInTime.trans _ _ _ _ _ _ d e
  have all := EvalsToInTime.trans _ _ _ _ _ _ abc de
  have i : initList machine (encodePair (x,w)) =
      cf (some 0) (List.replicate x.length true++false::(x++w)) [] [] [] := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change encodePair (x,w) = _
      simp [encodePair,cf,List.append_assoc]
  have o : haltList machine (separated (x,w)) = cf none [] [] [] (w.map some++none::x.map some) := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change separated (x,w) = _
      simp [separated,cf,List.append_assoc]
  change EvalsToInTime _ (initList machine _) (some (haltList machine _)) _
  rw [i,o]
  convert all using 1; omega

noncomputable def compiler : TM2ComputableInPolyTime encodePair separated id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Option Bool)
  time := 2*Polynomial.X+5
  outputsFun := by
    rintro ⟨x,w⟩
    have r := run x w
    change TM2OutputsInTime machine ((encodePair (x,w)).map id) (some ((separated (x,w)).map id)) _
    rw [List.map_id,List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encodePair]; omega)}

end ToSeparator
end PathExtension.Frame
