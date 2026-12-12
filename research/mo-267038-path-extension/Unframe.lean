import Frame
namespace PathExtension.Frame.FromSeparator
open Turing TM2 StateTransition OMA.S_mo_267038 Tape

abbrev alphabet : Tape → Type
  | input => Option Bool
  | _ => Bool

abbrev Cmd := TM2.Stmt alphabet (Fin 5) (Option Bool)
def jump (i : Fin 5) : Cmd := .load (fun _ => none) (.goto (fun _ => i))
def prog (i : Fin 5) : Cmd := ![
  .pop input (fun _ x => x.join) (.branch Option.isSome (.push buffer (fun x => x.getD false) (jump 0)) (jump 1)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output (fun x => x.getD false) (jump 1)) (jump 2)),
  .pop input (fun _ x => x.join) (.branch Option.isSome
    (.push buffer (fun x => x.getD false) (.push marks (fun _ => true) (jump 2))) (jump 3)),
  .pop buffer (fun _ x => x) (.branch Option.isSome
    (.push output (fun x => x.getD false) (jump 3)) (.push output (fun _ => false) (jump 4))),
  .pop marks (fun _ x => x) (.branch Option.isSome (.push output (fun _ => true) (jump 4)) (.load (fun _ => none) .halt))] i

abbrev machine : FinTM2 where
  K := Tape
  k₀ := input
  k₁ := output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

def cf (i : Option (Fin 5)) (s : List (Option Bool)) (cs rs out : List Bool) : machine.Cfg :=
  ⟨i,none,fun | input => s | marks => cs | buffer => rs | output => out⟩

theorem copy_w (b : Bool) (s : List (Option Bool)) (rs : List Bool) : machine.step (cf (some 0) (some b::s) [] rs []) =
    some (cf (some 0) s [] (b::rs) []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem separator (s : List (Option Bool)) (rs : List Bool) : machine.step (cf (some 0) (none::s) [] rs []) =
    some (cf (some 1) s [] rs []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem emit_w (b : Bool) (s : List (Option Bool)) (rs out : List Bool) : machine.step (cf (some 1) s [] (b::rs) out) =
    some (cf (some 1) s [] rs (b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch_x (s : List (Option Bool)) (out : List Bool) : machine.step (cf (some 1) s [] [] out) =
    some (cf (some 2) s [] [] out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_x (b : Bool) (s : List (Option Bool)) (cs rs out : List Bool) : machine.step (cf (some 2) (some b::s) cs rs out) =
    some (cf (some 2) s (true::cs) (b::rs) out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch_emit (cs rs out : List Bool) : machine.step (cf (some 2) [] cs rs out) =
    some (cf (some 3) [] cs rs out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem emit_x (b : Bool) (cs rs out : List Bool) : machine.step (cf (some 3) [] cs (b::rs) out) =
    some (cf (some 3) [] cs rs (b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem prefix_sep (cs out : List Bool) : machine.step (cf (some 3) [] cs [] out) =
    some (cf (some 4) [] cs [] (false::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem emit_mark (cs out : List Bool) : machine.step (cf (some 4) [] (true::cs) [] out) =
    some (cf (some 4) [] cs [] (true::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem finish (out : List Bool) : machine.step (cf (some 4) [] [] [] out) =
    some (cf none [] [] [] out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

def stageW (w rs : List Bool) (s : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 0) (w.map some++none::s) [] rs [])
    (some (cf (some 1) s [] (w.reverse++rs) [])) (w.length+1) := by
  induction w generalizing rs with
  | nil => exact PairMachine.oneStep (separator _ _)
  | cons b w ih =>
    simpa [List.append_assoc] using PairMachine.prepend (copy_w b _ rs) (ih (b::rs))

def emitW (s : List (Option Bool)) (rs out : List Bool) : EvalsToInTime machine.step
    (cf (some 1) s [] rs out) (some (cf (some 2) s [] [] (rs.reverse++out))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (switch_x _ _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (emit_w b s rs out) (ih (b::out))

def stageX (x cs rs out : List Bool) : EvalsToInTime machine.step
    (cf (some 2) (x.map some) cs rs out)
    (some (cf (some 3) [] (List.replicate x.length true++cs) (x.reverse++rs) out)) (x.length+1) := by
  induction x generalizing cs rs with
  | nil => exact PairMachine.oneStep (switch_emit _ _ _)
  | cons b x ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move,List.append_assoc] using
      PairMachine.prepend (copy_x b _ cs rs out) (ih (true::cs) (b::rs))

def emitX (cs rs out : List Bool) : EvalsToInTime machine.step
    (cf (some 3) [] cs rs out) (some (cf (some 4) [] cs [] (false::(rs.reverse++out)))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (prefix_sep _ _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (emit_x b cs rs out) (ih (b::out))

def emitHeader (n : ℕ) (out : List Bool) : EvalsToInTime machine.step
    (cf (some 4) [] (List.replicate n true) [] out)
    (some (cf none [] [] [] (List.replicate n true++out))) (n+1) := by
  induction n generalizing out with
  | zero => exact PairMachine.oneStep (finish _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (emit_mark _ out) (ih (true::out))

def run (x w : List Bool) : TM2OutputsInTime machine (separated (x,w)) (some (encodePair (x,w)))
    (3*x.length+2*w.length+5) := by
  have a := stageW w [] (x.map some)
  have b := emitW (x.map some) w.reverse []
  have c := stageX x [] [] w
  have d := emitX (List.replicate x.length true) x.reverse w
  have e := emitHeader x.length (false::(x++w))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d
  have ab := EvalsToInTime.trans _ _ _ _ _ _ a b
  have abc := EvalsToInTime.trans _ _ _ _ _ _ ab c
  have de := EvalsToInTime.trans _ _ _ _ _ _ d e
  have all := EvalsToInTime.trans _ _ _ _ _ _ abc de
  have i : initList machine (separated (x,w)) = cf (some 0) (w.map some++none::x.map some) [] [] [] := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change separated (x,w) = _
      simp [separated,cf,List.append_assoc]
  have o : haltList machine (encodePair (x,w)) =
      cf none [] [] [] (List.replicate x.length true++false::(x++w)) := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change encodePair (x,w) = _
      simp [encodePair,cf,List.append_assoc]
  change EvalsToInTime _ (initList machine _) (some (haltList machine _)) _
  rw [i,o]
  convert all using 1; omega

noncomputable def compiler : TM2ComputableInPolyTime separated encodePair id where
  tm := machine
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := 3*Polynomial.X+5
  outputsFun := by
    rintro ⟨x,w⟩
    have r := run x w
    change TM2OutputsInTime machine ((separated (x,w)).map id) (some ((encodePair (x,w)).map id)) _
    rw [List.map_id,List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [separated]; omega)}

end PathExtension.Frame.FromSeparator
