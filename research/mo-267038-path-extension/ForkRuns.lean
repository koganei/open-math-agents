import ForkSteps
namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

def rewind_input (x b : List (A m)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false false) none x b [])
    (some (inputCfg m n (take m false true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_input m n input output [] b []) (PairMachine.oneStep (flip_input m n input output b))
  | cons z x ih =>
    have r := PairMachine.prepend (read_input m n input output (z::x) b [])
      (PairMachine.prepend (stash_input m n input output z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def copy_input (b x : List (A m)) (y : List (A n)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false true) none x b y)
    (some ((leftFrame m n (b.reverse.map input++y)).lift (initList m (b.reverse++x)))) (2*b.length+2) := by
  induction b generalizing x y with
  | nil => exact PairMachine.prepend (read_dup m n input output x [] y) (PairMachine.oneStep (begin_left m n input output x y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_dup m n input output x (z::b) y)
      (PairMachine.prepend (duplicate m n input output z x b y) (ih (z::x) (input z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def rewind_output (x b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true false) none x b y)
    (some (outputCfg m n (take m true true) none [] (x.reverse++b) y)) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_output m n input output [] b y) (PairMachine.oneStep (flip_output m n input output b y))
  | cons z x ih =>
    have r := PairMachine.prepend (read_output m n input output (z::x) b y)
      (PairMachine.prepend (stash_output m n input output z x b y) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def join_output (b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true true) none [] b y)
    (some (haltList (machine m n input output) (b.reverse.map output++y))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_join m n input output [] y) (PairMachine.oneStep (finished m n input output y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_join m n input output (z::b) y)
      (PairMachine.prepend (prepend_output m n input output z b y) (ih (output z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (x.map input) (some z) u) :
    TM2OutputsInTime (machine m n input output) x (some (y.map output++z)) (4*x.length+t+u+4*y.length+9) := by
  let M := machine m n input output
  have a := rewind_input m n input output x []
  have b := copy_input m n input output x.reverse [] []
  have c := (leftFrame m n (x.map input)).invoke (program m n input output) (fun _ => rfl) first
  have d := PairMachine.oneStep (call_right m n input output y (x.map input))
  have e := (rightFrame m n y).invoke (program m n input output) (fun _ => rfl) second
  have f := rewind_output m n input output y [] z
  have g := join_output m n input output y.reverse z
  simp only [List.append_nil] at a f
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at b g
  rw [←start m n input output] at a
  rw [←return_right] at f
  have ab := EvalsToInTime.trans M.step _ _ _ _ _ a b
  have abc := EvalsToInTime.trans M.step _ _ _ _ _ ab c
  have abcd := EvalsToInTime.trans M.step _ _ _ _ _ abc d
  have abcde := EvalsToInTime.trans M.step _ _ _ _ _ abcd e
  have abcdef := EvalsToInTime.trans M.step _ _ _ _ _ abcde f
  have allSteps := EvalsToInTime.trans M.step _ _ _ _ _ abcdef g
  have clock : 4*x.length+t+u+4*y.length+9=
      (2*y.length+2)+((2*y.length+2)+(u+(1+(t+((2*x.length+2)+(2*x.length+2)))))) := by omega
  change EvalsToInTime M.step _ (some (haltList M _)) _
  rw [clock]
  exact allSteps

/-- Duplicate the input, run two polynomial-time machines, and concatenate their outputs. -/
noncomputable def append {D X Y : Type} [Fintype Y] {ea : D → List X} {f g : D → List Y}
    (P : TM2ComputableInPolyTime ea id f) (Q : TM2ComputableInPolyTime ea id g) :
    TM2ComputableInPolyTime ea id (fun d => f d++g d) := by
  let input := P.inputAlphabet.trans Q.inputAlphabet.symm
  let output := P.outputAlphabet.trans Q.outputAlphabet.symm
  letI : Fintype (B P.tm) := Fintype.ofEquiv Y P.outputAlphabet.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm input output,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := 4*Polynomial.X+P.time+Q.time+4*size+9, outputsFun := ?_}
  intro d
  let x := (ea d).map P.inputAlphabet.invFun
  let y := (f d).map P.outputAlphabet.invFun
  have hin : x.map input=(ea d).map Q.inputAlphabet.invFun := by
    simp [x,input,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have hout : y.map output=(f d).map Q.outputAlphabet.invFun := by
    simp [y,output,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have second := Q.outputsFun d
  rw [←hin] at second
  have r := fullRun P.tm Q.tm input output x y _ _ _ (P.outputsFun d) second
  rw [hout,←List.map_append] at r
  refine {r with steps_le_m := r.steps_le_m.trans ?_}
  have h := StackGrowth.size_bound P d
  change (f d).length ≤ size.eval (ea d).length at h
  simp [x,y]
  omega

end PathExtension.Fork

