import PipelineTransfer
namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (y.map wire) (some z) u) :
    TM2OutputsInTime (machine m n wire) x (some z) (t+4*y.length+u+5) := by
  let M := machine m n wire
  have one := (leftFrame m n).invoke (program m n wire) (fun _ => rfl) first
  change EvalsToInTime M.step ((leftFrame m n).lift (initList m x)) (some ((leftFrame m n).lift (haltList m y))) t at one
  rw [←start m n wire,after_left] at one
  have two := rewind m n wire y []
  have three := reload m n wire y.reverse []
  simp only [List.append_nil] at two
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at three
  have four := (rightFrame m n).invoke (program m n wire) (fun _ => rfl) second
  change EvalsToInTime M.step _ _ u at four
  have five := PairMachine.oneStep (after_right m n wire z)
  have a := EvalsToInTime.trans M.step _ _ _ _ _ one two
  have b := EvalsToInTime.trans M.step _ _ _ _ _ a three
  have c := EvalsToInTime.trans M.step _ _ _ _ _ b four
  have d := EvalsToInTime.trans M.step _ _ _ _ _ c five
  change EvalsToInTime M.step _ (some (haltList M z)) _
  have clock : t+4*y.length+u+5=1+(u+(2*y.length+2+(2*y.length+2+t))) := by omega
  rw [clock]
  exact d

/-- Polynomial-time composition for arbitrary input and output representations. Each callee
has private stacks. Two transfers relay the intermediate word without assuming it is nonempty. -/
noncomputable def compose {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (P : TM2ComputableInPolyTime ea eb f) (Q : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let wire := P.outputAlphabet.trans Q.inputAlphabet.symm
  let := Q.tm.Γk₀Fin
  letI : Fintype (B P.tm) := Fintype.ofEquiv (A Q.tm) wire.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm wire,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := P.time+4*size+Q.time.comp size+5, outputsFun := ?_}
  intro d
  let mid := (eb (f d)).map P.outputAlphabet.invFun
  have relay : mid.map wire=(eb (f d)).map Q.inputAlphabet.invFun := by
    simp [mid,wire,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  have second := Q.outputsFun (f d)
  rw [←relay] at second
  let run := fullRun P.tm Q.tm wire _ mid _ _ _ (P.outputsFun d) second
  refine {run with steps_le_m := run.steps_le_m.trans ?_}
  have len := StackGrowth.size_bound P d
  change (eb (f d)).length ≤ size.eval (ea d).length at len
  have limit := natEvalMono Q.time len
  simp [mid,Polynomial.eval_comp]
  omega

end PathExtension.Pipeline

