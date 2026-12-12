import BoardAdj
namespace PathExtension.BoardAccess
open Turing WordOps BoundedRows UnaryOps
open ThreeCNF.SharedNAE (uniform)

noncomputable def chooseTest {C A : Type} [Fintype A] {e : C → List A} {p q r : C → Bool}
    (P : Test e p) (Q : Test e q) (R : Test e r) : Test e (fun c => if p c then q c else r c) := by
  refine uniform (orTest (andTest P Q) (andTest (notTest P) R)) (fun c => ?_)
  change [(p c && q c) || (!p c && r c)]=[if p c then q c else r c]
  cases p c <;> simp

section
variable {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {i j : C → ℕ}

noncomputable def posAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => position (s c) (i c)) :=
  div (sub I (dimAt S)) (constNat e 3)

noncomputable def portAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => port (s c) (i c)) :=
  mod (sub I (dimAt S)) (constNat e 3)

noncomputable def colorAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => colorNat (s c) (i c)) :=
  branch (fieldTest S I 1) (branch (fieldTest S I 2) (constNat e 2) (constNat e 1)) (constNat e 0)

noncomputable def orientedTest (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (J : Unary e j) :
    Test e (fun c => oriented (s c) (i c) (j c)) := by
  let n := dimAt S
  let loc := add J (mul n I)
  let free := andTest (fieldTest S loc 0) (notTest (mask.test S loc))
  let row := div (pickedAt S (posAt S J)) n
  let col := mod (pickedAt S (posAt S I)) n
  let zero := constNat e 0
  let zI := eqNat (portAt S I) zero
  let zJ := eqNat (portAt S J) zero
  let same := eqNat (posAt S I) (posAt S J)
  let left := andTest (eqNat I row) zJ
  let right := andTest (eqNat J col) zI
  let internal := andTest same (notTest (andTest zI zJ))
  let pcb := chooseTest (lt I n) (chooseTest (lt J n) free left) (chooseTest (lt J n) right internal)
  refine uniform pcb (fun c => ?_)
  change [if decide (i c<(s c).n) then (if decide (j c<(s c).n) then present (s c) (j c+(s c).n*i c) && !marked (s c) (j c+(s c).n*i c)
    else decide (i c=endpoint (s c) (j c)/(s c).n) && decide (port (s c) (j c)=0)) else
    (if decide (j c<(s c).n) then decide (j c=endpoint (s c) (i c)%(s c).n) && decide (port (s c) (i c)=0)
    else decide (position (s c) (i c)=position (s c) (j c)) && !(decide (port (s c) (i c)=0) && decide (port (s c) (j c)=0)))]=_
  simp [oriented]

noncomputable def adjacencyTest (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (J : Unary e j) :
    Test e (fun c => rawAdj (s c) (i c) (j c)) := by
  let n := sideAt S
  let off : Test e (fun _ => false) := constant e [false]
  let lr := orientedTest S I (sub J n)
  let rl := orientedTest S J (sub I n)
  let M := chooseTest (lt I n) (chooseTest (lt J n) off lr) (chooseTest (lt J n) rl off)
  refine uniform M (fun c => ?_)
  change [if decide (i c<side (s c)) then (if decide (j c<side (s c)) then false else oriented (s c) (i c) (j c-side (s c)))
    else (if decide (j c<side (s c)) then oriented (s c) (j c) (i c-side (s c)) else false)]=_
  simp [rawAdj]

end
end PathExtension.BoardAccess

