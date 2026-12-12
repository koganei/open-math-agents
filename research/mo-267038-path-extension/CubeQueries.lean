import CubeBits
namespace PathExtension.PlanarCube.Writer
open Turing BoundedRows WordOps UnaryOps
open BoardAccess (Data input pins ord numPaths picked pickedAt pathCountAt dimAt present mask fieldTest colorAt
  colorNat chooseTest identity color_picked)
open WordProgram (uniform)

section
variable {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {i j : C → ℕ}

noncomputable def posAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => position (s c) (i c)) :=
  div (sub I (dimAt S)) (constNat e 4)

noncomputable def portAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => port (s c) (i c)) :=
  mod (sub I (dimAt S)) (constNat e 4)

noncomputable def orientedTest (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (J : Unary e j) :
    Test e (fun c => oriented (s c) (i c) (j c)) := by
  let n := dimAt S
  let loc := add J (mul n I)
  let free := andTest (fieldTest S loc 0) (notTest (mask.test S loc))
  let row := div (pickedAt S (posAt S J)) n
  let col := mod (pickedAt S (posAt S I)) n
  let zero := constNat e 0
  let zI := eqNat (portAt S I) zero
  let zJ := eqNat (portAt S J) (constNat e 1)
  let different := notTest (eqNat (portAt S I) (portAt S J))
  let same := eqNat (posAt S I) (posAt S J)
  let left := andTest (eqNat I row) zJ
  let right := andTest (eqNat J col) zI
  let internal := andTest same (andTest different (notTest (andTest zI zJ)))
  let pcb := chooseTest (lt I n) (chooseTest (lt J n) free left) (chooseTest (lt J n) right internal)
  refine uniform pcb (fun c => ?_)
  change [if decide (i c<(s c).n) then (if decide (j c<(s c).n) then present (s c) (j c+(s c).n*i c) && !BoardAccess.marked (s c) (j c+(s c).n*i c)
    else decide (i c=endpoint (s c) (j c)/(s c).n) && decide (port (s c) (j c)=1)) else
    (if decide (j c<(s c).n) then decide (j c=endpoint (s c) (i c)%(s c).n) && decide (port (s c) (i c)=0)
    else decide (position (s c) (i c)=position (s c) (j c)) && (!decide (port (s c) (i c)=port (s c) (j c)) && !(decide (port (s c) (i c)=0) && decide (port (s c) (j c)=1))))]=_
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
def request (d : Data) (i : Fin (numPaths d)) : Fin 4 → Fin (total d) :=
  let s := (ord d).symm i
  vertices (halves (side d)) (PlanarCube.markTile (number d) s (givenColor d.table s.val))

def pinPort (k : Spin) (j : Fin 4) : ℕ :=
  (![ (pin k).rightEnd,(pin k).left,(pin k).right,(pin k).leftEnd] j).val

def selectPort (c : ℕ) (j : Fin 4) :=
  if decide (c=0) then pinPort 0 j else if decide (c=1) then pinPort 1 j else pinPort 2 j

theorem select_correct (c : Spin) (j : Fin 4) : selectPort c.val j=pinPort c j := by
  fin_cases c <;> rfl

def requestedPort (d : Data) (i : ℕ) (j : Fin 4) := selectPort (colorNat d (picked d i)) j

def labelNat (d : Data) (i : ℕ) (j : Fin 4) :=
  (if j=0 ∨ j=2 then side d else 0)+(d.n+(requestedPort d i j+4*i))

theorem request_index (d : Data) (i : Fin (numPaths d)) (j : Fin 4) :
    (request d i j).val=labelNat d i.val j := by
  let s := (ord d).symm i
  let c := givenColor d.table s.val
  have eq : ord d s=i := (ord d).apply_symm_apply _
  have exactPort : requestedPort d i.val j=pinPort c j := by
    rw [requestedPort,color_picked,select_correct]
  unfold labelNat
  rw [exactPort]
  fin_cases j
  · change side d+(number d (.inr (s,(pin c).rightEnd))).val=_
    rw [pin_number,eq]
    simp [pinPort]
  · change (number d (.inr (s,(pin c).left))).val=_
    rw [pin_number,eq]
    simp [pinPort]
  · change side d+(number d (.inr (s,(pin c).right))).val=_
    rw [pin_number,eq]
    simp [pinPort]
  · change (number d (.inr (s,(pin c).leftEnd))).val=_
    rw [pin_number,eq]
    simp [pinPort]

noncomputable def labelAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (K : Unary e k) (j : Fin 4) :
    Unary e (fun q => labelNat (s q) (k q) j) := by
  let c := colorAt S (pickedAt S K)
  let port : Unary e (fun q => requestedPort (s q) (k q) j) :=
    branch (eqNat c (constNat e 0)) (constNat e (pinPort 0 j))
      (branch (eqNat c (constNat e 1)) (constNat e (pinPort 1 j)) (constNat e (pinPort 2 j)))
  let offset : Unary e (fun q => if j=0 ∨ j=2 then side (s q) else 0) := by
    by_cases h : j=0 ∨ j=2
    · simpa only [if_pos h] using sideAt S
    · simpa only [if_neg h] using constNat e 0
  exact add offset (add (dimAt S) (add port (mul (constNat e 4) K)))

end PathExtension.PlanarCube.Writer
