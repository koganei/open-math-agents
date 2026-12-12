import PortCost
import RawSwitches
import FrameCost
namespace OrderedSwaps.Table
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost
open PaperLib.Computability (polyTime_list_append)
variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {x y i c : D → ℕ}

theorem stubsM (W : Bin e w) : U e (fun d => stubs (w d)) := qmul (dimensionM W) (dimensionM W)
theorem rowM (W : Bin e w) (X : U e x) : U e (fun d => rowId (w d) (x d)) := qdiv X (dimensionM W)
theorem colM (W : Bin e w) (X : U e x) : U e (fun d => colId (w d) (x d)) := qmod X (dimensionM W)
theorem liveM (W : Bin e w) (X : U e x) : B e (fun d => liveAt (w d) (x d)) :=
  valueM W (rowM W X) (colM W X) (qconst 0)
theorem freeM (W : Bin e w) (X : U e x) : B e (fun d => freeAt (w d) (x d)) :=
  (liveM W X).and (qeq (pinNumberM W (rowM W X) (colM W X)) (qconst 0))
theorem locationM (W : Bin e w) (left : Bool) (I : U e i) (C : U e c) :
    U e (fun d => location (w d) left (i d) (c d)) := coordM (dimensionM W) (choiceM W left I) C

theorem finalColorM (W : Bin e w) (X : U e x) : U e (fun d => finalColor (w d) (x d)) := by
  let test (k : ℕ) := qeq (rowM W X) (locationM W false (colM W X) (qconst k))
  apply ((test 0).ite (qconst 0) ((test 1).ite (qconst 1) (qconst 2))).of_eq
  intro d; simp [finalColor]

theorem targetM (W : Bin e w) (X : U e x) : U e (fun d => targetAt (w d) (x d)) :=
  (liveM W X).ite (qadd (qmul (colM W X) (dimensionM W)) (locationM W true (colM W X) (finalColorM W X))) X

theorem classM (W : Bin e w) (phase : ℕ) (X : U e x) : U e (fun d => classAt (w d) phase (x d)) := by
  let rest := qadd (dimensionM W) X
  by_cases a : phase=0
  · exact ((freeM W X).ite (rowM W X) rest).of_eq (fun d => by simp [classAt,a])
  by_cases b : phase=1
  · exact ((liveM W X).ite (colM W X) rest).of_eq (fun d => by simp [classAt,b])
  exact (finalColorM W X).of_eq (fun d => by simp [classAt,a,b])

def emit (p : ℕ × ℕ) := OMA.S_mo_464686.encodeIndex p.1 ++ OMA.S_mo_464686.encodeIndex p.2
theorem oneM (W : Bin e w) (X : U e x) (Y : U e y) (phase : ℕ) :
    Bin e (fun d => if x d≠y d ∧ classAt (w d) phase (x d)=classAt (w d) phase (y d)
      then emit (x d,y d) else []) := by
  let test := (qeq X Y).not.and (qeq (classM W phase X) (classM W phase Y))
  let body := polyTime_list_append (putDelimit (binary X)) (putDelimit (binary Y))
  apply (test.ite body (qconst [])).of_eq
  intro d; simp [emit,OMA.S_mo_464686.encodeIndex]

theorem filter_body (w : Word) (phase x : ℕ) (ys : List ℕ) :
    ys.flatMap (fun y => if x≠y ∧ classAt w phase x=classAt w phase y then emit (x,y) else []) =
      (((ys.filter (fun y => decide (x≠y ∧ classAt w phase x=classAt w phase y))).map (fun y => (x,y))).flatMap emit) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x≠y ∧ classAt w phase x=classAt w phase y
    · simp only [List.flatMap_cons,if_pos h,List.filter_cons,decide_eq_true h,List.map_cons,if_true,ih]
    · simp only [List.flatMap_cons,if_neg h,List.filter_cons,decide_eq_false h,Bool.false_eq_true,if_false,List.nil_append,ih]

theorem bandM (W : Bin e w) (phase : ℕ) : Bin e (fun d => (band (w d) phase).flatMap emit) := by
  let outer := (qfst (eb:=unaryUnit)).comp W
  let inner := (qfst (eb:=unaryUnit)).comp outer
  let a := (qfst (eb:=unaryUnit)).comp (qsnd (ea:=e) (eb:=unaryUnit))
  let row := (stubsM outer).build_flatMap_bool (oneM inner a qsnd phase)
  apply ((stubsM W).build_flatMap_bool row).of_eq
  intro d
  simp only [Function.comp_apply,band,List.flatMap_assoc,filter_body]

theorem writeM (W : Bin e w) : Bin e (fun d => write (w d)) := by
  let next := targetM ((qfst (eb:=unaryUnit)).comp W) qsnd
  let target := putDelimit ((stubsM W).build_flatMap_bool (putDelimit (binary next)))
  let swaps := polyTime_list_append (polyTime_list_append (bandM W 0) (bandM W 1)) (bandM W 2)
  let reject := qconst (ea:=e) (eb:=id) (encodeInstance [1,0] [])
  apply ((allRowsM W).ite (polyTime_list_append target swaps) reject).of_eq
  intro d
  cases h : allRows (w d) <;> simp [write,output,h,encodeInstance,encodeWords,List.flatMap_map,
    OMA.S_mo_464686.encodeIndex,List.append_assoc]
  rfl
end OrderedSwaps.Table
