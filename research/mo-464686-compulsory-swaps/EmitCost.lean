import AddressCost
namespace OrderedSwaps.Cost
open OMA.S_mo_464686 Computability P156
open PaperLib.Computability (polyTime_list_append)

variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {i : D → ℕ}
theorem writeRegular (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).regular (i d)).flatMap OMA.S_mo_464686.encodeIndex) := by
  apply ((wideM W).build_flatMap_bool (indexM (oldM (qfst.comp W) (qfst.comp I) qsnd))).of_eq
  intro d; simp [Layout.regular,List.flatMap_map]

theorem writeLast (W : Bin e w) (copy : Bool) :
    Bin e (fun d => ((layout (w d)).last.map (fun j => if copy then wires (w d)+j else j)).flatMap OMA.S_mo_464686.encodeIndex) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let j := labelM w' qsnd
  cases copy with
  | false =>
    apply ((wiresM W).build_flatMap_bool (indexM j)).of_eq
    intro d; simp [Layout.last,layout,List.flatMap_map]
  | true =>
    apply ((wiresM W).build_flatMap_bool (indexM (qadd (wiresM w') j))).of_eq
    intro d; simp [Layout.last,layout,List.flatMap_map]

theorem writeParked (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).parked (i d)).flatMap OMA.S_mo_464686.encodeIndex) := by
  let idx := qadd I (qconst 1)
  let emit (b : Bool) := indexM (posM W idx (pinM W I b))
  apply (polyTime_list_append (emit false) (emit true)).of_eq
  intro d; simp [Layout.parked,project]

theorem writeTarget (W : Bin e w) : Bin e (fun d => ((layout (w d)).targetList).flatMap OMA.S_mo_464686.encodeIndex) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let old := (countM W).build_flatMap_bool (writeRegular w' qsnd)
  let last := polyTime_list_append (writeLast W false) (writeLast W true)
  let parked := (countM W).build_flatMap_bool (writeParked w' qsnd)
  apply (polyTime_list_append (polyTime_list_append old last) parked).of_eq
  intro d; simp [Layout.targetList,List.flatMap_assoc,List.flatMap_map,List.append_assoc,layout]

theorem writeRow (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).row (i d)).flatMap encPair) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let i' := (qfst (eb:=unaryUnit)).comp I
  let links := (wideM W).build_flatMap_bool (pairM (posM w' i' qsnd) (posM w' (qadd i' (qconst 1)) qsnd))
  let a := posM W I (pinM W I false)
  let b := posM W I (pinM W I true)
  let switches := polyTime_list_append (pairM a b) (polyTime_list_append (pairM a (portM W I 0)) (pairM b (portM W I 1)))
  apply (polyTime_list_append links switches).of_eq
  intro d; simp [Layout.row,Layout.a,Layout.b,project,List.flatMap_map]

theorem writeClean (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).clean (i d)).flatMap encPair) := by
  let x := portM W I 0
  let j := qadd (stagesM W) I
  let c := pairM x (portM W j 0)
  let b := pairM x (portM W I 1)
  let d := pairM x (portM W j 1)
  let dup {f : D → Word} (h : Bin e f) := polyTime_list_append h h
  apply (polyTime_list_append (dup c) (polyTime_list_append (dup b) (dup d))).of_eq
  intro d; simp [Layout.clean,List.append_assoc,layout]

theorem writeMoves (W : Bin e w) : Bin e (fun d => ((layout (w d)).swapList).flatMap encPair) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let layers := (countM W).build_flatMap_bool (writeRow w' qsnd)
  let cleanup := (stagesM W).build_flatMap_bool (writeClean w' qsnd)
  apply (polyTime_list_append layers cleanup).of_eq
  intro d; simp [Layout.swapList,List.flatMap_assoc,layout]

def write (w : Word) := encodeInstance (layout w).targetList (layout w).swapList
theorem writeMachine (W : Bin e w) : Bin e (fun d => write (w d)) :=
  polyTime_list_append (putDelimit (writeTarget W)) (writeMoves W)

theorem write_exact (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps) :
    write (encodeInstance t ps)=encodeInstance (expected t ps).1 (expected t ps).2 := by
  rw [write,layout_eq t ps valid,←Layout.asExpected]
end OrderedSwaps.Cost

