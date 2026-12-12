import ThreeLayout
namespace OrderedSwaps.Cost
open OMA.S_mo_464686 Computability P156
open PaperLib.Computability (polyTime_list_append)
variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {i j : D → ℕ}

theorem middleM (W : Bin e w) (I : U e i) (J : U e j) :
    U e (fun d => (layout (w d)).middle (i d) (j d)) :=
  qadd (portM W (countM W) 0) (posM W I J)
theorem otherM (W : Bin e w) (I : U e i) :
    U e (fun d => (layout (w d)).other (i d)) := by
  apply ((qlt I (stagesM W)).ite (qadd (stagesM W) I) (qsub I (stagesM W))).of_eq
  intro d; by_cases h : i d < stages (w d) <;> simp [Layout.other,layout,h]
theorem prevM (W : Bin e w) (I : U e i) (J : U e j) :
    U e (fun d => (layout (w d)).prev (i d) (j d)) := by
  apply ((qeq J (pinM W I false)).ite (portM W I 0)
    ((qeq J (pinM W I true)).ite (portM W I 1) (middleM W I J))).of_eq
  intro d; simp [Layout.prev,project]

theorem lineM (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).line (i d)).flatMap OMA.S_mo_464686.encodeIndex) := by
  apply ((wideM W).build_flatMap_bool (indexM (prevM (qfst.comp W) (qfst.comp I) qsnd))).of_eq
  intro d; simp [Layout.line,List.flatMap_map]
theorem atPortM (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).atPort (i d)).flatMap OMA.S_mo_464686.encodeIndex) := by
  let idx := otherM W I
  let emit (b : Bool) := indexM (middleM W idx (pinM W idx b))
  apply (polyTime_list_append (emit false) (emit true)).of_eq
  intro d; simp [Layout.atPort,project]
theorem atMiddleM (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).atMiddle (i d)).flatMap OMA.S_mo_464686.encodeIndex) := by
  apply ((wideM W).build_flatMap_bool (indexM (posM (qfst.comp W) (qfst.comp (qadd I (qconst 1))) qsnd))).of_eq
  intro d; simp [Layout.atMiddle,List.flatMap_map]
theorem target3M (W : Bin e w) :
    Bin e (fun d => (layout (w d)).target3.flatMap OMA.S_mo_464686.encodeIndex) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let old := (countM W).build_flatMap_bool (lineM w' qsnd)
  let last := polyTime_list_append (writeLast W false) (writeLast W true)
  let parked := (countM W).build_flatMap_bool (atPortM w' qsnd)
  let delays := (countM W).build_flatMap_bool (atMiddleM w' qsnd)
  apply (polyTime_list_append (polyTime_list_append old last) (polyTime_list_append parked delays)).of_eq
  intro d; simp [Layout.target3,List.flatMap_assoc,List.flatMap_map,List.append_assoc,layout]

theorem layer3M (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).layer3 (i d)).flatMap encPair) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let i' := (qfst (eb:=unaryUnit)).comp I
  let center := middleM w' i' qsnd
  let start := (wideM W).build_flatMap_bool (pairM (posM w' i' qsnd) center)
  let stop := (wideM W).build_flatMap_bool (pairM center (posM w' (qadd i' (qconst 1)) qsnd))
  let a := pinM W I false
  let b := pinM W I true
  let bar := pairM (middleM W I a) (middleM W I b)
  let links := polyTime_list_append (pairM (posM W I a) (portM W I 0)) (pairM (posM W I b) (portM W I 1))
  apply (polyTime_list_append (polyTime_list_append bar start) (polyTime_list_append stop links)).of_eq
  intro d; simp [Layout.layer3,Layout.first,Layout.second,Layout.a,Layout.b,project,List.flatMap_map,List.append_assoc]

theorem ring4M (W : Bin e w) (I : U e i) :
    Bin e (fun d => ((layout (w d)).ring4 (i d)).flatMap encPair) := by
  let a := portM W I 0
  let b := portM W I 1
  let c := portM W (qadd (stagesM W) I) 0
  let d := portM W (qadd (stagesM W) I) 1
  apply (polyTime_list_append (polyTime_list_append (pairM d a) (pairM b c))
    (polyTime_list_append (pairM c d) (pairM a b))).of_eq
  intro x; simp [Layout.ring4,List.append_assoc,layout]

theorem moves3M (W : Bin e w) : Bin e (fun d => (layout (w d)).moves3.flatMap encPair) := by
  let w' := (qfst (eb:=unaryUnit)).comp W
  let layers := (countM W).build_flatMap_bool (layer3M w' qsnd)
  let cleanup := (stagesM W).build_flatMap_bool (ring4M w' qsnd)
  apply (polyTime_list_append layers cleanup).of_eq
  intro d; simp [Layout.moves3,List.flatMap_assoc,layout]

def write3 (w : Word) := encodeInstance (layout w).target3 (layout w).moves3
theorem write3M (W : Bin e w) : Bin e (fun d => write3 (w d)) :=
  polyTime_list_append (putDelimit (target3M W)) (moves3M W)

end OrderedSwaps.Cost
