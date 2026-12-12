import FialaClause
import RectWriter
namespace PathExtension.FialaGrid
open Turing BoundedRows WordOps UnaryOps FialaCoordinates FialaPlacement
open ThreeCNF.SharedNAE (Triple encode graph uniform)
open Formula (VRow CRow Row rowIndex colIndex varIndex)

def cut (ts : List Triple) := splitAt (vars ts) (num ts)

def cell (ts : List Triple) (u v : ℕ) : Symbol :=
  if v<cut ts then (if u<cut ts then ringBlock (num ts) u v else none)
  else FialaClause.entry ts u ((v-cut ts)/6) ((v-cut ts)%6)

def grid : RectGrid.Grid (List Triple) where
  height ts := cut ts+num ts*9
  width ts := cut ts+num ts*6
  cell := cell

noncomputable def cutCode : Unary encode cut := mul varsCode (spanCode numCode)

noncomputable def code : grid.Code encode where
  height := add cutCode (mul numCode (constNat encode 9))
  width := add cutCode (mul numCode (constNat encode 6))
  cell {C A} _ {e s u v} S U V := by
    let h := RectGrid.compose S cutCode
    let m := RectGrid.compose S numCode
    let diff := sub V h
    let cons := constNat e 6
    let left := RectGrid.chooseWord (lt U h) (blockCode m U V) (constant e ([none] : List Symbol))
    let right := FialaClause.query S U (div diff cons) (mod diff cons)
    let M := RectGrid.chooseWord (lt V h) left right
    refine uniform M (fun d => ?_)
    by_cases hv : v d<cut (s d) <;> by_cases hu : u d<cut (s d) <;> simp [grid,cell,hv,hu]

theorem indexed (ts : List Triple) (a : Row (vars ts) (num ts)) (b : VRow (vars ts) (num ts) ⊕ (Fin (num ts) × Fin 6)) :
    grid.table ts (rowIndex (vars ts) (num ts) a) (colIndex (vars ts) (num ts) b)=Formula.board (instanceOf ts) a b := by
  let v := vars ts
  let m := num ts
  cases b with
  | inl b =>
    have hb : (varIndex v m b).val<cut ts := (varIndex v m b).isLt
    cases a with
    | inl a =>
      have ha : (varIndex v m a).val<cut ts := (varIndex v m a).isLt
      change (if (varIndex v m b).val<cut ts then (if (varIndex v m a).val<cut ts then _ else _) else _)=
        Formula.leftBoard v m (.inl a) b
      rw [if_pos hb,if_pos ha,Formula.left_at]
      exact ringBlock_correct a b
    | inr a =>
      change (if (varIndex v m b).val<cut ts then (if cut ts+(finProdFinEquiv a).val<cut ts then _ else _) else _)=
        Formula.leftBoard v m (.inr a) b
      rw [if_pos hb,if_neg (by omega : ¬cut ts+(finProdFinEquiv a).val<cut ts),Formula.left_empty]
  | inr b =>
    let j := (finProdFinEquiv b).val
    change (if cut ts+j<cut ts then _ else FialaClause.entry ts (rowIndex v m a).val ((cut ts+j-cut ts)/6) ((cut ts+j-cut ts)%6))=
      Formula.rightBoard (instanceOf ts) a b
    rw [if_neg (by omega : ¬cut ts+j<cut ts),Nat.add_sub_cancel_left]
    have h := finProdFinEquiv.symm_apply_apply b
    have divEq : j/6=b.1.val := congrArg (fun x : Fin m × Fin 6 => x.1.val) h
    have modEq : j%6=b.2.val := congrArg (fun x : Fin m × Fin 6 => x.2.val) h
    rw [divEq,modEq]
    exact FialaClause.entry_correct ts a b.1 b.2

theorem table_exact (ts : List Triple) :
    grid.table ts=Completion.pull (rowIndex (vars ts) (num ts)).symm (colIndex (vars ts) (num ts)).symm
      (Formula.board (instanceOf ts)) := by
  funext a b
  obtain ⟨x,rfl⟩ := (rowIndex (vars ts) (num ts)).surjective a
  obtain ⟨y,rfl⟩ := (colIndex (vars ts) (num ts)).surjective b
  unfold Completion.pull
  simp only [Equiv.symm_apply_apply]
  exact indexed ts x y

theorem cubic_input (ts : List Triple) : Completion.inRange (grid.table ts) 0 := by
  rw [table_exact]
  exact Completion.pull_range _ _ _ _ (Formula.board_range _)

theorem exact_word (ts : List Triple) : RectGrid.path grid ts=ThreeCNF.SharedNAE.graph ts := by
  rw [RectGrid.path_agrees grid ts (cubic_input ts),table_exact]
  rfl

noncomputable def graphMachine : TM2ComputableInPolyTime encode id ThreeCNF.SharedNAE.graph :=
  uniform (RectGrid.graphMachine code) exact_word

/-- NP-hardness of the exact binary recognition language of MathOverflow 267038.
The reduction produces a cubic bridgeless bipartite graph with disjoint prescribed
three-edge paths for every input to the canonical NAE construction. -/
theorem recognition_hard : OMA.S_mo_267038.NPHard OMA.S_mo_267038.Recognition :=
  ThreeCNF.SharedNAE.hard_of_canonical_graph graphMachine

end PathExtension.FialaGrid

