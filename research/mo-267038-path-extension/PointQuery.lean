import FocusIndex
import WordChoice
namespace PathExtension.PointQuery
open Turing CLRS.Chapter34.Turing.PolyBuilder
open ThreeCNF.SharedNAE (uniform thenWord substitute)
open WordOps

abbrev At {D X : Type} (e : D → List X) := (d : D) × Fin (e d).length

def pointed {D X : Type} (e : D → List X) (p : At e) := Focus.point (e p.1) p.2.val
def positions {D X : Type} (e : D → List X) (d : D) : List (At e) :=
  (List.finRange (e d).length).map (fun i => ⟨d,i⟩)

theorem points_exact {D X : Type} (e : D → List X) (d : D) :
    Records.pack (Focus.rows (e d))=Records.framed (pointed e) (positions e d) := by
  rw [Focus.rows_positions]
  simp only [Records.framed,positions,List.map_map,Function.comp_def,pointed]

/-- The loop body may assume its input is a valid one-position marking. Its source
type retains the original object and the index, even when source letters repeat. -/
noncomputable def generate {D X : Type} [Inhabited X] [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime e (Records.framed (pointed e)) (positions e) := by
  let base := Interop.reindex e (Focus.compiler X)
  refine {base with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,points_exact] using base.outputsFun d

noncomputable def each {D X Y : Type} [Inhabited X] [Fintype X] [Fintype Y] {e : D → List X}
    {f : At e → List Y} (M : TM2ComputableInPolyTime (pointed e) id f) :
    TM2ComputableInPolyTime e id (fun d => (positions e d).flatMap f) := by
  let witness := TM2Comp.TM2ComputableInPolyTime.comp_scratch (generate e) (batch M)
  exact Classical.choice witness

noncomputable def existsPos {D X : Type} [Inhabited X] [Fintype X] {e : D → List X}
    {f : At e → Bool} (M : Test (pointed e) f) : Test e (fun d => (positions e d).any f) := by
  let answers := each M
  refine uniform (thenWord answers (statefulFlatMap_computableInPolyTime anySpec)) (fun d => ?_)
  change rewriteStatefulFlatMapFrom anySpec false ((positions e d).flatMap fun p => [f p])=_
  rw [any_run]
  simp

def scanSpec {S X Y : Type} (initial : S) (step : S → X → S) (emit : S → List Y) :
    StatefulFlatMapSpec S X Y where
  initial := initial
  action q x := ([],step q x)
  finish := emit

theorem scan_eq {S X Y : Type} (initial q : S) (step : S → X → S) (emit : S → List Y) (xs : List X) :
    rewriteStatefulFlatMapFrom (scanSpec initial step emit) q xs=emit (xs.foldl step q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

noncomputable def scan {D S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (e : D → List X)
    (q : S) (step : S → X → S) (emit : S → List Y) :
    TM2ComputableInPolyTime e id (fun d => emit ((e d).foldl step q)) :=
  uniform (Interop.reindex e (statefulFlatMap_computableInPolyTime (scanSpec q step emit)))
    (fun d => scan_eq _ _ _ _ (e d))

def markedOutput {X Y : Type} (f : X → List Y) (m : Focus.Mark X) := if m.2 then f m.1 else []

theorem clear_output {X Y : Type} (f : X → List Y) (xs : List X) :
    (xs.map Focus.clear).flatMap (markedOutput f)=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem one_output {X Y : Type} (f : X → List Y) (xs : List X) (i : Fin xs.length) :
    (Focus.point xs i.val).flatMap (markedOutput f)=f (xs.get i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change f x++(xs.map Focus.clear).flatMap (markedOutput f)=f x
      rw [clear_output,List.append_nil]
    · exact ih j

noncomputable def letter {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (f : X → List Y) :
    TM2ComputableInPolyTime (pointed e) id (fun p => f ((e p.1).get p.2)) :=
  uniform (Interop.reindex (pointed e) (substitute (markedOutput f))) (fun p => one_output f (e p.1) p.2)

theorem erase_point {X : Type} (w : List X) (i : ℕ) : (Focus.point w i).map Prod.fst=w := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih => cases i with
    | zero => simp [Focus.point,Focus.chosen,Focus.clear,List.map_map,Function.comp_def]
    | succ i => exact congrArg (x::·) (ih i)

noncomputable def forget {D X : Type} [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime (pointed e) e Sigma.fst := by
  let M := Interop.reindex (pointed e) (mapLetters (Prod.fst : Focus.Mark X → X))
  refine {M with outputsFun := fun p => ?_}
  have eq : (pointed e p).map Prod.fst=e p.1 := erase_point _ _
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun p

end PathExtension.PointQuery

