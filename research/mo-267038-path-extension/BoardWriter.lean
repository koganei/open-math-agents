import BoardRequests
namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps UnaryOps GraphLayout
open ThreeCNF.SharedNAE (uniform)

def layout : Layout Data where
  n := total
  vbound := total
  pbound := numPaths
  vertex _ i := some i
  vertex_order _ := by simp
  path d i := some (request d i)
  edge d u v := rawAdj d u.val v.val

theorem listed_requests (d : Data) :
    layout.paths d = (listedMarks (pins d) (marks_nodup d.table)).map (fun s =>
      vertices (halves (side d)) (markTile (number d) s (givenColor d.table s.val))) := by
  change (List.finRange (numPaths d)).filterMap (fun i => some (request d i))=_
  simp only [List.filterMap_eq_map',listedMarks,List.map_map]
  rfl

theorem layout_word (d : Data) : layout.word d=compileTable d.table := by
  rw [layout.word_order,listed_requests]
  change List.replicate (total d) true ++ [false] ++
    ((List.finRange (total d)).flatMap (fun u => (List.finRange (total d)).map (fun v => rawAdj d u.val v.val))) ++ _ = _
  simp_rw [raw_bit]
  unfold compileTable compiledWord
  change _ = List.replicate (total d) true ++ false::((_ ++ _))
  simp only [List.append_assoc,List.singleton_append]
  rfl

noncomputable def queries : layout.Queries input where
  vertices := totalAt (identity input)
  requests := pathCountAt (identity input)
  header := constant (BoundedRows.inner input total) [true]
  edge := by
    let first := outer input total
    let base := lift layout.afterV first
    let u := lift layout.afterV (counter input total)
    let v := counter (BoundedRows.inner input total) layout.afterV
    exact adjacencyTest base u v
  vertexLabel j := by
    let first := outer input numPaths
    let base := lift layout.afterP first
    let k := lift layout.afterP (counter input numPaths)
    let v := counter (BoundedRows.inner input numPaths) layout.afterP
    let test := eqNat v (labelAt base k j)
    refine uniform test (fun q => ?_)
    change [decide (q.2.val=labelNat q.1.1 q.1.2.val j)]=[decide (q.2=request q.1.1 q.1.2 j)]
    rw [←request_index]
    simp only [Fin.ext_iff]

/-- The complete precolored-table to path-graph transformation has an explicit
polynomial-time finite-alphabet TM2 implementation, including numbering, pin
lookup and each bit of the final adjacency matrix and prescribed path labels. -/
noncomputable def tableMachine : TM2ComputableInPolyTime input id (fun d => compileTable d.table) :=
  uniform (layout.writer input queries) layout_word

theorem table_answer (d : Data) (h : cubic (sourceBoard d.table)) :
    OMA.S_mo_267038.Recognition (compileTable d.table) ↔ compatible d.table := table_correct _ h

theorem table_promise (d : Data) (h : cubic (sourceBoard d.table)) : promised (compileTable d.table) := table_promised _ h

/-- When the earlier cubic-completion stage provides the canonical table, the full
final graph writer composes with it directly, without any raw-word parsing obligation. -/
noncomputable def afterTable {C A : Type} {e : C → List A} {f : C → Data}
    (M : TM2ComputableInPolyTime e input f) : TM2ComputableInPolyTime e id (fun c => compileTable (f c).table) := by
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch M tableMachine
  exact Classical.choice both

end PathExtension.BoardAccess

