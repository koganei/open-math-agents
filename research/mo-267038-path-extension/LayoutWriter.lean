import GraphLayout
namespace PathExtension.GraphLayout.Layout
open Turing WordOps BoundedRows UnaryOps
open ThreeCNF.SharedNAE (uniform)

variable {D X : Type} [Fintype X] (L : Layout D) (e : D → List X)

/-- Each local query receives the original source and the chosen candidate indices.
It emits no bit for a skipped candidate. The common serializer handles all four
path labels, the complete adjacency matrix and the unary vertex count. -/
structure Queries where
  vertices : Unary e L.vbound
  requests : Unary e L.pbound
  header : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.header
  edge : TM2ComputableInPolyTime (BoundedRows.inner (BoundedRows.inner e L.vbound) L.afterV) id L.cell
  vertexLabel : ∀ j : Fin 4,TM2ComputableInPolyTime
    (BoundedRows.inner (BoundedRows.inner e L.pbound) L.afterP) id (L.label j)

noncomputable def writer (Q : L.Queries e) : TM2ComputableInPolyTime e id L.word := by
  let head := loop Q.vertices Q.header
  let delim := constant e [false]
  let vx : Unary (BoundedRows.inner e L.vbound) L.afterV := lift L.vbound Q.vertices
  let px : Unary (BoundedRows.inner e L.pbound) L.afterP := lift L.pbound Q.vertices
  let row : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.row := loop vx Q.edge
  let matrix := loop Q.vertices row
  let slot (i : Fin 4) : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id (L.oneLabel i) :=
    loop px (Q.vertexLabel i)
  let label : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id L.labels :=
    append (append (append (slot 0) (slot 1)) (slot 2)) (slot 3)
  let requests := loop Q.requests label
  exact append (append (append head delim) matrix) requests

/-- A concrete correctness condition for a polynomial-time machine producing the
*registered* path-graph encoding, with filtered vertex and request candidates. -/
noncomputable def registeredMachine (Q : L.Queries e) (G : (d : D) → SimpleGraph (Fin (L.n d)))
    (adj : ∀ d u v,L.edge d u v=true ↔ (G d).Adj u v) :
    TM2ComputableInPolyTime e id (fun d => OMA.S_mo_267038.encode (G d) (L.paths d)) :=
  uniform (L.writer e Q) (fun d => L.registered d (G d) (adj d))

end PathExtension.GraphLayout.Layout

