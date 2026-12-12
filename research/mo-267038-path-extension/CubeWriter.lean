import CubeQueries
namespace PathExtension.PlanarCube.Writer
open Turing BoundedRows WordOps UnaryOps GraphLayout OMA.S_mo_267038
open BoardAccess (Data input pins ord numPaths pathCountAt identity)
open WordProgram (uniform)
abbrev layout : Layout Data where
  n := total
  vbound := total
  pbound := numPaths
  vertex _ i := some i
  vertex_order _ := by simp
  path d i := some (request d i)
  edge d u v := rawAdj d u.val v.val

theorem listed_requests (d : Data) :
    layout.paths d = (listedMarks (pins d) (marks_nodup d.table)).map (fun s =>
      vertices (halves (side d)) (PlanarCube.markTile (number d) s (givenColor d.table s.val))) := by
  change (List.finRange (numPaths d)).filterMap (fun i => some (request d i))=_
  simp only [List.filterMap_eq_map',listedMarks,List.map_map]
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
    simp only [GraphLayout.Layout.label,layout,Option.elim_some]
    have h := GraphView.label_decisions (n:=total q.1.1) q.2 (request q.1.1 q.1.2 j)
    erw [request_index] at h
    exact congrArg List.singleton h

noncomputable abbrev output (d : Data) := indexed (number d) (joined (sourceBoard d.table) (pins d).toFinset)

theorem layout_word (d : Data) : layout.word d=encode (graph (halves (side d)) (output d)) (layout.paths d) := by
  apply layout.registered d
  intro u v
  change rawAdj d u.val v.val=true ↔ _
  rw [raw_bit]
  apply cross_bit
  intro i j
  simp only [indexedEdge,indexed_mem,decide_eq_true_eq]

/-- The complete planar-gadget serializer is polynomial on the precolored table encoding. -/
noncomputable def machine : TM2ComputableInPolyTime input id layout.word := layout.writer input queries

theorem result (d : Data) (regular : cubic (sourceBoard d.table)) :
    Recognition (layout.word d) ↔ compatible d.table := by
  let G := sourceBoard d.table
  let M := (pins d).toFinset
  let f := number d
  let wanted := fun s : ↥M => givenColor d.table s.val
  let Z := halves (side d)
  have sub : M⊆G := marks_subset d.table
  have reg := cube_cubic G M sub regular f
  rw [layout_word,recognition_encode,and_iff_right (graph_degree _ _ reg (labels_cover _)),
    and_iff_right (no_bridges _ _ reg)]
  refine Iff.trans ?_ ((extends_iff G M sub regular wanted f Z).symm.trans (marked_iff d.table))
  have path_order : layout.paths d=((listedMarks (pins d) (marks_nodup d.table)).map (fun s => PlanarCube.markTile f s (wanted s))).map (vertices Z) := by
    rw [listed_requests,List.map_map]
    rfl
  rw [path_order]
  rw [original_coloring _ _ _ reg,original_coloring _ _ _ reg]
  apply exists_congr fun c => and_congr_right fun _ => ?_
  apply forall_congr' fun t => ?_
  have eq : t∈(listedMarks (pins d) (marks_nodup d.table)).map (fun s => PlanarCube.markTile f s (wanted s)) ↔
      t∈requests f wanted := by
    change t∈List.map _ _ ↔ t∈List.map _ _
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨s,_,hp⟩; exact ⟨s,hp⟩
    · rintro ⟨s,hp⟩; exact ⟨s,all_listed _ _ _,hp⟩
  simp only [eq]

theorem output_promise (d : Data) (regular : cubic (sourceBoard d.table)) : promised (layout.word d) := by
  let f := number d
  let Z := halves (side d)
  have reg := cube_cubic _ _ (marks_subset d.table) regular f
  refine ⟨_,graph Z (output d),layout.paths d,(layout_word d).symm,
    graph_degree _ _ reg (labels_cover _),no_bridges _ _ reg,?_,?_⟩
  · intro p hp
    rw [listed_requests] at hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    exact path_valid _ (mark_good _ _ _ s _)
  · rw [listed_requests,List.pairwise_map]
    exact (listed_nodup (pins d) (marks_nodup d.table)).imp (fun h i j => separate_blocks f Z h _ _ i j)

end PathExtension.PlanarCube.Writer
#print axioms PathExtension.PlanarCube.Writer.machine
#print axioms PathExtension.PlanarCube.Writer.result
#print axioms PathExtension.PlanarCube.Writer.output_promise
