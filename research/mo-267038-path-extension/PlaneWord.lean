import PlaneBoard
import CubeWriter
namespace PathExtension.PlanarCube.Plane
open OMA.S_mo_267038
noncomputable section

/-- A finite graph has a realization by points and continuous simple arcs in the plane.
The endpoints range over precisely its undirected adjacency relation. -/
def Planar {Vt : Type} (G : SimpleGraph Vt) : Prop :=
  ∃ (Ed : Type) (_ : Finite Ed) (ends : Ed → Vt × Vt),
    Nonempty (Embedding Vt Ed ends) ∧ ∀ u v,G.Adj u v ↔ ∃ e,ends e=(u,v) ∨ ends e=(v,u)

def relabel {Vt W Ed : Type*} {ends : Ed → Vt × Vt} (D : Embedding Vt Ed ends) (f : Vt ≃ W) :
    Embedding W Ed (fun e => (f (ends e).1,f (ends e).2)) where
  vertex w := D.vertex (f.symm w)
  arc := D.arc
  continuous := D.continuous
  start e := by simp [D.start]
  finish e := by simp [D.finish]
  faithful := by
    intro x y h
    apply (Sum.map_injective.mpr ⟨f.symm.injective,Function.injective_id⟩ :
      Function.Injective (Sum.map f.symm (id : Ed × Time → Ed × Time)))
    apply D.faithful
    cases x <;> cases y <;> exact h

theorem graph_plane {n N} (G M : Board n) (f : Vertex M ≃ Fin N)
    (d : Straight (OldVertex n) (PlainEdges G M ⊕ ↥M) (sourceEnds G M)) :
    Planar (graph (halves N) (indexed f (joined G M))) := by
  classical
  obtain ⟨D⟩ := board_plane G M d
  let label : Vertex M ⊕ Vertex M ≃ Fin (N+N) := (Equiv.sumCongr f f).trans finSumFinEquiv
  let ends (e : BoardEdge G M) := (label (boardEnds e).1,label (boardEnds e).2)
  have oriented (e : BoardEdge G M) : ends e=((halves N).L (f e.val.1),(halves N).R (f e.val.2)) := rfl
  refine ⟨BoardEdge G M,inferInstance,ends,⟨relabel D label⟩,?_⟩
  intro u v
  constructor
  · rintro ⟨i,j,h,he⟩
    let e : BoardEdge G M := ⟨(f.symm i,f.symm j),(indexed_mem f _ i j).mp h⟩
    refine ⟨e,?_⟩
    rw [oriented]
    change ((halves N).L (f (f.symm i)),(halves N).R (f (f.symm j)))=(u,v) ∨
      ((halves N).L (f (f.symm i)),(halves N).R (f (f.symm j)))=(v,u)
    simp only [Equiv.apply_symm_apply]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rintro ⟨e,he⟩
    rw [oriented] at he
    refine ⟨f e.val.1, f e.val.2,(indexed_mem f _ _ _).mpr (by simpa using e.property),?_⟩
    rcases he with he|he
    · exact Or.inl ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    · exact Or.inr ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩

/-- The actual Boolean word has a planar registered graph as its adjacency-matrix
payload for every plane table, including tables whose precolors cannot extend. -/
theorem serialized_plane (d : BoardAccess.Data)
    (drawing : Straight (OldVertex d.n)
      (PlainEdges (sourceBoard d.table) (BoardAccess.pins d).toFinset ⊕ ↥(BoardAccess.pins d).toFinset)
      (sourceEnds (sourceBoard d.table) (BoardAccess.pins d).toFinset)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ps : List (Fin 4 → Fin n)),
      encode G ps=Writer.layout.word d ∧ Planar G :=
  ⟨_,_,_,(Writer.layout_word d).symm,graph_plane _ _ (Writer.number d) drawing⟩

end
end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.graph_plane
#print axioms PathExtension.PlanarCube.Plane.serialized_plane

