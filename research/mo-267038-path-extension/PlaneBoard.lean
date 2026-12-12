import PlaneSubstitution
import CubeOutput
namespace PathExtension.PlanarCube.Plane
open Drawing Finset
noncomputable section

abbrev OldVertex (n : ℕ) := Fin n ⊕ Fin n
abbrev PlainEdges {n} (G M : Board n) := ↥(G \ M)
def sourceEnds {n} (G M : Board n) (e : PlainEdges G M ⊕ ↥M) : OldVertex n × OldVertex n :=
  let pair := e.elim Subtype.val Subtype.val
  (.inl pair.1,.inr pair.2)

def site {n} (M : Board n) : Vertex M ⊕ Vertex M → NewVertex (OldVertex n) ↥M
  | .inl (.inl u) => .inl (.inl u)
  | .inr (.inl v) => .inl (.inr v)
  | .inl (.inr (m,i)) => .inr (m,⟨i.val,by omega⟩)
  | .inr (.inr (m,j)) => .inr (m,⟨j.val+4,by omega⟩)

theorem site_injective {n} (M : Board n) : Function.Injective (site M) := by
  rintro ((u|⟨m,i⟩)|(v|⟨s,j⟩)) ((w|⟨t,k⟩)|(z|⟨q,l⟩)) eq <;> simp_all [site,Fin.ext_iff]
  all_goals omega

abbrev BoardEdge {n} (G M : Board n) := {p : Vertex M × Vertex M // joined G M p.1 p.2}
def boardEnds {n} {G M : Board n} (e : BoardEdge G M) : (Vertex M ⊕ Vertex M) × (Vertex M ⊕ Vertex M) :=
  (.inl e.val.1,.inr e.val.2)

theorem edge_lift {n} (G M : Board n) (e : BoardEdge G M) :
    ∃ k : NewEdge (PlainEdges G M) ↥M,
      newEnds (sourceEnds G M) k = (site M (boardEnds e).1,site M (boardEnds e).2) := by
  obtain ⟨⟨u,v⟩,h⟩ := e
  rcases u with u|⟨s,i⟩ <;> rcases v with v|⟨t,j⟩
  · exact ⟨.inl ⟨(u,v),mem_sdiff.mpr h⟩,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (t,11),rfl⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (s,12),rfl⟩
  · obtain ⟨rfl,inside⟩ := h
    obtain ⟨k,hk⟩ := (cube_edges i j).mpr inside
    refine ⟨.inr (s,k),?_⟩
    simp only [newEnds,hk]
    have hi : i.val<8 := by omega
    have hj : j.val+4<8 := by omega
    simp [endpoint,hi,hj,site,boardEnds]

/-- The actual output incidence table has a plane embedding whenever its finite source
has a straight-line plane drawing. This applies to all markings, including adjacent ones. -/
theorem board_plane {n} (G M : Board n)
    (d : Straight (OldVertex n) (PlainEdges G M ⊕ ↥M) (sourceEnds G M)) :
    Nonempty (Embedding (Vertex M ⊕ Vertex M) (BoardEdge G M) boardEnds) := by
  obtain ⟨D⟩ := insert_cubes (sourceEnds G M) d
  choose lift sides using edge_lift G M
  have one : Function.Injective lift := by
    intro e f h
    have eq := (sides e).symm.trans ((congrArg (newEnds (sourceEnds G M)) h).trans (sides f))
    exact Subtype.ext (Prod.ext (Sum.inl.inj (site_injective M (congrArg Prod.fst eq)))
                                (Sum.inr.inj (site_injective M (congrArg Prod.snd eq))))
  refine ⟨⟨D.vertex ∘ site M,fun e => D.arc (lift e),fun e => D.continuous _,?_,?_,?_⟩⟩
  · intro e
    rw [D.start,sides]
    rfl
  · intro e
    rw [D.finish,sides]
    rfl
  · intro x y h
    let relabel (z : (Vertex M ⊕ Vertex M) ⊕ (BoardEdge G M × Time)) :=
      z.map (site M) (Prod.map lift id)
    have faithful : Function.Injective relabel := Sum.map_injective.mpr ⟨site_injective M,one.prodMap Function.injective_id⟩
    apply faithful
    apply D.faithful
    cases x <;> cases y <;> exact h

end
end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.board_plane

