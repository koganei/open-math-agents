import Mathlib
namespace PathExtension.PlanarCube.Plane
open Set Metric

/-- Interiors of a finite family of drawn edges may be thickened at one chosen point
per edge without meeting a vertex, another edge, or any other thickened interior. -/
theorem disjoint_neighborhoods {X E V : Type*} [MetricSpace X] [Finite E] [Finite V]
    (closedEdge interior : E → Set X) (vertex : V → X) (center : E → X)
    (closed : ∀ e,IsClosed (closedEdge e)) (subset : ∀ e,interior e ⊆ closedEdge e)
    (atCenter : ∀ e,center e ∈ interior e)
    (apart : ∀ e f,e ≠ f → Disjoint (interior e) (closedEdge f))
    (away : ∀ e v,vertex v ∉ interior e) :
    ∃ radius : E → ℝ, (∀ e,0 < radius e) ∧
      (∀ e v,vertex v ∉ interior e ∪ ball (center e) (radius e)) ∧
      (∀ e f,e ≠ f → Disjoint (interior e ∪ ball (center e) (radius e))
                              (interior f ∪ ball (center f) (radius f))) := by
  classical
  let bad (e : E) := (⋃ f : {f : E // f ≠ e},closedEdge f.val) ∪ range vertex
  have safe (e : E) : ∃ r > 0,ball (center e) r ⊆ (bad e)ᶜ := by
    apply Metric.isOpen_iff.mp
      ((isClosed_iUnion_of_finite (fun f : {f : E // f ≠ e} => closed f.val)).union
        (Set.finite_range vertex).isClosed).isOpen_compl
    rintro (h | ⟨v,hv⟩)
    · obtain ⟨f,inside⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (apart e f.val f.property.symm) (atCenter e) inside
    · exact away e v (hv.symm ▸ atCenter e)
  choose r pos safe using safe
  refine ⟨fun e => r e / 3,fun e => by dsimp; linarith [pos e],?_,?_⟩
  · intro e v hv
    rcases hv with hv|hv
    · exact away e v hv
    · exact safe e (mem_ball.mpr ((mem_ball.mp hv).trans (by dsimp; linarith [pos e]))) (Or.inr ⟨v,rfl⟩)
  · intro e f ne
    have avoid (i j : E) (ij : i ≠ j) {x : X} (hx : x ∈ closedEdge j) : r i ≤ dist x (center i) := by
      by_contra! lt
      exact safe i (mem_ball.mpr lt) (Or.inl (mem_iUnion.mpr ⟨⟨j,ij.symm⟩,hx⟩))
    have ef := avoid e f ne (subset f (atCenter f))
    have fe := avoid f e ne.symm (subset e (atCenter e))
    rw [dist_comm] at ef
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Set.disjoint_left.mp (apart e f ne) hx (subset f hy)
    · have near := mem_ball.mp hy
      have far := avoid f e ne.symm (subset e hx)
      dsimp at near
      linarith [pos f]
    · have near := mem_ball.mp hx
      have far := avoid e f ne (subset f hy)
      dsimp at near
      linarith [pos e]
    · have left := mem_ball.mp hx
      have right := mem_ball.mp hy
      dsimp at left right
      rw [dist_comm] at left
      have total := add_lt_add left right
      have positive : 0 < dist (center e) (center f) := (pos e).trans_le ef
      have tri : dist (center e) (center f) ≤ dist (center e) x + dist x (center f) :=
        dist_triangle _ _ _
      linarith only [total,positive,ef,fe,tri]

end PathExtension.PlanarCube.Plane
#print axioms PathExtension.PlanarCube.Plane.disjoint_neighborhoods

