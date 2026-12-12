import ThreeDegree
import ThreeNumeric

namespace OrderedSwaps.Network
open OrderedSwaps.Words OMA.S_mo_464686
variable {m n u : ℕ}
theorem board_sparse (G : Board m n u)
    {k : ℕ} (e : Cell (m+m) (n+n) ≃ Fin k) (l : ℕ) :
    Sparse l (G.twins.raw3.map (pairCode e)) := by
  let I := Index3 (m+m) (n+n) (m*4)
  let f := fun p : I × Bool =>
    ((e (side (G.twins.edge3 p.1) p.2)).val,(e (side (G.twins.edge3 p.1) (!p.2))).val)
  let color := fun p : I × Bool => tag p.1 p.2
  apply list_sparse (darts I) (darts_nodup I) f color
  · rintro ⟨i,s⟩ ⟨j,t⟩ one two
    apply Prod.ext
    · exact (local_unique G i j s t (e.injective (Fin.ext one))
        (two.imp_left fun h => e.injective (Fin.ext h))).1
    · exact (local_unique G i j s t (e.injective (Fin.ext one))
        (two.imp_left fun h => e.injective (Fin.ext h))).2
  · have h : G.twins.raw3.Perm (inventory G.twins.edge3) :=
      inventory3 G.twins (fun _ => false)
    have p := h.map (pairCode e)
    have q := p.append (p.map Prod.swap)
    rw [directed]
    apply q.trans
    simp only [darts,inventory,List.map_append,List.map_ofFn]
    exact List.Perm.refl _

theorem written_sparse (s : Input) :
    WellFormed (plan s).target3 (plan s).moves3 ∧
    Sparse (plan s).target3.length (plan s).moves3 := by
  rw [←target3_eq,←moves3_eq]
  exact ⟨table_valid (num s) _ (cross_bij _ _) _,board_sparse s.board (num s) _⟩
end OrderedSwaps.Network
