import ThreePorts
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def directed (ps : List (ℕ × ℕ)) := ps ++ ps.map Prod.swap

/-- A loop would contribute twice to its diagonal entry. The two orientations
of every unordered edge count against the same bound. -/
def Sparse (k : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ a<k,∀ b<k,ps.count (a,b)+ps.count (b,a) ≤ 1) ∧
  (∀ a<k,(ps.map Prod.fst).count a + (ps.map Prod.snd).count a ≤ 3)

noncomputable def darts (I : Type) [Fintype I] :=
  let rows := List.ofFn (Fintype.equivFin I).symm
  rows.map (fun i => (i,false)) ++ rows.map (fun i => (i,true))

theorem darts_nodup (I : Type) [Fintype I] : (darts I).Nodup := by
  unfold darts
  dsimp only
  rw [List.nodup_append,List.map_ofFn,List.map_ofFn,List.nodup_ofFn,List.nodup_ofFn]
  refine ⟨?_,?_,?_⟩
  · intro i j h; simpa using h
  · intro i j h; simpa using h
  · simp [List.mem_ofFn]

theorem list_sparse {I : Type} (L : List I) (no : L.Nodup) (f : I → ℕ × ℕ) (color : I → Option Bool)
    (bound : ∀ i j, (f i).1=(f j).1 → ((f i).2=(f j).2 ∨ color i=color j) → i=j)
    (ps : List (ℕ × ℕ)) (k : ℕ) (p : (directed ps).Perm (L.map f)) :
    Sparse k ps := by
  constructor
  · have inj : Function.Injective f := fun i j h => bound i j (congrArg Prod.fst h) (.inl (congrArg Prod.snd h))
    have unique := List.nodup_iff_count_le_one.mp (p.symm.nodup (no.map inj))
    intro a _ b _
    have h := unique (a,b)
    have flip : (ps.map Prod.swap).count (a,b)=ps.count (b,a) :=
      List.count_map_of_injective ps Prod.swap (fun _ _ eq => congrArg Prod.swap eq) (b,a)
    rwa [directed,List.count_append,flip] at h
  · intro a _
    let pred := fun i => (f i).1==a
    have cols : ((L.filter pred).map color).Nodup := by
      apply List.Nodup.map_on _ (no.filter pred)
      intro i hi j hj same
      have left : (f i).1=a := beq_iff_eq.mp (List.mem_filter.mp hi).2
      have right : (f j).1=a := beq_iff_eq.mp (List.mem_filter.mp hj).2
      exact bound i j (left.trans right.symm) (.inr same)
    have small : (L.filter pred).length ≤ 3 := by
      simpa using cols.length_le_card
    have cnt := (p.map Prod.fst).count_eq a
    simp only [directed,List.map_append,List.count_append,List.map_map] at cnt
    rw [show Prod.fst ∘ (Prod.swap : ℕ × ℕ → ℕ × ℕ) = Prod.snd from rfl] at cnt
    rw [cnt,List.count_eq_length_filter,List.filter_map,List.length_map]
    exact small

end OrderedSwaps.Network
