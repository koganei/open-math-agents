import Flow
namespace OrderedSwaps

theorem arrange {A B : Type} (g : A → B) (xs : List A) {n : ℕ} (f : Fin n → B)
    (h : (List.ofFn f).Perm (xs.map g)) :
    ∃ obs : Fin n → A, (List.ofFn obs).Perm xs ∧ ∀ i, g (obs i) = f i := by
  have rel := congrFun (congrFun (List.eq_map_comp_perm g) (List.ofFn f)) xs
  obtain ⟨ys,eq,perm⟩ := rel.symm ▸ h
  have len : ys.length=n := by simpa using (congrArg List.length eq).symm
  subst n
  let obs : Fin ys.length → A := fun i => ys[i]
  have yo : List.ofFn obs = ys := List.ofFn_getElem
  refine ⟨obs,by rwa [yo],?_⟩
  have ef : List.ofFn f = List.ofFn (g ∘ obs) := by rw [←List.map_ofFn,yo,eq]
  intro i
  exact congrFun (List.ofFn_injective ef).symm i

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
noncomputable def inventory (edge : I → V × V) : List (V × V) :=
  List.ofFn (edge ∘ (Fintype.equivFin I).symm)

theorem sum_inventory {I : Type} [Fintype I] (f : I → ℤ) :
    (List.ofFn (f ∘ (Fintype.equivFin I).symm)).sum = ∑ i, f i := by
  rw [List.sum_ofFn]
  exact Equiv.sum_comp _ _

/-- Every occurrence, even of repeated swaps, gets its own pre-swap token labels.
The flux identity then holds for all spatial cuts and all ways of marking tokens. -/
theorem routed (edge : I → V × V) (xs : List (V × V)) (p : xs.Perm (inventory edge))
    (start : V → V) :
    ∃ obs : I → Event V, (∀ i, (obs i).edge = edge i) ∧
      ∀ region mark : V → ℤ, (∑ i, (obs i).flux region mark) =
        stock region mark (run start xs) - stock region mark start := by
  let idx := Fintype.equivFin I
  have h : (List.ofFn (edge ∘ idx.symm)).Perm ((trace start xs).map Event.edge) := by
    rw [trace_edges]
    exact p.symm
  obtain ⟨obs,perm,ev⟩ := arrange Event.edge (trace start xs) _ h
  refine ⟨obs ∘ idx,?_,?_⟩
  · intro i
    simpa [Function.comp_def] using ev (idx i)
  intro region mark
  rw [←flux_sum]
  have sum := (perm.map (Event.flux region mark)).sum_eq
  rw [List.map_ofFn,List.sum_ofFn] at sum
  rw [←sum]
  exact Equiv.sum_comp idx (fun i => (obs i).flux region mark)

end OrderedSwaps
