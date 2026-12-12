import Duplicate
namespace OrderedSwaps.Network
variable {m n u : ℕ} {W : Type}

theorem halves (k : ℕ) : List.finRange (k+k) =
    (List.finRange k).map (copy false) ++ (List.finRange k).map (copy true) := by
  calc
    _ = List.ofFn (id : Fin (k+k) → _) := by simp [List.ofFn_eq_map]
    _ = _ := by rw [List.ofFn_add]; simp only [List.ofFn_eq_map,id_eq]; rfl

theorem choose_same (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    (s : Bool) (i : Fin m) :
    G.doubled.choose use r (copy s i) ∘ copy s = G.choose (use ∘ copy s) (r ∘ copy s) i := by
  funext j
  change (if use (copy s i) then r ∘ Equiv.swap (pairedWire G.a (copy s i)) (pairedWire G.b (copy s i)) else r) (copy s j) = _
  rw [pairedWire_copy,pairedWire_copy]
  cases h:use (copy s i) <;> simp only [h,Board.choose,Function.comp_apply,Bool.false_eq_true,if_false,if_true,same_half]

theorem choose_other (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    {s t : Bool} (ne : s≠t) (i : Fin m) :
    G.doubled.choose use r (copy s i) ∘ copy t = r ∘ copy t := by
  funext j
  change (if use (copy s i) then r ∘ Equiv.swap (pairedWire G.a (copy s i)) (pairedWire G.b (copy s i)) else r) (copy t j) = _
  rw [pairedWire_copy,pairedWire_copy]
  cases use (copy s i) <;> simp only [Bool.false_eq_true,if_true,if_false,Function.comp_apply,other_half ne]

theorem block_same (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    (s : Bool) (xs : List (Fin m)) :
    ((xs.map (copy s)).foldl (G.doubled.choose use) r) ∘ copy s =
      xs.foldl (G.choose (use ∘ copy s)) (r ∘ copy s) := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.foldl_cons,ih,choose_same]

theorem block_other (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    {s t : Bool} (ne : s≠t) (xs : List (Fin m)) :
    ((xs.map (copy s)).foldl (G.doubled.choose use) r) ∘ copy t = r ∘ copy t := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.foldl_cons,ih,choose_other G use _ ne]

theorem block_action (G : Board m n u) (use : Fin (m+m) → Bool) (s : Bool) :
    (List.foldl (G.doubled.choose use) id (List.finRange (m+m))) ∘ copy s =
    copy s ∘ (List.foldl (G.choose (use ∘ copy s)) id (List.finRange m)) := by
  rw [halves,List.foldl_append]
  cases s
  · rw [block_other _ _ _ (by decide : true ≠ false),block_same]
    exact map_schedule G _ (copy false) id _
  · rw [block_same,block_other _ _ _ (by decide : false ≠ true)]
    exact map_schedule G _ (copy true) id _

theorem duplicates_reach (G : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reach : (List.finRange m).foldl (G.choose use) id = (π : Fin n → Fin n)) :
    (List.finRange (m+m)).foldl (G.doubled.choose (dupUse use)) id = (samePermutation π : _ → _) := by
  funext j
  obtain ⟨⟨s,j⟩,rfl⟩ := (half n).surjective j
  change (List.finRange (m+m)).foldl (G.doubled.choose (dupUse use)) id (copy s j) = samePermutation π (copy s j)
  rw [samePermutation_copy]
  have h := congrFun (block_action G (dupUse use) s) j
  have ueq : dupUse use ∘ copy s = use := funext (dupUse_copy use s)
  rw [ueq,reach] at h
  exact h

theorem duplicates_reflect (G : Board m n u) (π : Equiv.Perm (Fin n))
    (h : G.doubled.optional (samePermutation π)) : G.optional π := by
  obtain ⟨use,e⟩ := h
  refine ⟨use ∘ copy false,?_⟩
  funext j
  have b := congrFun (block_action G use false) j
  rw [e] at b
  change samePermutation π (copy false j) = copy false (_) at b
  rw [samePermutation_copy] at b
  exact ((copy_eq _ _ _ _).mp b).2.symm

end OrderedSwaps.Network
