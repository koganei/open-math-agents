import Profile
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.choose {W : Type} (B : Board m n u) (use : Fin m → Bool) (row : Fin n → W) (i : Fin m) :=
  if use i then row ∘ Equiv.swap (B.a i) (B.b i) else row

def Board.optional (B : Board m n u) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ use : Fin m → Bool, (List.finRange m).foldl (B.choose use) id = (π : Fin n → Fin n)

theorem fold_steps {A : Type} {l : ℕ} (row : Fin (l+1) → A) (f : A → Fin l → A)
    (step : ∀ i, row i.succ = f (row i.castSucc) i) :
    (List.finRange l).foldl f (row 0) = row (Fin.last l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map]
    have first := step 0
    change row (0 : Fin (l+1)).succ = f (row 0) 0 at first
    rw [←first]
    exact ih (fun i => row i.succ) (fun a i => f a i.succ) (fun i => step i.succ)

theorem map_schedule {W T : Type} (B : Board m n u) (use : Fin m → Bool)
    (h : W → T) (row : Fin n → W) (xs : List (Fin m)) :
    xs.foldl (B.choose use) (h ∘ row) = h ∘ xs.foldl (B.choose use) row := by
  induction xs generalizing row with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons]
    have one : B.choose use (h ∘ row) i = h ∘ B.choose use row i := by
      cases e:use i <;> simp [Board.choose,e,Function.comp_assoc]
    rw [one,ih]

theorem final_wires {B : Board m n u} {start finish : Slot m n → Slot m n}
    {R : Routing B start finish} {D : Slot m n → ℤ} (d : DataRoute R D) :
    R.before (Fin.last m) = R.after (Fin.last m) := by
  funext j
  let p := R.before (Fin.last m) j
  have closed (i : Fin m) (h : i.castSucc=Fin.last m) : oneAt j (B.a i)=oneAt j (B.b i) :=
    (Fin.castSucc_ne_last i h).elim
  have eq := test_rows d (Fin.last m) (oneAt j) (oneAt p) closed
  simp only [one_row] at eq
  change oneAt p p = oneAt p (R.after (Fin.last m) j) at eq
  have pp : oneAt p p=1 := by simp [oneAt,ind]
  rw [pp] at eq
  exact ((ind_eq_one _).mp eq.symm).symm

/-- Any successful ordering of the raw compulsory edge list yields an optional
subsequence of the source switches in their fixed order. Corrections may be
arbitrary swaps internal to cleanup, repeated or interleaved with all layers. -/
theorem extract_optional (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (xs : List (Slot m n × Slot m n)) (p : xs.Perm (inventory B.edge))
    (finish : run id xs = B.goal π flip) : B.optional π := by
  classical
  obtain ⟨R⟩ := routed_board B xs p id
  rw [finish] at R
  have d := target_route B π flip R
  let use (i : Fin m) := decide (R.after i.castSucc ≠ R.before i.castSucc)
  have one (i : Fin m) : R.before i.succ = B.choose use (R.before i.castSucc) i := by
    have boundary : R.before i.succ=R.after i.castSucc := by simp
    rw [boundary]
    by_cases skip : R.after i.castSucc=R.before i.castSucc
    · have no : use i=false := decide_eq_false (not_ne_iff.mpr skip)
      simpa only [Board.choose,no,Bool.false_eq_true,if_false] using skip
    have yes : use i=true := decide_eq_true skip
    simpa only [Board.choose,yes,if_true] using (switch_or_skip d i).resolve_left skip
  have walk := fold_steps R.before (B.choose use) one
  rw [final_wires d,before_zero,after_last] at walk
  change (List.finRange m).foldl (B.choose use) (reg 0 ∘ id) = _ at walk
  rw [map_schedule] at walk
  refine ⟨use,?_⟩
  funext j
  have e := congrFun walk j
  change reg 0 (List.foldl (B.choose use) id (List.finRange m) j) = B.goal π flip (reg (Fin.last m) j) at e
  rw [goal_last] at e
  simpa [reg] using e

end OrderedSwaps.Network
