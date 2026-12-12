import Prefix
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.stages (B : Board m n u) (use : Fin m → Bool) :=
  (List.finRange m).flatMap (fun i => B.stage i (use i))
def Board.extras (B : Board m n u) := List.ofFn (fun i : Fin u => B.edge (aux i))
def Board.raw (B : Board m n u) := B.stages (fun _ => false) ++ B.extras

theorem flat_run {V I : Type} [DecidableEq V] (s : V → V) (xs : List I) (f : I → List (V × V)) :
    run s (xs.flatMap f) = xs.foldl (fun state i => run state (f i)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [run_append,ih]

theorem run_stages (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reaches : (List.finRange m).foldl (B.choose use) id = (π : Fin n → Fin n)) :
    run id (B.stages use) = B.goal π (fun i => !(use i)) := by
  have rs (i : Fin m) : B.rows use i.succ = B.choose use (B.rows use i.castSucc) i := by
    funext j
    rw [rows_succ]
    cases h:use i <;> simp [Board.choose,Board.wireMap,h]
  have last : B.rows use (Fin.last m) = (π : Fin n → Fin n) :=
    (fold_steps (B.rows use) (B.choose use) rs).symm.trans reaches
  have stages := fold_steps (B.stageState π use) (fun s i => run s (B.stage i (use i)))
    (fun i => (prefix_stage B π use i).symm)
  simpa only [Board.stages,flat_run,prefix_zero,prefix_last _ _ _ last] using stages

def weigh {A : Type} (f : A → ℤ) (xs : List A) := (xs.map f).sum
@[simp] theorem weigh_append {A : Type} (f : A → ℤ) (xs ys : List A) :
    weigh f (xs++ys) = weigh f xs + weigh f ys := by simp [weigh]
@[simp] theorem weigh_cons {A : Type} (f : A → ℤ) (a : A) (xs : List A) :
    weigh f (a::xs) = f a + weigh f xs := rfl
@[simp] theorem weigh_nil {A : Type} (f : A → ℤ) : weigh f [] = 0 := rfl
theorem weigh_map {A C : Type} (f : A → ℤ) (g : C → A) (xs : List C) :
    weigh f (xs.map g) = weigh (f ∘ g) xs := by simp [weigh]
theorem weigh_ofFn {A : Type} {n : ℕ} (f : A → ℤ) (g : Fin n → A) :
    weigh f (List.ofFn g) = ∑ i, f (g i) := by simp [weigh,List.map_ofFn,List.sum_ofFn]
theorem weigh_flat {A C : Type} (f : A → ℤ) (g : C → List A) (xs : List C) :
    weigh f (xs.flatMap g) = weigh (fun c => weigh f (g c)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]
theorem weigh_finRange {n : ℕ} (f : Fin n → ℤ) : weigh f (List.finRange n)=∑ i, f i := by
  simp [weigh,←List.ofFn_eq_map,List.sum_ofFn]
theorem weight_count {A : Type} [DecidableEq A] (a : A) (xs : List A) :
    weigh (oneAt a) xs=(xs.count a : ℤ) := by
  induction xs with
  | nil => simp
  | cons b xs ih => by_cases h:b=a <;> simp [oneAt,ind,h,ih,add_comm]
theorem equal_inventory {A : Type} [DecidableEq A] {xs ys : List A}
    (h : ∀ f : A → ℤ, weigh f xs=weigh f ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  have eq := h (oneAt a)
  rw [weight_count,weight_count] at eq
  exact_mod_cast eq

theorem weigh_stage (B : Board m n u) (i : Fin m) (take : Bool) (f : Slot m n × Slot m n → ℤ) :
    weigh f (B.stage i take) = (∑ j, f (B.edge (link i j))) + f (B.edge (turn i)) +
      (f (B.edge (bridge i false)) + f (B.edge (bridge i true))) := by
  cases take <;> simp [Board.stage,Board.trunk,Board.switchEdge,Board.bridgeEdges,
    linksOf,matched,Board.edge,link,bridge,turn,weigh_map,weigh_finRange,Function.comp_def,up,down] <;> abel

theorem stage_inventory (B : Board m n u) (use : Fin m → Bool) :
    (B.stages use ++ B.extras).Perm (inventory B.edge) := by
  apply equal_inventory
  intro f
  rw [weigh_append,Board.stages,weigh_flat,weigh_finRange,Board.extras,weigh_ofFn]
  simp_rw [weigh_stage]
  have h : weigh f (inventory B.edge) = ∑ e, f (B.edge e) := by
    rw [inventory,weigh_ofFn]
    exact Equiv.sum_comp (Fintype.equivFin _).symm (fun i => f (B.edge i))
  rw [h,moveSum,Finset.sum_add_distrib,Finset.sum_add_distrib]

end OrderedSwaps.Network
