import OMAStatements.S_mo_348907
import Mathlib

/-!
# A bijective proof of Sulanke’s recurrence in dimension two

Source: https://mathoverflow.net/questions/348907
The path definitions in the imported statement were formalized by @Genbox.
The arithmetic recurrence is Proposition 9 of Robert A. Sulanke (2004).
The circular deletion and gap-insertion proof is contributed by @koganei.

The equivalence `Sulanke.deletionEquiv` deletes two marked down-steps and reverses
the signs of the surviving steps. The theorem `Sulanke.all_sizes` applies it
to the original path count for every positive semilength. The final theorem also
supplies the finite three-dimensional check required by the upstream statement.
-/
namespace Sulanke
variable {α : Type*}

def wt (f : α → ℤ) (x : List α) : ℤ := (x.map f).sum

@[simp] theorem wt_append (f : α → ℤ) (a b : List α) : wt f (a++b) = wt f a + wt f b := by simp [wt]
@[simp] theorem wt_nil (f : α → ℤ) : wt f [] = 0 := rfl
@[simp] theorem wt_rotate (f : α → ℤ) (a : List α) (i : ℕ) : wt f (a.rotate i) = wt f a :=
  ((a.rotate_perm i).map f).sum_eq

def ht (f : α → ℤ) (x : List α) (i : ℕ) : ℤ := wt f (x.take i)
def Good (f : α → ℤ) (x : List α) := ∀ i < x.length, 0 ≤ ht f x i

theorem ht_drop (f : α → ℤ) (x : List α) (i j : ℕ) :
    ht f (x.drop i) j = ht f x (i+j) - ht f x i := by
  simp [ht, List.take_add]
theorem wt_drop (f : α → ℤ) (x : List α) (i : ℕ) :
    wt f (x.drop i) = wt f x - ht f x i := by
  have e := congrArg (wt f) (List.take_append_drop i x)
  simp only [wt_append] at e
  unfold ht
  omega

theorem ht_rotate_short (f : α → ℤ) (x : List α) {i j : ℕ}
    (hi : i ≤ x.length) (hj : j ≤ x.length-i) :
    ht f (x.rotate i) j = ht f x (i+j) - ht f x i := by
  rw [List.rotate_eq_drop_append_take hi]
  unfold ht
  rw [List.take_append_of_le_length (by simpa using hj)]
  exact ht_drop f x i j

theorem ht_rotate_wrap (f : α → ℤ) (x : List α) {i j : ℕ}
    (hi : i ≤ x.length) (hj : x.length-i ≤ j) (hj' : j ≤ x.length) :
    ht f (x.rotate i) j = wt f x - ht f x i + ht f x (j-(x.length-i)) := by
  rw [List.rotate_eq_drop_append_take hi]
  unfold ht
  rw [List.take_append, List.take_of_length_le (by simpa using hj), wt_append, List.length_drop,
    List.take_take, Nat.min_eq_left (by omega)]
  exact congrArg (· + _) (wt_drop f x i)

/-- On an integer walk of total weight minus one, the good cut is its first global minimum,
where the endpoint is excluded. This works with labels carrying arbitrary additional data. -/
theorem good_rotate_iff (f : α → ℤ) (x : List α) (hs : wt f x = -1) {i : ℕ} (hi : i < x.length) :
    Good f (x.rotate i) ↔ (∀ j < x.length, ht f x i ≤ ht f x j) ∧
      (∀ j < i, ht f x i < ht f x j) := by
  constructor
  · intro h
    have later : ∀ j, i ≤ j → j < x.length → ht f x i ≤ ht f x j := by
      intro j hij hj
      have g := h (j-i) (by simp; omega)
      rw [ht_rotate_short f x hi.le (by omega), Nat.add_sub_of_le hij] at g
      omega
    have earlier : ∀ j < i, ht f x i < ht f x j := by
      intro j hj
      have g := h (x.length-i+j) (by simp; omega)
      rw [ht_rotate_wrap f x hi.le (by omega) (by omega), hs] at g
      have : x.length-i+j-(x.length-i) = j := by omega
      rw [this] at g
      omega
    exact ⟨fun j hj => if hji : j < i then (earlier j hji).le else later j (by omega) hj, earlier⟩
  · rintro ⟨hm, he⟩ j hj
    simp only [List.length_rotate] at hj
    by_cases h : i+j < x.length
    · rw [ht_rotate_short f x hi.le (by omega)]
      exact sub_nonneg.mpr (hm _ h)
    · rw [ht_rotate_wrap f x hi.le (by omega) hj.le, hs]
      have := he (j-(x.length-i)) (by omega)
      omega

theorem unique_good_cut (f : α → ℤ) (x : List α) (hs : wt f x = -1) :
    ∃! i : ℕ, i < x.length ∧ Good f (x.rotate i) := by
  classical
  have hn : 0 < x.length := by
    by_contra! h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp_all
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range x.length) (ht f x)
      ⟨0, Finset.mem_range.mpr hn⟩
  simp only [Finset.mem_range] at hm hmin
  let p := fun j : ℕ => j < x.length ∧ ht f x j = ht f x m
  have hp : ∃ j, p j := ⟨m,hm,rfl⟩
  let i := Nat.find hp
  have hip : p i := Nat.find_spec hp
  obtain ⟨hi, hmi⟩ := hip
  have hm' : ∀ j < x.length, ht f x i ≤ ht f x j := fun j hj => hmi ▸ hmin j hj
  have he : ∀ j < i, ht f x i < ht f x j := by
    intro j hj
    have hj' : j < x.length := by omega
    have h1 := hm' j hj'
    by_contra! h
    have : p j := ⟨hj',by omega⟩
    exact Nat.find_min hp hj this
  refine ⟨i, ⟨hi,(good_rotate_iff f x hs hi).2 ⟨hm',he⟩⟩, ?_⟩
  rintro j ⟨hj,hg⟩
  obtain ⟨hmj,hej⟩ := (good_rotate_iff f x hs hj).1 hg
  rcases lt_trichotomy j i with h|h|h
  · exact False.elim ((not_lt_of_ge (hmj i hi)) (he j h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hm' j hj)) (hej i h))

theorem good_rotated_eq (f : α → ℤ) {x y : List α} (h : x.IsRotated y)
    (hs : wt f x = -1) (hx : Good f x) (hy : Good f y) : x = y := by
  obtain ⟨k,rfl⟩ := h
  have hn : 0 < x.length := by
    by_contra! h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp_all
  have h0 : 0 < x.length ∧ Good f (x.rotate 0) := ⟨hn,by simpa using hx⟩
  have hk : k%x.length < x.length ∧ Good f (x.rotate (k%x.length)) := ⟨Nat.mod_lt _ hn,by simpa using hy⟩
  have e := (unique_good_cut f x hs).unique h0 hk
  rw [← List.rotate_mod, ← e, List.rotate_zero]

end Sulanke

namespace Sulanke
variable {α : Type*}

/-- Choose the legal representative of a labelled walk's circle. -/
noncomputable def legalCut (f : α → ℤ) (x : List α) (h : wt f x = -1) : List α :=
  x.rotate (unique_good_cut f x h).exists.choose

theorem legalCut_good (f : α → ℤ) (x : List α) (h : wt f x = -1) :
    Good f (legalCut f x h) := (unique_good_cut f x h).exists.choose_spec.2

theorem legalCut_rotated (f : α → ℤ) (x : List α) (h : wt f x = -1) :
    (legalCut f x h).IsRotated x := List.IsRotated.forall _ _

theorem recut_back (f g : α → ℤ) (x : List α) (hs : wt f x = -1)
    (htot : wt g x = -1) (hs' : wt f (legalCut g x htot) = -1) (hg : Good f x) :
    legalCut f (legalCut g x htot) hs' = x := by
  apply good_rotated_eq f ((legalCut_rotated f _ hs').trans (legalCut_rotated g x htot))
  · simpa [legalCut] using hs
  · exact legalCut_good _ _ _
  · exact hg

/-- Recutting one decorated circle with a different weight is a bijection between the two
families of legal representatives, provided both weights have total minus one. -/
noncomputable def changeCut (f g : α → ℤ) (P : List α → Prop)
    (rot : ∀ {x y}, x.IsRotated y → P x → P y)
    (sums : ∀ x, P x → wt f x = -1 ∧ wt g x = -1) :
    {x // P x ∧ Good f x} ≃ {x // P x ∧ Good g x} where
  toFun x := ⟨legalCut g x.1 (sums _ x.2.1).2,
    rot (legalCut_rotated ..).symm x.2.1, legalCut_good _ _ _⟩
  invFun x := ⟨legalCut f x.1 (sums _ x.2.1).1,
    rot (legalCut_rotated ..).symm x.2.1, legalCut_good _ _ _⟩
  left_inv x := Subtype.ext (recut_back f g x.1 (sums _ x.2.1).1 (sums _ x.2.1).2 (by simpa [legalCut] using (sums _ x.2.1).1) x.2.2)
  right_inv x := Subtype.ext (recut_back g f x.1 (sums _ x.2.1).2 (sums _ x.2.1).1 (by simpa [legalCut] using (sums _ x.2.1).2) x.2.2)

end Sulanke

namespace Sulanke
variable {α : Type*}

def walk (f : α → ℤ) (z : ℤ) : List α → Prop
  | [] => True
  | a :: xs => 0 ≤ z ∧ walk f (z+f a) xs

theorem walk_iff (f : α → ℤ) (z : ℤ) (x : List α) :
    walk f z x ↔ ∀ i < x.length, 0 ≤ z + ht f x i := by
  induction x generalizing z with
  | nil => simp [walk]
  | cons a x ih =>
    rw [walk,ih]
    constructor
    · rintro ⟨hz,h⟩ (_|i) hi
      · simpa [ht, wt] using hz
      · simpa [ht,wt,add_assoc] using h i (by simpa using hi)
    · intro h
      constructor
      · simpa [ht,wt] using h 0 (by simp)
      · intro i hi
        simpa [ht,wt,add_assoc] using h (i+1) (by simpa using hi)

theorem walk_zero (f : α → ℤ) (x : List α) : walk f 0 x ↔ Good f x := by simp [walk_iff, Good]

/-- Marks before the first surviving letter occupy the wraparound gap. -/
def expand : List (α × ℕ) → List (Option α)
  | [] => []
  | (a,k) :: xs => List.replicate k none ++ some a :: expand xs

def unpack : ℕ → List (Option α) → List (α × ℕ)
  | _, [] => []
  | k, none :: xs => unpack (k+1) xs
  | k, some a :: xs => (a,k) :: unpack 0 xs

theorem unpack_prefix (i k : ℕ) (x : List (Option α)) :
    unpack i (List.replicate k none ++ x) = unpack (i+k) x := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,unpack,ih]
    congr 1; omega

@[simp] theorem unpack_expand (x : List (α × ℕ)) : unpack 0 (expand x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih => rcases a with ⟨a,k⟩; simp [expand,unpack_prefix,unpack,ih]

/-- A legal cut has no trailing zero-weight mark, so decoding loses no symbols. -/
theorem expand_unpack_end (a : α) (x : List (Option α)) (k : ℕ) :
    expand (unpack k (x ++ [some a])) = List.replicate k none ++ x ++ [some a] := by
  induction x generalizing k with
  | nil => simp [unpack,expand]
  | cons b x ih =>
    cases b with
    | none => simp [unpack, ih, List.replicate_add, List.append_assoc]
    | some b => simp [unpack,expand,ih, List.append_assoc]

def zeroMark (f : α → ℤ) : Option α → ℤ
  | none => 0
  | some a => f a

theorem walk_replicate (f : α → ℤ) (z : ℤ) (k : ℕ) (a : α) (x : List (Option α)) :
    walk (zeroMark f) z (List.replicate k none ++ some a :: x) ↔
      walk (zeroMark f) z (some a :: x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,walk,zeroMark,add_zero] at ih ⊢
    tauto

theorem walk_expand (f : α → ℤ) (z : ℤ) (x : List (α × ℕ)) :
    walk (zeroMark f) z (expand x) ↔ walk f z (x.map Prod.fst) := by
  induction x generalizing z with
  | nil => rfl
  | cons a x ih =>
    rcases a with ⟨a,k⟩
    simp [expand,walk_replicate,walk,zeroMark,ih]

theorem good_expand (f : α → ℤ) (x : List (α × ℕ)) :
    Good (zeroMark f) (expand x) ↔ Good f (x.map Prod.fst) := by
  simpa only [← walk_zero] using walk_expand f 0 x

theorem good_last_negative (f : α → ℤ) (x : List α) (a : α)
    (hs : wt f (x++[a]) = -1) (hg : Good f (x++[a])) : f a < 0 := by
  have e := hg x.length (by simp)
  simp [ht] at e
  simp [wt] at hs
  unfold wt at e
  omega

theorem expand_unpack_good (f : α → ℤ) (x : List (Option α)) (hs : wt (zeroMark f) x = -1)
    (hg : Good (zeroMark f) x) : expand (unpack 0 x) = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a _ =>
    cases a with
    | none => simpa [zeroMark] using good_last_negative (zeroMark f) _ _ hs hg
    | some a => simpa using expand_unpack_end a x 0

end Sulanke

namespace Sulanke


variable {α : Type*}

def edges (f : α → α → ℕ) : α → List α → ℕ
  | _, [] => 0
  | a, b :: xs => f a b + edges f b xs

def ring (f : α → α → ℕ) (initial : α) (x : List α) : ℕ :=
  edges f (x.getLastD initial) x

theorem last_append' (x y : List α) (a : α) :
    (x++y).getLastD a = y.getLastD (x.getLastD a) := by
  induction x generalizing a with
  | nil => rfl
  | cons b xs ih => simp [-List.getLastD_eq_getLast?,List.getLastD_cons,ih]

theorem edges_append (f : α → α → ℕ) (p : α) (x y : List α) :
    edges f p (x++y) = edges f p x + edges f (x.getLastD p) y := by
  induction x generalizing p with
  | nil => simp [edges]
  | cons a x ih => simp [-List.getLastD_eq_getLast?,edges,ih,List.getLastD_cons,add_assoc]

theorem ring_rot (f : α → α → ℕ) (p : α) (x : List α) (i : ℕ) :
    ring f p (x.rotate i) = ring f p x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    cases x with
    | nil => simp
    | cons a x =>
      rw [List.rotate_cons_succ,ih]
      simp [-List.getLastD_eq_getLast?,List.getLastD_nil,ring,last_append',edges_append,edges,List.getLastD_cons,add_comm]

def du (a b : Bool) : ℕ := if !a && b then 1 else 0
def ud (a b : Bool) : ℕ := if a && !b then 1 else 0
def dd (a b : Bool) : ℕ := if !a && !b then 1 else 0

theorem rise_fall (p : Bool) (x : List Bool) :
    edges du p x + p.toNat = edges ud p x + (x.getLastD p).toNat := by
  induction x generalizing p with
  | nil => simp [edges]
  | cons a x ih =>
    have := ih a
    cases p <;> cases a <;> simp_all [-List.getLastD_eq_getLast?,edges,du,ud,List.getLastD_cons] <;> omega

theorem last_idem (x : List α) (p : α) : x.getLastD (x.getLastD p) = x.getLastD p := by
  cases x <;> simp [-List.getLastD_eq_getLast?,List.getLastD_nil,List.getLastD_cons]

theorem ring_du_ud (x : List Bool) : ring du false x = ring ud false x := by
  have h := rise_fall (x.getLastD false) x
  rw [last_idem] at h
  exact Nat.add_right_cancel h

theorem last_map' {β : Type*} (f : α → β) (p : α) (x : List α) :
    (x.map f).getLastD (f p) = f (x.getLastD p) := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih => simp only [List.map_cons,List.getLastD_cons, ih]

theorem edges_not (p : Bool) (x : List Bool) :
    edges du (!p) (x.map Bool.not) = edges ud p x := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    have h := ih a
    cases p <;> cases a <;> simp_all [edges,du,ud]

theorem ring_initial (f : α → α → ℕ) (a b : α) (x : List α) :
    ring f a x = ring f b x := by cases x <;> simp [-List.getLastD_eq_getLast?,ring,edges,List.getLastD_cons]

theorem ring_flip (x : List Bool) : ring du false (x.map Bool.not) = ring du false x := by
  rw [ring_initial du false (!false),ring, last_map' Bool.not false x,edges_not]
  exact (ring_du_ud x).symm

theorem down_count (p : Bool) (x : List Bool) :
    edges dd p x + edges ud p x = x.count false := by
  induction x generalizing p with
  | nil => simp [edges]
  | cons a x ih =>
    have := ih a
    cases p <;> cases a <;> simp_all [edges,dd,ud] <;> omega

theorem ring_dd (x : List Bool) : ring dd false x + ring du false x = x.count false := by
  rw [ring_du_ud]
  exact down_count _ _

def inserted : List (Bool × ℕ) → List Bool
  | [] => []
  | (a,k) :: x => List.replicate k true ++ a :: inserted x

def activated : Bool → List (Bool × ℕ) → ℕ
  | _, [] => 0
  | p, (a,k) :: xs => (if 0 < k then dd p a else 0) + activated a xs

theorem insertion_edge (p a : Bool) (k : ℕ) (x : List Bool) :
    edges du p (List.replicate k true ++ a :: x) =
      du p a + (if 0 < k then dd p a else 0) + edges du a x := by
  cases k with
  | zero => simp [edges]
  | succ k =>
    have same : ∀ j, edges du true (List.replicate j true ++ a :: x) = edges du true (a :: x) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simpa [List.replicate_succ,edges,du] using ih
    rw [List.replicate_succ,List.cons_append,edges,same,edges]
    cases p <;> cases a <;> simp [du,dd]

theorem inserted_edges (p : Bool) (x : List (Bool × ℕ)) :
    edges du p (inserted x) = edges du p (x.map Prod.fst) + activated p x := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    rcases a with ⟨a,k⟩
    simp [inserted,insertion_edge,activated,edges,ih]
    omega

theorem inserted_last (p : Bool) (x : List (Bool × ℕ)) :
    (inserted x).getLastD p = (x.map Prod.fst).getLastD p := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih => rcases a with ⟨a,k⟩; simp [-List.getLastD_eq_getLast?,inserted,last_append',List.getLastD_cons,ih]

theorem runs_after_insert (x : List (Bool × ℕ)) :
    ring du false (inserted x) =
      ring du false (x.map Prod.fst) + activated ((x.map Prod.fst).getLastD false) x := by
  simp [-List.getLastD_eq_getLast?,ring,inserted_last,inserted_edges]

end Sulanke

namespace Sulanke
open OMA.S_mo_348907

theorem mem_words (d m : ℕ) (x : List (Fin d)) : x ∈ words d m ↔ x.length = m := by
  induction m generalizing x with
  | zero => simp [words]
  | succ m ih =>
    change x ∈ (words d m).flatMap _ ↔ _
    simp only [List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,ih]
    constructor
    · rintro ⟨y,hy,a,rfl⟩; simp [hy]
    · intro hx
      induction x using List.reverseRecOn with
      | nil => simp at hx
      | append_singleton y a _ => exact ⟨y,by simpa using hx,a,rfl⟩

theorem nodup_words (d m : ℕ) : (words d m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (List.nodup_finRange d).map ?_, ih.imp ?_⟩
    · intro a b h
      simpa using h
    · intro a b hab z hz hz'
      obtain ⟨u,_,hu⟩ := List.mem_map.mp hz
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hz'
      exact hab (List.append_inj_left' (hu.trans hv.symm) rfl)

def step (b : Bool) : Fin 2 := if b then 1 else 0
def bit (i : Fin 2) : Bool := decide (i=1)
@[simp] theorem bit_step (b : Bool) : bit (step b) = b := by cases b <;> decide
@[simp] theorem step_bit (i : Fin 2) : step (bit i) = i := by fin_cases i <;> decide
@[simp] theorem map_back (x : List Bool) : (x.map step).map bit = x := by simp [List.map_map,Function.comp_def]
@[simp] theorem map_forth (x : List (Fin 2)) : (x.map bit).map step = x := by simp [List.map_map,Function.comp_def]

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem bool_length (x : List Bool) : x.count true + x.count false = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp only [List.count_cons, List.length_cons] <;> simp <;> omega

theorem wt_counts (x : List Bool) : wt sign x = (x.count true : ℤ) - x.count false := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp_all [wt,sign] <;> omega

theorem step_count (x : List Bool) (a : Bool) : (x.map step).count (step a) = x.count a := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> cases a <;> simp_all [step]

theorem isPath_step (n : ℕ) (x : List Bool) :
    isPath 2 n (x.map step) = true ↔
    (∀ i ≤ x.length, 0 ≤ ht sign x i) ∧ x.count true = n ∧ x.count false = n := by
  have c0 (l : List Bool) : (l.map step).count 0 = l.count false := step_count l false
  have c1 (l : List Bool) : (l.map step).count 1 = l.count true := step_count l true
  simp only [isPath,Bool.and_eq_true,List.all_eq_true,List.finRange,List.length_map,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have h := hp i (by omega) 0 (by decide) 1 (by decide)
      simp [← List.map_take,c0,c1] at h
      simpa [ht,wt_counts] using h
    · simpa [c1] using he 1 (by decide)
    · simpa [c0] using he 0 (by decide)
  · rintro ⟨h,h1,h0⟩
    constructor
    · intro i hi j _ l _
      have g := h i (by omega)
      simp [ht,wt_counts] at g
      fin_cases j <;> fin_cases l <;> simp_all [← List.map_take]
    · intro j hj
      fin_cases j <;> simp_all

theorem asc_step (x : List Bool) : asc (x.map step) = edges du true x := by
  have aux (p : Bool) (y : List Bool) :
      asc ((p :: y).map step) = edges du p y := by
    induction y generalizing p with
    | nil => simp [asc,edges]
    | cons q y ih =>
      have e := ih q
      cases p <;> cases q <;> simp_all [asc,edges,du,step,List.zip_cons_cons,add_comm]
  cases x with
  | nil => rfl
  | cons a x => simpa [edges,du] using aux a x

def Paths (n k : ℕ) := {x : List Bool //
  (∀ i ≤ x.length, 0 ≤ ht sign x i) ∧ x.count true = n ∧ x.count false = n ∧ edges du true x = k}

end Sulanke

namespace Sulanke
open OMA.S_mo_348907

def accepted (n k : ℕ) := (words 2 (2*n)).filter fun w => isPath 2 n w && (asc w == k)

theorem mem_accepted (n k : ℕ) (x : List Bool) :
    x.map step ∈ accepted n k ↔ (∀ i ≤ x.length, 0 ≤ ht sign x i) ∧
    x.count true = n ∧ x.count false = n ∧ edges du true x = k := by
  simp [accepted,mem_words,isPath_step,asc_step]
  have h := bool_length x
  constructor
  · rintro ⟨_,⟨a,b,c⟩,d⟩; exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩; exact ⟨by omega,⟨a,b,c⟩,d⟩

noncomputable def pathsEquiv (n k : ℕ) : Paths n k ≃ ↥(accepted n k).toFinset where
  toFun x := ⟨x.1.map step,List.mem_toFinset.mpr ((mem_accepted n k x.1).mpr x.2)⟩
  invFun x := ⟨x.1.map bit, (mem_accepted n k _).mp
    (by rw [map_forth]; exact List.mem_toFinset.mp x.2)⟩
  left_inv x := Subtype.ext (map_back _)
  right_inv x := Subtype.ext (map_forth _)

instance (n k : ℕ) : Finite (Paths n k) := Finite.of_equiv _ (pathsEquiv n k).symm

theorem card_paths (n k : ℕ) : Nat.card (Paths n k) = N 2 n k := by
  rw [Nat.card_congr (pathsEquiv n k),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((nodup_words 2 (2*n)).filter _)

def Circle (n k : ℕ) := {w : List Bool // w.count true = n ∧ w.count false = n+1 ∧
  ring du false w = k+1 ∧ Good sign w}

theorem append_down_good (x : List Bool) : Good sign (x++[false]) ↔
    ∀ i ≤ x.length, 0 ≤ ht sign x i := by
  constructor <;> intro h i hi
  · have g := h i (by simp; omega)
    simpa [ht,List.take_append_of_le_length hi] using g
  · simp at hi
    simpa [ht,List.take_append_of_le_length hi] using h i hi

theorem first_up {x : List Bool} (hn : 0 < x.length) (h : ∀ i ≤ x.length, 0 ≤ ht sign x i) :
    ∃ y, x = true :: y := by
  cases x with
  | nil => simp at hn
  | cons a x =>
    cases a with
    | false => have := h 1 (by simp); simp [ht,wt,sign] at this
    | true => exact ⟨x,rfl⟩

theorem append_down_runs (x : List Bool) (hu : ∃ y, x = true :: y) :
    ring du false (x++[false]) = edges du true x + 1 := by
  obtain ⟨y,rfl⟩ := hu
  rw [ring,last_append',edges_append]
  simp only [List.getLastD_cons,List.getLastD_nil,edges]
  cases y.getLastD true <;> simp [du,add_comm]

theorem path_add (n k : ℕ) (hn : 0 < n) (x : Paths n k) :
    (x.val ++ [false]).count true = n ∧ (x.val ++ [false]).count false = n+1 ∧
    ring du false (x.val++[false]) = k+1 ∧ Good sign (x.val++[false]) := by
  obtain ⟨hp,hu,hd,hk⟩ := x.2
  have hl := bool_length x.val
  refine ⟨by simpa using hu,by simp [hd],?_,(append_down_good _).2 hp⟩
  rw [append_down_runs _ (first_up (by omega) hp),hk]

theorem circle_remove (n k : ℕ) (hn : 0 < n) (x : Circle n k) :
    ∃ y : Paths n k, y.val ++ [false] = x.val := by
  rcases x with ⟨z,hu,hd,hr,hg⟩
  induction z using List.reverseRecOn with
  | nil => simp at hu; omega
  | append_singleton z a _ =>
    have hs : wt sign (z++[a]) = -1 := by rw [wt_counts,hu,hd]; push_cast; omega
    have neg := good_last_negative sign z a hs hg
    cases a with
    | true => simp [sign] at neg
    | false =>
      have hp := (append_down_good z).1 hg
      simp at hu hd
      have hl := bool_length z
      rw [append_down_runs _ (first_up (by omega) hp)] at hr
      exact ⟨⟨z,hp,hu,hd,by omega⟩,rfl⟩

noncomputable def circleEquiv (n k : ℕ) (hn : 0 < n) : Paths n k ≃ Circle n k where
  toFun x := ⟨x.val++[false],path_add n k hn x⟩
  invFun x := (circle_remove n k hn x).choose
  left_inv x := by
    apply Subtype.ext
    exact List.append_inj_left' ((circle_remove n k hn _).choose_spec) rfl
  right_inv x := Subtype.ext (circle_remove n k hn x).choose_spec

end Sulanke

namespace Sulanke

/-- A marked large down-step is represented by none. A surviving step carries its small sign. -/
def large : Option Bool → Bool
  | none => false
  | some b => !b

def invariant (n k : ℕ) (w : List (Option Bool)) : Prop :=
  w.count none = 2 ∧ w.count (some false) = n ∧ w.count (some true) = n-1 ∧
    ring du false (w.map large) = k+1

theorem inv_rot {n k : ℕ} {w v : List (Option Bool)} (r : w.IsRotated v) :
    invariant n k w → invariant n k v := by
  obtain ⟨i,rfl⟩ := r
  have H (a : Option Bool) := (w.rotate_perm i).count_eq a
  simpa only [invariant,H,List.map_rotate,ring_rot] using id (α := invariant n k w)

theorem count_large_true (w : List (Option Bool)) : (w.map large).count true = w.count (some false) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | none => simp [large,ih]
    | some b => cases b <;> simp [large,ih]

theorem count_large_false (w : List (Option Bool)) :
    (w.map large).count false = w.count (some true) + w.count none := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | none => simp [large,ih]; omega
    | some b => cases b <;> simp [large,ih]; omega

theorem wt_large (w : List (Option Bool)) :
    wt (sign ∘ large) w = ((w.count (some false) : ℤ) - w.count (some true)) - w.count none := by
  have h := wt_counts (w.map large)
  rw [count_large_true,count_large_false] at h
  simpa [wt,List.map_map,sub_sub] using h

theorem wt_zero (w : List (Option Bool)) :
    wt (zeroMark sign) w = (w.count (some true) : ℤ) - w.count (some false) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a with
    | none => simpa [wt,zeroMark] using ih
    | some b => cases b <;> simp_all [wt,zeroMark,sign] <;> omega

theorem totals (n k : ℕ) (hn : 1 ≤ n) (w : List (Option Bool)) (p : invariant n k w) :
    wt (sign ∘ large) w = -1 ∧ wt (zeroMark sign) w = -1 := by
  obtain ⟨a,b,c,_⟩ := p
  rw [wt_large,wt_zero,a,b,c]
  omega

theorem count_marks (x : List (Bool × ℕ)) : (expand x).count none = (x.map Prod.snd).sum := by
  induction x with
  | nil => rfl
  | cons a x ih => rcases a with ⟨a,k⟩; simp [expand,ih]

theorem count_retained (x : List (Bool × ℕ)) (b : Bool) :
    (expand x).count (some b) = (x.map Prod.fst).count b := by
  induction x with
  | nil => rfl
  | cons a x ih => rcases a with ⟨a,k⟩; cases a <;> cases b <;> simp [expand,ih,List.count_replicate]

theorem large_expand (x : List (Bool × ℕ)) : (expand x).map large = (inserted x).map Bool.not := by
  induction x with
  | nil => rfl
  | cons a x ih => rcases a with ⟨a,k⟩; simp [expand,inserted,large,ih]

theorem runs_large (x : List (Bool × ℕ)) :
    ring du false ((expand x).map large) =
    ring du false (x.map Prod.fst) + activated ((x.map Prod.fst).getLastD false) x := by
  rw [large_expand,ring_flip,runs_after_insert]

def gapCondition (n k : ℕ) (x : List (Bool × ℕ)) :=
  (x.map Prod.snd).sum = 2 ∧ (x.map Prod.fst).count false = n ∧
    (x.map Prod.fst).count true = n-1 ∧
    ring du false (x.map Prod.fst) + activated ((x.map Prod.fst).getLastD false) x = k+1 ∧
    Good sign (x.map Prod.fst)

theorem expand_condition (n k : ℕ) (x : List (Bool × ℕ)) :
    invariant n k (expand x) ∧ Good (zeroMark sign) (expand x) ↔ gapCondition n k x := by
  simp only [invariant,count_marks,count_retained,runs_large,good_expand,gapCondition]
  tauto

abbrev Marked (n k : ℕ) := {w // invariant n k w ∧ Good (sign ∘ large) w}
abbrev Gapped (n k : ℕ) := {x // gapCondition n k x}

noncomputable def packEquiv (n k : ℕ) (hn : 1 ≤ n) :
    {w // invariant n k w ∧ Good (zeroMark sign) w} ≃ Gapped n k where
  toFun w := ⟨unpack 0 w.1, (expand_condition n k _).mp
    (by rw [expand_unpack_good sign w.1 (totals n k hn _ w.2.1).2 w.2.2]; exact w.2)⟩
  invFun x := ⟨expand x.1,(expand_condition n k x.1).mpr x.2⟩
  left_inv w := Subtype.ext (expand_unpack_good sign w.1 (totals n k hn _ w.2.1).2 w.2.2)
  right_inv x := Subtype.ext (unpack_expand _)

/-- Reversible deletion of the two marked down-steps with cyclic rerooting and gap recording. -/
noncomputable def deletionEquiv (n k : ℕ) (hn : 1 ≤ n) : Marked n k ≃ Gapped n k :=
  (changeCut _ _ (invariant n k) inv_rot (totals n k hn)).trans (packEquiv n k hn)

end Sulanke

namespace Sulanke
open Finset

/-- Count a finite domain by the fibers of a map. -/
theorem count_fibers {X Y : Type*} [Fintype Y] (f : X → Y)
    [∀ y, Finite {x // f x = y}] :
    Nat.card X = ∑ y, Nat.card {x // f x = y} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

variable {A : Type*} [Fintype A] [DecidableEq A]

def active (s : Finset A) (v : A → ℕ) : Finset A := s.filter (fun i => 0 < v i)
def permitted (s t : Finset A) := sᶜ ∪ t
def mandatory (t : Finset A) (i : A) : ℕ := if i ∈ t then 1 else 0
def extend (t : Finset A) (v : ↥t → ℕ) (i : A) : ℕ := if hi : i ∈ t then v ⟨i,hi⟩ else 0

theorem extend_sum (t : Finset A) (v : ↥t → ℕ) : ∑ i, extend t v i = ∑ i, v i := by
  calc
    _ = ∑ i ∈ t, extend t v i := (Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => by simp [extend,hi])).symm
    _ = ∑ i : t, extend t v i := (Finset.sum_coe_sort t _).symm
    _ = _ := by simp [extend]

theorem mandatory_sum (t : Finset A) : ∑ i, mandatory t i = t.card := by simp [mandatory]

def fill (s t : Finset A) (v : ↥(permitted s t) → ℕ) (i : A) :=
  mandatory t i + extend (permitted s t) v i

theorem fill_sum (s t : Finset A) (v : ↥(permitted s t) → ℕ) :
    ∑ i, fill s t v i = t.card + ∑ j, v j := by
  simp only [fill,Finset.sum_add_distrib,mandatory_sum,extend_sum]

theorem active_fill (s t : Finset A) (hst : t ⊆ s) (v : ↥(permitted s t) → ℕ) :
    active s (fill s t v) = t := by
  ext i
  by_cases h : i ∈ t
  · have hs := hst h
    simp [active,fill,mandatory,h,hs]
  · by_cases hs : i ∈ s <;> simp [active,fill,mandatory,extend,permitted,h,hs]

def remove (s t : Finset A) (v : A → ℕ) (i : ↥(permitted s t)) := v i - mandatory t i

theorem fill_remove (s t : Finset A) (v : A → ℕ) (ht : active s v = t) :
    fill s t (remove s t v) = v := by
  funext i
  have key : i ∈ t ↔ i ∈ s ∧ 0 < v i := by rw [←ht]; simp [active]
  by_cases h : i ∈ t
  · have hp : i ∈ permitted s t := by simp [permitted,h]
    have := (key.mp h).2
    simp [fill,extend,remove,mandatory,h,hp]; omega
  · by_cases hs : i ∈ s
    · have hv : v i = 0 := by by_contra! g; exact h (key.mpr ⟨hs,by omega⟩)
      simp [fill,extend,mandatory,permitted,h,hs,hv]
    · have hp : i ∈ permitted s t := by simp [permitted,hs]
      simp [fill,extend,remove,mandatory,h,hp]

theorem remove_fill (s t : Finset A) (v : ↥(permitted s t) → ℕ) :
    remove s t (fill s t v) = v := by
  funext i
  simp [remove,fill,extend,i.2]

def ExactSupport (s t : Finset A) (m : ℕ) := {v : A → ℕ // (∑ i, v i) = m ∧ active s v = t}

noncomputable def exactEquiv (s t : Finset A) (m : ℕ) (hs : t ⊆ s) (hm : t.card ≤ m) :
    ExactSupport s t m ≃ {v : ↥(permitted s t) → ℕ // ∑ i, v i = m-t.card} where
  toFun v := ⟨remove s t v.1, by
    have eqn := fill_sum s t (remove s t v.1)
    rw [fill_remove _ _ _ v.2.2,v.2.1] at eqn
    omega⟩
  invFun v := ⟨fill s t v.1,by rw [fill_sum,v.2]; omega,active_fill s t hs v.1⟩
  left_inv v := Subtype.ext (fill_remove _ _ _ v.2.2)
  right_inv v := Subtype.ext (remove_fill ..)

theorem permitted_card (s t : Finset A) (hs : t ⊆ s) :
    (permitted s t).card = Fintype.card A - s.card + t.card := by
  have hd : Disjoint sᶜ t := Finset.disjoint_left.mpr fun i hi ht => (Finset.mem_compl.mp hi) (hs ht)
  rw [permitted,Finset.card_union_of_disjoint hd,Finset.card_compl]

theorem card_exact (s t : Finset A) (m : ℕ) (hs : t ⊆ s) (hm : t.card ≤ m) :
    Nat.card (ExactSupport s t m) =
      (Fintype.card A - s.card + t.card + (m-t.card) - 1).choose (m-t.card) := by
  rw [Nat.card_congr (exactEquiv s t m hs hm),
    Nat.card_congr (Sym.equivNatSumOfFintype (↥(permitted s t)) (m-t.card)).symm,
    Sym.natCard_sym_eq_choose,Nat.card_eq_fintype_card,Fintype.card_coe,permitted_card s t hs]

def Occupied (s : Finset A) (m h : ℕ) :=
  {v : A → ℕ // (∑ i, v i) = m ∧ (active s v).card = h}

def supportMap (s : Finset A) (m h : ℕ) (v : Occupied s m h) : ↥(s.powersetCard h) :=
  ⟨active s v.1,Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,v.2.2⟩⟩

def supportFiber (s : Finset A) (m h : ℕ) (t : ↥(s.powersetCard h)) :
    {v // supportMap s m h v = t} ≃ ExactSupport s t.1 m where
  toFun v := ⟨v.1.1,v.1.2.1,congrArg Subtype.val v.2⟩
  invFun v := ⟨⟨v.1,v.2.1,by rw [v.2.2]; exact (Finset.mem_powersetCard.mp t.2).2⟩,
    Subtype.ext v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_occupied (s : Finset A) (m h : ℕ) (hh : h ≤ m) :
    Nat.card (Occupied s m h) = s.card.choose h *
      (Fintype.card A - s.card + h + (m-h) - 1).choose (m-h) := by
  classical
  let f := supportMap s m h
  have (t : ↥(s.powersetCard h)) : Finite {v // f v = t} := by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp t.2
    exact Finite.of_equiv (Sym (↥(permitted s t.1)) (m-t.1.card))
      ((Sym.equivNatSumOfFintype _ _).trans ((exactEquiv _ _ _ hs (by omega)).symm.trans
        (supportFiber s m h t).symm))
  rw [count_fibers f]
  have H (t : ↥(s.powersetCard h)) :
      Nat.card {v // f v = t} = (Fintype.card A - s.card + h + (m-h) - 1).choose (m-h) := by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp t.2
    rw [Nat.card_congr (supportFiber s m h t),card_exact _ _ _ hs (by omega),hc]
  simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.card_powersetCard,
    nsmul_eq_mul]
  rfl

end Sulanke

namespace Sulanke

/-- Enumerate the ways to mark exactly m of the down-steps. -/
def choices : List Bool → ℕ → List (List (Option Bool))
  | [], 0 => [[]]
  | [], _+1 => []
  | true :: x, m => (choices x m).map (List.cons (some false))
  | false :: x, 0 => (choices x 0).map (List.cons (some true))
  | false :: x, m+1 =>
    (choices x m).map (List.cons none) ++
    (choices x (m+1)).map (List.cons (some true))

theorem choices_nodup (x : List Bool) (m : ℕ) : (choices x m).Nodup := by
  induction x generalizing m with
  | nil => cases m <;> simp [choices]
  | cons a x ih =>
    have H (a : Option Bool) (j : ℕ) : ((choices x j).map (List.cons a)).Nodup :=
      (ih j).map (fun _ _ h => (List.cons.inj h).2)
    cases a with
    | true => exact H _ _
    | false =>
      cases m with
      | zero => exact H _ _
      | succ m =>
        apply List.nodup_append'.2
        refine ⟨H _ _,H _ _,?_⟩
        intro z hz hz'
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        obtain ⟨b,_,h⟩ := List.mem_map.mp hz'
        cases h

theorem choices_length (x : List Bool) (m : ℕ) : (choices x m).length = (x.count false).choose m := by
  induction x generalizing m with
  | nil => cases m <;> simp [choices]
  | cons a x ih => cases a <;> cases m <;> simp [choices,ih,Nat.choose_succ_succ]

theorem choices_mem (x : List Bool) (m : ℕ) (w : List (Option Bool)) :
    w ∈ choices x m ↔ w.map large = x ∧ w.count none = m := by
  induction x generalizing m w with
  | nil => cases m <;> cases w <;> simp [choices]
  | cons a x ih =>
    cases w with
    | nil => cases a <;> cases m <;> simp [choices]
    | cons o w =>
      cases a <;> cases m <;> cases o with
      | none => simp [choices,large,ih]
      | some b => cases b <;> simp [choices,large,ih]

theorem good_map {α β : Type*} (f : α → β) (g : β → ℤ) (w : List α) :
    Good g (w.map f) ↔ Good (g ∘ f) w := by
  simp only [Good,List.length_map,ht,←List.map_take,wt,List.map_map]

instance circleFinite (n k : ℕ) [NeZero n] : Finite (Circle n k) :=
  Finite.of_equiv _ (circleEquiv n k (Nat.pos_of_ne_zero (NeZero.ne n)))

def forget (n k : ℕ) (hn : 1 ≤ n) (w : Marked n k) : Circle n k :=
  ⟨w.1.map large,by
    obtain ⟨hm,hf,ht,hr⟩ := w.2.1
    exact ⟨by rwa [count_large_true],by rw [count_large_false,ht,hm]; omega,
      hr,(good_map _ _ _).mpr w.2.2⟩⟩

def markFiber (n k : ℕ) (hn : 1 ≤ n) (p : Circle n k) :
    {w // forget n k hn w = p} ≃ ↥(choices p.1 2).toFinset where
  toFun w := ⟨w.1.1,List.mem_toFinset.mpr ((choices_mem _ _ _).mpr
    ⟨congrArg Subtype.val w.2,w.1.2.1.1⟩)⟩
  invFun w :=
    let data := (choices_mem _ _ _).mp (List.mem_toFinset.mp w.2)
    ⟨⟨w.1,by
      obtain ⟨he,hm⟩ := data
      obtain ⟨hu,hd,hr,_⟩ := p.2
      have a := count_large_true w.1
      have b := count_large_false w.1
      rw [he,hu] at a
      rw [he,hd,hm] at b
      exact ⟨hm,a.symm,by omega,by rw [he]; exact hr⟩,
      (good_map _ _ _).mp (data.1.symm ▸ p.2.2.2.2)⟩,Subtype.ext data.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_marked (n k : ℕ) (hn : 1 ≤ n) :
    Nat.card (Marked n k) = (n+1).choose 2 * OMA.S_mo_348907.N 2 n k := by
  classical
  have : NeZero n := ⟨by omega⟩
  let := Fintype.ofFinite (Circle n k)
  have (p : Circle n k) : Finite {w // forget n k hn w = p} :=
    Finite.of_equiv _ (markFiber _ _ _ p).symm
  rw [count_fibers (forget n k hn)]
  have H (p : Circle n k) : Nat.card {w // forget n k hn w = p} = (n+1).choose 2 := by
    rw [Nat.card_congr (markFiber _ _ _ p),Nat.card_eq_fintype_card,Fintype.card_coe,
      List.toFinset_card_of_nodup (choices_nodup ..),choices_length,p.2.2.1]
  simp only [H,Finset.sum_const,Finset.card_univ]
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr (circleEquiv n k hn),card_paths]
  simp [mul_comm]

end Sulanke

namespace Sulanke
open Finset

def isSpecial (p : Bool) : (w : List Bool) → Fin w.length → Bool
  | [],i => Fin.elim0 i
  | a :: w,i => Fin.cases (!p && !a) (isSpecial a w) i

def special (p : Bool) (w : List Bool) : Finset (Fin w.length) :=
  Finset.univ.filter (fun i => isSpecial p w i)

def decorate : (w : List Bool) → (Fin w.length → ℕ) → List (Bool × ℕ)
  | [],_ => []
  | a :: w,f => (a,f 0) :: decorate w (fun i => f i.succ)

@[simp] theorem decorate_fst (w : List Bool) (f : Fin w.length → ℕ) :
    (decorate w f).map Prod.fst = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [decorate,ih]

theorem decorate_inj (w : List Bool) : Function.Injective (decorate w) := by
  induction w with
  | nil => intro x y _; funext i; exact Fin.elim0 i
  | cons a w ih =>
    intro f g h
    simp only [decorate,List.cons.injEq,Prod.mk.injEq,true_and] at h
    have tailEq := ih h.2
    funext i
    refine Fin.cases h.1 (fun j => congrFun tailEq j) i

theorem exists_decorate (x : List (Bool × ℕ)) :
    ∃ f : Fin (x.map Prod.fst).length → ℕ, decorate (x.map Prod.fst) f = x := by
  induction x with
  | nil => exact ⟨Fin.elim0,rfl⟩
  | cons a x ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨Fin.cases a.2 f,?_⟩
    change (a.1, _) :: decorate (x.map Prod.fst) _ = a :: x
    simp only [Fin.cases_zero,Fin.cases_succ,h]

theorem decorate_sum (w : List Bool) (f : Fin w.length → ℕ) :
    ((decorate w f).map Prod.snd).sum = ∑ i, f i := by
  induction w with
  | nil => simp [decorate]
  | cons a w ih =>
    erw [Fin.sum_univ_succ (n := w.length)]
    simp [decorate,ih]

theorem special_card (p : Bool) (w : List Bool) : (special p w).card = edges dd p w := by
  unfold special
  rw [Finset.card_filter]
  induction w generalizing p with
  | nil => simp [edges]
  | cons a w ih =>
    erw [Fin.sum_univ_succ (n := w.length)]
    simp only [isSpecial,Fin.cases_zero,Fin.cases_succ,edges]
    apply congrArg₂ (· + ·) _ (ih a)
    cases p <;> cases a <;> rfl

theorem active_card (p : Bool) (w : List Bool) (f : Fin w.length → ℕ) :
    (active (special p w) f).card = activated p (decorate w f) := by
  simp only [active,special,Finset.filter_filter,Finset.card_filter]
  induction w generalizing p with
  | nil => simp [decorate,activated]
  | cons a w ih =>
    erw [Fin.sum_univ_succ (n := w.length)]
    simp only [isSpecial,Fin.cases_zero,Fin.cases_succ,decorate,activated]
    apply congrArg₂ (· + ·) _ (ih a (fun i => f i.succ))
    cases p <;> cases a <;> by_cases h : 0 < f 0 <;> simp [h,dd]

theorem active_le_sum {A : Type*} [Fintype A] [DecidableEq A] (s : Finset A) (f : A → ℕ) :
    (active s f).card ≤ ∑ i, f i := by
  simp only [active,Finset.card_filter]
  calc
    _ ≤ ∑ i ∈ s, f i := by
      apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem activated_bound (p : Bool) (x : List (Bool × ℕ)) :
    activated p x ≤ (x.map Prod.snd).sum := by
  obtain ⟨f,h⟩ := exists_decorate x
  have e := active_le_sum (special p (x.map Prod.fst)) f
  rw [active_card,← decorate_sum,h] at e
  exact e

theorem runs_pos (w : List Bool) (n : ℕ) (hn : 0 < n) (hu : w.count true = n)
    (hd : w.count false = n+1) (hg : Good sign w) : 0 < ring du false w := by
  induction w using List.reverseRecOn with
  | nil => simp at hu; omega
  | append_singleton w a _ =>
    have hs : wt sign (w++[a]) = -1 := by rw [wt_counts,hu,hd]; push_cast; omega
    have hh := good_last_negative sign w a hs hg
    cases a with
    | true => simp [sign] at hh
    | false =>
      simp at hu hd
      have hlen := bool_length w
      rw [append_down_runs _ (first_up (by omega) ((append_down_good _).mp hg))]
      omega

end Sulanke

namespace Sulanke
open Finset

def change {n k : ℕ} (x : Gapped n k) := activated ((x.1.map Prod.fst).getLastD false) x.1

theorem change_le_two {n k : ℕ} (x : Gapped n k) : change x ≤ 2 := by
  exact (activated_bound _ _).trans_eq x.2.1

theorem change_le_k {n k : ℕ} (hn : 2 ≤ n) (x : Gapped n k) : change x ≤ k := by
  obtain ⟨_,hd,hu,hs,hg⟩ := x.2
  have hr := runs_pos _ (n-1) (by omega) hu (by omega) hg
  unfold change
  omega

def Group (n k h : ℕ) := {x : Gapped n k // change x = h}

def smaller (n k h : ℕ) (hn : 2 ≤ n) (z : Group n k h) : Circle (n-1) (k-h) :=
  ⟨z.1.1.map Prod.fst,by
    obtain ⟨_,hd,hu,hs,hg⟩ := z.1.2
    have hz := z.2
    have hle := change_le_k hn z.1
    unfold change at hz hle
    exact ⟨hu,by omega,by omega,hg⟩⟩

def sites (w : List Bool) := special (w.getLastD false) w

def put (n k h : ℕ) (hn : 2 ≤ n) (hk : h ≤ k) (p : Circle (n-1) (k-h))
    (f : Occupied (sites p.1) 2 h) : {z // smaller n k h hn z = p} :=
  ⟨⟨⟨decorate p.1 f.1,by
    obtain ⟨hu,hd,hr,hg⟩ := p.2
    obtain ⟨hs,hc⟩ := f.2
    change (active (special _ _) _).card = h at hc
    rw [active_card] at hc
    simp only [gapCondition,decorate_sum,decorate_fst]
    exact ⟨hs,by omega,hu,by omega,hg⟩⟩,by
    simp only [change,decorate_fst]
    exact (active_card _ _ _).symm.trans f.2.2⟩,Subtype.ext (decorate_fst _ _)⟩

theorem put_inj (n k h : ℕ) (hn : 2 ≤ n) (hk : h ≤ k) (p : Circle (n-1) (k-h)) :
    Function.Injective (put n k h hn hk p) := by
  intro a b e
  apply Subtype.ext
  exact decorate_inj _ (congrArg (fun z => z.val.val.val) e)

theorem exists_decorate_of (x : List (Bool × ℕ)) (w : List Bool) (e : x.map Prod.fst = w) :
    ∃ f : Fin w.length → ℕ, decorate w f = x := by subst w; exact exists_decorate x

theorem put_surj (n k h : ℕ) (hn : 2 ≤ n) (hk : h ≤ k) (p : Circle (n-1) (k-h)) :
    Function.Surjective (put n k h hn hk p) := by
  intro z
  have e : z.val.val.val.map Prod.fst = p.1 := congrArg Subtype.val z.2
  obtain ⟨f,hf⟩ := exists_decorate_of _ _ e
  have hs := z.val.val.2.1
  have hc := z.val.2
  change activated ((z.val.val.val.map Prod.fst).getLastD false) z.val.val.val = h at hc
  rw [e] at hc
  have H : (∑ i, f i) = 2 := by rw [← decorate_sum, hf]; exact hs
  have G : (active (sites p.1) f).card = h := by rw [sites,active_card,hf]; exact hc
  exact ⟨⟨f,H,G⟩,Subtype.ext (Subtype.ext (Subtype.ext hf))⟩

noncomputable def putEquiv (n k h : ℕ) (hn : 2 ≤ n) (hk : h ≤ k) (p : Circle (n-1) (k-h)) :
    Occupied (sites p.1) 2 h ≃ {z // smaller n k h hn z = p} :=
  Equiv.ofBijective _ ⟨put_inj _ _ _ hn hk p,put_surj _ _ _ hn hk p⟩

instance occupiedFinite {A : Type*} [Fintype A] [DecidableEq A] (s : Finset A) (m h : ℕ) :
    Finite (Occupied s m h) := by
  let f (v : Occupied s m h) : {u : A → ℕ // ∑ i, u i = m} := ⟨v.1,v.2.1⟩
  have := Finite.of_equiv (Sym A m) (Sym.equivNatSumOfFintype A m)
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  exact congrArg (fun u : {u : A → ℕ // ∑ i, u i = m} => u.val) h

theorem groupFinite (n k h : ℕ) (hn : 2 ≤ n) : Finite (Group n k h) := by
  classical
  by_cases hk : h ≤ k
  · have : NeZero (n-1) := ⟨by omega⟩
    have (p : Circle (n-1) (k-h)) : Finite {z // smaller n k h hn z = p} :=
      Finite.of_equiv _ (putEquiv _ _ _ hn hk p)
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (smaller n k h hn))
  · have : IsEmpty (Group n k h) := ⟨fun z => hk (z.2 ▸ change_le_k hn z.1)⟩
    infer_instance

theorem card_group (n k h : ℕ) (hn : 2 ≤ n) (hkn : k ≤ n-1) (htwo : h ≤ 2) :
    Nat.card (Group n k h) = (n-1-k+h).choose h * (n+k+1-h).choose (2-h) *
      (if h ≤ k then OMA.S_mo_348907.N 2 (n-1) (k-h) else 0) := by
  classical
  by_cases hk : h ≤ k
  · have : NeZero (n-1) := ⟨by omega⟩
    let := Fintype.ofFinite (Circle (n-1) (k-h))
    have (p : Circle (n-1) (k-h)) : Finite {z // smaller n k h hn z = p} :=
      Finite.of_equiv _ (putEquiv _ _ _ hn hk p)
    have H (p : Circle (n-1) (k-h)) : Nat.card {z // smaller n k h hn z = p} =
        (n-1-k+h).choose h * (n+k+1-h).choose (2-h) := by
      obtain ⟨hu,hd,hr,_⟩ := p.2
      have hd' := ring_dd p.1
      have hl := bool_length p.1
      have nc : (sites p.1).card = n-1-k+h := by
        rw [sites,special_card]
        change ring dd false p.val = _
        omega
      rw [Nat.card_congr (putEquiv n k h hn hk p).symm,card_occupied _ _ _ htwo,nc,Fintype.card_fin]
      congr 2
      omega
    rw [count_fibers (smaller n k h hn)]
    simp only [H,Finset.sum_const,Finset.card_univ,if_pos hk]
    rw [← Nat.card_eq_fintype_card,← Nat.card_congr (circleEquiv (n-1) (k-h) (by omega)),card_paths]
    simp [mul_comm]
  · have : IsEmpty (Group n k h) := ⟨fun z => hk (z.2 ▸ change_le_k hn z.1)⟩
    simp [hk,Nat.card_of_isEmpty]

end Sulanke

namespace Sulanke
open OMA.S_mo_348907

def level {n k : ℕ} (x : Gapped n k) : Fin 3 := ⟨change x,by have := change_le_two x; omega⟩

def levelFiber (n k : ℕ) (i : Fin 3) : {x : Gapped n k // level x = i} ≃ Group n k i :=
  Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)

theorem recurrence (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n-1) :
    (n+1).choose 2 * N 2 n k =
      ∑ h ∈ Finset.range 3, (n-1-k+h).choose h * (n+k+1-h).choose (2-h) *
        (if h ≤ k then N 2 (n-1) (k-h) else 0) := by
  classical
  have (i : Fin 3) : Finite {x : Gapped n k // level x = i} := by
    have := groupFinite n k i hn
    exact Finite.of_equiv _ (levelFiber n k i).symm
  rw [← card_marked n k (by omega),Nat.card_congr (deletionEquiv n k (by omega)),count_fibers level]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact (Nat.card_congr (levelFiber n k i)).trans (card_group n k i hn hk (by omega))

/-- Sulanke's two-dimensional recurrence, including semilength one. The bijection
`deletionEquiv` supplies the disjoint classes counted on the right for every n ≥ 2. -/
theorem all_sizes (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n-1) :
    (n+1).choose 2 * N 2 n k =
      ∑ h ∈ Finset.range 3, (n-1-k+h).choose h * (n+k+1-h).choose (2-h) *
        (if h ≤ k then N 2 (n-1) (k-h) else 0) := by
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    have : k = 0 := by omega
    subst k
    decide
  · exact recurrence n k h hk

end Sulanke

theorem OMA.solution : type_of% @OMA.S_mo_348907.main := by
  constructor
  · intro n hn k hk
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hk' : k ≤ n-1 := by simpa using hk
    have lhs : n+2-1 = n+1 := by omega
    have rhs (h : ℕ) : n+k+2-h-1 = n+k+1-h := by omega
    simp only [lhs,show 2-1=1 by decide,Nat.one_mul,rhs]
    exact Sulanke.all_sizes n k (by omega) hk'
  · intro n hn k hk
    have e : n = 2 := by simpa using hn
    subst n
    have h : k < 3 := by simpa using hk
    interval_cases k <;> decide +kernel
