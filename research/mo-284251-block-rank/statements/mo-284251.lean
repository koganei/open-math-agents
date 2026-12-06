import Mathlib

/-!
# Ranks of truncations of the block Pascal matrix, under both shift conventions

Source: https://mathoverflow.net/questions/284251/rank-of-truncations-of-block-binomial-coefficient-matrices
The source's prose shifts the row index of each Pascal block; its displayed
matrix shifts the column index. We state the rank method for both. Block a
has local indices 0 through n−a as in the example. The alternative convention
of n−a entries uses size parameter n−1 (an empty terminal block can be omitted).

For any selections and either rule, the exact rank over the rationals is
computed by scan. In each block, add the spans of incoming columns to the
reachable state space, count the rank of this block's observations there,
and carry forward its intersection with their kernel. cutEstimate is an
upper bound given by a single boundary between blocks.

Kersey (arXiv:1702.03194) treats a single Pascal block. The MathOverflow
comments suggest Gessel–Viennot paths. PRs 121213/121247 certify the displayed
5×5 truncation; PR 188786 gives an exact signed-path method for the displayed
shift and arbitrary selections. This companion gives a bounded-width
linear-algebra recurrence for both shifts. The companion is intended for
the existing review discussion.
-/

namespace OMA.S_mo_284251
open LinearMap Module Finset
open scoped BigOperators
section General
variable {K S C R : Type*} [Field K] [AddCommGroup S] [Module K S] [Fintype C] [Fintype R]
/-- A column born in block b contributes a vector to the state. -/
noncomputable def columnMap (b : C → ℕ) (e : C → S) (a : ℕ) : (C→K) →ₗ[K] S :=
  ∑ c, if b c=a then (LinearMap.proj c).smulRight (e c) else 0

/-- Row observations made in one block, padded by zeros. -/
noncomputable def observe (r : R → ℕ) (f : R → S →ₗ[K] K) (a : ℕ) : S →ₗ[K] (R→K) :=
  LinearMap.pi (fun i => if r i=a then f i else 0)

/-- The recurrence stores only the rank counted so far and the subspace
of attainable states for inputs giving zero previous observations. -/
noncomputable def scan (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K) :
    ℕ → ℕ × Submodule K S
  | 0 => (0, ⊥)
  | a+1 =>
    let (k,V) := scan b r e f a
    let W := V ⊔ (columnMap (K:=K) b e a).range
    (k+finrank K (W.map (observe r f a)), W ⊓ (observe r f a).ker)

noncomputable def blockMatrix (b : C → ℕ) (r : R → ℕ) (e : C → S) (f : R → S →ₗ[K] K) :
    Matrix R C K := Matrix.of fun i j => if b j ≤ r i then f i (e j) else 0


end General

section Bound
variable {K C R Z : Type*} [Field K] [Fintype C] [Fintype R] [Fintype Z]

noncomputable def rowCoeff (f : R → (Z→K) →ₗ[K] K) (i : R) (z : Z) : K := by
  classical
  exact f i (Pi.single z 1)

/-- Cardinality bound at a chosen block boundary. Active coordinates
are visible to at least one later row and supported by at least one
earlier column. -/
noncomputable def cutEstimate (b : C → ℕ) (r : R → ℕ) (e : C → Z→K)
    (f : R → (Z→K) →ₗ[K] K) (t : ℕ) : ℕ := by
  classical
  exact (univ.filter fun i => r i<t).card + (univ.filter fun j => t≤b j).card +
    (univ.filter fun z => (∃ i, t≤r i ∧ rowCoeff f i z≠0) ∧ (∃ j, b j<t ∧ e j z≠0)).card

end Bound

/-- Both formulas use the source display's indexing 0≤a≤m and 0≤j≤n−a.
Any selection is given by row and column maps into this finite type. -/
abbrev Cell (n m : ℕ) := Σ a : Fin (m+1), Fin (n-a.val+1)
def block {n m : ℕ} (c : Cell n m) := c.1.val
def localIndex {n m : ℕ} (c : Cell n m) := c.2.val
def degree {n m : ℕ} (c : Cell n m) := block c+localIndex c

def displayEntry {n m : ℕ} (u v : Cell n m) : ℚ :=
  let d := block u-block v
  if block v≤block u ∧ d≤localIndex v then (Nat.choose (localIndex u) (localIndex v-d) : ℚ) else 0

def printedEntry {n m : ℕ} (u v : Cell n m) : ℚ :=
  let d := block u-block v
  if block v≤block u ∧ d≤localIndex u then (Nat.choose (localIndex u-d) (localIndex v) : ℚ) else 0

/-- The displayed right shift keeps the total column degree b+k constant. -/
def displayColumn {n m : ℕ} (v : Cell n m) (d : Fin (n+1)) : ℚ := if d.val=degree v then 1 else 0
noncomputable def displayRow {n m : ℕ} (u : Cell n m) : (Fin (n+1)→ℚ) →ₗ[ℚ] ℚ :=
  ∑ d : Fin (n+1), (if block u≤d.val then (Nat.choose (localIndex u) (d.val-block u) : ℚ) else 0) • LinearMap.proj d

/-- The printed row shift uses t=j−a. The state coordinate is m+t. -/
def printedColumn {n m : ℕ} (v : Cell n m) (t : Fin (n+m+1)) : ℚ :=
  if m≤t.val+block v then (Nat.choose (t.val+block v-m) (localIndex v) : ℚ) else 0

def printedRow {n m : ℕ} (u : Cell n m) : (Fin (n+m+1)→ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj ⟨m+localIndex u-block u, by
    have h := u.2.isLt;dsimp [block, localIndex];omega⟩

theorem main :
    ∀ (n m : ℕ), m≤n → ∀ (rows cols : Finset (Cell n m)),
      let u := fun i : ↥rows => i.val
      let v := fun j : ↥cols => j.val
      let b := block ∘ v
      let r := block ∘ u
      let A := Matrix.of (fun i j => displayEntry (u i) (v j))
      let B := Matrix.of (fun i j => printedEntry (u i) (v j))
      A.rank = (scan b r (displayColumn ∘ v) (displayRow ∘ u) (m+1)).1 ∧
      B.rank = (scan b r (printedColumn ∘ v) (printedRow ∘ u) (m+1)).1 ∧
      ∀ t, A.rank ≤ cutEstimate b r (displayColumn ∘ v) (displayRow ∘ u) t ∧
        B.rank ≤ cutEstimate b r (printedColumn ∘ v) (printedRow ∘ u) t := by
  sorry

end OMA.S_mo_284251
