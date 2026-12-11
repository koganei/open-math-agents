import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The time of the k-th return of a lattice walk, first question only

Source: https://mathoverflow.net/questions/92417 (sqz, CC BY-SA)
Credit: @cphysics2001, @koganei

Local replay only. This extracts the first conjunct from PR #192339 at
07a4d6bb758464a2eb9de452703c97c8657fcd38 with its hypotheses unchanged.

The author's comment allows site-dependent transitions. The kernel below is the
one-step law of a time-homogeneous walk started at the lattice origin.
We read `≈` as two-sided comparison up to fixed positive factors, the unindexed
`g` as `g₁`, and both asymptotic estimates as uniform in the integer `k`.
-/

namespace OMA.S_mo_92417

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Mass arriving at `y` at time `n` with no intervening visit to the origin. -/
noncomputable def arrival {d : ℕ} (P : Lattice d → Lattice d → ℝ) :
    ℕ → Lattice d → ℝ
  | 0, y => if y = 0 then 1 else 0
  | n + 1, y => ∑' z, (if n = 0 ∨ z ≠ 0 then arrival P n z else 0) * P z y

noncomputable def firstReturn {d : ℕ} (P : Lattice d → Lattice d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => arrival P (n + 1) 0

noncomputable def convolution (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ j ∈ Finset.range (n + 1), f j * convolution f k (n - j)

noncomputable def g (f : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if 2 * k ≤ n then convolution f k n * Real.exp (-x) * x ^ n / n.factorial else 0

theorem main : ∀ (d : ℕ), 0 < d → ∀ P : Lattice d → Lattice d → ℝ,
    (∀ z y, 0 ≤ P z y) → (∀ z, HasSum (P z) 1) →
    ∀ α : ℝ, 0 < α → α < 1 → HasSum (firstReturn P) 1 →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ (-(1 + α)) ≤ firstReturn P n ∧
        firstReturn P n ≤ C * (n : ℝ) ^ (-(1 + α))) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X : ℝ, 0 < X ∧ ∀ x ≥ X, ∀ k : ℕ,
      0 < k → (k : ℝ) < x ^ α →
        c * k * g (firstReturn P) 1 x ≤ g (firstReturn P) k x ∧
          g (firstReturn P) k x ≤ C * k * g (firstReturn P) 1 x) := by
  sorry

end OMA.S_mo_92417
