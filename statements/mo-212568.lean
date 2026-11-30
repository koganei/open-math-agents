import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Parity of binary matrices with disjoint row and column sums

Source: https://mathoverflow.net/questions/212568
Credit: @koganei

The source asks how to describe an observed majority for even orders.
We interpret “most” at each fixed order as a strict majority of labelled
matrices in the indicated class, with every matrix counted once.
-/

namespace OMA.S_mo_212568

abbrev BinaryMatrix (n : ℕ) := Fin n → Fin n → Bool

def rowSum {n : ℕ} (A : BinaryMatrix n) (i : Fin n) : ℕ :=
  ∑ j, (A i j).toNat

def colSum {n : ℕ} (A : BinaryMatrix n) (j : Fin n) : ℕ :=
  ∑ i, (A i j).toNat

def total {n : ℕ} (A : BinaryMatrix n) := ∑ i, rowSum A i

def admissible (n : ℕ) : Finset (BinaryMatrix n) :=
  Finset.univ.filter fun A => ∀ i j, rowSum A i ≠ colSum A j

theorem main : ∀ n : ℕ, 0 < n → Even n →
    ((admissible n).filter fun A => Odd (total A)).card <
    ((admissible n).filter fun A => Even (total A)).card := by
  sorry

end OMA.S_mo_212568
