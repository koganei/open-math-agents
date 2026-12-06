import Mathlib

/-!
# A finite coefficient formula for the two-term HCIZ integral

Both traces use the same Haar-distributed unitary. For four arbitrary complex
matrices and every finite dimension, the statement computes all moments using
two determinant-polynomial coefficient pairings and gives the exponential
series with an explicit truncation bound. This addresses the finite-dimension
question. The alternative large-dimension question specifies no matrix sequence
or normalization.

Source: https://mathoverflow.net/questions/419941
Classical background: Collins–Śniady, arXiv:math-ph/0402073, and Cayley's
Omega process (Bürgisser–Garg–Oliveira–Walter–Wigderson, Section 7.2).
-/

open Matrix MvPolynomial MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace OMA.S_mo_419941

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev G (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

abbrev P (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

instance groupMeas (n) : MeasurableSpace (G n) := borel _

instance groupBorel (n) : BorelSpace (G n) := ⟨rfl⟩

instance groupCompact (n) : CompactSpace (G n) := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_closedBall (0:ℂ) 1
  apply h.of_isClosed_subset (isClosed_unitary (R := Mat n)) 
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

/-- Haar measure normalized to have mass one on the entire unitary group. -/
def normalizedHaar (n : ℕ) : Measure (G n) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (G n))

def generic (n : ℕ) : Matrix (Fin n) (Fin n) (P n) := fun i j => X (i,j)

def constM {n} (A : Mat n) : Matrix (Fin n) (Fin n) (P n) := C.mapMatrix A

def detP (n m : ℕ) : P n := (generic n).det ^ m

/-- Clearing the inverse of the generic matrix gives a holomorphic polynomial. -/
def trPoly {n} (A B : Mat n) : P n :=
  ((constM A) * generic n * (constM B) * (generic n).adjugate).trace

def numerator {n} (A B C D : Mat n) (m : ℕ) : P n := (trPoly A B + trPoly C D)^m

def sharedTrace {n} (A B C D : Mat n) (U : G n) : ℂ :=
  (A * (U : Mat n) * B * star (U : Mat n)).trace +
    (C * (U : Mat n) * D * star (U : Mat n)).trace

/-- A computable uniform bound for the absolute value of the two-trace exponent. -/
def sizeBound {n} (A B C D : Mat n) : ℝ := let p := numerator A B C D 1
  ∑ a ∈ p.support, ‖coeff a p‖

/-- The finite weighted coefficient pairing. Only exponents in the support of the first polynomial are used. -/
def contraction {n} (d p : P n) : ℂ :=
  ∑ a ∈ d.support, coeff a d * coeff a p / (a.multinomial : ℂ)

/-- The normalized determinant pairing computes the raw Taylor moment. -/
def moment {n} (A B C D : Mat n) (m : ℕ) : ℂ :=
  contraction (detP n m) (numerator A B C D m) / contraction (detP n m) (detP n m)

theorem main : ∀ (n : ℕ) (A B C D : Mat n),
    (∀ m, contraction (detP n m) (detP n m) ≠ 0 ∧
      moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂normalizedHaar n) ∧
    HasSum (fun m => moment A B C D m / (m.factorial : ℂ))
      (∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) ∧
    ∀ L, ‖(∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) -
      ∑ m ∈ Finset.range L, moment A B C D m / (m.factorial : ℂ)‖ ≤
      Real.exp (sizeBound A B C D) -
        ∑ m ∈ Finset.range L, (sizeBound A B C D)^m / (m.factorial : ℝ) := by
  sorry

end OMA.S_mo_419941
