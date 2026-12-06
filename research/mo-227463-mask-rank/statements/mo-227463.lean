import Mathlib

/-! MathOverflow 227463 asks for conditions on a binary mask B which guarantee
full column rank of stacked masked copies of X in general position.
A linear combination of the mask columns can isolate a small part of any
candidate dependence. General position of X refers to its N-column minors. -/
namespace OMA.S_mo_227463

def kernelVector {I : Type} {T : ℕ} (X : I → Fin T → ℝ) (c : Fin T → ℝ) : Prop :=
  ∀ i, ∑ t, X i t * c t = 0

def fullRank {I : Type} {T : ℕ} (X : I → Fin T → ℝ) : Prop :=
  ∀ c, kernelVector X c → ∀ t, c t = 0

def generalPosition {N T : ℕ} (X : Fin N → Fin T → ℝ) : Prop :=
  ∀ U : Finset (Fin T), U.card = N → ∀ c : Fin T → ℝ,
    (∀ t, t ∉ U → c t = 0) → kernelVector X c → ∀ t, c t = 0

def stack {N M T : ℕ} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    (p : Fin M × Fin N) (t : Fin T) : ℝ :=
  if B t p.1 then X p.2 t else 0

def maskValue {M T : ℕ} (B : Fin T → Fin M → Bool) (v : Fin M → ℝ) (t : Fin T) : ℝ :=
  ∑ j, if B t j then v j else 0

/-- On each nonempty set S, some combination of the mask columns is nonzero
somewhere on S and vanishes throughout S outside a set of N indices. -/
def separates {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.Nonempty →
    ∃ (v : Fin M → ℝ) (U : Finset (Fin T)), U.card = N ∧
    (∃ t ∈ S, maskValue B v t ≠ 0) ∧
    ∀ t ∈ S, t ∉ U → maskValue B v t = 0


/-- Span of the binary rows indexed by S, viewed as real row vectors. -/
def rowSpace {M T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T)) :
    Submodule ℝ (Fin M → ℝ) :=
  Submodule.span ℝ ((fun t j => if B t j then (1 : ℝ) else 0) '' (S : Set (Fin T)))

/-- A finite rank test on the binary mask alone. -/
def rankTest {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.Nonempty → ∃ U : Finset (Fin T), U.card = N ∧
    Module.finrank ℝ (rowSpace B (S \ U)) < Module.finrank ℝ (rowSpace B S)


/-- The capacity condition for generic full rank is finite and uses only B. -/
def capacityTest {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.card ≤ N * Module.finrank ℝ (rowSpace B S)

/-- In the dimensions of the source, deleting N indices must lower row rank
on every nonempty restriction exactly when every full-spark X gives full
stacked column rank. The capacity condition characterizes existence of a
full-spark X of full stacked rank. The final clause retains the prior example. -/
theorem main :
    (∀ (N M T : ℕ) (B : Fin T → Fin M → Bool),
      max M N < T → T < M*N →
      ((∀ X : Fin N → Fin T → ℝ, generalPosition X → fullRank (stack B X)) ↔ rankTest B N) ∧
      ((∃ X : Fin N → Fin T → ℝ, generalPosition X ∧ fullRank (stack B X)) ↔ capacityTest B N)) ∧
    (∃ (N M T : ℕ) (B : Fin T → Fin M → Bool) (X Y : Fin N → Fin T → ℝ),
      max M N < T ∧ T < M*N ∧ generalPosition X ∧ generalPosition Y ∧
      fullRank (stack B X) ∧ ¬ fullRank (stack B Y)) := by sorry

end OMA.S_mo_227463
