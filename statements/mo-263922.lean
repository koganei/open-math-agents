import Mathlib

/-!
# The directional Orlicz norm of uniform sphere measure
Source: https://mathoverflow.net/questions/263922

We use the random-vector convention in which the ψ₂ norm is the supremum
of the Luxemburg norms of its unit linear projections, with Young function
exp(t²)−1. The norm of the scalar Euclidean length is a different convention
discussed in the source comments. The dimension-dependent answer below
is the unique positive root of an explicit series equation.
-/

namespace OMA.S_mo_263922
open Set MeasureTheory
open scoped RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := Metric.sphere (0:E d) 1

noncomputable def uniformSphere (d : ℕ) : Measure (S d) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere

noncomputable def directionalPsi (d : ℕ) : ℝ := sInf {c : ℝ | 0<c ∧ ∀ a : S d,
  (∫ x : S d, Real.exp ((⟪(a:E d),(x:E d)⟫/c)^2) ∂uniformSphere d) ≤ 2}

/-- Coefficients before the factorial in the Laplace transform of a
squared unit projection. -/
noncomputable def moment (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => moment d m * (2*(m:ℝ)+1) / ((d:ℝ)+2*m)

noncomputable def transform (d : ℕ) (z : ℝ) :=
  ∑' m : ℕ, moment d m * z^m / m.factorial

theorem main : ∀ d : ℕ, 0<d → ∃ t : ℝ, 0<t ∧ directionalPsi d=t ∧
    ∀ c : ℝ, 0<c → (transform d (1/c^2)=2 ↔ c=t) := by
  sorry

end OMA.S_mo_263922
