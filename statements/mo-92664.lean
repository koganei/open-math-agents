import Mathlib

/-!
# Maximum entropy rotations for a prescribed Fréchet center and variance

Source: https://mathoverflow.net/questions/92664
Credit: @koganei. The Frobenius cutoff and the isotropic matrix Fisher
characterization were previously described by @davidNbreslauer, desk note 879908.

The question allows a choice of metric. We use the Frobenius distance on the
actual group SO(3), squared in the definition of risk. Haar probability is
canonical. Differential entropy is relative to that measure and is minus
infinity for densities whose log moment is not finite. The feasibility bound
also applies to arbitrary probability measures, including singular ones.
-/

open Set MeasureTheory Matrix TopologicalSpace
open scoped Topology
namespace OMA.S_mo_92664

abbrev I := Fin 3
abbrev M := Matrix I I ℝ
abbrev G := Matrix.specialOrthogonalGroup I ℝ

instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

noncomputable def cost (x g : G) : ℝ := ∑ i, ∑ j, (x.1 i j - g.1 i j)^2
noncomputable def risk (μ : Measure G) (p : G → ℝ) (x : G) : ℝ := ∫ g, cost x g * p g ∂μ
noncomputable def weight (b : ℝ) (x g : G) : ℝ := Real.exp (-b*cost x g)
noncomputable def partition (μ : Measure G) (b : ℝ) (x : G) : ℝ := ∫ g, weight b x g ∂μ
noncomputable def fisher (μ : Measure G) (b : ℝ) (x g : G) : ℝ := weight b x g / partition μ b x

def Density (μ : Measure G) (p : G → ℝ) : Prop :=
  (∀ᵐ g ∂μ, 0 ≤ p g) ∧ Integrable p μ ∧ (∫ g, p g ∂μ)=1
noncomputable def entropy (μ : Measure G) (p : G → ℝ) : EReal := by
  classical
  exact if Integrable (fun g => p g * Real.log (p g)) μ
    then (-(∫ g, p g * Real.log (p g) ∂μ) : ℝ) else ⊥

noncomputable def lawRisk (μ : Measure G) (x : G) : ℝ := ∫ g, cost x g ∂μ

theorem main :
    (∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsHaarMeasure) ∧
    ∀ (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
    ∀ (x : G) (v : ℝ), 0<v →
    ((v<6) ↔ ∃! b : ℝ, 0<b ∧ risk μ (fisher μ b x) x=v ∧ Density μ (fisher μ b x) ∧
      (∀ y, y≠x → risk μ (fisher μ b x) x < risk μ (fisher μ b x) y) ∧
      ∀ p : G → ℝ, Density μ p → risk μ p x=v →
        entropy μ p ≤ entropy μ (fisher μ b x) ∧ (entropy μ p=entropy μ (fisher μ b x) ↔ p =ᵐ[μ] fisher μ b x)) ∧
    (∀ (μ : Measure G) [IsProbabilityMeasure μ], (∀ y, y≠x → lawRisk μ x < lawRisk μ y) → lawRisk μ x<6) := by
  sorry

end OMA.S_mo_92664
