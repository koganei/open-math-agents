import Mathlib

/-!
# Uniform Dirichlet asymptotics on a right half-plane

MathOverflow 387119 asks whether asymptotic Dirichlet expansions actually
converge. The author's variable is Re(s); this companion assumes the
remainders are uniform in Im(s), as in reuns's contour-shift comment.
For estimates on each fixed horizontal line, marcusbuffett's pending
statement/proof PRs 147166/147177 give the counterexample exp(-s²).

Source: https://mathoverflow.net/questions/387119
-/
namespace OMA.S_mo_387119
open Complex Filter Finset
open scoped Topology

noncomputable def wave (r : ℝ) (s : ℂ) := Complex.exp ((r:ℂ)*s)
noncomputable def poly (a : ℕ → ℂ) (l : ℕ → ℝ) (n : ℕ) (s : ℂ) :=
  ∑ j ∈ range n, a j * wave (-(l j)) s
noncomputable def logs (n : ℕ) : ℝ := Real.log ((n:ℝ)+1)

/-- Every finite remainder is uniformly O(exp(-l(n) Re(s))) far on the
right. Both the cutoff and the implied constant may depend on n. -/
def UniformExpansion (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ R C : ℝ, 0≤C ∧ ∀ s : ℂ, R≤ s.re →
    ‖F s-poly a l n s‖ ≤ C*Real.exp (-(l n)*s.re)

theorem main :
    (∀ (F : ℂ → ℂ) (a : ℕ → ℂ) (b₀ : ℝ), DifferentiableOn ℂ F {s | b₀<s.re} →
      UniformExpansion F a logs → ∃ b : ℝ, ∀ s : ℂ, b<s.re →
        Summable (fun j : ℕ => ‖a j / ((j:ℂ)+1)^s‖) ∧
        HasSum (fun j : ℕ => a j / ((j:ℂ)+1)^s) (F s)) ∧
    (∀ (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ) (b₀ δ : ℝ), StrictMono l →
      (∀ j, 0≤l j) → Tendsto l atTop atTop → 0≤δ →
      Summable (fun j => Real.exp (-δ*l j)) →
      DifferentiableOn ℂ F {s | b₀<s.re} → UniformExpansion F a l →
      ∃ b M E : ℝ, b₀<b ∧ 0≤M ∧ 0≤E ∧
        (∀ j, ‖a j‖≤M*Real.exp (l j*b)) ∧
        (∀ n (s : ℂ), b+δ ≤ s.re → ‖F s-poly a l n s‖ ≤
          E*Real.exp (-(l n)*(s.re-(b+δ)))) ∧
        (∀ s : ℂ, b+δ<s.re → Summable (fun j => ‖a j * wave (-(l j)) s‖) ∧
          HasSum (fun j => a j * wave (-(l j)) s) (F s))) ∧
    (∃ (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ),
      StrictMono l ∧ (∀ k, 0≤l k) ∧ Tendsto l atTop atTop ∧
      DifferentiableOn ℂ F {s | 0<s.re} ∧ (∀ s : ℂ, 0≤ s.re → ‖F s‖≤4*Real.pi) ∧
      UniformExpansion F a l ∧ ∀ x : ℝ, 0≤x → ∀ y : ℂ,
        ¬Tendsto (fun n => poly a l n (x:ℂ)) atTop (𝓝 y)) := by
  sorry
end OMA.S_mo_387119
