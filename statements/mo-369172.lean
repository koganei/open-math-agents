import Mathlib

/-!
# The exit mass of a symmetric heavy-tailed integer walk

Kernel asks for matching bounds, especially at a small distance from the
wall. Fix the stopping convention in the question: exit occurs when
`|S| ≥ n`. Write the radius as `N+1` and the right landing site as
`N+1+d`. Reflection gives the same mass on the left. In coordinates
`j=N-S` the live sites are `0,…,2N` and the starting site is `N`.

Source: https://mathoverflow.net/questions/369172
-/ 

namespace OMA.S_mo_369172
open Finset

/-- The probability of a jump of a given nonzero signed displacement
depends only on its absolute size. The sum is ζ(1+a). -/
noncomputable def normConst (a : ℝ) : ℝ :=
  (2 * ∑' k : ℕ, ((k : ℝ)+1)^(-(1+a)))⁻¹

noncomputable def jump (a : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else normConst a * (k : ℝ)^(-(1+a))

/-- Mass at a live site at a given time, with all earlier sites live. -/
noncomputable def live (a : ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = N then 1 else 0
  | t+1, j => if j ≤ 2*N then
      ∑ i ∈ range (2*N+1), live a N t i * jump a (Nat.dist i j)
    else 0

noncomputable def green (a : ℝ) (N j : ℕ) : ℝ :=
  ∑' t, live a N t j

/-- Sum over the last live site. Site j is j+d+1 steps from the target. -/
noncomputable def exitMass (a : ℝ) (N d : ℕ) : ℝ :=
  ∑ j ∈ range (2*N+1), green a N j * jump a (j+d+1)

/-- With n=N+1 and r=d+1, the near-wall profile is n^(a/2-1) r^(-a/2).
For r≥n the far-field profile is n^a r^(-1-a). -/
noncomputable def profile (a : ℝ) (N d : ℕ) : ℝ :=
  if d ≤ N then ((N:ℝ)+1)^(a/2-1) * ((d:ℝ)+1)^(-(a/2))
  else ((N:ℝ)+1)^a * ((d:ℝ)+1)^(-(1+a))

theorem main : ∀ a : ℝ, 0 < a → a < 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N d : ℕ,
      c * profile a N d ≤ exitMass a N d ∧
      exitMass a N d ≤ C * profile a N d := by
  sorry

end OMA.S_mo_369172
