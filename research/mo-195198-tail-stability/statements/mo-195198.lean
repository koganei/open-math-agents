import Mathlib

open MeasureTheory

namespace OMA.S_mo_195198

def position (steps : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, steps j

/-- Paths whose first exit from the interval is on the indicated side. -/
def exits (n : ℕ) (side : ℤ) : Set (ℕ → ℤ) :=
  {steps | ∃ t : ℕ, (n : ℤ) ≤ side * position steps t ∧
    ∀ s : ℕ, s < t → (position steps s).natAbs < n}

noncomputable def walkLaw (p : PMF ℤ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)


/-- Signed probability of a first exit through the positive barrier. -/
noncomputable def bias (p : PMF ℤ) (n : ℕ) :=
  (walkLaw p (exits n 1)).toReal - (walkLaw p (exits n (-1))).toReal

/-- Difference of the upper and lower jump tails at distance k. -/
noncomputable def tailDiff (M : ℕ) (p : PMF ℤ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(M:ℤ)) M, (p j).toReal *
    ((if (k:ℤ)≤j then 1 else 0) - (if j≤-(k:ℤ) then 1 else 0))

noncomputable def drift (M : ℕ) (p : PMF ℤ) : ℝ :=
  ∑ j∈Finset.Icc (-(M:ℤ)) M, (p j).toReal*(j:ℝ)

/-- Companion to MO 195198. Small bias at two barriers controls the total
jump-tail discrepancy, with an explicit penalty for tails of both signs. -/
theorem main :
    ∀ (p : PMF ℤ) (M : ℕ), 3≤M → p.support ⊆ Set.Icc (-(M:ℤ)) M →
      (∑ k∈Finset.Icc 1 M, |tailDiff M p k| ≤
        59*(1-(p 0).toReal)*max |bias p 1| |bias p 2| + 2*|drift M p| +
        3*min (∑ k∈Finset.Icc 3 M, max (tailDiff M p k) 0)
          (∑ k∈Finset.Icc 3 M, max (-(tailDiff M p k)) 0)) ∧
      (drift M p=0 → walkLaw p (exits 1 1)=walkLaw p (exits 1 (-1)) →
        walkLaw p (exits 2 1)=walkLaw p (exits 2 (-1)) →
        ((∀ k∈Finset.Icc 3 M, 0≤tailDiff M p k) ∨ (∀ k∈Finset.Icc 3 M, tailDiff M p k≤0)) →
        ∀ j : ℤ, p j=p (-j)) := by
  sorry

end OMA.S_mo_195198
