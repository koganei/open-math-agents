import OMAReductions.R_oeis_a109812_R2

/-!
# Dyadic record density and Mersenne sums in A109812

Companion to JohannesDav's pending dyadic-density reduction (PR 166502).
H1 identifies the first visit to a dyadic record from a pair of prior masks
and gives an unconditional three-halves growth ceiling. Its proof uses
Harris–Kleitman anticorrelation. H2 isolates the remaining additive question
within the range permitted by that ceiling.
-/
namespace OMA.R_oeis_a109812_R2_H1_R1
open OMA.S_oeis_a109812

/-- Record detection in a prefix with its quantitative ceiling.
Zero is included as the empty mask. The prefix before the record has
length n+1, and the record has been reached by index n+2. -/
def H1 : Prop :=
  ∀ k n : ℕ, 0 < k →
    (2^k ∈ terms (n+1) ↔
      ∃ u ∈ (0 :: terms n), ∃ v ∈ (0 :: terms n),
        u+v+1 = 2^k ∧ (u+v+1)^2 ≤ 16*(n+2)^3)

/-- Open. Can all Mersenne sums of two visited masks, within the proved
ceiling, be bounded linearly in the prefix length? -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n u v k : ℕ, u ∈ (0 :: terms n) → v ∈ (0 :: terms n) →
    0 < k → u+v+1 = 2^k → (u+v+1)^2 ≤ 16*(n+2)^3 → u+v+1 ≤ C*(n+2)

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2.H1 := by
  rintro crossing ⟨C,density⟩
  refine ⟨C+1,?_⟩
  intro k n seen
  have pos : 1 ≤ (C+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
  by_cases zero : k=0
  · simpa [zero] using pos
  cases n with
  | zero =>
    have one : 2^k=1 := by simpa [terms] using seen
    simpa [one] using pos
  | succ n =>
    obtain ⟨u,hu,v,hv,sum,cap⟩ := (crossing k n (by omega)).mp seen
    exact sum ▸ (density n u v k hu hv (by omega) sum cap).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ C))

/-- Under the proved crossing criterion, the additive condition is also
necessary for the parent step. -/
theorem converse (crossing : H1) (capacity : OMA.R_oeis_a109812_R2.H1) : H2 := by
  obtain ⟨C,hC⟩ := capacity
  refine ⟨C,?_⟩
  intro n u v k hu hv hk sum cap
  rw [sum]
  exact hC k (n+1) ((crossing k n hk).mpr ⟨u,hu,v,hv,sum,cap⟩)

end OMA.R_oeis_a109812_R2_H1_R1
