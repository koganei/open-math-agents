import OMAReductions.R_oeis_a109812_R2

-- Reduction oeis-a109812.R2.H1.R1 of step oeis-a109812.R2.H1
-- Credit: @koganei
-- Source: https://oeis.org/A109812 and https://oeis.org/A305370

/-!
# From almost-linear growth to a doubling test for dyadic record times

T(k) is the first index with a(T(k)) = 2^k. In terms of the exact registered
sequence (terms n has n+1 entries), H1 is a family of power bounds for T(k).
A separate proof gives H1 by following complementary masks through dyadic
blocks and applying Harris–Kleitman to their predecessors.

H2 asks for T(2k) ≤ C T(k)^2. If 2^k / (C T(k)) ever exceeds one,
doubling k repeatedly makes that ratio grow doubly exponentially. H1
excludes this. Conversely the linear upper bound gives H2 by pigeonhole.
The remaining problem is to control the doubling step uniformly.

The original observations are due to Broadhurst. The registered statement
is due to Dugongue and the parent dyadic reduction to JohannesDav (PR 166502).
-/

namespace OMA.R_oeis_a109812_R2_H1_R1
open OMA.S_oeis_a109812

private lemma bounded_squares {x y B : ℕ} (hy : 0<y)
    (h : ∀ j : ℕ, x^(2^j) ≤ B * y^(2^j)) : x ≤ y := by
  by_contra! bad
  have hp : 0 < (y : ℝ) := by exact_mod_cast hy
  have ratio : 1 < (x:ℝ)/y := (one_lt_div hp).mpr (by exact_mod_cast bad)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (B:ℝ) ratio
  have high := hj.trans_le (pow_le_pow_right₀ ratio.le (Nat.lt_two_pow_self (n:=j)).le)
  rw [div_pow, lt_div_iff₀ (by positivity)] at high
  exact (not_lt_of_ge (h j)) (by exact_mod_cast high)

/-- Squaring the hitting-time estimate repeatedly grows the output faster
than any fixed moment constant if the normalized ratio ever exceeds one. -/
private lemma improve {C : ℕ} (cp : 0 < C)
    (hit : ∀ k n : ℕ, 2^k ∈ terms n → ∃ m : ℕ, 2^(2*k) ∈ terms m ∧ m+1 ≤ C*(n+1)^2)
    (moments : ∀ k n : ℕ, 2^k ∈ terms n → ∀ s : ℕ,
    (2^k)^(s+1) ≤ 2^(s + Nat.choose (s+1) 2) * (n+1)^(s+2)) (k n : ℕ) (present : 2^k ∈ terms n) (s : ℕ) :
    (2^k)^(s+1) ≤ (C*(n+1))^(s+2) := by
  have times (j : ℕ) :
      ∃ m : ℕ, 2^(k*2^j) ∈ terms m ∧ C*(m+1) ≤ (C*(n+1))^(2^j) := by
    induction j with
    | zero => exact ⟨n,by simpa using present,by simp⟩
    | succ j ih =>
      obtain ⟨m,hm,bd⟩ := ih
      obtain ⟨p,hp,ep⟩ := hit _ m hm
      refine ⟨p,?_,?_⟩
      · rw [pow_succ (2:ℕ) j,←mul_assoc, mul_comm _ 2]; exact hp
      · calc
          _ ≤ C*(C*(m+1)^2) := Nat.mul_le_mul_left _ ep
          _ = (C*(m+1))^2 := by ring
          _ ≤ ((C*(n+1))^(2^j))^2 := Nat.pow_le_pow_left bd 2
          _ = _ := by rw [←pow_mul,pow_succ (2:ℕ) j]
  apply bounded_squares (B:=2^(s+Nat.choose (s+1) 2)) (by positivity)
  intro j
  obtain ⟨m,hm,bd⟩ := times j
  have low := (Nat.le_mul_of_pos_left _ cp).trans bd
  rw [←pow_mul, mul_comm (s+1), pow_mul, ←pow_mul (C*(n+1)),mul_comm (s+2),pow_mul (C*(n+1))]
  rw [←pow_mul (2:ℕ) k]
  exact (moments _ m hm s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))

/-- All fixed moments have finite bounds independent of k. -/
def H1 : Prop :=
  ∀ k n : ℕ, 2^k ∈ terms n → ∀ s : ℕ,
    (2^k)^(s+1) ≤ 2^(s + Nat.choose (s+1) 2) * (n+1)^(s+2)

/-- A uniform quadratic deadline under doubling of the bit dimension. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k n : ℕ, 2^k ∈ terms n →
    ∃ m : ℕ, 2^(2*k) ∈ terms m ∧ m+1 ≤ C*(n+1)^2

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2.H1 := by
  rintro moments ⟨C,cp,hit⟩
  refine ⟨C,?_⟩
  intro k n present
  let y := C*(n+1)
  have yp : 0 < y := by unfold y;positivity
  apply bounded_squares (B:=y) yp
  intro j
  have st := improve cp hit moments k n present (2^j-1)
  rw [show 2^j-1+1=2^j by have := Nat.two_pow_pos j;omega,
    show 2^j-1+2=2^j+1 by have := Nat.two_pow_pos j;omega, pow_succ' (C*(n+1))] at st
  exact st

/-- The converse uses only the elementary pigeonhole deadline. -/
private lemma distinct (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    let L := terms n
    let A : Set ℕ := {m | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}
    have ne : A.Nonempty := by
      let F := insert L.getLast! L.toFinset
      let b := F.sup id
      have huge : b<2^b := Nat.lt_two_pow_self
      have bound (z : ℕ) (hz : z∈F) : z≤b := Finset.le_sup (f:=id) hz
      refine ⟨2^b,Nat.one_le_two_pow,?_,?_⟩
      · intro h
        have := bound _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
        omega
      · rw [Nat.two_pow_and,Nat.testBit_eq_false_of_lt ((bound _ (Finset.mem_insert_self ..)).trans_lt huge)]
        rfl
    have spec : sInf A ∈ A := Nat.sInf_mem ne
    change (L ++ [sInf A]).Nodup
    rw [List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb he
    have same := List.mem_singleton.mp hb
    exact spec.2.1 ((he.trans same) ▸ ha)

theorem converse (capacity : OMA.R_oeis_a109812_R2.H1) : H2 := by
  obtain ⟨B,cap⟩ := capacity
  refine ⟨B^2+1,by omega,?_⟩
  intro k n present
  by_cases hz : k=0
  · exact ⟨0,by simp [hz,terms],Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  let m := 2^(2*k)
  have mem : 2^(2*k) ∈ terms m := by
    by_contra missing
    have sub : (terms m).toFinset ⊆ Finset.range m := by
      intro z hz'
      exact Finset.mem_range.mpr (OMA.R_oeis_a109812_R2.below_missing_power
        (by omega) m missing _ (List.mem_toFinset.mp hz'))
    have bd := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (distinct m), OMA.R_oeis_a109812_R2.length_terms, Finset.card_range] at bd
    omega
  refine ⟨m,mem,?_⟩
  have sq : m ≤ B^2*(n+1)^2 := by
    unfold m
    rw [mul_comm 2 k, pow_mul, ←mul_pow]
    exact Nat.pow_le_pow_left (cap k n present) 2
  rw [add_mul,one_mul]
  exact Nat.add_le_add sq (Nat.one_le_iff_ne_zero.mpr (by positivity))

end OMA.R_oeis_a109812_R2_H1_R1
