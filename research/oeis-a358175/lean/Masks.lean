import Runs

namespace ExactWalk
open Nat Finset

/-- A balanced product of a consecutive interval. -/
def prodBlock (a : ℕ) : ℕ → ℕ
  | 0 => a+1
  | k+1 => prodBlock a k * prodBlock (a + 2^k) k

theorem covers_block {m a k : ℕ} (ha : a < m) (hb : m ≤ a + 2^k) :
    m ∣ prodBlock a k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rw [prodBlock,show a + 1 = m by omega]
  | succ k ih =>
    rw [prodBlock]
    rw [pow_succ] at hb
    by_cases h : m ≤ a + 2^k
    · exact dvd_mul_of_dvd_left (ih ha h) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (if p < 4 then true else
  if p < 16 then p.gcd (prodBlock 0 2) == 1 else
  if p < 256 then p.gcd (prodBlock 0 4) == 1 else
  if p < 65536 then p.gcd (prodBlock 0 8) == 1 else
    decide (p < 8192*8192) && p.gcd (prodBlock 0 13) == 1)

theorem prime_sound {p : ℕ} (h : primeCheck p) : p.Prime := by
  rw [primeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1,fun m hm hl d => ?_⟩
  have l := (Nat.mul_le_mul hl hl).trans (Nat.sqrt_le p)
  have step (k : ℕ) (u : p < (2^k)*(2^k)) (t : p.gcd (prodBlock 0 k) == 1) : False := by
    have md : m ∣ prodBlock 0 k := covers_block (by omega) (by
      by_contra! hi
      have w : 2^k ≤ m := by omega
      exact (u.not_ge ((Nat.mul_le_mul w w).trans l)))
    have e := Nat.dvd_gcd d md
    rw [eq_of_beq t,Nat.dvd_one] at e
    omega
  obtain ⟨_,h⟩ := h
  split_ifs at h with a b c d
  · nlinarith
  · exact step 2 b h
  · exact step 4 c h
  · exact step 8 d h
  · rw [Bool.and_eq_true,decide_eq_true_eq] at h
    exact step 13 h.1 h.2

/-- The bit positions 0,p,...,kp. -/
def spaced (p k : ℕ) : ℕ := ((1 <<< (p*(k+1))) - 1) / ((1 <<< p)-1)

theorem geometric (x n : ℕ) (h : 1 < x) :
    (x^n-1)/(x-1) = ∑ i ∈ range n, x^i := by
  have w := geom_sum_mul_add (x-1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at w
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

theorem spaced_spec (p k : ℕ) (hp : 0 < p) :
    spaced p k = ∑ i ∈ range (k+1), (2^p : ℕ)^i := by
  rw [spaced,shiftLeft_eq,shiftLeft_eq,one_mul,one_mul,Nat.pow_mul,
    geometric _ _ (Nat.one_lt_two_pow (by omega))]

theorem spaced_hits {p j k : ℕ} (hp : 0 < p) (hj : j ≤ k) :
    (spaced p k).testBit (j*p) = true := by
  have hi : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  rw [spaced_spec p k hp]
  induction k generalizing j with
  | zero =>
    rw [show j = 0 by omega,zero_mul]
    simp
  | succ k ih =>
    rw [geom_sum_succ]
    cases j with
    | zero =>
      rw [zero_mul,testBit_zero]
      have d : 2 ∣ 2^p := dvd_pow_self 2 hp.ne'
      have a := dvd_mul_of_dvd_left d (∑ i ∈ range (k+1), (2^p : ℕ)^i)
      exact decide_eq_true (by omega)
    | succ j =>
      rw [Nat.succ_mul,Nat.testBit_add,Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hi,add_zero]
      exact ih (by omega)

def prior (u x p : ℕ) : Bool :=
  decide (x ≤ p) || (decide (x ≤ 20000) &&
    let z := spaced p ((x-1)/p)
    (u &&& z) == z)

theorem prior_sound {u x p m : ℕ} (h : prior u x p) (hp : 0 < p)
    (d : p ∣ m) (lt : m < x) (pos : 0 < m) : m ≤ 20000 ∧ u.testBit m = true := by
  have le := Nat.le_of_dvd pos d
  rw [prior,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with l|⟨l,t⟩
  · omega
  refine ⟨by omega,?_⟩
  have eq : (u &&& spaced p ((x-1)/p)) = spaced p ((x-1)/p) := eq_of_beq t
  have z := congrArg (fun a : ℕ => a.testBit m) eq
  have s := spaced_hits hp (Nat.div_le_div_right (c:=p) (show m ≤ x-1 by omega))
  rw [Nat.div_mul_cancel d] at s
  change (u &&& _).testBit m = _ at z
  simpa only [Nat.testBit_and,s,Bool.and_true] using z
end ExactWalk
