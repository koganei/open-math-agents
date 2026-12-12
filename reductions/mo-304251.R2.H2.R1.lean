import OMAReductions.R_mo_304251_R2
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# A digit factorization, a sign region and a prime covering problem for Racah sums

Abdelmalek Abdesselam, https://mathoverflow.net/questions/304251,
Conjecture 3 of https://arxiv.org/abs/1903.11147. The registered sum
uses the shifted index in Gerhard Paseman's comments. Credit to
@bigdegenenergy for R2, @ygurski-hash for the recurrence and residual
polynomial in R1, and desk note 1714726 and PR 272607 for the single
packet congruence at p < k < 2p.

Write F(k,a,b) for the convolution in normalization, and put b=m-k.
Cancelling one copy of choose(k,j) in the Racah sum gives the
integer normalization
    choose(3k+1,k) racahSum(k,m)
      = (-1)^(k+m) choose(k+m+1,2k+1) F(k,b+2k+1,b).
For each prime p, F mod p is a product of independent digit values.
A borrow in k-j kills the summand by Lucas's theorem. A carry in a+j
also kills it. This gives a finite test for an entire row even when
the normalization factors themselves are divisible by p.

Unconditional results include
* racah_zero_one, covering all k with digits in {0,1} in any prime base ≥ 5,
* racah_ternary, covering 2k+1 a power of three,
* cover_tail, allowing an arbitrary certified low digit followed by
  any string of zeros and ones,
* racah_small, covering all 3 ≤ k ≤ 130 without a bound on m,
* racah_wedge, proving the exact diagonal sign when 3m² ≤ 4k² + 2k.
  The proof uses a fixed ratio bound throughout a three-term recurrence.

H1 and H2 are sufficient prime covering conjectures for the remaining
odd and even row indices. For each k they involve only primes
2k/3 < p ≤ k and low digits s=k−p < k/3. All the tests have finite
ranges independent of m. Neither conjecture is assumed in the results
above. A failure of coverage would leave open nonvanishing in that row.
-/

namespace OMA.R_mo_304251_R2_H2_R1

open OMA.S_mo_304251
open Finset

/-- The two binomial terms left over after cancelling one copy of
    choose(k,j). This works when either side vanishes as well. -/
lemma choose_identity (k m j : ℕ) (hj : j ≤ k) :
    (k+m+j+1).choose (3*k+1) * (3*k+1).choose k * k.choose j =
    (k+m+1).choose (2*k+1) * (k+m+1+j).choose j * (m-k).choose (k-j) := by
  rw [mul_assoc, Nat.choose_mul hj, ← mul_assoc,
    Nat.choose_mul (show j ≤ 3*k+1 by omega)]
  rw [show k+m+j+1 = k+m+1+j by omega, Nat.add_sub_cancel]
  rw [← Nat.choose_symm (show k-j ≤ 3*k+1-j by omega),
    show 3*k+1-j-(k-j)=2*k+1 by omega]
  rw [mul_assoc, Nat.choose_mul (show 2*k+1 ≤ 3*k+1-j by omega),
    show 3*k+1-j-(2*k+1)=k-j by omega,
    show k+m+1-(2*k+1)=m-k by omega]
  ac_rfl

section Normalized
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma normalization (k m : ℕ) :
    ((3*k+1).choose k : ℤ) * racahSum k m =
      (-1:ℤ)^(k+m) * (k+m+1).choose (2*k+1) * F k (k+m+1) (m-k) := by
  rw [hF,racahSum,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have eq := congrArg (Nat.cast : ℕ → ℤ) (choose_identity k m j
    (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp only [Nat.cast_mul] at eq
  rw [pow_add]
  linear_combination (-1:ℤ)^(k+m) * (-1:ℤ)^j * (k.choose j : ℤ)^2 * eq

include hF in
lemma normalized_zero_iff (k m : ℕ) (h : k ≤ m) :
    racahSum k m = 0 ↔ F k (k+m+1) (m-k) = 0 := by
  have h₁ : ((3*k+1).choose k : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 3*k+1 by omega)).ne'
  have h₂ : ((k+m+1).choose (2*k+1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2*k+1 ≤ k+m+1 by omega)).ne'
  have hu := congrArg (fun x : ℤ => x = 0) (normalization F hF k m)
  simpa only [mul_eq_zero,h₁,h₂,pow_ne_zero _ (show (-1:ℤ) ≠ 0 by decide),false_or] using iff_of_eq hu

include hF in
lemma digit_zero (a b : ℕ) : F 0 a b = 1 := by simp [hF]

include hF in
lemma digit_one (a b : ℕ) : F 1 a b = (b : ℤ) - a - 1 := by
  simp [hF,sum_range_succ]
  ring

end Normalized

section Congruence
variable {p : ℕ} [Fact p.Prime]

lemma lucas (n k : ℕ) : (n.choose k : ZMod p) =
    ((n%p).choose (k%p) : ZMod p) * (n/p).choose (k/p) := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma neg_lucas (j : ℕ) :
    (-1:ZMod p)^j = (-1:ZMod p)^(j%p) * (-1:ZMod p)^(j/p) := by
  have eq : (-1:ZMod p)^p = -1 := by
    have hp := Fact.out (p:=p.Prime)
    rcases hp.eq_two_or_odd with h|h
    · subst p
      rw [neg_sq,one_pow,eq_neg_iff_add_eq_zero,one_add_one_eq_two]
      exact ZMod.natCast_self 2
    · apply Odd.neg_one_pow
      exact Nat.odd_iff.mpr h
  conv_lhs => rw [← Nat.mod_add_div j p,pow_add,pow_mul,eq]

lemma rising_lucas (a j : ℕ) : ((a+j).choose j : ZMod p) =
    ((a%p+j%p).choose (j%p) : ZMod p) * (a/p+j/p).choose (j/p) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hu := Nat.mod_lt a hp
  have hv := Nat.mod_lt j hp
  have eq : a+j=a%p+j%p+p*(a/p+j/p) := by
    rw [mul_add]
    have := Nat.mod_add_div a p
    have := Nat.mod_add_div j p
    omega
  rw [lucas,eq,Nat.add_mul_mod_self_left]
  by_cases h : a%p+j%p < p
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h,zero_add,Nat.mod_eq_of_lt h]
  · have ht : (a%p+j%p)%p < j%p := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.choose_eq_zero_of_lt ht,Nat.cast_zero,zero_mul,
      lucas (a%p+j%p) (j%p),Nat.mod_eq_of_lt hv,Nat.choose_eq_zero_of_lt ht,
      Nat.cast_zero,zero_mul,zero_mul]

lemma subtract_lucas {k j : ℕ} (b : ℕ) (h : j%p ≤ k%p) (hu : j/p ≤ k/p) :
    (b.choose (k-j) : ZMod p) =
      ((b%p).choose (k%p-j%p) : ZMod p) * (b/p).choose (k/p-j/p) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hl : k%p-j%p < p := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hp)
  have he : k-j=k%p-j%p+p*(k/p-j/p) := by
    rw [Nat.mul_sub]
    have hv := Nat.mul_le_mul_left p hu
    have := Nat.mod_add_div k p
    have := Nat.mod_add_div j p
    omega
  rw [lucas,he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
    Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,zero_add]

end Congruence

lemma sum_blocks {R : Type} [AddCommMonoid R] (f : ℕ → R) (p n : ℕ) :
    ∑ j ∈ range (p*n), f j = ∑ u ∈ range n, ∑ v ∈ range p, f (v+p*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [Nat.add_comm])

lemma sum_pad {R : Type} [AddCommMonoid R] (f : ℕ → R) (k n : ℕ) (hn : k ≤ n)
    (hz : ∀ i, k ≤ i → f i = 0) :
    ∑ i ∈ range k, f i = ∑ i ∈ range n, f i := by
  apply sum_subset (range_mono hn)
  exact fun i _ h => hz i (by simpa using h)

section Digits
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
/-- A complete digit rule with no restrictions on the prime or the digits. -/
theorem lucas_step {p : ℕ} (hp : p.Prime) (k a b : ℕ) :
    (F k a b : ZMod p) =
      (F (k%p) (a%p) (b%p) : ZMod p) * F (k/p) (a/p) (b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let g (u v w j : ℕ) : ZMod p :=
    (-1)^j * (u.choose j : ZMod p)^2 * (v+j).choose j * w.choose (u-j)
  have castF (u v w : ℕ) : (F u v w : ZMod p) = ∑ j ∈ range (u+1), g u v w j := by
    simp only [hF,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,g]
  have zero (u v w j : ℕ) (hj : u+1 ≤ j) : g u v w j = 0 := by
    simp [g,Nat.choose_eq_zero_of_lt (show u < j by omega)]
  have hp₀ := hp.pos
  have hk := Nat.mod_lt k hp₀
  have hi : k+1 ≤ p*(k/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div k p
    omega
  rw [castF,castF,castF,sum_pad _ _ _ hi (zero k a b),
    sum_pad _ _ p (show k%p+1 ≤ p by omega) (zero (k%p) (a%p) (b%p)),
    sum_blocks,mul_sum]
  apply sum_congr rfl
  intro u hu
  have hu' : u ≤ k/p := by simpa using hu
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  have hv' := mem_range.mp hv
  let j := v+p*u
  have jm : j%p = v := by simp [j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv']
  have jd : j/p = u := by
    rw [show j = v+p*u from rfl,Nat.add_mul_div_left _ _ hp₀,Nat.div_eq_of_lt hv',zero_add]
  change g k a b j = _
  by_cases h : j%p ≤ k%p
  · unfold g
    rw [neg_lucas j,lucas k j,rising_lucas a j,subtract_lucas b h (by omega),
      jm,jd]
    ring
  · rw [zero _ _ _ v (by omega),zero_mul]
    unfold g
    rw [lucas k j,Nat.choose_eq_zero_of_lt (by omega : k%p < j%p)]
    simp

include hF in
/-- All lower digits and one final tail. -/
theorem lucas_iterate {p : ℕ} (hp : p.Prime) (k a b h : ℕ) :
    (F k a b : ZMod p) =
      (∏ i ∈ range h, (F (k/p^i%p) (a/p^i%p) (b/p^i%p) : ZMod p)) *
      F (k/p^h) (a/p^h) (b/p^h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ = _ := ih
      _ = _ := by
        rw [lucas_step F hF hp (k/p^h) (a/p^h) (b/p^h),prod_range_succ,
          pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul,mul_assoc]

include hF in
theorem lucas_product {p : ℕ} (hp : p.Prime) (k a b h : ℕ) (hk : k < p^h) :
    (F k a b : ZMod p) =
      ∏ i ∈ range h, (F (k/p^i%p) (a/p^i%p) (b/p^i%p) : ZMod p) := by
  rw [lucas_iterate F hF hp k a b h,Nat.div_eq_of_lt hk,digit_zero F hF,
    Int.cast_one,mul_one]

end Digits

lemma next_carry {p k a b c : ℕ} (hp : 0 < p) (ha : a=b+2*k+c)
    (h : 2*(k%p)+c ≤ p) :
    ∃ c' : ℕ, c' ≤ 1 ∧ a/p=b/p+2*(k/p)+c' ∧
      (2*(k%p)+c=p → c'=1) := by
  let r := b%p+2*(k%p)+c
  have hb := Nat.mod_lt b hp
  have hr : r < p*2 := by dsimp [r]; omega
  have he : a=r+p*(b/p+2*(k/p)) := by
    have eq := Nat.mod_add_div b p
    have eq' := Nat.mod_add_div k p
    calc
      a = (b%p+p*(b/p))+2*(k%p+p*(k/p))+c := by rw [eq,eq',ha]
      _ = _ := by unfold r;ring
  refine ⟨r/p,?_,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · rw [he,Nat.add_mul_div_left _ _ hp,Nat.add_comm]
  · intro hs
    have hlo := (Nat.le_div_iff_mul_le hp).mpr (show 1*p ≤ r by dsimp [r]; omega)
    have hhi := (Nat.div_lt_iff_lt_mul hp).mpr (show r < 2*p by omega)
    omega

lemma residue_digit {p k a b c : ℕ} (ha : a=b+2*k+c) :
    a%p=(b%p+2*(k%p)+c)%p := by
  simp [ha,Nat.add_mod,Nat.mul_mod]

lemma next_digit {p k i : ℕ} : k/p/p^i%p = k/p^(i+1)%p := by
  rw [Nat.div_div_eq_div_mul,pow_succ']

section Rows
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma digit_one_safe {p c a b : ℕ}
    (ha : a=(b+2*1+c)%p) (hn : ¬ p ∣ 3+c) : (F 1 a b : ZMod p) ≠ 0 := by
  have hz : ((3+c:ℕ) : ZMod p) ≠ 0 := fun h =>
    hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [digit_one F hF,ha]
  push_cast at hz ⊢
  convert neg_ne_zero.mpr hz using 1
  ring

include hF in
theorem safe_digits {p : ℕ} (hp : p.Prime) (k a b c : ℕ) (ha : a=b+2*k+c)
    (hc : c ≤ 1)
    (hd : ∀ i : ℕ, let d := k / p^i % p
      2*d+1 ≤ p ∧ ∀ t ≤ 1, ∀ r < p,
        (F d ((r+2*d+t)%p) r : ZMod p) ≠ 0) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  induction k using Nat.strong_induction_on generalizing a b c with
  | h k ih =>
    by_cases he : k = 0
    · subst k
      rw [digit_zero F hF,Int.cast_one]
      exact one_ne_zero
    have hs := hd 0
    simp only [pow_zero,Nat.div_one] at hs
    obtain ⟨t,ht,heq,_⟩ := next_carry hp.pos ha (by have := hs.1;omega)
    rw [lucas_step F hF hp,residue_digit (p:=p) ha]
    apply mul_ne_zero (hs.2 c hc (b%p) (Nat.mod_lt _ hp.pos))
    apply ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero he) hp.one_lt) _ _ t heq ht
    intro i
    simpa only [next_digit] using hd (i+1)

end Rows

section ZeroOne
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma zero_one_criterion {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (k a b c : ℕ) (ha : a=b+2*k+c) (hc : c ≤ 1)
    (hd : ∀ i : ℕ, k / p^i % p ≤ 1) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply safe_digits F hF hp k a b c ha hc
  intro i
  have hi := hd i
  dsimp only
  refine ⟨by omega,?_⟩
  intro t ht r _
  rcases (show k/p^i%p=0 ∨ k/p^i%p=1 by omega) with h|h
  · rw [h,digit_zero F hF,Int.cast_one]
    exact one_ne_zero
  · rw [h]
    exact digit_one_safe F hF rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

include hF in
lemma repunit_three (k a b : ℕ) (ha : a=b+2*k+1)
    (hd : ∃ i : ℕ, 2*k+1=3^i) : (F k a b : ZMod 3) ≠ 0 := by
  obtain ⟨i,hi⟩ := hd
  induction i generalizing k a b with
  | zero =>
    have hk : k=0 := by rw [pow_zero] at hi; omega
    rw [hk,digit_zero F hF,Int.cast_one]
    exact one_ne_zero
  | succ i ih =>
    rw [pow_succ] at hi
    have hm : k%3 = 1 := by omega
    obtain ⟨t,_,he,ht⟩ := next_carry (show 0<3 by decide) ha (by omega)
    rw [ht (by omega)] at he
    rw [lucas_step F hF Nat.prime_three,residue_digit (p:=3) ha,hm]
    apply mul_ne_zero
    · exact digit_one_safe F hF rfl (by decide)
    · exact ih _ _ _ he (by omega)

end ZeroOne

/-- All base-p rows with digits in {0,1}, at any prime p ≥ 5. -/
theorem racah_zero_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (k m : ℕ)
    (hm : k ≤ m) (hd : ∀ i : ℕ, k / p^i % p ≤ 1) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  apply zero_one_criterion F (fun _ _ _ => rfl) hp h5 k (k+m+1) (m-k) 1
    (by omega) (by omega) hd
  rw [hz,Int.cast_zero]

/-- All rows whose ternary expansion consists solely of ones. -/
theorem racah_ternary (k m i : ℕ) (hm : k ≤ m) (hi : 2*k+1=3^i) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  apply repunit_three F (fun _ _ _ => rfl) k (k+m+1) (m-k) (by omega) ⟨i,hi⟩
  rw [hz,Int.cast_zero]

section Cert
variable (F : ℕ → ℕ → ℕ → ℤ)
  (hF : ∀ k a b, F k a b = ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j))

include hF in
lemma final_digit {p : ℕ} (hp : p.Prime) (k a b : ℕ) (hk : k < p) :
    (F k a b : ZMod p) = F k (a%p) (b%p) := by
  rw [lucas_step F hF hp,Nat.div_eq_of_lt hk,digit_zero F hF,Int.cast_one,mul_one,
    Nat.mod_eq_of_lt hk]

include hF in
lemma two_digits {p : ℕ} (hp : p.Prime) (k a b s q : ℕ)
    (ha : a=b+2*k+1) (hk : k=s+p*q) (hs : 2*s+1 ≤ p) (hq : q < p)
    (lo : ∀ r < p, (F s ((r+2*s+1)%p) r : ZMod p) ≠ 0)
    (hi : ∀ c ≤ 1, ∀ r < p, (F q ((r+2*q+c)%p) r : ZMod p) ≠ 0) :
    (F k a b : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hm⟩ := (Nat.div_mod_unique hp.pos).mpr
    (show s+p*q=k ∧ s < p from ⟨hk.symm,by omega⟩)
  obtain ⟨c,hc,he,_⟩ := next_carry hp.pos ha (by omega)
  rw [lucas_step F hF hp,residue_digit (p:=p) ha,hm,hd]
  apply mul_ne_zero (lo _ (Nat.mod_lt _ hp.pos))
  rw [final_digit F hF hp _ _ _ hq,residue_digit (p:=p) he,hd,Nat.mod_eq_of_lt hq]
  exact hi c hc _ (Nat.mod_lt _ hp.pos)

include hF in
lemma high_one {p : ℕ} (h5 : 5 ≤ p) (t : ℕ) (ht : t ≤ 1) (r : ℕ) :
    (F 1 ((r+2*1+t)%p) r : ZMod p) ≠ 0 :=
  digit_one_safe F hF rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

include hF in
lemma high_zero {p : ℕ} (hp : p.Prime) (t r : ℕ) :
    (F 0 ((r+2*0+t)%p) r : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [digit_zero F hF,Int.cast_one]
  exact one_ne_zero

end Cert

/-- The test for k = s+p q only involves the two digits. A single
    certificate rules out every m ≥ k, with arbitrary higher digits. -/
theorem row_certificate (p s q k : ℕ) (hp : p.Prime) (he : k=s+p*q)
    (hs : 2*s+1 ≤ p) (hq : q < p)
    (lo : ∀ r : Fin p, (∑ j ∈ range (s+1),
      (-1:ℤ)^j * (Nat.fast_choose s j : ℤ)^2 *
      Nat.fast_choose ((r.val+2*s+1)%p+j) j * Nat.fast_choose r.val (s-j)) % p ≠ 0)
    (hi : q=0 ∨ (q=1 ∧ 5 ≤ p) ∨
       ∀ c : Fin 2, ∀ r : Fin p, (∑ j ∈ range (q+1),
        (-1:ℤ)^j * (Nat.fast_choose q j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*q+c.val)%p+j) j * Nat.fast_choose r.val (q-j)) % p ≠ 0)
    (m : ℕ) (hm : k ≤ m) : racahSum k m ≠ 0 := by
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  have unfoldF (k a b : ℕ) : F k a b = ∑ j ∈ range (k+1),
      (-1:ℤ)^j * (Nat.fast_choose k j : ℤ)^2 *
      Nat.fast_choose (a+j) j * Nat.fast_choose b (k-j) := by
    unfold F
    rw [Nat.choose_eq_fast_choose]
  intro h
  have hz := (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h
  suffices (F k (k+m+1) (m-k) : ZMod p) ≠ 0 by exact this (by rw [hz,Int.cast_zero])
  apply two_digits F (fun _ _ _ => rfl) hp _ _ _ s q (by omega) he hs hq
  · intro r hr h
    apply lo ⟨r,hr⟩
    rw [← unfoldF]
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  · intro t ht r hr
    rcases hi with hq|⟨hq,h5⟩|hf
    · rw [hq]
      exact high_zero F (fun _ _ _ => rfl) hp t r
    · rw [hq]
      exact high_one F (fun _ _ _ => rfl) h5 t ht r
    · intro h
      apply hf ⟨t,by omega⟩ ⟨r,hr⟩
      rw [← unfoldF]
      exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

lemma zero_one_pair {p k : ℕ} (hs : k%p ≤ 1)
    (h : ∀ i : ℕ, k/p/p^i%p ≤ 1) : ∀ i : ℕ, k/p^i%p ≤ 1 := by
  intro i
  cases i with
  | zero => simpa using hs
  | succ i => rw [← next_digit]; exact h i

lemma zero_one_stop (p : ℕ) : ∀ i : ℕ, 0/p^i%p ≤ 1 := by simp

theorem power_rows {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (i m : ℕ) (hm : p^i ≤ m) :
    racahSum (p^i) m ≠ 0 := by
  apply racah_zero_one hp h5 _ _ hm
  clear hm
  induction i with
  | zero =>
    rw [pow_zero]
    exact fun j => le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
  | succ i ih =>
    rw [pow_succ']
    apply zero_one_pair
    · simp
    · rwa [Nat.mul_div_cancel_left _ hp.pos]

/- A compact table of primes for the first 128 rows. Entries zero
    use the repunit and binary-digit theorems instead. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem racah_small (k m : ℕ) (hk : 3 ≤ k) (hu : k ≤ 130) (hm : k ≤ m) :
    racahSum k m ≠ 0 := by
  let primes : List ℕ := [
    7, 0, 5, 5, 7, 7, 19, 7, 11, 11, 13, 13, 59, 13, 17, 17,
    19, 19, 17, 17, 23, 23, 0, 23, 83, 23, 29, 29, 31, 31, 29, 11,
    31, 31, 37, 37, 13, 37, 41, 41, 43, 43, 41, 43, 47, 47, 43, 47,
    47, 43, 53, 53, 43, 53, 53, 179, 59, 59, 61, 61, 59, 53, 61, 59,
    67, 67, 59, 61, 71, 71, 73, 73, 71, 67, 73, 71, 79, 79, 73, 73,
    83, 83, 73, 83, 83, 79, 89, 89, 83, 89, 79, 73, 89, 89, 97, 97,
    89, 97, 101, 101, 103, 103, 101, 97, 107, 107, 109, 109, 101, 109, 113, 113,
    109, 113, 113, 109, 109, 113, 109, 113, 113, 113, 113, 107, 127, 127, 109, 0]
  have checked : ∀ i : Fin 128, let n := i.val+3
    let p := primes.getD i.val 0
    let s := n%p
    let q := n/p
    n=4 ∨ n=25 ∨ n=130 ∨
    (p.Prime ∧ 2*s+1 ≤ p ∧ q < p ∧
      (∀ r : Fin p, (∑ j ∈ range (s+1),
        (-1:ℤ)^j * (Nat.fast_choose s j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*s+1)%p+j) j * Nat.fast_choose r.val (s-j)) % p ≠ 0) ∧
      (q=0 ∨ (q=1 ∧ 5 ≤ p) ∨
       ∀ c : Fin 2, ∀ r : Fin p, (∑ j ∈ range (q+1),
        (-1:ℤ)^j * (Nat.fast_choose q j : ℤ)^2 *
        Nat.fast_choose ((r.val+2*q+c.val)%p+j) j * Nat.fast_choose r.val (q-j)) % p ≠ 0)) := by
    unfold primes
    decide +kernel
  have h := checked ⟨k-3,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hk] at h
  rcases h with rfl|rfl|rfl|⟨hp,hs,hq,lo,hi⟩
  · exact racah_ternary 4 m 2 hm (by decide)
  · apply racah_zero_one (show Nat.Prime 5 by decide) (by decide) _ _ hm
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    exact zero_one_stop 5
  · apply racah_zero_one (show Nat.Prime 5 by decide) (by decide) _ _ hm
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    apply zero_one_pair (by decide)
    exact zero_one_stop 5
  · exact row_certificate _ _ _ k hp (Nat.mod_add_div _ _).symm hs hq lo hi m hm

/- The recurrence and two initial values are due to @ygurski-hash,
   who checked this telescoping proof in the first reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_mul_right_int (n r : ℕ) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      ((n : ℤ) - (r : ℤ) + 1) * (Nat.choose n (r - 1) : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases h : r' ≤ n
  · have hnat := Nat.choose_succ_right_eq n r'
    have hcast : ((Nat.choose n (r' + 1) * (r' + 1) : ℕ) : ℤ) =
        ((Nat.choose n r' * (n - r') : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hcast ⊢
    linarith
  · have h1 : Nat.choose n (r' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n r' = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_mul_left_int (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (r : ℤ) * (Nat.choose n r : ℤ) =
      (n : ℤ) * (Nat.choose (n - 1) (r - 1) : ℤ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  have hnat := Nat.add_one_mul_choose_eq n' r'
  have hcast : (((n' + 1) * Nat.choose n' r' : ℕ) : ℤ) =
      ((Nat.choose (n' + 1) (r' + 1) * (r' + 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma choose_cube_shift (k j : ℕ) (hj : j ≤ k) :
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3 =
      ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by
  have hnat := Nat.choose_succ_right_eq k j
  have hcast : ((Nat.choose k (j + 1) * (j + 1) : ℕ) : ℤ) =
      ((Nat.choose k j * (k - j) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hj] at hcast
  have h1 : ((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) =
      ((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ) := by push_cast; linarith
  calc
    ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose k (j + 1) : ℤ) ^ 3
      = (((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ)) ^ 3 := by ring
    _ = (((k : ℤ) - (j : ℤ)) * (Nat.choose k j : ℤ)) ^ 3 := by rw [h1]
    _ = ((k : ℤ) - (j : ℤ)) ^ 3 * (Nat.choose k j : ℤ) ^ 3 := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma telescope_term (k x j : ℕ) (hk : 1 ≤ k) (hx : 1 ≤ x) (hj : j ≤ k) :
    ((x : ℤ) - k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
      ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
    ((x : ℤ) + k) ^ 3 * ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) =
    ((-1 : ℤ) ^ (k + (j + 1) + 1) * ((j + 1 : ℕ) : ℤ) ^ 3 *
      (Nat.choose (x + k + (j + 1) - 1) (3 * k) : ℤ) * (Nat.choose k (j + 1) : ℤ) ^ 3) -
    ((-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
      (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3) := by
  set N : ℕ := x + k + j
  set R : ℕ := 3 * k + 1
  have hN : 1 ≤ N := by omega
  have hR : 1 ≤ R := by omega
  have hN1 : x + 1 + k + j = N + 1 := by omega
  have hNm1 : x - 1 + k + j = N - 1 := by omega
  have hG1 : x + k + (j + 1) - 1 = N := by omega
  have hG0 : x + k + j - 1 = N - 1 := by omega
  have hRsub : R - 1 = 3 * k := by omega
  rw [hN1, hNm1, hG1, hG0]
  have hsign1 : (-1 : ℤ) ^ (k + (j + 1) + 1) = (-1 : ℤ) ^ (k + j) := by
    rw [show k + (j + 1) + 1 = (k + j) + 2 by omega, pow_add]; ring
  have hsign0 : (-1 : ℤ) ^ (k + j + 1) = -((-1 : ℤ) ^ (k + j)) := by
    rw [pow_succ]; ring
  rw [hsign1, hsign0]
  have hcube := choose_cube_shift k j hj
  have hrhs :
      (-1 : ℤ) ^ (k + j) * ((j + 1 : ℕ) : ℤ) ^ 3 * (Nat.choose N (3 * k) : ℤ) *
        (Nat.choose k (j + 1) : ℤ) ^ 3 -
      -(-1 : ℤ) ^ (k + j) * (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) *
        (Nat.choose k j : ℤ) ^ 3 =
      (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 *
        (((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
         (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ)) := by
    linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose N (3 * k) : ℤ) * hcube
  rw [hrhs]
  have hcore :
      ((x : ℤ) - k) ^ 3 * (Nat.choose (N + 1) R : ℤ) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * (Nat.choose N R : ℤ) +
      ((x : ℤ) + k) ^ 3 * (Nat.choose (N - 1) R : ℤ) =
      ((k : ℤ) - j) ^ 3 * (Nat.choose N (3 * k) : ℤ) +
      (j : ℤ) ^ 3 * (Nat.choose (N - 1) (3 * k) : ℤ) := by
    have hNR_ne : ((N : ℤ) * (R : ℤ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hNR_ne
    have hpas : (Nat.choose (N + 1) R : ℤ) =
        (Nat.choose N R : ℤ) + (Nat.choose N (3 * k) : ℤ) := by
      have h1 : Nat.choose (N + 1) (3 * k + 1) = Nat.choose N (3 * k) + Nat.choose N (3 * k + 1) :=
        Nat.choose_succ_succ N (3 * k)
      have h2 : (Nat.choose (N + 1) R : ℤ) = (Nat.choose N (3 * k) : ℤ) + (Nat.choose N R : ℤ) := by
        exact_mod_cast h1
      linarith
    have h1 := choose_mul_right_int N R hR
    rw [hRsub] at h1
    have h2 := choose_mul_left_int N R hN hR
    rw [hRsub] at h2
    have h3 := choose_mul_right_int (N - 1) R hR
    rw [hRsub] at h3
    have hNsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
    rw [hNsub] at h3
    have hNdef : (N : ℤ) = (x : ℤ) + (k : ℤ) + (j : ℤ) := by exact_mod_cast rfl
    have hRdef : (R : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast rfl
    have e1 : (N : ℤ) * (R : ℤ) * (Nat.choose N R : ℤ) =
        (N : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination (N : ℤ) * h1
    have e2 : (N : ℤ) * (R : ℤ) * (Nat.choose (N + 1) R : ℤ) =
        (N : ℤ) * ((N : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      rw [hpas]
      linear_combination e1
    have e3 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
        (R : ℤ) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      linear_combination -(R : ℤ) * h2 + (R : ℤ) * h1
    have e4 : (N : ℤ) * (R : ℤ) * (Nat.choose (N - 1) R : ℤ) =
        ((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by
      have htmp : (N : ℤ) * (Nat.choose (N - 1) (3 * k) : ℤ) =
          ((N : ℤ) - (R : ℤ) + 1) * (Nat.choose N (3 * k) : ℤ) := by linarith
      linear_combination (N : ℤ) * h3 + ((N : ℤ) - (R : ℤ)) * htmp
    have hpoly :
        ((x : ℤ) - k) ^ 3 * ((N : ℤ) * ((N : ℤ) + 1)) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * ((N : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) +
        ((x : ℤ) + k) ^ 3 * (((N : ℤ) - (R : ℤ)) * ((N : ℤ) - (R : ℤ) + 1)) -
        ((k : ℤ) - j) ^ 3 * ((N : ℤ) * (R : ℤ)) -
        (j : ℤ) ^ 3 * ((R : ℤ) * ((N : ℤ) - (R : ℤ) + 1)) = 0 := by
      rw [hNdef, hRdef]; ring
    linear_combination
      ((x : ℤ) - k) ^ 3 * e2 +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) * e1 +
      ((x : ℤ) + k) ^ 3 * e4 -
      (j : ℤ) ^ 3 * e3 +
      (Nat.choose N (3 * k) : ℤ) * hpoly
  linear_combination (-1 : ℤ) ^ (k + j) * (Nat.choose k j : ℤ) ^ 3 * hcore

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_eq_sign_mul (k m : ℕ) :
    racahSum k m = (-1 : ℤ) ^ m *
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 := by
  unfold racahSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : k + m + j + 1 = m + 1 + k + j := by omega
  have h2 : (-1 : ℤ) ^ (k + m + j) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_recurrence (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((m : ℤ) + 1 - k) ^ 3 * racahSum k (m + 1) +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) * racahSum k m +
    ((m : ℤ) + 1 + k) ^ 3 * racahSum k (m - 1) = 0 := by
  set x : ℕ := m + 1
  have hx : 1 ≤ x := by omega
  have hsum :
      ((x : ℤ) - k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
      ((x : ℤ) + k) ^ 3 *
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    let g : ℕ → ℤ := fun j =>
      (-1 : ℤ) ^ (k + j + 1) * (j : ℤ) ^ 3 *
        (Nat.choose (x + k + j - 1) (3 * k) : ℤ) * (Nat.choose k j : ℤ) ^ 3
    have hcongr :
        (∑ j ∈ Finset.range (k + 1),
          (((x : ℤ) - k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
            ((x : ℤ) + k) ^ 3 *
              ((-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3))) =
        ∑ j ∈ Finset.range (k + 1), (g (j + 1) - g j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact telescope_term k x j hk hx hjle
    rw [hcongr, Finset.sum_range_sub g (k + 1)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgk : g (k + 1) = 0 := by
      simp [g]
    rw [hgk, hg0, sub_self]
  have hp := racahSum_eq_sign_mul k (m + 1)
  have h0 := racahSum_eq_sign_mul k m
  have hm1 := racahSum_eq_sign_mul k (m - 1)
  have hm1_idx : m - 1 + 1 = m := by omega
  have hsign_m : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
  have hsign_m1 : (-1 : ℤ) ^ (m - 1) = (-1 : ℤ) ^ (m + 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  rw [hm1_idx, hsign_m1] at hm1
  have hmul :
      (-1 : ℤ) ^ (m + 1) *
        (((x : ℤ) - k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        (3 * (k : ℤ) * (k + 1) * x - 2 * (x : ℤ) ^ 3) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) +
        ((x : ℤ) + k) ^ 3 *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + j) * (Nat.choose (x - 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3)) = 0 := by
    rw [hsum, mul_zero]
  have hxcast : (x : ℤ) = (m : ℤ) + 1 := by exact_mod_cast rfl
  have hxm1 : x - 1 = m := by omega
  rw [hxm1, hxcast] at hmul
  dsimp only [x] at hmul
  rw [hp, h0, hm1]
  linear_combination hmul +
    (2 * ((m : ℤ) + 1) ^ 3 - 3 * (k : ℤ) * (k + 1) * ((m : ℤ) + 1)) *
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + j) * (Nat.choose (m + 1 + k + j) (3 * k + 1) : ℤ) * (Nat.choose k j : ℤ) ^ 3) *
      (by linarith [hsign_m] : (-1 : ℤ) ^ m + (-1 : ℤ) ^ (m + 1) = 0)

/-! ### The two starting values for the sign argument -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_sub_one (k : ℕ) (hk : 1 ≤ k) : racahSum k (k - 1) = 0 := by
  unfold racahSum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt : k + (k - 1) + j + 1 < 3 * k + 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-304251.R1.lean (via LTS Wiki)
lemma racahSum_diag (k : ℕ) : racahSum k k = (-1 : ℤ) ^ k := by
  unfold racahSum
  rw [Finset.sum_range_succ]
  have hzero :
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k + k + j) * (Nat.choose (k + k + j + 1) (3 * k + 1) : ℤ) *
          (Nat.choose k j : ℤ) ^ 3 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hlt : k + k + j + 1 < 3 * k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hzero, zero_add]
  have h3k : k + k + k + 1 = 3 * k + 1 := by omega
  rw [h3k, Nat.choose_self, Nat.choose_self]
  have hs : (-1 : ℤ) ^ (k + k + k) = (-1 : ℤ) ^ k := by
    rw [show k + k + k = 2 * k + k by omega, pow_add, pow_mul]
    norm_num
  rw [hs]; ring



section Wedge

lemma middle_decreases {k x m : ℤ} (hk : 1 ≤ k) (hx : k ≤ x) (hm : x ≤ m) :
    3*k*(k+1)*m-2*m^3 ≤ 3*k*(k+1)*x-2*x^3 := by
  have hk₀ : 0 ≤ k := by omega
  have hx₀ : 0 ≤ x := by omega
  have hm₀ : 0 ≤ m := by omega
  have h : 0 ≤ 2*(m^2+m*x+x^2)-3*k*(k+1) := by
    nlinarith [mul_le_mul hk hx hk₀ hk₀, mul_le_mul hx hx hk₀ hx₀,
      mul_le_mul hx (hx.trans hm) hk₀ hx₀,mul_le_mul (hx.trans hm) (hx.trans hm) hk₀ hm₀]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) h]

lemma cone_transfer {k x m B f g h : ℤ} (hk : 1 ≤ k) (hx : k < x) (hm : x ≤ m)
    (hb : B ≤ 3*k*(k+1)*m-2*m^3) (hb₀ : 0 < B)
    (gap : 4*(m^2-k^2)^3 ≤ B^2)
    (rec : (x-k)^3*h + (2*x^3-3*k*(k+1)*x)*g + (x+k)^3*f = 0)
    (pos : 0 < g) (prev : B*f ≤ 2*(m-k)^3*g) :
    0 < h ∧ B*g ≤ 2*(m-k)^3*h := by
  have hm₀ : 0 ≤ m := by omega
  have hk₀ : 0 ≤ k := by omega
  have hx₀ : 0 ≤ x := by omega
  have hw : B ≤ 3*k*(k+1)*x-2*x^3 :=
    hb.trans (middle_decreases hk hx.le hm)
  have hpow : (x+k)^3 ≤ (m+k)^3 :=
    pow_le_pow_left₀ (by omega) (by omega) _
  have htail : 2*(x+k)^3*f ≤ B*g := by
    apply le_of_mul_le_mul_left _ hb₀
    calc
      B*(2*(x+k)^3*f) = 2*(x+k)^3*(B*f) := by ring
      _ ≤ 2*(x+k)^3*(2*(m-k)^3*g) :=
        mul_le_mul_of_nonneg_left prev (by positivity)
      _ ≤ 2*(m+k)^3*(2*(m-k)^3*g) := by
        have : 0 ≤ m-k := by omega
        exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) (by positivity)
      _ = 4*(m^2-k^2)^3*g := by ring
      _ ≤ B^2*g := mul_le_mul_of_nonneg_right gap pos.le
      _ = B*(B*g) := by ring
  have hstep : B*g ≤ 2*(x-k)^3*h := by
    linarith only [rec,htail,mul_le_mul_of_nonneg_right hw pos.le]
  have hh : 0 < h := by
    by_contra! bad
    have ht : 0 ≤ x-k := by omega
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad))
      ((mul_pos hb₀ pos).trans_le hstep)
  refine ⟨hh,hstep.trans (mul_le_mul_of_nonneg_right ?_ hh.le)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) _) (by decide)

theorem positive_solution (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) (f : ℕ → ℤ)
    (initial : 0 < f k) (zero : f (k-1) = 0)
    (rec : ∀ t, k ≤ t →
      ((t:ℤ)+1-k)^3*f (t+1) + (2*((t:ℤ)+1)^3-3*(k:ℤ)*(k+1)*(t+1))*f t +
      ((t:ℤ)+1+k)^3*f (t-1) = 0)
    (B : ℤ) (hb : B ≤ 3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)
    (hb₀ : 0 < B) (gap : 4*((m:ℤ)^2-(k:ℤ)^2)^3 ≤ B^2) :
    0 < f m ∧ B*f (m-1) ≤ 2*((m:ℤ)-k)^3*f m := by
  have all (t : ℕ) (ht : k ≤ t) (hle : t ≤ m) :
      0 < f t ∧ B*f (t-1) ≤ 2*((m:ℤ)-k)^3*f t := by
    induction t, ht using Nat.le_induction with
    | base =>
      have : 0 ≤ (m:ℤ)-k := by omega
      rw [zero,mul_zero]
      exact ⟨initial,by positivity⟩
    | succ t ht ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [Nat.succ_sub_one]
      exact cone_transfer (x:=(t:ℤ)+1) (by omega) (by omega) (by omega)
        hb hb₀ gap (rec t ht) h₁ h₂
  exact all m hm le_rfl

end Wedge

/-- Sign and quantitative lower recurrence ratio throughout the region
    in which the middle coefficient dominates the two side coefficients
    in geometric mean. The bound is tested at the final index only. -/
theorem forbidden_region (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hb : 0 < 3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)
    (gap : 4*((m:ℤ)^2-(k:ℤ)^2)^3 ≤ (3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3)^2) :
    0 < (-1:ℤ)^k * racahSum k m ∧
      (3*(k:ℤ)*(k+1)*m-2*(m:ℤ)^3) * ((-1:ℤ)^k * racahSum k (m-1)) ≤
        2*((m:ℤ)-k)^3*((-1:ℤ)^k * racahSum k m) := by
  apply positive_solution k m hk hm (fun t => (-1:ℤ)^k * racahSum k t)
    _ _ _ _ le_rfl hb gap
  · rw [racahSum_diag,← sq,pow_right_comm,neg_sq,one_pow,one_pow]
    decide
  · rw [racahSum_sub_one k hk,mul_zero]
  · intro t ht
    linear_combination (-1:ℤ)^k * racahSum_recurrence k t hk (hk.trans ht)

lemma inside_region {k m : ℤ} (hk : 1 ≤ k) (hm : k ≤ m)
    (h : 3*m^2 ≤ 4*k^2 + 2*k) :
    0 < 3*k*(k+1)*m-2*m^3 ∧ 4*(m^2-k^2)^3 ≤ (3*k*(k+1)*m-2*m^3)^2 := by
  have hk₀ : 0 < k := by omega
  have hm₀ : 0 < m := by omega
  have hi : 0 ≤ m^2-k^2 := sub_nonneg.mpr (pow_le_pow_left₀ hk₀.le hm _)
  have bound : 3*(m^2-k^2) ≤ k*(k+2) := by linarith
  have step : (4*k+2)*(m^2-k^2) ≤ (k+2)*m^2 := by
    linarith only [mul_le_mul_of_nonneg_left bound hk₀.le]
  have mid : k*(k+5)*m ≤ 3*(3*k*(k+1)*m-2*m^3) := by
    linarith only [mul_le_mul_of_nonneg_right h hm₀.le]
  have hex : 0 < k*(k+5)*m := by positivity
  refine ⟨by linarith only [mid,hex],?_⟩
  have coeff : 4*(k*(k+2))^2*(k+2) ≤ (4*k+2)*(k*(k+5))^2 := by
    linarith only [show 0 ≤ 18*k^2*(k^2+4*k+1) by positivity]
  have final : (4*k+2)*9*(4*(m^2-k^2)^3) ≤
      (4*k+2)*9*(3*k*(k+1)*m-2*m^3)^2 := by
    calc
      _ = 4*(3*(m^2-k^2))^2*((4*k+2)*(m^2-k^2)) := by ring
      _ ≤ 4*(k*(k+2))^2*((4*k+2)*(m^2-k^2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound _) (by decide))
          (by positivity)
      _ ≤ 4*(k*(k+2))^2*((k+2)*m^2) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = 4*(k*(k+2))^2*(k+2)*m^2 := by ring
      _ ≤ (4*k+2)*(k*(k+5))^2*m^2 := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = (4*k+2)*(k*(k+5)*m)^2 := by ring
      _ ≤ (4*k+2)*(3*(3*k*(k+1)*m-2*m^3))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hex.le mid _) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left final (by positivity)

/-- Every fixed offset, and a linear range of offsets, have the diagonal sign. -/
theorem racah_wedge (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (h : 3*m^2 ≤ 4*k^2 + 2*k) : 0 < (-1:ℤ)^k * racahSum k m := by
  have hw := inside_region (k:=(k:ℤ)) (m:=(m:ℤ)) (by omega) (by omega) (by exact_mod_cast h)
  exact (forbidden_region k m hk hm hw.1 hw.2).1

/-- If the low-digit polynomial at s is root-free modulo p, it covers
    all rows s+p*q whose higher digits are zero or one. -/
theorem cover_tail {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (s q : ℕ) (hs : 2*s+1 ≤ p) (hq : ∀ i : ℕ, q / p^i % p ≤ 1)
    (cert : ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j))
    (m : ℕ) (hm : s+p*q ≤ m) : racahSum (s+p*q) m ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := fun k a b : ℕ => ∑ j ∈ range (k+1),
    (-1:ℤ)^j * (k.choose j : ℤ)^2 * (a+j).choose j * b.choose (k-j)
  let k := s+p*q
  let a := k+m+1
  let b := m-k
  have ha : a=b+2*k+1 := by unfold a b k; omega
  have hd : k/p=q := by
    rw [show k = s+p*q by rfl,Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (show s < p by omega),zero_add]
  have hk : k%p=s := by
    rw [show k = s+p*q by rfl,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show s < p by omega)]
  obtain ⟨t,ht,he,_⟩ := next_carry hp.pos ha (by omega)
  intro h
  have hz : (F k a b : ZMod p) = 0 := by
    rw [show F k a b = 0 from
      (normalized_zero_iff F (fun _ _ _ => rfl) k m hm).mp h, Int.cast_zero]
  rw [lucas_step F (fun _ _ _ => rfl) hp,residue_digit (p:=p) ha,hk] at hz
  have hi := zero_one_criterion F (fun _ _ _ => rfl) hp hp₅ _ _ _ _ he ht
    (by rw [hd]; exact hq)
  have lo := (mul_eq_zero.mp hz).resolve_right hi
  apply cert (b%p) (Nat.mod_lt _ hp.pos)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (F s (b%p+2*s+1) (b%p) : ZMod p) = 0
  rw [final_digit F (fun _ _ _ => rfl) hp _ _ _ (by omega),Nat.mod_mod]
  exact lo

theorem covered_row {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (s : ℕ) (hs : 2*s+1 ≤ p)
    (cert : ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j))
    (m : ℕ) (hm : p+s ≤ m) : racahSum (p+s) m ≠ 0 := by
  have h := cover_tail hp hp₅ s 1 hs
    (fun i => le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) cert m (by omega)
  rwa [mul_one,add_comm s] at h

/-- Even offsets at an odd prime. This is a statement about one row
    index at a time, with a finite search independent of m. -/
def H1 : Prop :=
  ∀ k : ℕ, 131 ≤ k → Odd k → ∃ p s : ℕ,
    p.Prime ∧ 5 ≤ p ∧ 2*s+1 ≤ p ∧ k = p+s ∧
    ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j)

/-- Odd offsets at an odd prime. In this case the coefficient of
    degree s in the low-digit polynomial cancels by reflection. -/
def H2 : Prop :=
  ∀ k : ℕ, 131 ≤ k → Even k → ∃ p s : ℕ,
    p.Prime ∧ 5 ≤ p ∧ 2*s+1 ≤ p ∧ k = p+s ∧
    ∀ r < p, ¬ (p:ℤ) ∣ ∑ j ∈ range (s+1),
      (-1:ℤ)^j * (s.choose j : ℤ)^2 * (r+2*s+1+j).choose j * r.choose (s-j)

theorem main : H1 → H2 → OMA.R_mo_304251_R2.H2 := by
  intro odd even k m hk hm
  by_cases h : k ≤ 130
  · exact racah_small k m hk h hm
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨p,s,hp,h5,hs,rfl,cert⟩ := even k (by omega) he
    exact covered_row hp h5 s hs cert m hm
  · obtain ⟨p,s,hp,h5,hs,rfl,cert⟩ := odd k (by omega) ho
    exact covered_row hp h5 s hs cert m hm

end OMA.R_mo_304251_R2_H2_R1
