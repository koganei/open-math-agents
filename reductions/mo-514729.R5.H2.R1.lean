import OMAReductions.R_mo_514729_R5

/-!
# Entropy curvature of sums of weighted Bernoulli variables

Source: https://mathoverflow.net/questions/514729 and
https://arxiv.org/html/2609.05546v2#S3 (Jörg Neunhäuserer).
Credit: @koganei. The representation by positive weights is explained
by Amir in https://mathoverflow.net/a/518301. The vacuum Fisher bound
was suggested by the board discussion of @manolosake (#508660).
We use the parent reduction by @ordinarybob including regularity lemmas
of @manolosake, and the reflection lemmas of @SantaDemolisher from R2.
The sparse signed relation method for labeled bits is due to
@sunidhiashtekar (#1803988). The present bound groups equal weights
before using it. The binomial second-difference argument follows
Shepp and Olkin, Entropy of the sum of independent Bernoulli random
variables and of the multinomial distribution (1981).
The count and sum viewpoint also appears in #2288785 by @brennanmceachran.

Write m for the number of coins and y=mp. For all positive integer
weights the entropy has strictly negative second derivative for
0<y≤2−√2 and by reflection for the opposite end of the interval.
There is no restriction on the size or number of collisions.

A second estimate applies for all biases. Index the distinct weights by j.
Write n_j for their multiplicities. Let r run through the distinct nonzero
differences of count vectors giving the same weighted sum, including both
signs. Write R = sum |r_j| and B = product choose(n_j,|r_j|). If C is
the sum of sqrt(B) * (m + (sum r_j)^2) / 2^R over these r, then

  -p(1-p) H″ >= sum_j (1 + (n_j-1)/2^n_j) - C.

The binomial estimate gives at least 1 + (b-1)/2^b units of scaled
curvature per bin of size b. We bound separately the logarithmic and
conditional variance losses from identifying different count vectors.
Products of binomial probabilities at two count vectors can be bounded
using B and binomial laws with |r_j| fewer trials in each bin. The latter
laws sum to one, leaving only the cost per signed difference.

In particular C=0 if the weighted sum determines all the counts. For N
copies each of 1 and N, two nonzero signed differences suffice. The proof
of repeated_pair_strict gives strictly negative curvature for every N >= 2.

Scale all second derivatives by [p(1-p)]². The second derivative of
the probability f of a labeled subset of size k is now f times
k(k−1)−2k(m−1)p+m(m−1)p². This is nonnegative for every k≥2 in
the range above. Subtract the additive function of the selected labels
given by the sum of log multiplicities of their weights. Its expected
value is linear in p. At size one the remaining loss is bounded by the
probability of selecting at least two labels. At all larger sizes we
count distinct subsets obtained by relabeling equal weights and bound the
error by a quadratic sum over pairs of equal labels. Its expectation is
exactly quadratic in p. An estimate of Fisher information using the
empty subset absorbs both costs. The proof first treats labeled subsets
of any finite set of natural numbers, then identifies the resulting law
with the registered recursion.
-/

namespace OMA.R_mo_514729_R5_H2_R1
open Finset
open OMA.S_mo_514729

/-! ## Second derivative of the expected log binomial coefficient -/

lemma log_secant (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - 1/x)/2 := by
  let g := fun t : ℝ => (t-1/t)/2-Real.log t
  have hd (t : ℝ) (ht : t ∈ Set.Ici (1:ℝ)) :
      HasDerivAt g (((t-1)^2)/(2*t^2)) t := by
    have h : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ((((hasDerivAt_id' t).sub ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) h.ne')).div_const 2).sub
      (Real.hasDerivAt_log h.ne')).congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      positivity
  have h := hm (show (1:ℝ) ∈ Set.Ici 1 by simp) hx hx
  simpa [g,sub_nonneg] using h

lemma powers_half (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q=1) :
    2/(2:ℝ)^m ≤ p^m+q^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hs : 0 ≤ (p-q)*(p^m-q^m) := by
      rcases le_total q p with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hq h m))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hp h m))
    rw [pow_succ,pow_succ p,pow_succ q,← div_div]
    linarith only [ih,hs,congrArg (fun x => x*(p^m+q^m)) he]

lemma powers_partial (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q=1) :
    p^(m+1)+q^(m+1) ≤ 1-p*q*(4-4/(2:ℝ)^m) := by
  induction m with
  | zero => norm_num [he]
  | succ m ih =>
    have hx := mul_le_mul_of_nonneg_left (powers_half m p q hp hq he) (mul_nonneg hp hq)
    rw [pow_succ (2:ℝ),← div_div]
    simp only [pow_succ p,pow_succ q] at ih ⊢
    linear_combination ih + hx + (p^m*p+q^m*q)*he

lemma power_remainder (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (1-p)^(n+3)*(1-((n:ℝ)+3)*p) + p^(n+3)*(1-((n:ℝ)+3)*(1-p)) ≤
      ((1-p)-p)^2 - 2*p*(1-p)*((n:ℝ)+1)/2^(n+2) := by
  have hq := sub_nonneg.mpr hp.2.le
  have hm := powers_partial (n+2) p (1-p) hp.1.le hq (by ring)
  have hx := powers_half (n+2) p (1-p) hp.1.le hq (by ring)
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((n:ℝ)+3)*p*(1-p) from
    mul_nonneg (mul_nonneg (by positivity) hp.1.le) hq)
  rw [pow_succ p (n+2),pow_succ (1-p) (n+2)] at hm ⊢
  linear_combination hm+h

set_option maxHeartbeats 4000000 in
theorem binomial_log_choose_bound (M : ℕ) (hM : 0 < M) (P : ℝ) (hP : P ∈ Set.Ioo (0:ℝ) 1) :
    1+((M:ℝ)-1)/2^M-(M:ℝ) ≤ P*(1-P)*deriv (deriv (fun x : ℝ => ∑ k ∈ range (M+1),
      (M.choose k:ℝ)*x^k*(1-x)^(M-k)*Real.log (M.choose k:ℝ))) P := by
  classical

  -- Labeled probabilities, grouping by sum, and the scaled derivatives.
  let atom (s t : Finset ℕ) (p : ℝ) := p^t.card * (1-p)^(s.card-t.card)
  let expect (s : Finset ℕ) (f : Finset ℕ → ℝ) (p : ℝ) :=
    ∑ t ∈ s.powerset, atom s t p * f t
  let varp (p : ℝ) := p*(1-p)
  let bern (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :=
    ∑ k ∈ range (n+1), (n.choose k : ℝ)*p^k*(1-p)^(n-k)*g k
  let cost (k : ℕ) : ℝ := 1/((k:ℝ)+1) - 1/2 * (1/(((k:ℝ)+1)*(k+2)))
  let logC (n k : ℕ) : ℝ := Real.log (n.choose k : ℝ)
  have atom_def (s t : Finset ℕ) (p : ℝ) : atom s t p = p^t.card * (1-p)^(s.card-t.card) := rfl

  -- First and second factorial moments of the selected subset.
  have split {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (p : ℝ) (f : Finset ℕ → ℝ) :
      expect (insert i s) f p = (1-p)*expect s f p +
        p*expect s (fun t => f (insert i t)) p := by
    unfold expect
    rw [sum_powerset_insert hi,mul_sum,mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro t ht
      have h := card_le_card (mem_powerset.mp ht)
      rw [atom_def,atom_def,card_insert_of_notMem hi,show s.card+1-t.card = s.card-t.card+1 by omega,pow_succ]
      ring
    · refine sum_congr rfl ?_
      intro t ht
      have it : i ∉ t := fun h => hi (mem_powerset.mp ht h)
      rw [atom_def,atom_def,card_insert_of_notMem hi,card_insert_of_notMem it,pow_succ,Nat.succ_sub_succ_eq_sub]
      ring
  have total (s : Finset ℕ) (p : ℝ) : (∑ t ∈ s.powerset, atom s t p) = 1 := by
    suffices expect s (fun _ => 1) p = 1 by simpa [expect] using this
    induction s using Finset.induction_on with
    | empty => simp [expect,atom]
    | insert i s hi ih =>
      rw [split hi,ih]
      ring
  have vp {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < varp p := mul_pos hp.1 (sub_pos.mpr hp.2)
  have on_card (s : Finset ℕ) (g : ℕ → ℝ) (p : ℝ) :
      expect s (fun t => g t.card) p = bern s.card g p := by
    unfold expect bern
    rw [sum_powerset]
    refine sum_congr rfl ?_
    intro k hk
    have h := sum_powersetCard k s (fun j => p^j*(1-p)^(s.card-j)*g j)
    rw [nsmul_eq_mul] at h
    simp only [atom,← mul_assoc] at h ⊢
    exact h
  have bern_succ (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      bern (n+1) g p = (1-p)*bern n g p + p*bern n (fun k => g (k+1)) p := by
    have he (m : ℕ) (f : ℕ → ℝ) :
        expect (range m) (fun t => f t.card) p = bern m f p := by
      rw [on_card,card_range]
    rw [← he,← he,← he,range_add_one (n:=n),split notMem_range_self]
    congr 2
    unfold expect
    refine sum_congr rfl ?_
    intro t ht
    simp only [card_insert_of_notMem (show n ∉ t from fun e => notMem_range_self (mem_powerset.mp ht e))]

  -- Differentiation in the bias takes a forward difference and drops one bit.
  have bern_deriv (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      HasDerivAt (bern (n+1) g)
        (((n:ℝ)+1)*(bern n (fun k => g (k+1)) p - bern n g p)) p := by
    induction n generalizing g with
    | zero =>
      have he : bern 1 g = fun y => (1-y)*g 0+y*g 1 := by
        funext y
        simpa [bern] using bern_succ 0 g y
      rw [he]
      refine ((((hasDerivAt_id' p).const_sub 1).mul_const (g 0)).add
        ((hasDerivAt_id' p).mul_const (g 1))).congr_deriv ?_
      simp [bern]
      ring
    | succ n ih =>
      have he : bern (n+1+1) g = fun y => (1-y)*bern (n+1) g y +
          y*bern (n+1) (fun k => g (k+1)) y := funext (bern_succ _ _)
      rw [he]
      refine ((((hasDerivAt_id' p).const_sub 1).mul (ih g)).add
        ((hasDerivAt_id' p).mul (ih (fun k => g (k+1))))).congr_deriv ?_
      simp only [bern_succ n, Nat.cast_add,Nat.cast_one]
      ring
  have bern_second (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      deriv (deriv (bern (n+2) g)) p =
        ((n:ℝ)+2)*(n+1:ℝ)*bern n (fun k => g (k+2)-2*g (k+1)+g k) p := by
    have d : deriv (bern (n+2) g) = fun y => (((n+1:ℕ):ℝ)+1)*
        (bern (n+1) (fun k => g (k+1)) y - bern (n+1) g y) :=
      funext fun y => (bern_deriv (n+1) g y).deriv
    rw [d]
    refine Eq.trans (((bern_deriv n (fun k => g (k+1)) p).sub (bern_deriv n g p)).const_mul
      (((n+1:ℕ):ℝ)+1)).deriv ?_
    have e : bern n (fun k => g (k+2)-2*g (k+1)+g k) p =
        bern n (fun k => g (k+2)) p - 2*bern n (fun k => g (k+1)) p + bern n g p := by
      unfold bern
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro k _
      dsimp only
      ring
    rw [e]
    push_cast
    ring
  have bern_reflect (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      bern n (fun k => g (n-k)) p = bern n g (1-p) := by
    unfold bern
    rw [← sum_range_reflect _ (n+1)]
    refine sum_congr rfl ?_
    intro k hk
    have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [Nat.add_sub_cancel,Nat.choose_symm h,Nat.sub_sub_self h,sub_sub_cancel]
    ring
  have bern_one (n : ℕ) (p : ℝ) : bern n (fun _ => 1) p = 1 := by
    have h := on_card (range n) (fun _ => 1) p
    simpa [expect,total] using h.symm
  have bern_shift (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
      ((n:ℝ)+1)*p*bern n (fun k => g (k+1)/((k:ℝ)+1)) p =
        bern (n+1) g p - (1-p)^(n+1)*g 0 := by
    unfold bern
    rw [sum_range_succ' _ (n+1)]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,add_sub_cancel_right]
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k _
    have h : ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k : ℝ)*(n+1:ℝ) := by
      have h₁ := Nat.choose_mul_succ_eq n k
      have h₂ := Nat.choose_succ_right_eq (n+1) k
      exact_mod_cast h₂.trans h₁.symm
    rw [Nat.succ_sub_succ_eq_sub,pow_succ p k]
    field_simp
    linear_combination -(p*p^k*(1-p)^(n-k)*g (k+1))*h

  -- Two binomial reciprocal moments give a quantitative curvature bound.
  have bern_recip (n : ℕ) (p : ℝ) :
      ((n:ℝ)+1)*p*bern n (fun k => 1/((k:ℝ)+1)) p = 1-(1-p)^(n+1) := by
    simpa only [bern_one,mul_one] using bern_shift n p (fun _ => 1)
  have bern_recip2 (n : ℕ) (p : ℝ) :
      ((n:ℝ)+2)*(n+1:ℝ)*p^2*bern n (fun k => 1/(((k:ℝ)+1)*(k+2))) p =
        1-(1-p)^(n+1)*(1+((n:ℝ)+1)*p) := by
    have he := bern_shift n p (fun k => 1/((k:ℝ)+1))
    have e (k : ℕ) : (1:ℝ)/(((k+1:ℕ):ℝ)+1) / ((k:ℝ)+1) = 1/(((k:ℝ)+1)*(k+2)) := by
      push_cast
      field_simp
      ring
    simp_rw [e] at he
    have hu := bern_recip (n+1) p
    rw [pow_succ (1-p) (n+1)] at hu
    push_cast at hu he
    linear_combination ((n:ℝ)+2)*p*he + hu
  have cost_inc (k : ℕ) :
      Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1) ≤ cost k := by
    have h : 1 ≤ ((k:ℝ)+2)/((k:ℝ)+1) := by
      field_simp
      linarith
    rw [← Real.log_div (by positivity) (by positivity)]
    apply (log_secant _ h).trans_eq
    unfold cost
    field_simp
    ring
  have change_C (n k : ℕ) (hk : k < n) :
      logC n (k+1) - logC n k =
        Real.log ((n:ℝ)-k)-Real.log ((k:ℝ)+1) := by
    have h : ((n.choose (k+1)):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
      have he := Nat.cast_inj (R:=ℝ) |>.mpr (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using he
    have ha : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hb : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk.le
    have hc : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
    have e := congrArg Real.log h
    rw [Real.log_mul ha.ne' (by positivity),Real.log_mul hb.ne' hc.ne'] at e
    unfold logC
    linarith only [e]
  have second_diff (n k : ℕ) (hk : k ≤ n) :
      -(cost k + cost (n-k)) ≤
        logC (n+2) (k+2)-2*logC (n+2) (k+1)+logC (n+2) k := by
    have h₀ := change_C (n+2) k (by omega)
    have h₁ := change_C (n+2) (k+1) (by omega)
    have h₂ := cost_inc (n-k)
    rw [Nat.cast_sub hk] at h₂
    push_cast at h₀ h₁
    rw [show (n:ℝ)+2-k=n-k+2 by ring] at h₀
    rw [show (n:ℝ)+2-(k+1)=n-k+1 by ring,show (k:ℝ)+1+1=k+2 by ring] at h₁
    linarith only [h₀,h₁,h₂,cost_inc k]
  have bern_cost (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      -((n:ℝ)+2)*((n:ℝ)+1)*(bern n cost p + bern n cost (1-p)) ≤
        deriv (deriv (bern (n+2) (logC (n+2)))) p := by
    rw [bern_second,← bern_reflect n cost p]
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
    have hp₀ := hp.1
    rw [neg_mul,neg_mul,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold bern
    rw [← sum_add_distrib,← sum_neg_distrib]
    refine sum_le_sum ?_
    intro k hk
    rw [← mul_add,← mul_neg]
    exact mul_le_mul_of_nonneg_left (second_diff _ _ (Nat.le_of_lt_succ (mem_range.mp hk)))
      (by positivity)
  have cost_expected (n : ℕ) (p : ℝ) :
      ((n:ℝ)+2)*((n:ℝ)+1)*p^2*bern n cost p =
        ((n:ℝ)+2)*p*(1-(1-p)^(n+1)) -
         (1-(1-p)^(n+1)*(1+((n:ℝ)+1)*p))/2 := by
    have e : bern n cost p = bern n (fun k => 1/((k:ℝ)+1)) p -
        1/2 * bern n (fun k => 1/(((k:ℝ)+1)*(k+2))) p := by
      unfold bern cost
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro k _
      dsimp only
      ring
    rw [e]
    linear_combination ((n:ℝ)+2)*p*bern_recip n p - (1/2)*bern_recip2 n p

  -- Keep the boundary masses in the inverse moment formulas.
  have combined_cost (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      varp p * (((n:ℝ)+2)*((n:ℝ)+1)*(bern n cost p + bern n cost (1-p))) ≤ (n:ℝ)+1-((n:ℝ)+1)/2^(n+2) := by
    have h₁ := cost_expected n p
    have h₂ := cost_expected n (1-p)
    rw [sub_sub_cancel] at h₂
    have h₃ := power_remainder n p hp
    rw [show n+3=n+1+2 by omega,pow_add,pow_add p] at h₃
    apply le_of_mul_le_mul_left _ (show 0 < 2*varp p from mul_pos (by norm_num) (vp hp))
    unfold varp
    linear_combination 2*(1-p)^2*h₁+2*p^2*h₂+h₃
  have bern_curvature (m : ℕ) (hm : 0 < m) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      1+((m:ℝ)-1)/2^m-(m:ℝ) ≤ varp p * deriv (deriv (bern m (logC m))) p := by
    match m with
    | 0 => omega
    | 1 =>
      have he : bern 1 (logC 1) = (fun _ => 0) := by
        funext t
        rw [bern_succ]
        simp [bern,logC]
      simp [he]
    | n+2 =>
      have h := mul_le_mul_of_nonneg_left (bern_cost n p hp) (vp hp).le
      push_cast
      linear_combination h + combined_cost n p hp
  exact bern_curvature M hM P hP

/-! ## Endpoint estimates -/

lemma log_increment (n r : ℝ) (hr : 0 ≤ r) (hn : r+2 ≤ n) :
    Real.log (r+2) - Real.log (r+1) + Real.log (n-r) - Real.log (n-r-1)
      ≤ 7/10 + 1/(n-1) := by
  have hp : 0 < n := by linarith
  have ha : 0 < n-r := by linarith
  have hb : 0 < n-r-1 := by linarith
  have hc : 0 < n-1 := by linarith
  have he : ((r+2)/(r+1))*(n-r)/(n-r-1) ≤ 2*(n/(n-1)) := by
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hr (show 0 ≤ n+1 by linarith))
      (show 0 ≤ n-r-2 by linarith)]
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_div (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',
    Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)] at hl
  have he' : n/(n-1) = 1+1/(n-1) := by field_simp; ring
  have hu := Real.log_le_sub_one_of_pos (div_pos hp hc)
  rw [he'] at hu hl
  linarith only [hl,hu,Real.log_two_lt_d9]

lemma log_ratio (n : ℝ) (r : ℕ) (hn : (r:ℝ)+1 ≤ n) :
    Real.log n + Real.log ((r:ℝ)+1) - Real.log (n-r) ≤
      (r:ℝ) * (7/10 + 1/(n-1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast at hn ⊢
    have he := log_increment n r (by positivity) (by linarith)
    rw [show n-((r:ℝ)+1)=n-r-1 by ring,show (r:ℝ)+1+1=r+2 by ring]
    linarith [ih (by linarith)]

lemma cubic (m : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    1-(m:ℝ)*p + m*(m-1:ℝ)*p^2/2 - m*(m-1:ℝ)*(m-2:ℝ)*p^3/6 ≤ (1-p)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp.2.le)
    have he : 0 ≤ (m:ℝ)*(m-1)*(m-2)*p^4 := by
      by_cases h : 2 ≤ m
      · have h₂ : (2:ℝ) ≤ m := by exact_mod_cast h
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (show (0:ℝ) ≤ m-1 by linarith)) (by linarith)) (by positivity)
      · interval_cases m <;> norm_num
    rw [pow_succ (1-p) m]
    push_cast
    linarith only [he,hu]

lemma numeric_one (x y p : ℝ) (hx : 0 ≤ x) (hp : 0 < p)
    (he : x+p=y) (hy : y ≤ 293/500) :
    (7/10*x+p)*(1-p)^2 + x^2*(1-y/2) <
      (1-y+2/5*x*y)*(1+2/5*x) := by
  have hxy : x ≤ y := by linarith
  have h₁ : 0 ≤ (7/10*x+p) := by linarith
  have h₂ : 0 ≤ x^2*y := by exact mul_nonneg (sq_nonneg _) (by linarith)
  by_cases h : y < 1/2
  · have e : (1-p)^2 ≤ 1 := by nlinarith
    have hu := mul_le_mul_of_nonneg_left e h₁
    have hf := mul_le_mul_of_nonneg_left (show x ≤ 1/2 by linarith) hx
    linarith only [hu,h₂,hf,he,h,hx]
  have hm : 1/2 ≤ y := le_of_not_gt h
  have he' : (7/10*x+p)*(1-p)^2 ≤ 7/10*y := by
    have hu : (1-p)^2 ≤ 1-p := by nlinarith
    have hf := mul_le_mul_of_nonneg_left hu h₁
    have hc : 3/10 ≤ 7/10*x+p := by linarith
    linarith only [he,hf,mul_le_mul_of_nonneg_right hc hp.le]
  have h₃ : y*(1-y/2) ≤ 83/200 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2-y-293/500 by linarith)]
  have h₄ : x^2*(1-y/2) ≤ 83/200*x := by
    have hu := mul_le_mul_of_nonneg_left hxy hx
    have hf := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1-y/2 by linarith)
    linarith only [hf,mul_le_mul_of_nonneg_right h₃ hx]
  have h₅ := mul_le_mul_of_nonneg_left hm (sq_nonneg x)
  linarith only [he',h₄,h₅,hy,sq_nonneg (x-3/32)]

lemma numeric_two (x y p v : ℝ) (hx : 0 ≤ x) (hp : 0 < p)
    (he : x+p=y) (hy : y ≤ 293/500) (hv : 1-y+2/5*x*y ≤ v) :
    let z := 1+x/2
    v*(z^2*(1-v)-2*z*y) + y*(7/10*x+p)*(1-p)^2 + y*x^2*(1-y/2) < 0 := by
  intro z
  have hp' : 0 < y := by linarith
  have hv' : 0 < v := by nlinarith
  have hz : z^2*(1-v)-2*z*y ≤ -y*(1+2/5*x) := by
    have ha := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
    have hb : 0 ≤ 3/20*x^2*y + 1/10*x^3*y := by positivity
    unfold z at *
    linarith only [ha,hb]
  have hu := mul_le_mul_of_nonneg_left hz hv'.le
  have hf := mul_le_mul_of_nonneg_right hv (show 0 ≤ y*(1+2/5*x) by positivity)
  have hn := mul_lt_mul_of_pos_left (numeric_one x y p hx hp he hy) hp'
  linarith only [hu,hf,hn]

lemma num_pow (m : ℕ) (p : ℝ) (hm : 0 < m) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hy : (m:ℝ)*p ≤ 293/500) :
    1-m*p+2/5*((m:ℝ)-1)*p*(m*p) ≤ (1-p)^m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp' := hp.1
  have he : 0 ≤ (m:ℝ)*(m-1)*p^2 := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm')) (sq_nonneg p)
  have hh := mul_nonneg he (show 0 ≤ 3/5-((m:ℝ)-2)*p by linarith)
  linarith only [cubic m p hp,hh]

lemma threshold (y : ℝ) (hy : y ≤ 2-Real.sqrt 2) :
    y ≤ 293/500 ∧ 0 ≤ 2-4*y+y^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have hn := Real.sqrt_nonneg 2
  have hr : (707:ℝ)/500 ≤ Real.sqrt 2 := by nlinarith
  constructor
  · linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2+Real.sqrt 2-y by linarith)]

/-! ## Logarithmic cost and variance after grouping by the sum -/

lemma log_hyp (x : ℝ) (hx : 0 ≤ x) : Real.log (1+x^2) ≤ x := by
  let g := fun t : ℝ => t - Real.log (1+t^2)
  have hd (t : ℝ) : HasDerivAt g ((t-1)^2/(1+t^2)) t := by
    have h : 0 < 1+t^2 := by positivity
    refine ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).pow 2).const_add 1).log h.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      positivity
  have h := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx
  simpa [g,sub_nonneg] using h

lemma log_bound {P f A R : ℝ} (hf : 0 < f) (ha : 0 < A) (hr : 0 ≤ R)
    (he : A * f ≤ P) (h : f * (P - A * f) ≤ A * R^2) :
    0 ≤ f * (Real.log P - Real.log f - Real.log A) ∧
      f * (Real.log P - Real.log f - Real.log A) ≤ R := by
  have hp := (mul_pos ha hf).trans_le he
  rw [sub_sub,← Real.log_mul hf.ne' ha.ne',mul_comm f A,← Real.log_div hp.ne' (mul_pos ha hf).ne']
  refine ⟨mul_nonneg hf.le (Real.log_nonneg ((one_le_div (mul_pos ha hf)).mpr he)),?_⟩
  have hu : P/(A*f) ≤ 1 + (R/f)^2 := by
    field_simp
    linarith only [h]
  rw [← le_div_iff₀' hf]
  exact (Real.log_le_log (by positivity) hu).trans (log_hyp _ (by positivity))

lemma pair_bound {P f g A B R : ℝ} (hf : 0 < f) (hg : 0 < g)
    (ha : 0 < A) (hb : 0 < B) (hr : 0 ≤ R)
    (he : A*f + B*g ≤ P) (h : f*g ≤ A*B*(4*R)^2) :
    f*g/(2*P) ≤ R := by
  have hp := (add_pos (mul_pos ha hf) (mul_pos hb hg)).trans_le he
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 2 by norm_num)) hr)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linear_combination f*g*h + 4*R^2*sq_nonneg (A*f-B*g)

lemma spread_id {ι : Type} (T : Finset ι) (f g : ι → ℝ) (h : 0 < ∑ t ∈ T, f t) :
    (∑ t ∈ T, f t * (g t)^2) - (∑ t ∈ T, f t*g t)^2 / (∑ t ∈ T, f t) =
      ∑ t ∈ T, ∑ u ∈ T, (f t*f u/(2*∑ i ∈ T, f i))*(g t-g u)^2 := by
  let P := ∑ i ∈ T, f i
  let A := ∑ i ∈ T, f i*g i
  let B := ∑ i ∈ T, f i*(g i)^2
  have he (t u : ι) : (f t*f u/(2*P))*(g t-g u)^2 =
      (f u*(f t*(g t)^2) + f t*(f u*(g u)^2) - (2*(f t*g t))*(f u*g u))/(2*P) := by
    ring
  change B-A^2/P = ∑ t ∈ T, ∑ u ∈ T, (f t*f u/(2*P))*(g t-g u)^2
  simp only [he,← sum_div,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  change B-A^2/P = (P*B+P*B-2*A*A)/(2*P)
  have hp : 0 < P := h
  field_simp
  ring

lemma choose_double (k a b : ℕ) :
    (k+a+b).choose k ≤ (k+a).choose k * (k+b).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ := Nat.choose_mul_succ_eq (k+a+b) k
    have h₂ := Nat.choose_mul_succ_eq (k+b) k
    rw [show k+a+b+1-k=a+b+1 by omega] at h₁
    rw [show k+b+1-k=b+1 by omega] at h₂
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+b+1)*(b+1) by positivity)
    rw [show k+a+b.succ=k+a+b+1 by omega,show k+b.succ=k+b+1 by omega]
    calc
      _ = (k+a+b).choose k * ((k+a+b+1)*(b+1)) := by
        rw [← mul_assoc,← h₁]; ring
      _ ≤ ((k+a).choose k * (k+b).choose k) * ((k+b+1)*(a+b+1)) :=
        Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by
        rw [mul_assoc ((k+a).choose k),← mul_assoc ((k+b).choose k),h₂]
        ring

lemma choose_overlap (n k r : ℕ) (h : k+r ≤ n) :
    n.choose k * n.choose (k+r) ≤ n.choose r * ((n-r).choose k)^2 := by
  have he := Nat.choose_mul (n:=n) (k:=k+r) (s:=r) (by omega)
  rw [Nat.add_sub_cancel] at he
  have hu := choose_double k r (n-r-k)
  rw [show k+r+(n-r-k)=n by omega,show k+(n-r-k)=n-r by omega,
    ← Nat.choose_symm (show k ≤ k+r by omega),show k+r-k=r by omega] at hu
  calc
    _ ≤ ((k+r).choose r * (n-r).choose k) * n.choose (k+r) := Nat.mul_le_mul_right _ hu
    _ = _ := by
      rw [mul_comm _ (n.choose (k+r)),← mul_assoc,he]
      ring

lemma overlap_charge {a b f g m v z : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    (h : a*f*(b*g) ≤ m*v^n*z^2) (hr : v^n ≤ (4*v/2^n)^2) :
    f*g ≤ a*b*(4*v*(Real.sqrt m/2^n*z/(a*b)))^2 := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  rw [mul_mul_mul_comm _ _ f]
  apply h.trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hm) (sq_nonneg _)).trans_eq ?_
  simp only [mul_pow,div_pow,Real.sq_sqrt hm]
  field_simp

lemma curve_lower (n k p : ℝ) (hn : 1 ≤ n) :
    -n/4 ≤ k*(k-1) - 2*k*(n-1)*p + n*(n-1)*p^2 := by
  linarith only [sq_nonneg (k-1/2-(n-1)*p),mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (p-1/2))]

lemma combine_cost {m f c v r n P : ℝ} (hm : 0 ≤ m) (hc : -m/4 ≤ c)
    (h₁ : 0 ≤ f*(Real.log P - Real.log f - Real.log n))
    (h₂ : f*(Real.log P - Real.log f - Real.log n) ≤ 4*v*r) :
    f*c*(Real.log f+1) + f*c*Real.log n - v*(m*r) ≤ f*c*(Real.log P+1) := by
  linear_combination mul_le_mul_of_nonneg_right hc h₁ + m/4*h₂

lemma charge_term {a b r R : ℝ} (v : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (h : b*r ≤ R) :
    a*b*(v*r)^2 ≤ a*(v^2*R)*r := by
  linear_combination a*v^2*r*h

lemma charge_total (a v R : ℝ) : a*(v^2*R)*R = a*(v*R)^2 := by ring

lemma spread_cancel (a b c d v f : ℝ) (hv : 0 < v) (hf : 0 < f) :
    (-(a/v^2)*b + -(c/v)*(c/v/f))*v^2 + a*b + d = d-c^2/f := by
  field_simp
  ring

lemma overlap_power {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (h : 2 ≤ n) :
    ((p*(1-p)))^n ≤ (4*(p*(1-p))/2^n)^2 := by
  have hv : 0 < (p*(1-p)) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hx : (p*(1-p)) ≤ 1/4 := by nlinarith [sq_nonneg (2*p-1)]
  have hr : n=n-2+2 := by omega
  calc
    _ = ((p*(1-p)))^(n-2)*((p*(1-p)))^2 := by rw [← pow_add,← hr]
    _ ≤ (1/4)^(n-2)*((p*(1-p)))^2 := by gcongr
    _ = _ := by
      conv => rhs; rw [hr,pow_add]
      rw [div_pow,one_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul,pow_mul' (2:ℝ)]
      field_simp

open scoped Classical

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 3000 in
theorem weighted_bounds {U I : Finset ℕ} {W : ℕ → ℕ} {P : ℝ}
    (hP : P ∈ Set.Ioo (0:ℝ) 1) (hW : ∀ i ∈ U, 0 < W i)
    (hI : ∀ T ∈ U.powerset, T.sum W ∈ I) (hU : 0 < U.card) :
    let S := fun p : ℝ => ∑ j ∈ I,
      let a := ∑ T ∈ U.powerset with T.sum W = j, p^T.card * (1-p)^(U.card-T.card); -a * Real.log a
    let J := U.image W
    let a := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => W i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum W = T.sum W ∧ ∀ j, a V j = a T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum W = T.sum W)) \ F T
    let L := D.image fun z j => (a z.1 j - a z.2 j, a z.2 j - a z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((a U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    ((U.card:ℝ)*P ≤ 2-Real.sqrt 2 → deriv (deriv S) P < 0) ∧
      deriv (deriv S) P * (P*(1-P)) ≤ C - (∑ j ∈ J, (1+(((a U j):ℝ)-1)/2^(a U j))) := by
  intro S J a F D L C
  classical

  -- Track all labeled subsets with the same multiplicities of each weight.
  let bin (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) : Finset ℕ := s.filter (fun i => w i = j)
  let family (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) : Finset (Finset ℕ) :=
    s.powerset.filter fun u => u.card = t.card ∧ u.sum w = t.sum w ∧
      ∀ j, (bin u w j).card = (bin t w j).card

  -- Labeled probabilities, grouping by sum, and the scaled derivatives.
  let atom (s t : Finset ℕ) (p : ℝ) := p^t.card * (1-p)^(s.card-t.card)
  let falling (t : Finset ℕ) : ℝ := (t.card : ℝ) * (t.card-1)
  let fiber (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) :=
    s.powerset.filter (fun t => t.sum w = j)
  let law (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (p : ℝ) :=
    ∑ t ∈ fiber s w j, atom s t p
  let expect (s : Finset ℕ) (f : Finset ℕ → ℝ) (p : ℝ) :=
    ∑ t ∈ s.powerset, atom s t p * f t
  let score (s t : Finset ℕ) (p : ℝ) : ℝ := t.card - s.card*p
  let curv (s t : Finset ℕ) (p : ℝ) : ℝ :=
    falling t - 2*t.card*(s.card-1)*p + falling s * p^2
  let varp (p : ℝ) := p*(1-p)
  let firstSum (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (p : ℝ) :=
    ∑ t ∈ fiber s w j, atom s t p * score s t p
  let secondSum (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (p : ℝ) :=
    ∑ t ∈ fiber s w j, atom s t p * curv s t p
  let term (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (p : ℝ) :=
    -law s w j p * Real.log (law s w j p)
  let H (s : Finset ℕ) (w : ℕ → ℕ) (B : Finset ℕ) (p : ℝ) :=
    ∑ j ∈ B, term s w j p
  let residual (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) :=
    Real.log (law s w (t.sum w) p) - Real.log (atom s t p) -
      ∑ i ∈ t, Real.log (bin s w (w i)).card
  let pairPenalty (s : Finset ℕ) (w : ℕ → ℕ) (i j : ℕ) : ℝ :=
    if w j = w i ∧ j ≠ i then (7/10 + 1/((bin s w (w i)).card-1:ℝ))/2 else 0
  let penalty (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) : ℝ :=
    ∑ i ∈ t, ∑ j ∈ t, pairPenalty s w i j
  let bern (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :=
    ∑ k ∈ range (n+1), (n.choose k : ℝ)*p^k*(1-p)^(n-k)*g k
  let logC (n k : ℕ) : ℝ := Real.log (n.choose k : ℝ)
  let other (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) :=
    fiber s w (t.sum w) \ family s w t
  let pmf (n k : ℕ) (p : ℝ) : ℝ :=
    (n.choose k : ℝ)*p^k*(1-p)^(n-k)
  let diffs (w : ℕ → ℕ) (t u : Finset ℕ) (j : ℕ) : ℕ × ℕ :=
    ((bin t w j).card - (bin u w j).card,(bin u w j).card - (bin t w j).card)
  let spanD (r : ℕ → ℕ × ℕ) (j : ℕ) : ℕ := (r j).1 + (r j).2
  let orderD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℕ :=
    ∑ j ∈ s.image w, spanD r j
  let skewD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℝ :=
    ∑ j ∈ s.image w, (((r j).1:ℝ)-(r j).2)
  let multD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℝ :=
    ∏ j ∈ s.image w, ((bin s w j).card.choose (spanD r j):ℝ)
  let common (w : ℕ → ℕ) (t u : Finset ℕ) (j : ℕ) :=
    min (bin t w j).card (bin u w j).card
  let remD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) (j : ℕ) :=
    (bin s w j).card - spanD r j
  let restD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) (c : ℕ → ℕ) (p : ℝ) :=
    ∏ j ∈ s.image w, pmf (remD s w r j) (c j) p
  let coeffD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :=
    Real.sqrt (multD s w r) / (2:ℝ)^(orderD s w r)
  let fee (s : Finset ℕ) (w : ℕ → ℕ) (t u : Finset ℕ) (p : ℝ) :=
    coeffD s w (diffs w t u) * restD s w (diffs w t u) (common w t u) p /
      (((family s w t).card:ℝ) * (family s w u).card)
  let lossK (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) :=
    ∑ u ∈ other s w t, fee s w t u p * ((t.card:ℝ)-u.card)^2
  let collision (s : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) : ℝ :=
    ∑ t ∈ s.powerset, ∑ u ∈ other s w t,
      fee s w t u p * ((s.card:ℝ) + ((t.card:ℝ)-u.card)^2)
  let allD (s : Finset ℕ) (w : ℕ → ℕ) :=
    s.powerset.sigma (fun t => other s w t)
  let keyD (w : ℕ → ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) :=
    diffs w z.1 z.2
  let midD (s : Finset ℕ) (w : ℕ → ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) (j : s.image w) :=
    common w z.1 z.2 j
  let statesD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :=
    Fintype.piFinset (fun j : s.image w => range (remD s w r j + 1))
  let probD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) (c : s.image w → ℕ) (p : ℝ) :=
    ∏ j : s.image w, pmf (remD s w r j) (c j) p
  let budget (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :=
    coeffD s w r * ((s.card:ℝ) + (skewD s w r)^2)
  let debit (s : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) (z : Σ _ : Finset ℕ, Finset ℕ) :=
    fee s w z.1 z.2 p * ((s.card:ℝ) + ((z.1.card:ℝ)-z.2.card)^2)
  let budgetAll (s : Finset ℕ) (w : ℕ → ℕ) :=
    ∑ r ∈ (allD s w).image (keyD w), budget s w r
  have atom_def (s t : Finset ℕ) (p : ℝ) : atom s t p = p^t.card * (1-p)^(s.card-t.card) := rfl
  have score_def (s t : Finset ℕ) (p : ℝ) : score s t p = t.card - s.card*p := rfl
  have secondSum_def (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (p : ℝ) : secondSum s w j p = ∑ t ∈ fiber s w j, atom s t p * curv s t p := rfl
  have residual_def (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) : residual s w t p = Real.log (law s w (t.sum w) p) - Real.log (atom s t p) -
      ∑ i ∈ t, Real.log (bin s w (w i)).card := rfl
  have fee_def (s : Finset ℕ) (w : ℕ → ℕ) (t u : Finset ℕ) (p : ℝ) : fee s w t u p = coeffD s w (diffs w t u) * restD s w (diffs w t u) (common w t u) p /
      (((family s w t).card:ℝ) * (family s w u).card) := rfl
  have lossK_def (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) : lossK s w t p = ∑ u ∈ other s w t, fee s w t u p * ((t.card:ℝ)-u.card)^2 := rfl
  have collision_def (s : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) : collision s w p = ∑ t ∈ s.powerset, ∑ u ∈ other s w t,
      fee s w t u p * ((s.card:ℝ) + ((t.card:ℝ)-u.card)^2) := rfl
  have keyD_def (w : ℕ → ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) : keyD w z = diffs w z.1 z.2 := rfl
  have budget_def (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : budget s w r = coeffD s w r * ((s.card:ℝ) + (skewD s w r)^2) := rfl
  have debit_def (s : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) (z : Σ _ : Finset ℕ, Finset ℕ) : debit s w p z = fee s w z.1 z.2 p * ((s.card:ℝ) + ((z.1.card:ℝ)-z.2.card)^2) := rfl
  have bin_pos {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (w : ℕ → ℕ) : 0 < (bin s w (w i)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have bin_insert {t : Finset ℕ} {i : ℕ} (ht : i ∉ t) (w : ℕ → ℕ) (j : ℕ) :
      (bin (insert i t) w j).card = (bin t w j).card + if w i = j then 1 else 0 := by
    simp only [bin,filter_insert]
    split <;> simp [ht]
  have family_mem {s t : Finset ℕ} {w : ℕ → ℕ} {u : Finset ℕ} :
      u ∈ family s w t ↔ u ⊆ s ∧ u.card = t.card ∧ u.sum w = t.sum w ∧
        ∀ j, (bin u w j).card = (bin t w j).card := by
    classical
    simp only [family,mem_filter,mem_powerset]
  have atom_pos {p : ℝ} (s t : Finset ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < atom s t p := by
    have ha := hp.1
    have hb : 0 < 1-p := sub_pos.mpr hp.2
    unfold atom
    positivity
  have fiber_mem {s t : Finset ℕ} {w : ℕ → ℕ} {j : ℕ} : t ∈ fiber s w j ↔ t ⊆ s ∧ t.sum w = j := by
    simp only [fiber,mem_filter,mem_powerset]
  have law_ge {s t : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      atom s t p ≤ law s w (t.sum w) p := single_le_sum (f:=fun t => atom s t p) (fun _ _ => (atom_pos _ _ hp).le)
      (fiber_mem.mpr ⟨ht,rfl⟩)
  have law_pos {s t : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      0 < law s w (t.sum w) p := (atom_pos _ _ hp).trans_le (law_ge ht w hp)

  -- First and second factorial moments of the selected subset.
  have split {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (p : ℝ) (f : Finset ℕ → ℝ) :
      expect (insert i s) f p = (1-p)*expect s f p +
        p*expect s (fun t => f (insert i t)) p := by
    unfold expect
    rw [sum_powerset_insert hi,mul_sum,mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro t ht
      have h := card_le_card (mem_powerset.mp ht)
      rw [atom_def,atom_def,card_insert_of_notMem hi,show s.card+1-t.card = s.card-t.card+1 by omega,pow_succ]
      ring
    · refine sum_congr rfl ?_
      intro t ht
      have it : i ∉ t := fun h => hi (mem_powerset.mp ht h)
      rw [atom_def,atom_def,card_insert_of_notMem hi,card_insert_of_notMem it,pow_succ,Nat.succ_sub_succ_eq_sub]
      ring
  have total (s : Finset ℕ) (p : ℝ) : (∑ t ∈ s.powerset, atom s t p) = 1 := by
    suffices expect s (fun _ => 1) p = 1 by simpa [expect] using this
    induction s using Finset.induction_on with
    | empty => simp [expect,atom]
    | insert i s hi ih =>
      rw [split hi,ih]
      ring
  have marked (s : Finset ℕ) (f : ℕ → ℝ) (p : ℝ) :
      expect s (fun t => ∑ i ∈ t, f i) p = p * (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp [expect]
    | insert i s hi ih =>
      rw [split hi,ih,sum_insert hi]
      have he : expect s (fun t => ∑ j ∈ insert i t, f j) p =
          f i + expect s (fun t => ∑ j ∈ t, f j) p := by
        unfold expect
        rw [← one_mul (f i),← total s p,sum_mul,← sum_add_distrib]
        refine sum_congr rfl ?_
        intro t ht
        dsimp only
        rw [sum_insert (show i ∉ t from fun h => hi (mem_powerset.mp ht h))]
        ring
      rw [he,ih]
      ring
  have first (s : Finset ℕ) (p : ℝ) :
      expect s (fun t => t.card) p = s.card * p := by
    simpa [mul_comm] using marked s (fun _ => 1) p
  have factorialMoment (s : Finset ℕ) (p : ℝ) :
      expect s falling p = falling s * p^2 := by
    induction s using Finset.induction_on with
    | empty => simp [expect,falling]
    | insert i s hi ih =>
      have he : expect s (fun t => falling (insert i t)) p = expect s falling p +
          2*expect s (fun t => t.card) p := by
        unfold expect
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl ?_
        intro t ht
        simp only [falling,card_insert_of_notMem (show i ∉ t from fun h => hi (mem_powerset.mp ht h))]
        push_cast
        ring
      rw [split hi,he,ih,first]
      simp only [falling,card_insert_of_notMem hi]
      push_cast
      ring
  have vacuum {s : Finset ℕ} {w : ℕ → ℕ} (hw : ∀ i ∈ s, 0 < w i) :
      fiber s w 0 = {∅} := by
    ext t
    rw [fiber_mem,mem_singleton]
    constructor
    · rintro ⟨hs,he⟩
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      exact (lt_of_lt_of_le (hw i (hs hi)) (single_le_sum (f:=w) (fun j _ => Nat.zero_le _) hi)).ne he.symm
    · rintro rfl
      simp
  have vp {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < varp p := mul_pos hp.1 (sub_pos.mpr hp.2)

  -- First and second derivatives of the labeled atoms.
  have pow_sub (n : ℕ) (x : ℝ) :
      (n:ℝ) * x^(n-1) * x = n * x^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  have atom_deriv {s t : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (atom s t) (atom s t p * score s t p / varp p) p := by
    have a := (hasDerivAt_id' p).pow t.card
    have b := ((hasDerivAt_id' p).const_sub 1).pow (s.card-t.card)
    refine (a.mul b).congr_deriv ?_
    rw [eq_div_iff (vp hp).ne']
    unfold atom score varp
    simp only [mul_one,Pi.pow_apply]
    have h₁ := pow_sub t.card p
    have h₂ := pow_sub (s.card-t.card) (1-p)
    rw [Nat.cast_sub (card_le_card ht)] at h₂ ⊢
    linear_combination ((1-p)^(s.card-t.card)*(1-p)) * h₁ - (p ^ t.card*p) * h₂
  have atom_second {s t : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (deriv (atom s t)) (atom s t p * curv s t p / varp p ^ 2) p := by
    have d : HasDerivAt (score s t) (-((s.card:ℝ)*1)) p :=
      ((hasDerivAt_id' p).const_mul (s.card:ℝ)).const_sub (t.card:ℝ)
    have e : HasDerivAt varp (1*(1-p)+p*(-1)) p :=
      (hasDerivAt_id' p).mul ((hasDerivAt_id' p).const_sub 1)
    refine ((((atom_deriv ht hp).mul d).div e (vp hp).ne').congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [div_mul_eq_mul_div]
      have hv := (vp hp).ne'
      field_simp
      simp only [Pi.mul_apply]
      unfold varp score curv falling
      ring
    · filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (atom_deriv ht hx).deriv
  have second_sum {p : ℝ} {ι : Type} {B : Finset ι} (g : ι → ℝ → ℝ)
      (h₁ : ∀ i ∈ B, ∀ x ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (g i) x)
      (h₂ : ∀ i ∈ B, DifferentiableAt ℝ (deriv (g i)) p)
      (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      deriv (deriv (fun x => ∑ i ∈ B, g i x)) p = ∑ i ∈ B, deriv (deriv (g i)) p := by
    refine ((HasDerivAt.fun_sum (fun i hi => (h₂ i hi).hasDerivAt)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact (HasDerivAt.fun_sum (fun i hi => (h₁ i hi x hx).hasDerivAt)).deriv
  have expect_second {p : ℝ} (s : Finset ℕ) (f : Finset ℕ → ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      (∑ t ∈ s.powerset, atom s t p * curv s t p * f t) =
        deriv (deriv (expect s f)) p * varp p ^ 2 := by
    let g t (x : ℝ) := atom s t x * f t
    have g₁ (t) (ht : t ∈ s.powerset) (x) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
        DifferentiableAt ℝ (g t) x :=
      ((atom_deriv (mem_powerset.mp ht) hx).mul_const (f t)).differentiableAt
    have g₂ (t) (ht : t ∈ s.powerset) :
        HasDerivAt (deriv (g t)) (atom s t p * curv s t p / varp p ^ 2 * f t) p := by
      refine ((atom_second (mem_powerset.mp ht) hp).mul_const (f t)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (((atom_deriv (mem_powerset.mp ht) hx).differentiableAt.hasDerivAt).mul_const (f t)).deriv
    change _ = deriv (deriv (fun x => ∑ t ∈ s.powerset, g t x)) p * _
    rw [second_sum g g₁ (fun t ht => (g₂ t ht).differentiableAt) hp,sum_mul]
    refine sum_congr rfl ?_
    intro t ht
    rw [(g₂ t ht).deriv]
    have hv := (vp hp).ne'
    field_simp
  have zero_expect {p : ℝ} (s : Finset ℕ) (c : ℝ) (f : ℕ → ℝ)
      (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      ∑ t ∈ s.powerset, atom s t p * curv s t p * (c + ∑ i ∈ t, f i) = 0 := by
    have he : expect s (fun t => c + ∑ i ∈ t, f i) =
        (fun x : ℝ => c + x*(∑ i ∈ s, f i)) := by
      funext x
      rw [← marked s f]
      simp only [expect,mul_add,sum_add_distrib,← sum_mul,total,one_mul]
    rw [expect_second s (fun t => c + ∑ i ∈ t, f i) hp,he]
    have d : deriv (fun x : ℝ => c + x*(∑ i ∈ s, f i)) = (fun _ => 1*(∑ i ∈ s, f i)) :=
      funext fun x => (((hasDerivAt_id' x).mul_const _).const_add _).deriv
    simp [d]

  -- Differentiate the entropy after grouping, including empty fibers.
  have d_law {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (law s w j) (firstSum s w j p / varp p) p := by
    unfold firstSum
    rw [sum_div]
    exact HasDerivAt.fun_sum (fun t ht => atom_deriv (fiber_mem.mp ht).1 hp)
  have d2_law {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (deriv (law s w j)) (secondSum s w j p / varp p ^ 2) p := by
    unfold secondSum
    rw [sum_div]
    refine (HasDerivAt.fun_sum (fun t ht => atom_second (fiber_mem.mp ht).1 hp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact (HasDerivAt.fun_sum (fun t ht =>
      (atom_deriv (fiber_mem.mp ht).1 hx).differentiableAt.hasDerivAt)).deriv
  have d_term {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} {j : ℕ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : (fiber s w j).Nonempty) :
      HasDerivAt (term s w j)
        (-deriv (law s w j) p * (Real.log (law s w j p)+1)) p := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨hs,rfl⟩ := fiber_mem.mp ht
    have h₁ := (d_law s w (t.sum w) hp).differentiableAt.hasDerivAt
    have pos := (law_pos hs w hp).ne'
    refine (h₁.neg.mul (h₁.log pos)).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have d2_term {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} {j : ℕ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : (fiber s w j).Nonempty) :
      HasDerivAt (deriv (term s w j))
        (-(secondSum s w j p / varp p ^ 2) * (Real.log (law s w j p)+1) +
          -(firstSum s w j p / varp p) * (firstSum s w j p / varp p / law s w j p)) p := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨hs,rfl⟩ := fiber_mem.mp ht
    have d := d_law s w (t.sum w) hp
    refine (((d2_law s w (t.sum w) hp).neg.mul ((d.log (law_pos hs w hp).ne').add_const 1)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.neg_apply,d.deriv]
    · filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (d_term hx ⟨t,ht⟩).deriv
  have term_smooth {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ (term s w j) p ∧ DifferentiableAt ℝ (deriv (term s w j)) p := by
    by_cases h : (fiber s w j).Nonempty
    · exact ⟨(d_term hp h).differentiableAt,(d2_term hp h).differentiableAt⟩
    · have hh : term s w j = fun _ => 0 := by
        funext x
        simp [term,law,not_nonempty_iff_eq_empty.mp h]
      simp [hh]
  have term_bound {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : ℝ) :
      deriv (deriv (term s w j)) p * varp p ^ 2 +
        secondSum s w j p * (Real.log (law s w j p)+1) ≤
        2*b*firstSum s w j p + b^2*law s w j p := by
    by_cases h : (fiber s w j).Nonempty
    · rw [(d2_term hp h).deriv]
      obtain ⟨t,ht⟩ := h
      obtain ⟨hs,rfl⟩ := fiber_mem.mp ht
      have hv := vp hp
      have hl := law_pos hs w hp
      field_simp
      nlinarith only [sq_nonneg (firstSum s w (t.sum w) p + b * law s w (t.sum w) p)]
    · have hh : term s w j = fun _ => 0 := by
        funext x
        simp [term,law,not_nonempty_iff_eq_empty.mp h]
      simp [hh,law,firstSum,secondSum,not_nonempty_iff_eq_empty.mp h]

  -- Subtract a quantity with affine expectation.
  have residual_eq {s t : Finset ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (ht : t ⊆ s) (w : ℕ → ℕ) :
      Real.log (law s w (t.sum w) p) + 1 = residual s w t p +
        (s.card * Real.log (1-p) + 1 +
          ∑ i ∈ t, (Real.log p - Real.log (1-p) + Real.log (bin s w (w i)).card)) := by
    have a := hp.1
    have b : 0 < 1-p := sub_pos.mpr hp.2
    rw [residual_def,atom_def,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_sub (card_le_card ht),sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  have residual_sum {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) :
      ∑ j ∈ B, secondSum s w j p * (Real.log (law s w j p)+1) =
        ∑ t ∈ s.powerset, atom s t p * curv s t p * residual s w t p := by
    calc
      _ = ∑ t ∈ s.powerset, atom s t p * curv s t p * (Real.log (law s w (t.sum w) p)+1) := by
        rw [← sum_fiberwise_of_maps_to (s:=s.powerset) (g:=fun t : Finset ℕ => t.sum w) hb]
        refine sum_congr rfl ?_
        intro j hj
        rw [secondSum_def,sum_mul]
        refine sum_congr rfl ?_
        intro t ht
        rw [(fiber_mem.mp ht).2]
      _ = _ := by
        have h := zero_expect s (s.card * Real.log (1-p) + 1)
          (fun i => Real.log p - Real.log (1-p) + Real.log (bin s w (w i)).card) hp
        rw [← add_zero (∑ t ∈ s.powerset, atom s t p * curv s t p * residual s w t p),
          ← h,← sum_add_distrib]
        refine sum_congr rfl ?_
        intro t ht
        rw [residual_eq hp (mem_powerset.mp ht),mul_add]
  have sum_firstSum {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (_hp : p ∈ Set.Ioo (0:ℝ) 1)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) :
      ∑ j ∈ B, firstSum s w j p = 0 := by
    unfold firstSum fiber
    rw [sum_fiberwise_of_maps_to hb]
    simp only [score,mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]
    exact sub_eq_zero.mpr (first s p)

  -- Test Fisher information with the indicator of the empty subset.
  have vacuum_bound {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) (z : ℝ) :
      let q := (1-p)^s.card
      deriv (deriv (H s w B)) p * varp p ^ 2 +
        (∑ t ∈ s.powerset, atom s t p * curv s t p * residual s w t p) ≤
        q * (z^2*(1-q) - 2*z*(s.card*p)) := by
    intro q
    let b := fun j : ℕ => if j = 0 then z*(1-q) else -z*q
    have h := sum_le_sum (s:=B) (fun j _ => term_bound s w j hp (b j))
    have e₀ : 0 ∈ B := by simpa using hb ∅ (mem_powerset.mpr (empty_subset s))
    have es : ∑ j ∈ B, law s w j p = 1 := by
      unfold law fiber
      rw [sum_fiberwise_of_maps_to hb,total]
    have ed : deriv (deriv (H s w B)) p = ∑ j ∈ B, deriv (deriv (term s w j)) p :=
      second_sum (term s w) (fun j _ _ ha => (term_smooth s w j ha).1)
        (fun j _ => (term_smooth s w j hp).2) hp
    rw [sum_add_distrib,← sum_mul,residual_sum hp hb,← ed] at h
    refine h.trans_eq ?_
    have ev : law s w 0 p = q := by simp [law,vacuum hw,atom,q]
    have eu : firstSum s w 0 p = q * (-(s.card*p)) := by
      simp [firstSum,vacuum hw,atom,q,score]
    have form (j : ℕ) : 2*b j*firstSum s w j p + b j^2*law s w j p =
        ((-2*z*q)*firstSum s w j p + (z*q)^2*law s w j p) +
        if j=0 then 2*z*firstSum s w 0 p + z^2*(1-2*q)*law s w 0 p else 0 := by
      by_cases hj : j=0
      · subst j; simp only [b,if_true]; ring
      · simp only [b,if_neg hj]; ring
    simp_rw [form]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_firstSum hp hb,es,eu,ev]
    simp [e₀]
    ring

  have family_pos {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) : 0 < (family s w t).card := card_pos.mpr ⟨t,family_mem.mpr ⟨ht,rfl,rfl,fun _ => rfl⟩⟩

  -- Insert a label and count the possible extensions in both directions.
  have countstep {t : Finset ℕ} {i : ℕ} (ht : i ∉ t) (s : Finset ℕ) (w : ℕ → ℕ) :
      ((bin s w (w i)).card-(bin t w (w i)).card) * (family s w t).card =
        ((bin t w (w i)).card+1) * (family s w (insert i t)).card := by
    let b := bin s w (w i)
    let F := family s w t
    let G := family s w (insert i t)
    let L := F.sigma (fun u => b \ u)
    let R := G.sigma (fun u => bin u w (w i))
    have ha (u : Finset ℕ) (hu : u ∈ F) :
        (b \ u).card = b.card - (bin t w (w i)).card := by
      obtain ⟨hs,_,_,hb⟩ := family_mem.mp hu
      have he : u ∩ b = bin u w (w i) := by
        ext j
        simp only [b,bin,mem_inter,mem_filter]
        exact ⟨fun H => ⟨H.1,H.2.2⟩,fun H => ⟨H.1,hs H.1,H.2⟩⟩
      have hn := card_sdiff_add_card_inter b u
      rw [inter_comm,he] at hn
      rw [hb] at hn
      omega
    have hLR : L.card = R.card := by
      apply le_antisymm
      · refine card_le_card_of_injOn (fun z : (Σ _ : Finset ℕ, ℕ) => ⟨insert z.2 z.1,z.2⟩) ?_ ?_
        · rintro ⟨u,j⟩ hu
          obtain ⟨hu,hj⟩ := mem_sigma.mp hu
          obtain ⟨hs,hc,hsum,hb⟩ := family_mem.mp hu
          obtain ⟨hj,hju⟩ := mem_sdiff.mp hj
          obtain ⟨hjs,hij⟩ := mem_filter.mp hj
          apply mem_sigma.mpr
          refine ⟨family_mem.mpr ⟨insert_subset hjs hs,?_,?_,?_⟩,mem_filter.mpr ⟨mem_insert_self ..,hij⟩⟩
          · simp only [card_insert_of_notMem hju,card_insert_of_notMem ht,hc]
          · simp only [sum_insert hju,sum_insert ht,hij,hsum]
          · intro d
            simp only [bin_insert hju,bin_insert ht,hb,hij]
        · rintro ⟨u,j⟩ hu ⟨v,k⟩ hv he
          have hj := (mem_sdiff.mp (mem_sigma.mp hu).2).2
          have hk := (mem_sdiff.mp (mem_sigma.mp hv).2).2
          have h₁ : j=k := congrArg (fun z : (Σ _ : Finset ℕ, ℕ) => z.2) he
          subst k
          have h₂ : insert j u = insert j v := congrArg Sigma.fst he
          have h₃ : u = v := by simpa [hj,hk] using congrArg (fun r : Finset ℕ => r.erase j) h₂
          subst v
          rfl
      · refine card_le_card_of_surjOn (fun z : (Σ _ : Finset ℕ, ℕ) => ⟨insert z.2 z.1,z.2⟩) ?_
        rintro ⟨u,j⟩ hu
        obtain ⟨hu,hj⟩ := mem_sigma.mp hu
        obtain ⟨hs,hc,hsum,hb⟩ := family_mem.mp hu
        obtain ⟨hju,hij⟩ := mem_filter.mp hj
        have h₁ : j ∉ u.erase j := notMem_erase j u
        have h₂ : insert j (u.erase j) = u := insert_erase hju
        refine ⟨⟨u.erase j,j⟩,mem_sigma.mpr ⟨family_mem.mpr
          ⟨(erase_subset _ _).trans hs,?_,?_,?_⟩,
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs hju,hij⟩,h₁⟩⟩,?_⟩
        · rw [← h₂,card_insert_of_notMem h₁,card_insert_of_notMem ht] at hc
          exact Nat.succ.inj hc
        · rw [← h₂,sum_insert h₁,sum_insert ht,hij] at hsum
          exact Nat.add_left_cancel hsum
        · intro d
          specialize hb d
          rw [← h₂,bin_insert h₁,bin_insert ht,hij] at hb
          exact Nat.add_right_cancel hb
        · simp only [h₂]
    have hR : R.card = G.card * ((bin t w (w i)).card+1) := by
      have hconst (u : Finset ℕ) (hu : u ∈ G) :
          (bin u w (w i)).card = (bin t w (w i)).card+1 := by
        rw [(family_mem.mp hu).2.2.2,bin_insert ht,if_pos rfl]
      unfold R
      rw [card_sigma,sum_congr rfl hconst,sum_const,smul_eq_mul]
    have hL : L.card = F.card * (b.card-(bin t w (w i)).card) := by
      unfold L
      rw [card_sigma,sum_congr rfl ha,sum_const,smul_eq_mul]
    rw [hR,hL,mul_comm F.card,mul_comm G.card] at hLR
    exact hLR
  have within {s t : Finset ℕ} {i : ℕ} (h : insert i t ⊆ s) (ht : i ∉ t) (w : ℕ → ℕ) :
      (bin t w (w i)).card + 1 ≤ (bin s w (w i)).card := by
    have hh : bin (insert i t) w (w i) ⊆ bin s w (w i) := filter_subset_filter _ h
    simpa [bin_insert ht] using card_le_card hh
  have log_step {s t : Finset ℕ} {i : ℕ} (h : insert i t ⊆ s) (ht : i ∉ t) (w : ℕ → ℕ) :
      Real.log (family s w t).card + Real.log (bin s w (w i)).card ≤
        Real.log (family s w (insert i t)).card +
          (bin t w (w i)).card * (7/10 + 1/((bin s w (w i)).card-1:ℝ)) := by
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp h
    have hn : ((bin t w (w i)).card:ℝ)+1 ≤ (bin s w (w i)).card := by
      exact_mod_cast within h ht w
    have hm : 0 < ((bin s w (w i)).card:ℝ)-(bin t w (w i)).card := by linarith
    have ht₀ : 0 < ((family s w t).card:ℝ) := by exact_mod_cast family_pos hs w
    have hi₀ : 0 < ((family s w (insert i t)).card:ℝ) := by exact_mod_cast family_pos h w
    have he := Nat.cast_le (α:=ℝ) |>.mpr (countstep ht s w).le
    rw [Nat.cast_mul,Nat.cast_sub (Nat.le_of_succ_le (within h ht w)),Nat.cast_mul,
      Nat.cast_add,Nat.cast_one] at he
    have hl := Real.log_le_log (mul_pos hm ht₀) he
    rw [Real.log_mul hm.ne' ht₀.ne',Real.log_mul (by positivity) hi₀.ne'] at hl
    linarith only [hl, log_ratio _ (bin t w (w i)).card hn]

  -- Charge the logarithmic cost of the insertion to pairs of equal weights.
  have symmetric (s : Finset ℕ) (w : ℕ → ℕ) (i j : ℕ) :
      pairPenalty s w i j = pairPenalty s w j i := by
    by_cases h : w j = w i
    · simp [pairPenalty,h,ne_comm]
    · simp [pairPenalty,h,Ne.symm h]
  have penalty_insert {t : Finset ℕ} {i : ℕ} (s : Finset ℕ) (w : ℕ → ℕ) (ht : i ∉ t) :
      penalty s w (insert i t) = penalty s w t + 2 * ∑ j ∈ t, pairPenalty s w i j := by
    have he (j : ℕ) : (∑ k ∈ insert i t, pairPenalty s w j k) =
        pairPenalty s w i j + ∑ k ∈ t, pairPenalty s w j k := by
      rw [sum_insert ht, symmetric s w j i]
    simp only [penalty,he,sum_insert ht,sum_add_distrib,show pairPenalty s w i i = 0 by simp [pairPenalty]]
    ring
  have rowPenalty {t : Finset ℕ} {i : ℕ} (s : Finset ℕ) (w : ℕ → ℕ) (ht : i ∉ t) :
      (2 * ∑ j ∈ t, pairPenalty s w i j) =
        (bin t w (w i)).card * (7/10 + 1/((bin s w (w i)).card-1:ℝ)) := by
    have he : t.filter (fun j => w j = w i ∧ j ≠ i) = bin t w (w i) := by
      ext j
      simp only [bin,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun e => ht (e ▸ h.1)⟩⟩
    unfold pairPenalty
    rw [← sum_filter,he,sum_const,nsmul_eq_mul]
    ring
  have penalty_total (s : Finset ℕ) (w : ℕ → ℕ) :
      2 * penalty s w s ≤ s.card * (7/10*((s.card:ℝ)-1) + 1) := by
    have aux (i : ℕ) (hi : i ∈ s) :
        (2 * ∑ j ∈ s, pairPenalty s w i j) ≤ 7/10*((s.card:ℝ)-1)+1 := by
      have e : ∑ j ∈ s, pairPenalty s w i j = ∑ j ∈ s.erase i, pairPenalty s w i j := by
        simpa [show pairPenalty s w i i = 0 by simp [pairPenalty]] using (sum_erase_add _ (pairPenalty s w i) hi).symm
      have he : ((bin (s.erase i) w (w i)).card:ℝ) = (bin s w (w i)).card-1 := by
        have h := bin_insert (notMem_erase i s) w (w i)
        rw [if_pos rfl,insert_erase hi] at h
        rw [h]
        push_cast
        ring
      have hm : ((bin s w (w i)).card:ℝ) ≤ s.card := by exact_mod_cast card_filter_le s _
      rw [e,rowPenalty s w (notMem_erase i s),he,mul_add]
      have h : ((bin s w (w i)).card:ℝ)-1 = 0 ∨ ((bin s w (w i)).card:ℝ)-1 ≠ 0 := em _
      rcases h with h|h
      · rw [h]
        linarith
      · rw [mul_one_div_cancel h]
        linarith
    have h := sum_le_sum aux
    simpa only [penalty,mul_sum,sum_const,nsmul_eq_mul] using h
  have label_lower {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      ∑ i ∈ t, Real.log (bin s w (w i)).card ≤
        Real.log (family s w t).card + penalty s w t := by
    induction t using Finset.induction_on with
    | empty =>
      simpa only [sum_empty,penalty,add_zero] using Real.log_nonneg
        (show (1:ℝ) ≤ (family s w ∅).card by exact_mod_cast family_pos ht w)
    | @insert i t hi ih =>
      rw [sum_insert hi,penalty_insert s w hi,rowPenalty s w hi]
      linarith only [log_step ht hi w,ih (insert_subset_iff.mp ht).2]
  have residual_lower {s t : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      -penalty s w t ≤ residual s w t p := by
    have sub : family s w t ⊆ fiber s w (t.sum w) := by
      intro u hu
      obtain ⟨hs,_,he,_⟩ := family_mem.mp hu
      exact fiber_mem.mpr ⟨hs,he⟩
    have hle : ((family s w t).card:ℝ) * atom s t p ≤ law s w (t.sum w) p := by
      calc
        _ = ∑ u ∈ family s w t, atom s t p := by rw [sum_const,nsmul_eq_mul]
        _ = ∑ u ∈ family s w t, atom s u p := by
          refine sum_congr rfl ?_
          intro u hu
          simp only [atom,(family_mem.mp hu).2.1]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (atom_pos _ _ hp).le)
    have hf : 0 < ((family s w t).card:ℝ) := by exact_mod_cast family_pos ht w
    have he := Real.log_le_log (mul_pos hf (atom_pos _ _ hp)) hle
    rw [Real.log_mul hf.ne' (atom_pos _ _ hp).ne'] at he
    unfold residual
    linarith only [he,label_lower ht w]
  have expect_penalty (s t : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) :
      expect t (penalty s w) p = penalty s w t * p^2 := by
    induction t using Finset.induction_on with
    | empty => simp [expect,penalty]
    | insert i t hi ih =>
      have he : expect t (fun u => penalty s w (insert i u)) p =
          expect t (penalty s w) p + 2 * expect t (fun u => ∑ j ∈ u, pairPenalty s w i j) p := by
        unfold expect
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl ?_
        intro u hu
        dsimp only
        rw [penalty_insert s w (show i ∉ u from fun h => hi (mem_powerset.mp hu h))]
        ring
      rw [split hi,he,ih,marked,penalty_insert s w hi]
      ring
  have second_penalty {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      (∑ t ∈ s.powerset, atom s t p * curv s t p * penalty s w t) =
        2 * penalty s w s * varp p ^ 2 := by
    have he : expect s (penalty s w) = (fun x => penalty s w s * x^2) :=
      funext (expect_penalty s s w)
    rw [expect_second s (penalty s w) hp,he]
    have d : deriv (fun (x:ℝ) => penalty s w s * x^2) = (fun x => penalty s w s * (2*x)) := by
      funext x
      simp
    rw [d,(((hasDerivAt_id' p).const_mul 2).const_mul (penalty s w s)).deriv]
    ring

  -- The exceptional singleton contribution is bounded by the tail probability.
  have single_sum (s : Finset ℕ) (g : Finset ℕ → ℝ) :
      (∑ t ∈ s.powerset with t.card = 1, g t) = ∑ i ∈ s, g {i} := by
    symm
    apply sum_bij (fun i _ => ({i} : Finset ℕ))
    · intro i hi
      simp [hi]
    · intro i _ j _ h
      simpa using h
    · intro t ht
      obtain ⟨ht,hc⟩ := mem_filter.mp ht
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      exact ⟨i,mem_powerset.mp ht (mem_singleton_self i),rfl⟩
    · intro _ _
      rfl
  have single_charge {s : Finset ℕ} {i : ℕ} {p : ℝ} (hi : i ∈ s) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      atom s {i} p * residual s w {i} p + atom s {i} p ≤
        law s w (w i) p / (bin s w (w i)).card := by
    have ht : ({i} : Finset ℕ) ⊆ s := singleton_subset_iff.mpr hi
    have hl : 0 < law s w (w i) p := by simpa using law_pos ht w hp
    have ha := atom_pos s {i} hp
    have hb : 0 < ((bin s w (w i)).card:ℝ) := by exact_mod_cast bin_pos hi w
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hl ha) hb)
    rw [Real.log_div (div_pos hl ha).ne' hb.ne',Real.log_div hl.ne' ha.ne'] at h
    simp only [residual,sum_singleton]
    have he := (mul_le_mul_of_nonneg_left h ha.le)
    rw [mul_sub _ _ (1:ℝ),mul_one,← mul_div_assoc,mul_div_cancel₀ _ ha.ne'] at he
    linarith only [he]
  have single_fibres (s : Finset ℕ) (w : ℕ → ℕ) (p : ℝ) :
      (∑ i ∈ s, law s w (w i) p / (bin s w (w i)).card) =
        ∑ j ∈ s.image w, law s w j p := by
    rw [← sum_fiberwise_of_maps_to (g:=w) (t:=s.image w) (fun i hi => mem_image_of_mem w hi)]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hb : 0 < ((bin s w (w i)).card:ℝ) := by exact_mod_cast bin_pos hi w
    calc
      _ = ∑ _j ∈ bin s w (w i), law s w (w i) p / (bin s w (w i)).card := by
        refine sum_congr rfl ?_
        intro k hk
        rw [(mem_filter.mp hk).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hb.ne']
  have single_tail {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i) :
      (∑ j ∈ s.image w, law s w j p) ≤
        (∑ i ∈ s, atom s {i} p) + falling s * p^2 / 2 := by
    let A := s.powerset.filter fun t => t.sum w ∈ s.image w
    have hm : ∑ j ∈ s.image w, law s w j p = ∑ t ∈ A, atom s t p := by
      rw [← sum_fiberwise_of_maps_to (s:=A) (t:=s.image w) (g:=fun t => t.sum w)
        (fun _ ht => (mem_filter.mp ht).2)]
      refine sum_congr rfl ?_
      intro j hj
      have h : A.filter (fun t => t.sum w = j) = fiber s w j := by
        ext t
        simp only [A,fiber,mem_filter]
        exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.symm ▸ hj⟩,e.2⟩⟩
      rw [h]
    
    have hx : (∑ i ∈ s, atom s {i} p) = ∑ t ∈ s.powerset with t.card=1, atom s t p :=
      (single_sum s (fun t => atom s t p)).symm
    rw [hm,hx,← factorialMoment s p]
    unfold expect A
    rw [sum_filter,sum_filter,sum_div,← sum_add_distrib]
    refine sum_le_sum ?_
    intro t ht
    have ha := atom_pos s t hp
    by_cases he : t.card = 1
    · simp only [he,if_true,falling,Nat.cast_one,sub_self,mul_zero,zero_div,add_zero]
      split <;> linarith
    rw [if_neg he,zero_add]
    by_cases hz : t.card = 0
    · have ht₀ : t = ∅ := card_eq_zero.mp hz
      have hn : 0 ∉ s.image w := by
        rintro hm
        obtain ⟨i,hi,hh⟩ := mem_image.mp hm
        exact (hw i hi).ne' hh
      simp [ht₀,hn,falling]
    have hc : 2 ≤ (t.card:ℝ) := by exact_mod_cast (show 2 ≤ t.card by omega)
    have hf : 2 ≤ falling t := by unfold falling; nlinarith
    split <;> nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hf)]
  have singles {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i) :
      ∑ t ∈ s.powerset with t.card = 1, atom s t p * residual s w t p ≤
        falling s * p^2 / 2 := by
    rw [single_sum s (fun t => atom s t p * residual s w t p)]
    have h := sum_le_sum (s:=s) (fun i hi => single_charge hi w hp)
    rw [sum_add_distrib,single_fibres] at h
    linarith only [h,single_tail hp hw]
  have curv_nonneg (s t : Finset ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1)
      (hy : (s.card:ℝ)*p ≤ 2-Real.sqrt 2) (ht : 2 ≤ t.card) :
      0 ≤ curv s t p := by
    have ht' : (2:ℝ) ≤ t.card := by exact_mod_cast ht
    have h₁ := (threshold _ hy).1
    have h₂ := (threshold _ hy).2
    have h₃ := mul_nonneg (sub_nonneg.mpr ht')
      (show 0 ≤ (t.card:ℝ)+1-2*s.card*p by linarith)
    have h₄ := mul_nonneg hp.1.le
      (show 0 ≤ 2*(t.card:ℝ)-s.card*p by linarith)
    unfold curv falling
    linarith only [h₂,h₃,h₄]

  -- Use the sign of the second derivative for each size k ≥ 2.
  have local_loss {s t : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (ht : t ⊆ s) (hy : (s.card:ℝ)*p ≤ 2-Real.sqrt 2) :
      -(((s.card:ℝ)-1)*p*(2-s.card*p))*
        (if t.card=1 then atom s t p * residual s w t p else 0) ≤
      atom s t p * curv s t p * residual s w t p + atom s t p * curv s t p * penalty s w t := by
    by_cases he : t.card = 1
    · rw [if_pos he]
      have hb : penalty s w t = 0 := by
        obtain ⟨i,rfl⟩ := card_eq_one.mp he
        simp [penalty,pairPenalty]
      rw [hb]
      simp only [curv,falling,he,Nat.cast_one]
      exact le_of_eq (by ring)
    rw [if_neg he,mul_zero]
    by_cases hz : t.card = 0
    · obtain rfl := card_eq_zero.mp hz
      simp [residual,penalty,law,vacuum hw]
    rw [← mul_add]
    exact mul_nonneg (mul_nonneg (atom_pos _ _ hp).le (curv_nonneg s t p hp hy (by omega)))
      (neg_le_iff_add_nonneg.mp (residual_lower ht w hp))
  have global_loss {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hs : 0 < s.card) (hy : (s.card:ℝ)*p ≤ 2-Real.sqrt 2) :
      let y := (s.card:ℝ)*p
      let x := ((s.card:ℝ)-1)*p
      0 - (y*(7/10*x+p)*(1-p)^2) - y*x^2*(1-y/2) ≤
        ∑ t ∈ s.powerset, atom s t p * curv s t p * residual s w t p := by
    intro y x
    have h := sum_le_sum (s:=s.powerset) fun t ht => local_loss hp hw (mem_powerset.mp ht) hy
    rw [← mul_sum,← sum_filter,sum_add_distrib,second_penalty s w hp] at h
    have h₁ := mul_le_mul_of_nonneg_right (penalty_total s w) (sq_nonneg (varp p))
    have h₂ : 0 ≤ ((s.card:ℝ)-1)*p*(2-s.card*p) := by
      have hm : 1 ≤ (s.card:ℝ) := by exact_mod_cast hs
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hp.1.le)
        (by linarith only [(threshold _ hy).1])
    have h₃ := mul_le_mul_of_nonneg_left (singles hp hw) h₂
    unfold y x
    unfold varp at h h₁
    unfold falling at h₃
    linarith only [h,h₁,h₃]
  have endpoint {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) (hs : 0 < s.card)
      (hy : (s.card:ℝ)*p ≤ 2-Real.sqrt 2) : deriv (deriv (H s w B)) p < 0 := by
    let x := ((s.card:ℝ)-1)*p
    let y := (s.card:ℝ)*p
    have hm : 1 ≤ (s.card:ℝ) := by exact_mod_cast hs
    have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hm) hp.1.le
    have hp' := (threshold _ hy).1
    have hv : 1-y+2/5*x*y ≤ (1-p)^s.card := by
      unfold x y
      rw [← mul_assoc (2/5:ℝ) _ p]
      exact num_pow _ p hs hp hp'
    have h := numeric_two x y p ((1-p)^s.card) hx hp.1 (by unfold x y; ring) hp' hv
    have hf := vacuum_bound hp hw hb (1+x/2)
    have hg := global_loss hp hw hs hy
    apply neg_of_mul_neg_left _ (sq_nonneg (varp p))
    unfold x y at *
    dsimp only at h hf hg
    linarith only [h,hf,hg]
  have on_card (s : Finset ℕ) (g : ℕ → ℝ) (p : ℝ) :
      expect s (fun t => g t.card) p = bern s.card g p := by
    unfold expect bern
    rw [sum_powerset]
    refine sum_congr rfl ?_
    intro k hk
    have h := sum_powersetCard k s (fun j => p^j*(1-p)^(s.card-j)*g j)
    rw [nsmul_eq_mul] at h
    simp only [atom,← mul_assoc] at h ⊢
    exact h
  have bern_succ (n : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      bern (n+1) g p = (1-p)*bern n g p + p*bern n (fun k => g (k+1)) p := by
    have he (m : ℕ) (f : ℕ → ℝ) :
        expect (range m) (fun t => f t.card) p = bern m f p := by
      rw [on_card,card_range]
    rw [← he,← he,← he,range_add_one (n:=n),split notMem_range_self]
    congr 2
    unfold expect
    refine sum_congr rfl ?_
    intro t ht
    simp only [card_insert_of_notMem (show n ∉ t from fun e => notMem_range_self (mem_powerset.mp ht e))]
  have bern_one (n : ℕ) (p : ℝ) : bern n (fun _ => 1) p = 1 := by
    have h := on_card (range n) (fun _ => 1) p
    simpa [expect,total] using h.symm
  have change_C (n k : ℕ) (hk : k < n) :
      logC n (k+1) - logC n k =
        Real.log ((n:ℝ)-k)-Real.log ((k:ℝ)+1) := by
    have h : ((n.choose (k+1)):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
      have he := Nat.cast_inj (R:=ℝ) |>.mpr (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] using he
    have ha : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hb : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk.le
    have hc : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
    have e := congrArg Real.log h
    rw [Real.log_mul ha.ne' (by positivity),Real.log_mul hb.ne' hc.ne'] at e
    unfold logC
    linarith only [e]

  -- The logarithm of a count class size is a sum of log binomial coefficients.
  have log_count {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      Real.log (family s w t).card =
        ∑ j ∈ s.image w, logC (bin s w j).card (bin t w j).card := by
    have lower (t : Finset ℕ) (ht : t ⊆ s) : 0 < ((family s w t).card:ℝ) :=
      by exact_mod_cast family_pos ht w
    induction t using Finset.induction_on with
    | empty =>
      have he : family s w ∅ = {∅} := by
        ext u
        rw [family_mem,mem_singleton]
        exact ⟨fun H => card_eq_zero.mp H.2.1,by rintro rfl; simp⟩
      simp [he,bin,logC]
    | @insert i t hi ih =>
      obtain ⟨his,hs⟩ := insert_subset_iff.mp ht
      have hc := countstep hi s w
      have hn := within ht hi w
      have hk := change_C _ _ hn
      have he := congrArg (fun n : ℕ => Real.log (n:ℝ)) hc
      have hh : 0 < ((bin s w (w i)).card:ℝ) - (bin t w (w i)).card := by
        exact sub_pos.mpr (by exact_mod_cast (show (bin t w (w i)).card < _ from hn))
      simp only [Nat.cast_mul,Nat.cast_sub (Nat.le_of_succ_le hn),Nat.cast_add,Nat.cast_one] at he
      rw [Real.log_mul hh.ne' (lower t hs).ne',Real.log_mul (by positivity) (lower _ ht).ne'] at he
      have hsum : (∑ j ∈ s.image w, logC (bin s w j).card (bin (insert i t) w j).card) =
          (∑ j ∈ s.image w, logC (bin s w j).card (bin t w j).card) +
          (logC (bin s w (w i)).card ((bin t w (w i)).card+1) -
            logC (bin s w (w i)).card (bin t w (w i)).card) := by
        rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single (w i)]
        · simp only [bin_insert hi,if_true]
        · intro j _ hj
          simp [bin_insert hi,Ne.symm hj]
        · exact fun h => False.elim (h (mem_image_of_mem w his))
      rw [hsum,← ih hs,hk]
      linarith only [he]

  -- Each marginal count has its own binomial law.
  have marked_count (w : ℕ → ℕ) (s : Finset ℕ) (j : ℕ) (g : ℕ → ℝ) (p : ℝ) :
      expect s (fun t => g (bin t w j).card) p = bern (bin s w j).card g p := by
    induction s using Finset.induction_on generalizing g with
    | empty => simp [expect,atom,bin,bern]
    | @insert i s hi ih =>
      rw [split hi,ih,bin_insert hi]
      have e : expect s (fun t => g (bin (insert i t) w j).card) p =
          expect s (fun t => g ((bin t w j).card + if w i=j then 1 else 0)) p := by
        unfold expect
        refine sum_congr rfl ?_
        intro t ht
        simp only [bin_insert (show i ∉ t from fun h => hi (mem_powerset.mp ht h))]
      rw [e]
      by_cases he : w i = j
      · simp only [he,if_true]
        rw [ih (fun k => g (k+1)),bern_succ]
      · simp only [he,if_false,Nat.add_zero]
        rw [ih]
        ring
  have marked_curvature {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : Finset ℕ) (w : ℕ → ℕ)
      (j : ℕ) (hj : j ∈ s.image w) :
      ((1+(((bin s w j).card:ℝ)-1)/2^(bin s w j).card)-((bin s w j).card:ℝ))*varp p ≤
        ∑ t ∈ s.powerset, atom s t p * curv s t p *
          logC (bin s w j).card (bin t w j).card := by
    have hm : 0 < (bin s w j).card := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact bin_pos hi w
    let g := logC (bin s w j).card
    have he : expect s (fun t => g (bin t w j).card) = bern (bin s w j).card g :=
      funext (marked_count w s j g)
    rw [expect_second s (fun t => logC (bin s w j).card (bin t w j).card) hp,he]
    exact (mul_le_mul_of_nonneg_right (binomial_log_choose_bound _ hm _ hp) (vp hp).le).trans_eq
      (by unfold g; ring)

  -- Sum the quantitative binomial estimate over distinct weights.
  have count_curvature {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : Finset ℕ) (w : ℕ → ℕ) :
      ((∑ j ∈ s.image w, (1+(((bin s w j).card:ℝ)-1)/2^(bin s w j).card))-s.card)*varp p ≤
        ∑ t ∈ s.powerset, atom s t p * curv s t p * Real.log (family s w t).card := by
    have hm := sum_le_sum (marked_curvature hp s w)
    have hc : ∑ j ∈ s.image w, ((bin s w j).card:ℝ) = s.card := by
      have he := sum_fiberwise_of_maps_to (s:=s) (t:=s.image w) (g:=w)
        (fun _ hi => mem_image_of_mem w hi) (fun _ => (1:ℝ))
      simpa only [bin,sum_const,nsmul_eq_mul,mul_one] using he
    rw [← sum_mul,sum_sub_distrib,hc,sum_comm] at hm
    apply hm.trans_eq
    refine sum_congr rfl ?_
    intro t ht
    rw [log_count (mem_powerset.mp ht) w,mul_sum]
  have score_square {p : ℝ} (s : Finset ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      ∑ t ∈ s.powerset, atom s t p * (score s t p)^2 = s.card * varp p := by
    have h₁ := first s p
    have h₂ := factorialMoment s p
    unfold expect at h₁ h₂
    calc
      _ = ∑ t ∈ s.powerset, (atom s t p * falling t +
          (1-2*s.card*p)*(atom s t p*t.card) + (s.card*p)^2*atom s t p) := by
        refine sum_congr rfl ?_
        intro t ht
        unfold score falling
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,h₁,h₂,total]
        unfold varp falling
        ring
  have affine_log {p : ℝ} (s : Finset ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      ∑ t ∈ s.powerset, atom s t p * curv s t p * (Real.log (atom s t p)+1) = 0 := by
    refine Eq.trans ?_ (zero_expect s (s.card*Real.log (1-p)+1)
      (fun _ => Real.log p - Real.log (1-p)) hp)
    refine sum_congr rfl ?_
    intro t ht
    have ha := hp.1
    have hb := sub_pos.mpr hp.2
    rw [atom_def,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_sub (card_le_card (mem_powerset.mp ht)),sum_const,nsmul_eq_mul]
    ring
  have family_sub (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) :
      family s w t ⊆ fiber s w (t.sum w) := by
    intro u hu
    obtain ⟨hs,_,he,_⟩ := family_mem.mp hu
    exact fiber_mem.mpr ⟨hs,he⟩
  have family_eq {s t u : Finset ℕ} {w : ℕ → ℕ} (hu : u ∈ family s w t) : family s w u = family s w t := by
    obtain ⟨_,hc,he,hb⟩ := family_mem.mp hu
    ext v
    rw [family_mem,family_mem,hc,he]
    simp only [hb]
  have other_sub {s t u : Finset ℕ} {w : ℕ → ℕ} (hu : u ∈ other s w t) : family s w u ⊆ other s w t := by
    intro v hv
    obtain ⟨hu,hf⟩ := mem_sdiff.mp hu
    apply mem_sdiff.mpr
    constructor
    · have he := family_sub s w u hv
      rwa [(fiber_mem.mp hu).2] at he
    · intro h
      have e : family s w u = family s w t := (family_eq hv).symm.trans (family_eq h)
      exact hf (by rw [← e]; exact family_mem.mpr ⟨(fiber_mem.mp hu).1,rfl,rfl,fun _ => rfl⟩)
  have family_total (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) :
      (∑ u ∈ family s w t, atom s u p) = (family s w t).card * atom s t p := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl ?_
    intro u hu
    simp only [atom,(family_mem.mp hu).2.1]
  have law_split (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) (p : ℝ) :
      (∑ u ∈ other s w t, atom s u p) + (family s w t).card * atom s t p =
        law s w (t.sum w) p := by
    rw [← family_total]
    exact sum_sdiff (family_sub s w t)
  have pmf_nn (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      0 ≤ pmf n k p := by
    unfold pmf
    have ha := hp.1
    have hb := sub_pos.mpr hp.2
    positivity
  have pmf_sum (n : ℕ) (p : ℝ) : (∑ k ∈ range (n+1), pmf n k p) = 1 := by
    simpa [bern,pmf] using bern_one n p

  -- Remove r trials to control a pair of masses r counts apart.
  have pmf_step (n k r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : k+r ≤ n) :
      pmf n k p * pmf n (k+r) p ≤
        (n.choose r : ℝ) * (varp p)^r * (pmf (n-r) k p)^2 := by
    have ha := hp.1
    have hb := sub_pos.mpr hp.2
    have hm : (n.choose k:ℝ) * n.choose (k+r) ≤ (n.choose r:ℝ) * ((n-r).choose k:ℝ)^2 :=
      by exact_mod_cast choose_overlap n k r h
    unfold pmf varp
    rw [show n-k=n-r-k+r by omega,show n-(k+r)=n-r-k by omega,pow_add,pow_add,mul_pow]
    linear_combination (p^k)^2 * p^r * ((1-p)^(n-r-k))^2 * (1-p)^r * hm
  have pmf_overlap (n a b : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (ha : a ≤ n) (hb : b ≤ n) :
      pmf n a p * pmf n b p ≤
        (n.choose ((a-b)+(b-a)) : ℝ) * (varp p)^((a-b)+(b-a)) *
        (pmf (n-((a-b)+(b-a))) (min a b) p)^2 := by
    rcases le_total a b with h|h
    · have hx := pmf_step n a (b-a) hp (by omega)
      rw [show a+(b-a)=b by omega] at hx
      rwa [min_eq_left h,Nat.sub_eq_zero_of_le h,zero_add]
    · have hx := pmf_step n b (a-b) hp (by omega)
      rw [show b+(a-b)=a by omega] at hx
      rwa [mul_comm (pmf n a p),min_eq_right h,Nat.sub_eq_zero_of_le h,add_zero]
  have cnt_sum {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      ∑ j ∈ s.image w, (bin t w j).card = t.card := by
    have he := sum_fiberwise_of_maps_to (s:=t) (t:=s.image w) (g:=w)
      (fun _ hi => mem_image_of_mem w (ht hi)) (fun _ => (1:ℕ))
    simpa only [bin,sum_const,smul_eq_mul,mul_one] using he
  have val_sum {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      ∑ j ∈ s.image w, (bin t w j).card * j = t.sum w := by
    rw [← sum_fiberwise_of_maps_to (s:=t) (t:=s.image w) (g:=w)
      (fun _ hi => mem_image_of_mem w (ht hi)) w]
    refine sum_congr rfl ?_
    intro j hj
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun i hi => (mem_filter.mp hi).2.symm)
  have cnt_eq {s t u : Finset ℕ} {w : ℕ → ℕ} (ht : t ⊆ s) (hu : u ⊆ s)
      (hc : ∀ j ∈ s.image w, (bin u w j).card = (bin t w j).card) : u ∈ family s w t := by
    apply family_mem.mpr
    refine ⟨hu,?_,?_,?_⟩
    · rw [← cnt_sum ht w,← cnt_sum hu w]
      exact sum_congr rfl hc
    · rw [← val_sum ht w,← val_sum hu w]
      exact sum_congr rfl (fun j hj => congrArg (·*j) (hc j hj))
    · intro j
      by_cases hj : j ∈ s.image w
      · exact hc j hj
      have he (a : Finset ℕ) (ha : a ⊆ s) : bin a w j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        exact hj (mem_image.mpr ⟨i,ha hi,h⟩)
      rw [he u hu,he t ht]
  have cnt_le {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) (j : ℕ) : (bin t w j).card ≤ (bin s w j).card := card_le_card (filter_subset_filter _ ht)
  have product_mass {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) (p : ℝ) :
      ∏ j ∈ s.image w, pmf (bin s w j).card (bin t w j).card p =
        (family s w t).card * atom s t p := by
    have hf : 0 < ((family s w t).card:ℝ) := by exact_mod_cast family_pos ht w
    have he := congrArg Real.exp (log_count ht w)
    rw [Real.exp_log hf,Real.exp_sum] at he
    have h (j : ℕ) :
        Real.exp (logC (bin s w j).card (bin t w j).card) =
        ((bin s w j).card.choose (bin t w j).card:ℝ) :=
      Real.exp_log (by exact_mod_cast Nat.choose_pos (cnt_le ht w j))
    simp only [h] at he
    simp only [pmf,prod_mul_distrib,prod_pow_eq_pow_sum,← he,atom]
    rw [sum_tsub_distrib (s.image w) (fun j _ => cnt_le ht w j),cnt_sum ht w,cnt_sum (Subset.refl s) w]
    ring
  have mult_nn (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : 0 ≤ multD s w r := by
    unfold multD
    positivity
  have rest_nn {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) (c : ℕ → ℕ)
      (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ restD s w r c p := prod_nonneg (fun _ _ => pmf_nn _ _ hp)
  have common_le {s t u : Finset ℕ} (ht : t ⊆ s) (hu : u ⊆ s) (w : ℕ → ℕ) (j : ℕ) :
      common w t u j ≤ remD s w (diffs w t u) j := by
    have ha := cnt_le ht w j
    have hb := cnt_le hu w j
    unfold common remD spanD diffs
    dsimp only
    omega
  have skew_eq {s t u : Finset ℕ} (ht : t ⊆ s) (hu : u ⊆ s) (w : ℕ → ℕ) :
      skewD s w (diffs w t u) = (t.card:ℝ)-u.card := by
    rw [← cnt_sum ht w,← cnt_sum hu w,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j hj
    dsimp only [diffs]
    rcases le_total (bin t w j).card (bin u w j).card with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]; ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]; ring
  have cnt_strict {s t u : Finset ℕ} {w : ℕ → ℕ} (ht : t ⊆ s) (hu : u ⊆ s) (hw : ∀ i ∈ s, 0 < w i)
      (he : t.sum w = u.sum w) (hn : u ∉ family s w t) :
      ∃ j ∈ s.image w, (bin t w j).card < (bin u w j).card := by
    by_contra! hc
    rw [← val_sum ht w,← val_sum hu w] at he
    have hb := (sum_eq_sum_iff_of_le (fun j hj => Nat.mul_le_mul_right j (hc j hj))).mp he.symm
    apply hn
    apply cnt_eq ht hu
    intro j hj
    have hj' : 0 < j := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact hw i hi
    exact Nat.eq_of_mul_eq_mul_right hj' (hb j hj)

  -- An equal sum with different counts requires a change of both signs.
  have order_lower {s t u : Finset ℕ} {w : ℕ → ℕ} (hw : ∀ i ∈ s, 0 < w i) (ht : t ⊆ s) (hu : u ∈ other s w t) :
      2 ≤ orderD s w (diffs w t u) := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hs,he⟩ := fiber_mem.mp h
    obtain ⟨j,hj,hj'⟩ := cnt_strict ht hs hw he.symm hn
    have hn' : t ∉ family s w u := fun h => hn (by
      rw [family_eq h]
      exact family_mem.mpr ⟨hs,rfl,rfl,fun _ => rfl⟩)
    obtain ⟨k,hk,hk'⟩ := cnt_strict hs ht hw he hn'
    unfold orderD spanD
    rw [sum_add_distrib]
    have ha := single_le_sum (f:=fun i => (diffs w t u i).1) (fun _ _ => Nat.zero_le _) hk
    have hb := single_le_sum (f:=fun i => (diffs w t u i).2) (fun _ _ => Nat.zero_le _) hj
    have hc : 0 < (diffs w t u k).1 := Nat.sub_pos_of_lt hk'
    have hd : 0 < (diffs w t u j).2 := Nat.sub_pos_of_lt hj'
    omega

  -- Tensor the one-dimensional overlap inequality over the weights.
  have prob_overlap {s t u : Finset ℕ} {p : ℝ} (ht : t ⊆ s) (hu : u ⊆ s) (w : ℕ → ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      ((family s w t).card * atom s t p) * ((family s w u).card * atom s u p) ≤
        multD s w (diffs w t u) * (varp p)^(orderD s w (diffs w t u)) *
          (restD s w (diffs w t u) (common w t u) p)^2 := by
    rw [← product_mass ht w p,← product_mass hu w p,← prod_mul_distrib]
    unfold multD orderD restD
    rw [← prod_pow_eq_pow_sum,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => mul_nonneg (pmf_nn _ _ hp) (pmf_nn _ _ hp))
      (fun j _ => pmf_overlap _ _ _ hp (cnt_le ht w j) (cnt_le hu w j))

  -- Allocate a fraction of the signed relation bound to each labeled pair.
  have fee_nn {p : ℝ} (s : Finset ℕ) (w : ℕ → ℕ) (t u : Finset ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      0 ≤ fee s w t u p := by
    unfold fee coeffD
    exact div_nonneg
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by norm_num) _))
        (rest_nn s w (diffs w t u) (common w t u) hp))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have fee_lower {s t u : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hu : u ∈ other s w t) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      (family s w u).card * fee s w t u p ≤ ∑ z ∈ other s w t, fee s w t z p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (other_sub hu)
      (fun z _ _ => fee_nn s w t z hp))
    rw [← nsmul_eq_mul,← sum_const]
    refine le_of_eq (sum_congr rfl ?_)
    intro z hz
    have e₁ : diffs w t z = diffs w t u := by
      funext j
      simp only [diffs,(family_mem.mp hz).2.2.2]
    have e₂ : common w t z = common w t u := by
      funext j
      simp only [common,(family_mem.mp hz).2.2.2]
    simp only [fee,e₁,e₂,family_eq hz]
  have fee_bound {s t u : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (ht : t ⊆ s) (hu : u ∈ other s w t) :
      atom s t p * atom s u p ≤
        (family s w t).card * ((family s w u).card:ℝ) * (4 * varp p * fee s w t u p)^2 := by
    have hs := (fiber_mem.mp (mem_sdiff.mp hu).1).1
    have hb := prob_overlap ht hs w hp
    have hr := overlap_power hp _ (order_lower hw ht hu)
    have hm := mult_nn s w (diffs w t u)
    have hq : 0 < ((family s w t).card:ℝ) := by exact_mod_cast family_pos ht w
    have hz : 0 < ((family s w u).card:ℝ) := by exact_mod_cast family_pos hs w
    exact overlap_charge hq hz hm hb hr

  -- Control the logarithmic loss using the full class of every second mask.
  have cost_loss {s t : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hs : 0 < s.card) (ht : t ⊆ s) :
      atom s t p * curv s t p * (Real.log (atom s t p)+1) +
        atom s t p * curv s t p * Real.log (family s w t).card -
        varp p * (s.card * ∑ u ∈ other s w t, fee s w t u p) ≤
      atom s t p * curv s t p * (Real.log (law s w (t.sum w) p)+1) := by
    let R := ∑ u ∈ other s w t, fee s w t u p
    have ha := atom_pos s t hp
    have hv := vp hp
    have hm : 0 < ((family s w t).card:ℝ) := by exact_mod_cast family_pos ht w
    have hr : 0 ≤ R := sum_nonneg (fun u _ => fee_nn s w t u hp)
    have he : (family s w t).card * atom s t p ≤ law s w (t.sum w) p := by
      rw [← law_split]
      exact le_add_of_nonneg_left (sum_nonneg (fun u _ => (atom_pos s u hp).le))
    have hb : atom s t p * (law s w (t.sum w) p - (family s w t).card * atom s t p) ≤
        (family s w t).card * (4*varp p*R)^2 := by
      rw [← law_split,add_sub_cancel_right,mul_sum]
      calc
        _ ≤ ∑ u ∈ other s w t, (family s w t).card * ((4*varp p)^2*R) * fee s w t u p := by
          refine sum_le_sum ?_
          intro u hu
          apply (fee_bound hp hw ht hu).trans
          have hr' := fee_nn s w t u hp
          exact charge_term _ hm hr' (fee_lower hu hp)
        _ = _ := by rw [← mul_sum]; exact charge_total _ _ R
    obtain ⟨h₁,h₂⟩ := log_bound ha hm (mul_nonneg (mul_nonneg (by norm_num) hv.le) hr) he hb
    have hm' : (1:ℝ) ≤ s.card := by exact_mod_cast hs
    have hc : -(s.card:ℝ)/4 ≤ curv s t p := curve_lower _ t.card p hm'
    exact combine_cost (Nat.cast_nonneg s.card) hc h₁ h₂
  have cost_pair {s t u : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (ht : t ⊆ s) (hu : u ∈ other s w t) :
      atom s t p * atom s u p / (2*law s w (t.sum w) p) ≤ varp p * fee s w t u p := by
    have hs := (fiber_mem.mp (mem_sdiff.mp hu).1).1
    apply pair_bound (A:=(family s w t).card) (B:=(family s w u).card) (atom_pos s t hp) (atom_pos s u hp)
      (by exact_mod_cast family_pos ht w) (by exact_mod_cast family_pos hs w)
      (mul_nonneg (vp hp).le (fee_nn s w t u hp))
    · rw [← law_split,add_comm,add_le_add_iff_right,← family_total]
      exact sum_le_sum_of_subset_of_nonneg (other_sub hu) (fun v _ _ => (atom_pos s v hp).le)
    · rw [← mul_assoc 4]
      exact fee_bound hp hw ht hu

  -- The conditional variance costs zero within a count class.
  have spread_row {s t : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} {j : ℕ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (ht : t ∈ fiber s w j) :
      ∑ u ∈ fiber s w j, (atom s t p * atom s u p/(2*law s w j p)) *
        (score s t p - score s u p)^2 ≤ varp p * lossK s w t p := by
    obtain ⟨hts,rfl⟩ := fiber_mem.mp ht
    rw [← sum_sdiff (family_sub s w t)]
    conv => rhs; rw [lossK_def,mul_sum]
    have hz : ∑ u ∈ family s w t, (atom s t p * atom s u p/(2*law s w (t.sum w) p)) *
        (score s t p - score s u p)^2 = 0 := by
      refine sum_eq_zero ?_
      intro u hu
      simp [score,(family_mem.mp hu).2.1]
    rw [hz,add_zero]
    refine sum_le_sum ?_
    intro u hu
    rw [score_def,score_def,sub_sub_sub_cancel_right]
    conv => rhs; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_pair hp hw hts hu) (sq_nonneg _)
  have spread_term {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i) (j : ℕ) :
      deriv (deriv (term s w j)) p * varp p ^ 2 +
        secondSum s w j p * (Real.log (law s w j p)+1) +
        (∑ t ∈ fiber s w j, atom s t p * (score s t p)^2) ≤
        varp p * ∑ t ∈ fiber s w j, lossK s w t p := by
    by_cases h : (fiber s w j).Nonempty
    · rw [(d2_term hp h).deriv]
      obtain ⟨u,hu⟩ := h
      obtain ⟨hs,rfl⟩ := fiber_mem.mp hu
      have hv := vp hp
      have hl := law_pos hs w hp
      calc
        _ = (∑ t ∈ fiber s w (u.sum w), atom s t p * (score s t p)^2) -
            (firstSum s w (u.sum w) p)^2 / law s w (u.sum w) p := by
          exact spread_cancel _ _ _ _ _ _ hv hl
        _ ≤ _ := by
          rw [mul_sum]
          exact le_trans (spread_id (fiber s w (u.sum w)) (fun t => atom s t p) (fun t => score s t p) hl).le
            (sum_le_sum (fun t ht => spread_row hp hw ht))
    · have hh : term s w j = fun _ => 0 := by
        funext x
        simp [term,law,not_nonempty_iff_eq_empty.mp h]
      simp [hh,secondSum,not_nonempty_iff_eq_empty.mp h]
  have spread_total {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) :
      deriv (deriv (H s w B)) p * varp p ^ 2 +
        (∑ t ∈ s.powerset, atom s t p * curv s t p * (Real.log (law s w (t.sum w) p)+1)) +
        s.card * varp p ≤
        varp p * ∑ t ∈ s.powerset, lossK s w t p := by
    have h := sum_le_sum (s:=B) (fun j _ => spread_term hp hw j)
    have ed : deriv (deriv (H s w B)) p = ∑ j ∈ B, deriv (deriv (term s w j)) p :=
      second_sum (term s w) (fun j _ _ ha => (term_smooth s w j ha).1)
        (fun j _ => (term_smooth s w j hp).2) hp
    have e₁ : ∑ j ∈ B, secondSum s w j p * (Real.log (law s w j p)+1) =
        ∑ t ∈ s.powerset, atom s t p * curv s t p * (Real.log (law s w (t.sum w) p)+1) := by
      rw [← sum_fiberwise_of_maps_to (s:=s.powerset) (g:=fun t : Finset ℕ => t.sum w) hb]
      refine sum_congr rfl ?_
      intro j hj
      rw [secondSum_def,sum_mul]
      refine sum_congr rfl ?_
      intro t ht
      rw [(fiber_mem.mp ht).2]
    have e₂ : ∑ j ∈ B, ∑ t ∈ fiber s w j, atom s t p*(score s t p)^2 = s.card * varp p :=
      (sum_fiberwise_of_maps_to hb (fun t => atom s t p*(score s t p)^2)).trans (score_square s hp)
    have e₃ : ∑ j ∈ B, ∑ t ∈ fiber s w j, lossK s w t p = ∑ t ∈ s.powerset, lossK s w t p :=
      sum_fiberwise_of_maps_to hb _
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← ed,e₁,e₂,e₃] at h
    exact h

  -- Combine the two derivative estimates with the binomial estimate.
  have curvature_bound {s B : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i ∈ s, 0 < w i)
      (hb : ∀ t ∈ s.powerset, t.sum w ∈ B) (hs : 0 < s.card) :
      deriv (deriv (H s w B)) p * varp p ≤ collision s w p - (∑ j ∈ s.image w, (1+(((bin s w j).card:ℝ)-1)/2^(bin s w j).card)) := by
    have h := sum_le_sum (s:=s.powerset) (fun t ht => cost_loss hp hw hs (mem_powerset.mp ht))
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,affine_log s hp] at h
    have e : collision s w p =
        (∑ t ∈ s.powerset, s.card * ∑ u ∈ other s w t, fee s w t u p) +
        ∑ t ∈ s.powerset, lossK s w t p := by
      rw [collision_def,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro t ht
      simp only [lossK,mul_add,sum_add_distrib,← mul_sum,mul_comm _ (s.card:ℝ)]
    rw [e]
    apply le_of_mul_le_mul_right _ (vp hp)
    linarith only [spread_total hp hw hb,count_curvature hp s w,h]
  have probD_sum (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) (p : ℝ) :
      ∑ c ∈ statesD s w r, probD s w r c p = 1 := by
    unfold statesD probD
    rw [← prod_univ_sum _ (fun j : s.image w => fun k => pmf (remD s w r j) k p)]
    simp only [pmf_sum,prod_const_one]
  have budget_nn (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :
      0 ≤ budget s w r := by
    unfold budget coeffD
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by norm_num) _))
      (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have allD_subset {s : Finset ℕ} {w : ℕ → ℕ} {z : Σ _ : Finset ℕ, Finset ℕ} (hz : z ∈ allD s w) : z.1 ⊆ s ∧ z.2 ⊆ s := by
    obtain ⟨ht,hu⟩ := mem_sigma.mp hz
    exact ⟨mem_powerset.mp ht,(fiber_mem.mp (mem_sdiff.mp hu).1).1⟩
  have midD_mem {s : Finset ℕ} {w : ℕ → ℕ} {z : Σ _ : Finset ℕ, Finset ℕ} (hz : z ∈ allD s w) : midD s w z ∈ statesD s w (keyD w z) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [mem_range]
    exact Nat.lt_succ_of_le (common_le (allD_subset hz).1 (allD_subset hz).2 w j)
  have equal_keys {s : Finset ℕ} {w : ℕ → ℕ} {z y : Σ _ : Finset ℕ, Finset ℕ} (hz : z ∈ allD s w) (hy : y ∈ allD s w)
      (he : keyD w y = keyD w z) (hc : midD s w y = midD s w z) :
      y.1 ∈ family s w z.1 ∧ y.2 ∈ family s w z.2 := by
    obtain ⟨ha,hb⟩ := allD_subset hz
    obtain ⟨ha',hb'⟩ := allD_subset hy
    refine ⟨cnt_eq ha ha' ?_,cnt_eq hb hb' ?_⟩ <;> intro j hj <;>
      have h := congrFun he j <;> have h' := congrFun hc ⟨j,hj⟩ <;>
      simp only [keyD,diffs,Prod.mk.injEq,midD,common] at h h' <;> omega
  have debit_id {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} {z : Σ _ : Finset ℕ, Finset ℕ} (hz : z ∈ allD s w) :
      debit s w p z =
        budget s w (keyD w z) * probD s w (keyD w z) (midD s w z) p /
          (((family s w z.1).card:ℝ)*(family s w z.2).card) := by
    obtain ⟨ha,hb⟩ := allD_subset hz
    have he : probD s w (keyD w z) (midD s w z) p =
        restD s w (keyD w z) (common w z.1 z.2) p :=
      prod_coe_sort (s.image w) (fun j => pmf (remD s w (keyD w z) j) (common w z.1 z.2 j) p)
    rw [he,debit_def,budget_def,keyD_def,skew_eq ha hb,fee_def]
    ring

  -- A count difference and the coordinatewise minimum fix both count vectors.
  have set_budget {s : Finset ℕ} {w : ℕ → ℕ} {p : ℝ} {D : Finset (Σ _ : Finset ℕ, Finset ℕ)} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hD : D ⊆ allD s w)
      (r : ℕ → ℕ × ℕ) (c : s.image w → ℕ)
      (hr : ∀ y ∈ D, keyD w y = r) (hc : ∀ y ∈ D, midD s w y = c) :
      ∑ y ∈ D, debit s w p y ≤ budget s w r * probD s w r c p := by
    have hn : 0 ≤ budget s w r * probD s w r c p :=
      mul_nonneg (budget_nn _ _ _) (prod_nonneg (fun _ _ => pmf_nn _ _ hp))
    by_cases h : D.Nonempty
    · obtain ⟨z,hz⟩ := h
      have hz' := hD hz
      obtain ⟨ha,hb⟩ := allD_subset hz'
      let T := family s w z.1
      let U := family s w z.2
      have hT : 0 < (T.card:ℝ) := by exact_mod_cast family_pos ha w
      have hU : 0 < (U.card:ℝ) := by exact_mod_cast family_pos hb w
      have hmem (y) (hy : y ∈ D) : y.1 ∈ T ∧ y.2 ∈ U :=
        equal_keys hz' (hD hy) ((hr y hy).trans (hr z hz).symm) ((hc y hy).trans (hc z hz).symm)
      have hsize : (D.card:ℝ) ≤ (T.card:ℝ)*U.card := by
        have hs : D ⊆ T.sigma (fun _ => U) := fun y hy => mem_sigma.mpr (hmem y hy)
        have hu := card_le_card hs
        rw [card_sigma,sum_const,smul_eq_mul] at hu
        exact_mod_cast hu
      have he (y) (hy : y ∈ D) : debit s w p y =
          budget s w r * probD s w r c p / ((T.card:ℝ)*U.card) := by
        rw [debit_id (hD hy),hr y hy,hc y hy,family_eq (hmem y hy).1,family_eq (hmem y hy).2]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (mul_pos hT hU)]
      rw [mul_comm (D.card:ℝ)]
      exact mul_le_mul_of_nonneg_left hsize hn
    · rwa [not_nonempty_iff_eq_empty.mp h,sum_empty]

  -- Sum out the residual binomial law of the coordinatewise minima.
  have relation_budget {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : Finset ℕ) (w : ℕ → ℕ)
      (r : ℕ → ℕ × ℕ) :
      ∑ z ∈ (allD s w).filter (fun z => keyD w z = r), debit s w p z ≤ budget s w r := by
    let T := (allD s w).filter (fun z => keyD w z = r)
    have ht (z) (hz : z ∈ T) : midD s w z ∈ statesD s w r := by
      obtain ⟨hz,hr⟩ := mem_filter.mp hz
      rw [← hr]
      exact midD_mem hz
    rw [← sum_fiberwise_of_maps_to ht]
    calc
      _ ≤ ∑ c ∈ statesD s w r, budget s w r * probD s w r c p := by
        refine sum_le_sum ?_
        intro c hc
        apply set_budget hp _ r c
        · exact fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2
        · exact fun _ hy => (mem_filter.mp hy).2
        · exact fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1
      _ = budget s w r := by rw [← mul_sum,probD_sum,mul_one]
  have collision_bound {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : Finset ℕ) (w : ℕ → ℕ) :
      collision s w p ≤ budgetAll s w := by
    classical
    have ht (z) (hz : z ∈ allD s w) : keyD w z ∈ (allD s w).image (keyD w) :=
      mem_image_of_mem _ hz
    have h := sum_le_sum (s:=(allD s w).image (keyD w)) (fun r _ => relation_budget hp s w r)
    rw [sum_fiberwise_of_maps_to ht] at h
    rw [collision_def,sum_sigma']
    exact h
  exact ⟨endpoint hP hW hI hU,(curvature_bound hP hW hI hU).trans
    (sub_le_sub (collision_bound hP U W) le_rfl)⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-514729.R2.lean#L10-L49 (via LTS Wiki)
-- @SantaDemolisher
theorem mass_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) (i : ℕ) (hi : i < a n) :
    mass a p n i = mass a (1-p) n (a n - 1 - i) := by
  induction n generalizing i with
  | zero =>
    rw [h0] at hi ⊢
    interval_cases i <;> norm_num [mass]
  | succ n ih =>
    let w := a n
    let N := a (n+1)
    let d := N-w
    let j := N-1-i
    change i<N at hi
    have hw : w ≤ N := ha (Nat.le_succ n)
    have hj : j<N := by dsimp [j]; omega
    have e₁ : (if i<w then mass a p n i else 0) =
        (if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0) := by
      by_cases h : i<w
      · have hjd : d ≤ j := by dsimp [d,j]; omega
        have hid : j-d=w-1-i := by dsimp [d,j]; omega
        simp only [h, hjd, hj, and_self, if_true, hid]
        exact ih _ h
      · have hjd : ¬ d ≤ j := by dsimp [d,j]; omega
        simp [h,hjd]
    have e₂ : (if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
        (if j<w then mass a (1-p) n j else 0) := by
      by_cases h : d ≤ i
      · have hwj : j<w := by dsimp [d,j] at *; omega
        have hwi : i-d<w := by dsimp [d] at *; omega
        have heq : w-1-(i-d)=j := by dsimp [d,j] at *; omega
        simp only [h,hi,hwj,and_self,if_true]
        simpa only [← heq] using ih (i-d) hwi
      · have hwj : ¬ j<w := by dsimp [d,j] at *; omega
        simp [h,hwj]
    change p*(if i<w then mass a p n i else 0) +
        (1-p)*(if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
      (1-p)*(if j<w then mass a (1-p) n j else 0) +
        (1-(1-p))*(if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0)
    rw [e₁,e₂]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/mo-514729.R2.lean#L51-L61 (via LTS Wiki)
-- @SantaDemolisher
theorem entropy_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) : entropy a n p = entropy a n (1-p) := by
  unfold entropy
  congr 1
  let f (i : ℕ) := mass a (1-p) n i * Real.log (mass a (1-p) n i)
  calc
    _ = ∑ i ∈ Finset.range (a n), f (a n-1-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mass_reflection ha h0 n p i (Finset.mem_range.mp hi)]
    _ = _ := Finset.sum_range_reflect f (a n)


lemma reflect_second (f : ℝ → ℝ) (hs : ∀ x, f x = f (1-x))
    (hf : ∀ x ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x)
    (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv f) p = deriv (deriv f) (1-p) := by
  have mir (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : 1-x ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have d (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : deriv f x = -deriv f (1-x) := by
    have he := (hf _ (mir _ hx)).1.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub 1)
    have e : f ∘ (fun z : ℝ => 1-z) = f := funext fun z => (hs z).symm
    rw [e] at he
    simpa using he.deriv
  have he := ((hf _ (mir _ hp)).2.hasDerivAt.comp p ((hasDerivAt_id' p).const_sub 1)).neg
  have ht : HasDerivAt (deriv f) (-(deriv (deriv f) (1-p)*(-1))) p := by
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact d x hx
  simpa using ht.deriv

lemma entropy_second_reflect {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv (entropy a n)) p = deriv (deriv (entropy a n)) (1-p) := by
  refine reflect_second _ (entropy_reflection ha.monotone h₀ n) ?_ _ hp
  intro x hx
  exact ⟨(EntropyRegular.smooth_entropy_at a n 1 hx).differentiableAt_one,
    ((EntropyRegular.smooth_entropy_at a n 2 hx).derivWithin (m:=1) (by norm_num)).differentiableAt_one⟩

lemma weight_eq {a w : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (h₁ : w 0 = 1) (hw : ∀ i, w (i+1) = a (i+1) - a i) (n : ℕ) :
    (∑ i ∈ range (n+1), w i)+1 = a n := by
  induction n with
  | zero => simp [h₁,h₀]
  | succ n ih =>
    rw [sum_range_succ,hw]
    have he : a n < a (n+1) := ha (Nat.lt_succ_self n)
    omega

lemma weight_lt {a w : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (h₁ : w 0 = 1) (hw : ∀ i, w (i+1) = a (i+1) - a i) (n : ℕ)
    (t : Finset ℕ) (ht : t ∈ (range (n+1)).powerset) : t.sum w < a n := by
  have he := weight_eq ha h₀ h₁ hw n
  have hu : t.sum w ≤ ∑ i ∈ range (n+1), w i :=
    sum_le_sum_of_subset_of_nonneg (mem_powerset.mp ht) (fun _ _ _ => Nat.zero_le _)
  omega

lemma mass_subset {a w : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (h₁ : w 0 = 1) (hw : ∀ i, w (i+1) = a (i+1) - a i)
    (n : ℕ) (p : ℝ) (j : ℕ) :
    mass a (1-p) n j =
      ∑ t ∈ (range (n+1)).powerset with t.sum w = j, p^t.card * (1-p)^(n+1-t.card) := by
  induction n generalizing j with
  | zero =>
    rw [sum_filter,range_add_one,range_zero,sum_powerset_insert (notMem_empty 0)]
    by_cases h : j=0
    · simp [mass,h,h₁]
    by_cases k : j=1
    · simp [mass,k,h₁]
    simp [mass,h,k,h₁,Ne.symm h,Ne.symm k]
  | succ n ih =>
    let d := a (n+1)-a n
    have hh : a n < a (n+1) := ha (Nat.lt_succ_self n)
    change (1-p)*(if j < a n then mass a (1-p) n j else 0) +
        (1-(1-p))*(if d ≤ j ∧ j < a (n+1) then mass a (1-p) n (j-d) else 0) = _
    rw [show (1:ℝ)-(1-p)=p by ring,ih,ih,sum_filter,sum_filter,sum_filter,
      range_add_one (n:=n+1),sum_powerset_insert (notMem_range_self (n:=n+1))]
    rw [ite_sum_zero,ite_sum_zero,mul_sum,mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro t ht
      have hu := weight_lt ha h₀ h₁ hw n t ht
      have hc := card_le_card (mem_powerset.mp ht)
      rw [card_range] at hc
      have e : (n+1+1)-t.card = n+1-t.card+1 := by omega
      rw [e,pow_succ _ (n+1-t.card)]
      by_cases htj : t.sum w = j
      · simp only [htj,if_true,show j < a n by omega]; ring
      · simp [htj]
    · refine sum_congr rfl ?_
      intro t ht
      have hu := weight_lt ha h₀ h₁ hw n t ht
      have hi : n+1 ∉ t := fun h => notMem_range_self (mem_powerset.mp ht h)
      rw [sum_insert hi,card_insert_of_notMem hi,hw,pow_succ _ t.card,Nat.succ_sub_succ_eq_sub]
      unfold d
      have eta : (∑ x ∈ t, w x) = t.sum w := rfl
      simp only [eta]
      split_ifs <;> first | ring1 | (exfalso; omega)

theorem entropy_bounds {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    let J := U.image w
    let count := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => w i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum w = T.sum w ∧ ∀ j, count V j = count T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum w = T.sum w)) \ F T
    let L := D.image fun z j => (count z.1 j - count z.2 j, count z.2 j - count z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((count U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    let G := ∑ j ∈ J, (1 + ((count U j:ℝ)-1)/2^(count U j))
    (((n+1:ℕ):ℝ)*p ≤ 2-Real.sqrt 2 → deriv (deriv (entropy a n)) p < 0) ∧
      deriv (deriv (entropy a n)) p * (p*(1-p)) ≤ C - G := by
  intro w U J count F D L C G
  have h₁ : w 0 = 1 := by simp [w]
  have hw (i : ℕ) : w (i+1) = a (i+1)-a i := by simp [w]
  have hpos (i : ℕ) (_ : i ∈ range (n+1)) : 0 < w i := by
    cases i with
    | zero => simp [h₁]
    | succ i => rw [hw]; exact Nat.sub_pos_of_lt (ha (Nat.lt_succ_self i))
  have hI (t : Finset ℕ) (ht : t ∈ (range (n+1)).powerset) : t.sum w ∈ range (a n) :=
    mem_range.mpr (weight_lt ha h₀ h₁ hw n t ht)
  have he : entropy a n = fun z : ℝ =>
      ∑ j ∈ range (a n), let b := ∑ t ∈ (range (n+1)).powerset with t.sum w = j,
        z^t.card * (1-z)^((range (n+1)).card-t.card);
                         -b*Real.log b := by
    funext z
    rw [entropy_reflection ha.monotone h₀,entropy,← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro j _
    rw [mass_subset ha h₀ h₁ hw,card_range]
    simp only [neg_mul]
  rw [he]
  have hc := weighted_bounds hp hpos hI (by simp)
  exact ⟨fun hy => hc.1 (by simpa using hy),hc.2⟩

theorem strict_left {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hy : ((n+1:ℕ):ℝ)*p ≤ 2-Real.sqrt 2) : deriv (deriv (entropy a n)) p < 0 := by
  exact (entropy_bounds ha h₀ n hp).1 hy

theorem strict_endpoints {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hy : ((n+1:ℕ):ℝ)*min p (1-p) ≤ 2-Real.sqrt 2) :
    deriv (deriv (entropy a n)) p < 0 := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h] at hy
    exact strict_left ha h₀ n hp hy
  · rw [min_eq_right h] at hy
    rw [entropy_second_reflect ha h₀ n hp]
    exact strict_left ha h₀ n ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩ hy

/-! ## A two-weight family with arbitrarily many representations -/

lemma root_margin (n : ℕ) (hn : 5 ≤ n) :
    Real.sqrt n * ((n:ℝ)^2+1) < (2:ℝ)^(n+1) := by
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    have ha : ((n:ℝ)+1)*(((n:ℝ)+1)^2+1)^2 < 4*((n:ℝ)*((n:ℝ)^2+1)^2) := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      apply sub_pos.mp
      ring_nf
      positivity
    rw [pow_succ (2:ℝ) (n+1),mul_pow]
    linarith only [ih,ha]


lemma root_sharp (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt n * ((n:ℝ)^2+1)/(2:ℝ)^(n+1) < 1 + ((n:ℝ)-1)/2^n := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases h : 5 ≤ n
  · apply lt_of_lt_of_le ((div_lt_one (by positivity)).mpr (root_margin n h))
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr he) (by positivity))
  rw [div_lt_iff₀ (by positivity)]
  have ha : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr he
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  interval_cases n <;> norm_num

lemma extreme_counts {a b c d n : ℕ} (ha : a ≤ n) (_hb : b ≤ n)
    (hn : 2 ≤ n) (he : a+c*n = b+d*n) (h : c < d) :
    a=n ∧ b=0 ∧ d=c+1 := by
  have hu := Nat.mul_le_mul_right n (show c+1 ≤ d by omega)
  rw [add_mul,one_mul] at hu
  have hd : d ≤ c+1 := by
    by_contra! ht
    have hv := Nat.mul_le_mul_right n (show c+2 ≤ d by omega)
    rw [add_mul] at hv
    omega
  omega

set_option maxHeartbeats 2000000 in
theorem two_weight_budget {U : Finset ℕ} {W : ℕ → ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hJ : U.image W = {1,N})
    (h₁ : (U.filter (fun i => W i = 1)).card = N)
    (h₂ : (U.filter (fun i => W i = N)).card = N) :
    let J := U.image W
    let a := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => W i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum W = T.sum W ∧ ∀ j, a V j = a T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum W = T.sum W)) \ F T
    let L := D.image fun z j => (a z.1 j - a z.2 j, a z.2 j - a z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((a U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    C < (∑ j ∈ J, (1+(((a U j):ℝ)-1)/2^(a U j))) := by
  intro J a F D L C
  classical
  let bin (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) : Finset ℕ := s.filter (fun i => w i = j)
  let family (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) : Finset (Finset ℕ) :=
    s.powerset.filter fun u => u.card = t.card ∧ u.sum w = t.sum w ∧
      ∀ j, (bin u w j).card = (bin t w j).card
  let fiber (s : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) :=
    s.powerset.filter (fun t => t.sum w = j)
  let other (s : Finset ℕ) (w : ℕ → ℕ) (t : Finset ℕ) :=
    fiber s w (t.sum w) \ family s w t
  let diffs (w : ℕ → ℕ) (t u : Finset ℕ) (j : ℕ) : ℕ × ℕ :=
    ((bin t w j).card - (bin u w j).card,(bin u w j).card - (bin t w j).card)
  let spanD (r : ℕ → ℕ × ℕ) (j : ℕ) : ℕ := (r j).1 + (r j).2
  let orderD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℕ :=
    ∑ j ∈ s.image w, spanD r j
  let skewD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℝ :=
    ∑ j ∈ s.image w, (((r j).1:ℝ)-(r j).2)
  let multD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) : ℝ :=
    ∏ j ∈ s.image w, ((bin s w j).card.choose (spanD r j):ℝ)
  let coeffD (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :=
    Real.sqrt (multD s w r) / (2:ℝ)^(orderD s w r)
  let allD (s : Finset ℕ) (w : ℕ → ℕ) :=
    s.powerset.sigma (fun t => other s w t)
  let keyD (w : ℕ → ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) :=
    diffs w z.1 z.2
  let budget (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :=
    coeffD s w r * ((s.card:ℝ) + (skewD s w r)^2)
  let budgetAll (s : Finset ℕ) (w : ℕ → ℕ) :=
    ∑ r ∈ (allD s w).image (keyD w), budget s w r
  let oneRel (n j : ℕ) : ℕ × ℕ :=
    if j=1 then (n,0) else if j=n then (0,1) else (0,0)
  let twoRel (n j : ℕ) : ℕ × ℕ :=
    ((oneRel n j).2,(oneRel n j).1)
  have keyD_def (w : ℕ → ℕ) (z : Σ _ : Finset ℕ, Finset ℕ) : keyD w z = diffs w z.1 z.2 := rfl
  have twoRel_def (n j : ℕ) : twoRel n j = ((oneRel n j).2,(oneRel n j).1) := rfl
  have family_mem {s t : Finset ℕ} {w : ℕ → ℕ} {u : Finset ℕ} :
      u ∈ family s w t ↔ u ⊆ s ∧ u.card = t.card ∧ u.sum w = t.sum w ∧
        ∀ j, (bin u w j).card = (bin t w j).card := by
    classical
    simp only [family,mem_filter,mem_powerset]
  have fiber_mem {s t : Finset ℕ} {w : ℕ → ℕ} {j : ℕ} : t ∈ fiber s w j ↔ t ⊆ s ∧ t.sum w = j := by
    simp only [fiber,mem_filter,mem_powerset]
  have cnt_sum {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      ∑ j ∈ s.image w, (bin t w j).card = t.card := by
    have he := sum_fiberwise_of_maps_to (s:=t) (t:=s.image w) (g:=w)
      (fun _ hi => mem_image_of_mem w (ht hi)) (fun _ => (1:ℕ))
    simpa only [bin,sum_const,smul_eq_mul,mul_one] using he
  have val_sum {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) :
      ∑ j ∈ s.image w, (bin t w j).card * j = t.sum w := by
    rw [← sum_fiberwise_of_maps_to (s:=t) (t:=s.image w) (g:=w)
      (fun _ hi => mem_image_of_mem w (ht hi)) w]
    refine sum_congr rfl ?_
    intro j hj
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun i hi => (mem_filter.mp hi).2.symm)
  have cnt_eq {s t u : Finset ℕ} {w : ℕ → ℕ} (ht : t ⊆ s) (hu : u ⊆ s)
      (hc : ∀ j ∈ s.image w, (bin u w j).card = (bin t w j).card) : u ∈ family s w t := by
    apply family_mem.mpr
    refine ⟨hu,?_,?_,?_⟩
    · rw [← cnt_sum ht w,← cnt_sum hu w]
      exact sum_congr rfl hc
    · rw [← val_sum ht w,← val_sum hu w]
      exact sum_congr rfl (fun j hj => congrArg (·*j) (hc j hj))
    · intro j
      by_cases hj : j ∈ s.image w
      · exact hc j hj
      have he (a : Finset ℕ) (ha : a ⊆ s) : bin a w j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        exact hj (mem_image.mpr ⟨i,ha hi,h⟩)
      rw [he u hu,he t ht]
  have cnt_le {s t : Finset ℕ} (ht : t ⊆ s) (w : ℕ → ℕ) (j : ℕ) : (bin t w j).card ≤ (bin s w j).card := card_le_card (filter_subset_filter _ ht)
  have budget_nn (s : Finset ℕ) (w : ℕ → ℕ) (r : ℕ → ℕ × ℕ) :
      0 ≤ budget s w r := by
    unfold budget coeffD
    positivity
  have allD_subset {s : Finset ℕ} {w : ℕ → ℕ} {z : Σ _ : Finset ℕ, Finset ℕ} (hz : z ∈ allD s w) : z.1 ⊆ s ∧ z.2 ⊆ s := by
    obtain ⟨ht,hu⟩ := mem_sigma.mp hz
    exact ⟨mem_powerset.mp ht,(fiber_mem.mp (mem_sdiff.mp hu).1).1⟩
  have off_pair {s t : Finset ℕ} {w : ℕ → ℕ} {n : ℕ} (hJ : s.image w = {1,n}) (ht : t ⊆ s) (j : ℕ) (h : j ≠ 1) (h' : j ≠ n) :
      (bin t w j).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hx : j ∈ s.image w := mem_image.mpr ⟨i,ht hi,he⟩
    simp [hJ,h,h'] at hx
  have oriented {s t u : Finset ℕ} {w : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (hJ : s.image w = {1,n})
      (h₁ : (bin s w 1).card = n)
      (ht : t ⊆ s) (hu : u ⊆ s) (he : t.sum w = u.sum w)
      (hk : (bin t w n).card < (bin u w n).card) : diffs w t u = oneRel n := by
    have hm : (1:ℕ) ≠ n := by omega
    rw [← val_sum ht w,← val_sum hu w,hJ] at he
    simp only [sum_pair hm,mul_one] at he
    obtain ⟨ha,hb,hc⟩ := extreme_counts ((cnt_le ht w 1).trans_eq h₁)
      ((cnt_le hu w 1).trans_eq h₁) hn he hk
    funext j
    by_cases h : j=1
    · subst j; simp [oneRel,diffs,ha,hb]
    by_cases h' : j=n
    · subst j; simp [oneRel,diffs,h,hc]
    simp [oneRel,diffs,h,h',off_pair hJ ht j h h',off_pair hJ hu j h h']
  have two_relations {s : Finset ℕ} {w : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (hJ : s.image w = {1,n})
      (h₁ : (bin s w 1).card = n) :
      (allD s w).image (keyD w) ⊆ {oneRel n,twoRel n} := by
    classical
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨ht,hu⟩ := allD_subset hz
    obtain ⟨hx,hf⟩ := mem_sdiff.mp (mem_sigma.mp hz).2
    have he := (fiber_mem.mp hx).2
    rcases lt_trichotomy (bin z.1 w n).card (bin z.2 w n).card with h|h|h
    · rw [keyD_def,oriented hn hJ h₁ ht hu he.symm h]
      exact mem_insert_self ..
    · exfalso
      apply hf
      have hm : (1:ℕ) ≠ n := by omega
      rw [← val_sum ht w,← val_sum hu w,hJ] at he
      simp only [sum_pair hm,mul_one,h] at he
      apply cnt_eq ht hu
      intro j hj
      rw [hJ,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> omega
    · have hv := oriented hn hJ h₁ hu ht he h
      have hs : keyD w z = twoRel n := by
        funext j
        rw [twoRel_def,← hv]
      exact mem_insert_of_mem (mem_singleton.mpr hs)
  have two_budget {s : Finset ℕ} {w : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (hJ : s.image w = {1,n})
      (h₁ : (bin s w 1).card = n) (h₂ : (bin s w n).card = n) :
      budgetAll s w < (∑ j ∈ s.image w, (1+(((bin s w j).card:ℝ)-1)/2^(bin s w j).card)) := by
    classical
    have hm : (1:ℕ) ≠ n := by omega
    have hc : s.card = n+n := by
      have hx := cnt_sum (Subset.refl s) w
      rw [hJ,sum_pair hm,h₁,h₂] at hx
      exact hx.symm
    have hA : budget s w (oneRel n) =
        Real.sqrt n * ((n:ℝ)^2+1)/(2:ℝ)^(n+1) := by
      unfold budget coeffD multD orderD skewD
      rw [hc,hJ,prod_pair hm,sum_pair hm,sum_pair hm]
      simp only [oneRel,spanD,h₁,h₂,if_true,if_neg hm.symm,add_zero,zero_add,
        Nat.cast_add,Nat.choose_one_right,Nat.choose_self,Nat.cast_zero,Nat.cast_one,one_mul]
      ring
    have hB : budget s w (twoRel n) = budget s w (oneRel n) := by
      unfold budget coeffD multD orderD skewD
      rw [hc,hJ,prod_pair hm,sum_pair hm,sum_pair hm,prod_pair hm,sum_pair hm,sum_pair hm]
      simp only [twoRel,oneRel,spanD,h₁,h₂,if_true,if_neg hm.symm,add_zero,zero_add]
      ring
    have hne : oneRel n ≠ twoRel n := by
      intro h
      have he := congrArg (fun f : ℕ → ℕ × ℕ => (f n).2) h
      simp [oneRel,twoRel,hm.symm] at he
    have hi : budget s w (oneRel n) < 1+((n:ℝ)-1)/2^n := by
      rw [hA]
      exact root_sharp n hn
    apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (two_relations hn hJ h₁)
      (fun r _ _ => budget_nn s w r))
    rw [sum_pair hne,hB,hJ,sum_pair hm,h₁,h₂]
    exact add_lt_add hi hi
  exact two_budget hN hJ h₁ h₂

/-- A genuinely colliding family. There are N copies of each of 1 and N. -/
theorem repeated_pair_strict {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    {n N : ℕ} (hN : 2 ≤ N) :
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    U.image w = {1,N} →
    (U.filter (fun i => w i = 1)).card = N →
    (U.filter (fun i => w i = N)).card = N →
    ∀ p ∈ Set.Ioo (0:ℝ) 1, deriv (deriv (entropy a n)) p < 0 := by
  intro w U hJ h₁ h₂ p hp
  have h := (entropy_bounds ha h₀ n hp).2
  have hm := two_weight_budget hN hJ h₁ h₂
  exact neg_of_mul_neg_left (lt_of_le_of_lt h (sub_neg.mpr hm))
    (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))

/-- The two closed intervals on which strict concavity holds unconditionally. -/
theorem strict_endpoint_intervals {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    (n : ℕ) :
    let c := (2-Real.sqrt 2)/((n+1:ℕ):ℝ)
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) c) (entropy a n) ∧
    StrictConcaveOn ℝ (Set.Icc (1-c) (1:ℝ)) (entropy a n) := by
  intro c
  have hm : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hc : c ≤ 1 := by
    have h := (threshold _ (le_refl (2-Real.sqrt 2))).1
    apply (div_le_iff₀ hp).mpr
    linarith only [h,hm]
  constructor
  · apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (EntropyRegular.continuous_entropy a n).continuousOn
    rw [interior_Icc]
    intro x hx
    exact strict_left ha h₀ n ⟨hx.1,hx.2.trans_le hc⟩ ((le_div_iff₀' hp).mp hx.2.le)
  · apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (EntropyRegular.continuous_entropy a n).continuousOn
    rw [interior_Icc]
    intro x hx
    have h : 1-c < x := hx.1
    exact strict_endpoints ha h₀ n ⟨by linarith only [h,hc],hx.2⟩
      ((le_div_iff₀' hp).mp ((min_le_right x (1-x)).trans (show 1-x ≤ c by linarith only [h])))

/-- An explicit family satisfying strict concavity on the full closed interval. -/
theorem repeated_pair_concave {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2)
    {n N : ℕ} (hN : 2 ≤ N) :
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    U.image w = {1,N} →
    (U.filter (fun i => w i = 1)).card = N →
    (U.filter (fun i => w i = N)).card = N →
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (entropy a n) := by
  intro w U hJ h₁ h₂
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (EntropyRegular.continuous_entropy a n).continuousOn
  rw [interior_Icc]
  exact repeated_pair_strict ha h₀ (n:=n) hN hJ h₁ h₂

/-- The multiplicity-sensitive criterion gives concavity on the closed interval.
A strict margin gives strict concavity there. -/
theorem signed_concavity {a : ℕ → ℕ} (ha : StrictMono a) (h₀ : a 0 = 2) (n : ℕ) :
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    let J := U.image w
    let count := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => w i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum w = T.sum w ∧ ∀ j, count V j = count T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum w = T.sum w)) \ F T
    let L := D.image fun z j => (count z.1 j - count z.2 j, count z.2 j - count z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((count U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    let G := ∑ j ∈ J, (1 + ((count U j:ℝ)-1)/2^(count U j))
    (C ≤ G → ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (entropy a n)) ∧
    (C < G → StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (entropy a n)) := by
  intro w U J count F D L C G
  constructor
  · intro h
    apply EntropyRegular.of_curvature
    intro p hp
    exact nonpos_of_mul_nonpos_left
      ((entropy_bounds ha h₀ n hp).2.trans (sub_nonpos.mpr h)) (mul_pos hp.1 (sub_pos.mpr hp.2))
  · intro h
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (EntropyRegular.continuous_entropy a n).continuousOn
    rw [interior_Icc]
    intro p hp
    exact neg_of_mul_neg_left
      (lt_of_le_of_lt (entropy_bounds ha h₀ n hp).2 (sub_neg.mpr h))
      (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))

/-- The remaining biases for distinct coordinate weights. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ n,
    (∃ i < a n, 2 < (2:ℝ)^(n+1)*mass a (1/2) n i) →
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    let J := U.image w
    let count := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => w i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum w = T.sum w ∧ ∀ j, count V j = count T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum w = T.sum w)) \ F T
    let L := D.image fun z j => (count z.1 j - count z.2 j, count z.2 j - count z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((count U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    let G := ∑ j ∈ J, (1 + ((count U j:ℝ)-1)/2^(count U j))
    G < C →
    Set.InjOn w ↑(range (n+1)) →
    ∀ p ∈ Set.Ioo (0:ℝ) 1, p ≤ 1/2 → 2-Real.sqrt 2 < ((n+1:ℕ):ℝ)*p →
    deriv (deriv (entropy a n)) p ≤ 0

/-- The remaining biases for repeated coordinate weights. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), StrictMono a → a 0 = 2 → ∀ n,
    (∃ i < a n, 2 < (2:ℝ)^(n+1)*mass a (1/2) n i) →
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    let J := U.image w
    let count := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => w i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum w = T.sum w ∧ ∀ j, count V j = count T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum w = T.sum w)) \ F T
    let L := D.image fun z j => (count z.1 j - count z.2 j, count z.2 j - count z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((count U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    let G := ∑ j ∈ J, (1 + ((count U j:ℝ)-1)/2^(count U j))
    G < C →
    (∃ i ∈ range (n+1), ∃ j ∈ range (n+1), w i = w j ∧ i ≠ j) →
    ∀ p ∈ Set.Ioo (0:ℝ) 1, p ≤ 1/2 → 2-Real.sqrt 2 < ((n+1:ℕ):ℝ)*p →
    deriv (deriv (entropy a n)) p ≤ 0

theorem main : H1 → H2 → OMA.R_mo_514729_R5.H2 := by
  intro distinct repeated a ha h₀ n hm p hp
  have lower (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hh : u ≤ 1/2) :
      deriv (deriv (entropy a n)) u ≤ 0 := by
    by_cases hy : ((n+1:ℕ):ℝ)*u ≤ 2-Real.sqrt 2
    · exact (strict_left ha h₀ n hu hy).le
    let w : ℕ → ℕ := fun i => if i=0 then 1 else a i-a (i-1)
    let U := range (n+1)
    let J := U.image w
    let count := fun (T : Finset ℕ) (j : ℕ) => (T.filter (fun i => w i = j)).card
    let F := fun T : Finset ℕ => U.powerset.filter fun V =>
      V.card = T.card ∧ V.sum w = T.sum w ∧ ∀ j, count V j = count T j
    let D := U.powerset.sigma fun T => (U.powerset.filter (fun V => V.sum w = T.sum w)) \ F T
    let L := D.image fun z j => (count z.1 j - count z.2 j, count z.2 j - count z.1 j)
    let C : ℝ := ∑ r ∈ L,
      Real.sqrt (∏ j ∈ J, ((count U j).choose ((r j).1 + (r j).2) : ℝ)) /
        (2:ℝ)^(∑ j ∈ J, ((r j).1 + (r j).2)) *
          ((U.card:ℝ) + (∑ j ∈ J, (((r j).1:ℝ)-(r j).2))^2)
    let G := ∑ j ∈ J, (1 + ((count U j:ℝ)-1)/2^(count U j))
    by_cases hb : C ≤ G
    · have he : deriv (deriv (entropy a n)) u * (u*(1-u)) ≤ C - G :=
        (entropy_bounds ha h₀ n hu).2
      have hv : 0 < u*(1-u) := mul_pos hu.1 (sub_pos.mpr hu.2)
      exact nonpos_of_mul_nonpos_left (he.trans (sub_nonpos.mpr hb)) hv
    by_cases hi : Set.InjOn w ↑(range (n+1))
    · exact distinct a ha h₀ n hm (lt_of_not_ge hb) hi u hu hh (lt_of_not_ge hy)
    apply repeated a ha h₀ n hm (lt_of_not_ge hb) _ u hu hh (lt_of_not_ge hy)
    unfold Set.InjOn at hi
    push Not at hi
    exact hi
  by_cases hh : p ≤ 1/2
  · exact lower p hp hh
  rw [entropy_second_reflect ha h₀ n hp]
  exact lower _ ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩ (by linarith)

end OMA.R_mo_514729_R5_H2_R1
