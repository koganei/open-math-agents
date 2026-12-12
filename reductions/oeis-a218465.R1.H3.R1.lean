import OMAReductions.R_oeis_a218465_R1
import Mathlib

-- Reduction of the Galois group step for A218465
-- Credit: @koganei
-- Original conjecture by Zhi-Wei Sun. Parent reduction by @EN1AK.
-- The sparse identity, unit-disk argument and special cases were discussed by
-- @ckpxgfnksd-max on the statement PR (https://github.com/lefttosolve2/open-math-agents/pull/61708#issuecomment-7623813852).
-- Here one takes the product of roots of a monic factor modulo every prime
-- dividing n+1. This imposes simultaneous congruences on its constant term.
-- The proof below bounds the number of surviving degrees by elementary counting.
-- Separately, it computes a square class for the discriminant, uses the Mathlib
-- one-collision theorem by Thomas Browning and derives transpositions from odd
-- prime valuations, in particular for every degree congruent to 2 modulo 4.
-- A fourth-order expansion plus a residue count proves that the transposition
-- criterion itself holds for a set of degrees of natural density one.

namespace OMA.R_oeis_a218465_R1_H3_R1
open OMA.S_oeis_a218465 Polynomial Finset

lemma digit_step (n : ℕ) :
    S (n+1) = S n * X + C (2*(n:ℤ)+3) := by
  unfold S
  rw [sum_range_succ, sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,pow_succ,mul_assoc]
  · rw [Nat.sub_self,pow_zero,mul_one]
    congr 1

lemma digit_degree (n : ℕ) : (S n).Monic ∧ (S n).natDegree = n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [digit_step]
    have hm := ih.1.mul monic_X
    have hd : (S n*X).natDegree = n+1 := by rw [ih.1.natDegree_mul monic_X, ih.2,natDegree_X]
    refine ⟨hm.add_of_left ?_,?_⟩
    · exact degree_C_le.trans_lt (by rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast Nat.succ_pos n)
    · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hd,natDegree_C]; omega),hd]

lemma digit_const (n : ℕ) : (S n).eval 0 = 2*(n:ℤ)+1 := by
  cases n with
  | zero => simp [S]
  | succ n => rw [digit_step];simp;ring

lemma digit_one (n : ℕ) : (S n).eval 1 = ((n:ℤ)+1)^2 := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [digit_step];simp [ih];ring

lemma digit_first (n : ℕ) :
    (X-1)*S n = X^(n+1) + 2*(∑ i ∈ range n, X^(i+1)) - C (2*(n:ℤ)+1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [digit_step,mul_add,← mul_assoc,ih,sum_range_succ']
    rw [show (∑ i ∈ range n, (X:ℤ[X])^(i+1+1)) = (∑ i ∈ range n, X^(i+1))*X by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => pow_succ _ _]
    simp only [map_add,map_mul,map_natCast,map_ofNat,map_one,Nat.cast_add,Nat.cast_one]
    ring

lemma digit_sparse (n : ℕ) :
    (X-1)^2 * S n = X^(n+1)*(X+1)-C (2*(n:ℤ)+3)*X + C (2*(n:ℤ)+1) := by
  induction n with
  | zero => simp [S];ring
  | succ n ih =>
    rw [digit_step,mul_add,← mul_assoc,ih,pow_succ _ (n+1)]
    simp only [map_add,map_mul,map_natCast,map_ofNat,map_one,Nat.cast_add,Nat.cast_one]
    ring

lemma outside_disk (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hr : eval z ((S n).map (Int.castRingHom ℂ)) = 0) : 1 < ‖z‖ := by
  by_contra! h
  have hz : z ≠ 1 := by
    intro hz
    subst z
    have ht := eval_map_apply (p:=S n) (Int.castRingHom ℂ) 1
    rw [map_one,hr,digit_one] at ht
    have he : (0:ℂ) = ((n:ℂ)+1)^2 := by simpa using ht
    exact (pow_ne_zero 2 (by norm_cast : (n:ℂ)+1 ≠ 0)) he.symm
  have hr' : z.re < 1 := by
    have he := (Complex.re_le_norm z).trans h
    apply lt_of_le_of_ne he
    intro hz'
    apply hz
    apply Complex.ext
    · simpa
    · have hsq := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply,hz'] at hsq
      rw [Complex.one_im]
      nlinarith [norm_nonneg z]
  have hb (i : ℕ) : (z^i).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  have hs : (∑ i ∈ range n, (z^(i+1)).re) < (n:ℝ) := by
    calc
      _ < ∑ _i ∈ range n, (1:ℝ) := by
        apply sum_lt_sum (fun i _ => hb _)
        exact ⟨0,mem_range.mpr hn,by simpa⟩
      _ = _ := by simp
  have he := congrArg (fun P : ℤ[X] => eval z (P.map (Int.castRingHom ℂ))) (digit_first n)
  have he' : z^(n+1) + 2*(∑ i ∈ range n, z^(i+1)) = 2*(n:ℂ)+1 := by
    simpa [hr,Polynomial.map_sum,eval_finsetSum,sub_eq_zero] using he.symm
  have hre := congrArg Complex.re he'
  norm_num [Complex.mul_re,Complex.re_sum] at hre
  linarith [hb (n+1)]

lemma root_norm_product (s : Multiset ℂ) (hs : 0 < s.card)
    (he : ∀ x ∈ s, 1 < ‖x‖) : 1 < ‖(s.map (0 - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,zero_sub,norm_neg]
    have hx := he x (Multiset.mem_cons_self _ _)
    by_cases h : s = 0
    · simpa [h] using hx
    · have h' := ih (Multiset.card_pos.mpr h) (fun y hy => he y (Multiset.mem_cons_of_mem hy))
      exact one_lt_mul_of_lt_of_le hx h'.le

lemma large_constant {n : ℕ} (hn : 1 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : 0 < g.natDegree) (hf : g ∣ S n) :
    1 < (g.eval 0).natAbs := by
  let φ := Int.castRingHom ℂ
  have h := IsAlgClosed.splits (g.map φ)
  have hs : 0 < (g.map φ).roots.card := by
    rw [← h.natDegree_eq_card_roots, hm.natDegree_map]
    exact hd
  have ht := root_norm_product _ hs (fun z hz => outside_disk n hn z
    (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ hf)
      ((mem_roots (hm.map φ).ne_zero).mp hz)))
  rw [← h.eval_eq_prod_roots_of_monic (hm.map _) 0, ← map_zero φ, eval_map_apply] at ht
  change 1 < ‖((g.eval 0:ℤ):ℂ)‖ at ht
  rw [Complex.norm_intCast] at ht
  have he : (1:ℤ) < |g.eval 0| := by exact_mod_cast ht
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

lemma factor_quotient_root {n p : ℕ} (hd : p ∣ n+1)
    {K : Type} [Field K] [CharP K p] (g : ℤ[X]) (hg : g ∣ S n) (z : K)
    (hz : eval z (g.map (Int.castRingHom K)) = 0) :
    (0-z)^(2*(n+1)) = 1 := by
  let φ := Int.castRingHom K
  have ht := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ hg) hz
  have he := congrArg (fun P : ℤ[X] => eval z (P.map φ)) (digit_sparse n)
  have hm : (n:K)+1 = 0 := by
    rw [← Nat.cast_add_one]
    exact (CharP.cast_eq_zero_iff K p _).mpr hd
  have hn : (n:K) = -1 := eq_neg_of_add_eq_zero_left hm
  have hu : 0 = z^(n+1)*(z+1)-((2:K)*n+3)*z+(2*n+1) := by
    simpa [ht,φ] using he
  have hf : (z^(n+1)-1)*(z+1) = 0 := by
    rw [hn] at hu
    linear_combination -hu
  rw [zero_sub,(even_two.mul_right (n+1)).neg_pow, Nat.mul_comm,pow_mul]
  rcases mul_eq_zero.mp hf with h|h
  · rw [sub_eq_zero.mp h, one_pow]
  · rw [← pow_mul, Nat.mul_comm,pow_mul,eq_neg_of_add_eq_zero_left h, neg_sq,one_pow,one_pow]

lemma prod_exponent {K : Type} [CommMonoid K] (s : Multiset K) (f : K → K) (e : ℕ)
    (h : ∀ z ∈ s, f z ^ e = 1) : (s.map f).prod ^ e = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,mul_pow,h x (Multiset.mem_cons_self _ _),one_mul]
    exact ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))

lemma constant_mod {n p : ℕ} (hp : p.Prime) (hd : p ∣ n+1)
    (g : ℤ[X]) (hm : g.Monic) (hg : g ∣ S n) :
    (((g.eval 0:ℤ):ZMod p)) ^ (2*(n+1)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ := Int.castRingHom K
  have hs := IsAlgClosed.splits (g.map φ)
  have ht := prod_exponent (g.map φ).roots (fun z => 0-z) (2*(n+1)) fun z hz =>
    factor_quotient_root hd g hg z ((mem_roots (hm.map φ).ne_zero).mp hz)
  rw [← hs.eval_eq_prod_roots_of_monic (hm.map φ) 0,← map_zero φ, eval_map_apply] at ht
  apply (algebraMap (ZMod p) K).injective
  simpa [φ] using ht

theorem factor_constant_test {n p : ℕ} (hp : p.Prime) (hd : p ∣ n+1)
    (g : ℤ[X]) (hm : g.Monic) (hg : g ∣ S n) :
    p ∣ (g.eval 0).natAbs^(2*Nat.gcd (n+1) (p-1)) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he := constant_mod hp hd g hm hg
  let a := (g.eval 0).natAbs
  have hs : (a:ZMod p)^2 = ((g.eval 0:ℤ):ZMod p)^2 := by
    have ht : (a:ℤ)^2 = g.eval 0 ^ 2 := by simp [a]
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) ht
  have h : ((a:ZMod p)^2)^(n+1) = 1 := by rw [hs,← pow_mul,he]
  have ha : (a:ZMod p)^2 ≠ 0 := fun e => by rw [e,zero_pow (by omega)] at h;exact zero_ne_one h
  have hu := pow_gcd_eq_one.mpr ⟨h,ZMod.pow_card_sub_one_eq_one ha⟩
  have hm' : a^(2*Nat.gcd (n+1) (p-1)) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rwa [Nat.cast_pow,Nat.cast_one,pow_mul]
  rcases le_total 1 (a^(2*Nat.gcd (n+1) (p-1))) with hl|hl
  · exact (Nat.modEq_iff_dvd' hl).mp hm'.symm
  · rw [Nat.sub_eq_zero_of_le hl]; exact dvd_zero _


lemma split_coprime {n : ℕ} (hn : 1 ≤ n) (u v : ℤ[X]) (he : u*v = S n) :
    (u.eval 0).natAbs.Coprime (v.eval 0).natAbs := by
  refine Nat.coprime_of_dvd' fun k _ hu hv => Int.natCast_dvd_natCast.mp ?_
  have hd : (k:ℤ) ∣ (derivative (S n)).eval 0 := by
    rw [← he,derivative_mul,eval_add,eval_mul,eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hv) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hu) _)
  have hc : (k:ℤ) ∣ 2*(n:ℤ)+1 := by
    rw [← digit_const, ← he, eval_mul]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hu) _
  cases n with
  | zero => omega
  | succ n =>
    rw [digit_step,derivative_add,derivative_C,add_zero,derivative_mul] at hd
    simp only [eval_add,eval_mul,eval_X,mul_zero,zero_add,derivative_X,mul_one,digit_const] at hd
    convert dvd_sub hd (dvd_mul_of_dvd_right (dvd_sub hc hd) (n:ℤ)) using 1
    · rfl
    push_cast
    ring

theorem obstruction {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ Irreducible ((S n).map (Int.castRingHom ℚ))) :
    ∃ a b : ℕ, 1 < a ∧ a ≤ b ∧ a*b = 2*n+1 ∧ a.Coprime b ∧
      ∀ p : ℕ, p.Prime → p ∣ n+1 → p ∣ a ^ (2 * (n+1).gcd (p-1)) - 1 := by
  obtain ⟨hm,hdeg⟩ := digit_degree n
  have hr : ¬ Irreducible (S n) :=
    fun hg => h ((hm.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp hg)
  rw [hm.irreducible_iff_natDegree] at hr
  have hne : S n ≠ 1 := fun he => by rw [he,natDegree_one] at hdeg; omega
  push Not at hr
  obtain ⟨u,v,hu,hv,he,du,dv⟩ := hr hne
  have hd1 : u ∣ S n := by rw [← he];exact dvd_mul_right _ _
  have hd2 : v ∣ S n := by rw [← he];exact dvd_mul_left _ _
  have hh : (u.eval 0).natAbs * (v.eval 0).natAbs = 2*n+1 := by
    rw [← Int.natAbs_mul,← eval_mul,he,digit_const]
    exact_mod_cast (Int.natAbs_natCast (2*n+1))
  have hco := split_coprime hn u v he
  rcases le_total (u.eval 0).natAbs (v.eval 0).natAbs with hl|hl
  · exact ⟨_,_,large_constant hn u hu (Nat.pos_of_ne_zero du) hd1,hl,hh,hco,
      fun p hp hpd => factor_constant_test hp hpd u hu hd1⟩
  · exact ⟨_,_,large_constant hn v hv (Nat.pos_of_ne_zero dv) hd2,hl,
      by rw [mul_comm];exact hh, hco.symm, fun p hp hpd => factor_constant_test hp hpd v hv hd2⟩

/-- A sufficient criterion involving one large prime factor of n+1. -/
theorem large_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (ho : p ≠ 2)
    (hd : p ∣ n+1) (hg : (n+1).Coprime (p-1)) (hl : n + 2*p < 2*p^2) :
    Irreducible ((S n).map (Int.castRingHom ℚ)) := by
  by_contra h
  obtain ⟨a,b,ha,hab,he,_,ht⟩ := obstruction hn h
  have hodd : ¬ 2 ∣ a := by
    intro hh
    have h2 := dvd_mul_of_dvd_left hh b
    omega
  have hsm : a+1 < 2*p := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left a hab, Nat.mul_le_mul hh hh]
  specialize ht p hp hd
  rw [hg.gcd_eq_one,mul_one,show a^2-1 = (a-1)*(a+1) by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,Nat.mul_one,pow_two];omega] at ht
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho
  rcases hp.dvd_mul.mp ht with h | h
  · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
    omega
  · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h hsm
    omega

theorem prime_square {n p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hm : n+1 = p^2) :
    Irreducible ((S n).map (Int.castRingHom ℚ)) := by
  have h3 : 3 ≤ p := by have := hp.two_le;omega
  apply large_prime (p:=p) (by nlinarith) hp ho
  · rw [hm];exact dvd_pow_self p (by decide)
  · rw [hm]
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)
  · nlinarith

lemma cover_count (s I : Finset ℕ) (P : ℕ → ℕ → Prop) (B : ℕ → ℝ)
    (hc : ∀ m ∈ s, ∃ i ∈ I, P i m)
    (hb : ∀ i ∈ I, ∀ t : Finset ℕ, (∀ m ∈ t, P i m) → (t.card : ℝ) ≤ B i) :
    (s.card : ℝ) ≤ ∑ i ∈ I, B i := by
  classical
  let F := fun i => s.filter (P i)
  have hs : s ⊆ I.biUnion F := by
    intro m hm
    obtain ⟨i,hi,h⟩ := hc m hm
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hm,h⟩⟩
  have h := (card_le_card hs).trans card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => hb i hi (F i) fun _ hm => (mem_filter.mp hm).2

lemma divide_count (s : Finset ℕ) (P Q : ℕ → Prop) {B C : ℝ}
    (hc : ∀ m ∈ s, P m ∨ Q m)
    (h₁ : ∀ t : Finset ℕ, (∀ m ∈ t, P m) → (t.card : ℝ) ≤ B)
    (h₂ : ∀ t : Finset ℕ, (∀ m ∈ t, Q m) → (t.card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ B + C := by
  classical
  have h := add_le_add (h₁ (s.filter P) fun _ hm => (mem_filter.mp hm).2)
    (h₂ (s.filter (fun m => ¬ P m)) fun m hm =>
      (hc m (mem_filter.mp hm).1).resolve_left (mem_filter.mp hm).2)
  rwa [← Nat.cast_add, card_filter_add_card_filter_not] at h

lemma harmonic_sum (x : ℕ) :
    ∑ j ∈ Icc 1 x, 1 / (j : ℝ) ≤ 1 + Real.log x := by
  simpa [harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log x

lemma square_sum {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ∑ j ∈ Icc (d+1) x, 1 / (j : ℝ)^2 ≤ 1 / (d : ℝ) := by
  by_cases h : d+1 ≤ x
  · let g := fun j : ℕ => -(1 / ((j-1:ℕ) : ℝ))
    calc
      _ ≤ ∑ j ∈ Icc (d+1) x, (g (j+1) - g j) := by
        apply sum_le_sum
        intro j hj
        have h₁ := (mem_Icc.mp hj).1
        have h₂ : 1 < j := by omega
        have h₃ : (1 : ℝ) < j := by exact_mod_cast h₂
        have h₄ : 0 < (j:ℝ)-1 := by linarith
        simp only [g,Nat.add_sub_cancel,Nat.cast_sub h₂.le,Nat.cast_one]
        field_simp
        linarith
      _ ≤ _ := by
        rw [sum_Icc_sub h]
        simp only [g,Nat.add_sub_cancel]
        have hx : 0 ≤ 1 / (x : ℝ) := by positivity
        linarith
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    positivity

lemma legendre_bound (x k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    p * (∑ i ∈ range k, x / p ^ (1+i)) ≤ 2*x := by
  have hi : ∀ j : ℕ, p * (x / p ^ (1+j)) ≤ x / p ^ j := by
    intro j
    rw [add_comm,pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have ht : p * (∑ i ∈ range k, x / p ^ (1+i)) ≤
      ∑ i ∈ range k, x / p ^ i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hi i
  have hu : ∑ i ∈ range k, x / p ^ i ≤ ∑ i ∈ range (k+1), x / p ^ i :=
    sum_le_sum_of_subset (range_mono (by omega))
  rw [sum_range_succ',pow_zero,Nat.div_one] at hu
  simp only [add_comm 1] at ht ⊢
  nlinarith

lemma prime_mass (x p : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 x) :
    p * (∑ m ∈ s, m.factorization p) ≤ 2*x := by
  by_cases hp : Nat.Prime p
  · have he : (∑ m ∈ Icc 1 x, m.factorization p) = x.factorial.factorization p := by
      rw [Nat.factorial_eq_prod_range_add_one,
        Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i),
        ← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
      simp [add_comm 1]
    refine (Nat.mul_le_mul_left p (sum_le_sum_of_subset (f:=fun m => m.factorization p) hs)).trans ?_
    rw [he,Nat.factorization_factorial hp (Nat.lt_succ_self _),sum_Ico_eq_sum_range]
    exact legendre_bound _ _ hp.two_le
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma smooth_count {x y : ℕ} (hy : 1 ≤ y) (L : ℝ) (hL : 0 < L)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧
      L ≤ Real.log m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) :
    (s.card:ℝ) ≤ 2*x * Real.log y * (1 + Real.log y) / L := by
  have hy' : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have he (m : ℕ) (hm : m ∈ s) :
      Real.log m = ∑ p ∈ Icc 1 y, (m.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset _ _ _ (by simp)
    rw [Nat.support_factorization]
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨pr.pos,(hs m hm).2.2.2 p pr hd⟩
  rw [le_div_iff₀ hL]
  calc
    _ = ∑ _m ∈ s, L := by simp
    _ ≤ ∑ m ∈ s, Real.log m := sum_le_sum fun m hm => (hs m hm).2.2.1
    _ = ∑ p ∈ Icc 1 y, ∑ m ∈ s, (m.factorization p:ℝ) * Real.log p := by
      rw [sum_comm]
      exact sum_congr rfl he
    _ ≤ ∑ p ∈ Icc 1 y, (2*(x:ℝ) * Real.log y) * (1 / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hp
      have hp' : 0 < (p:ℝ) := by exact_mod_cast hp₁
      rw [← sum_mul,← Nat.cast_sum]
      have hq : (∑ m ∈ s, m.factorization p : ℕ) ≤ (2*(x:ℝ)) / p := by
        rw [le_div_iff₀ hp',mul_comm]
        exact_mod_cast prime_mass x p s fun m hm => mem_Icc.mpr ⟨(hs m hm).1,(hs m hm).2.1⟩
      calc
        _ ≤ ((∑ m ∈ s, m.factorization p : ℕ) : ℝ) * Real.log y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hp' (by exact_mod_cast hp₂)) (by positivity)
        _ ≤ (2*x/p)*Real.log y := mul_le_mul_of_nonneg_right hq hy'
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_sum y) (by positivity)

lemma multiples_progression {x d : ℕ} (hd : 0 < d)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ m.gcd (p-1) = d) :
    (s.card:ℝ) ≤ x * (1 + Real.log x) * (1 / (d : ℝ)^2) := by
  calc
    _ ≤ ∑ j ∈ Icc 1 x, ((x:ℝ)/d^2) * (1/j) := by
      apply cover_count s (Icc 1 x) (fun j m => 1 ≤ m ∧ m ≤ x ∧ d*(d*j+1) ∣ m)
      · intro m hm
        obtain ⟨h₁,h₂,p,hp,hm,hg⟩ := hs m hm
        have hp₁ := hp.two_le
        have hp₂ := Nat.le_of_dvd h₁ hm
        have h₃ : d ∣ p-1 := hg ▸ Nat.gcd_dvd_right _ _
        have h₄ : d ∣ m := hg ▸ Nat.gcd_dvd_left _ _
        obtain ⟨j,hj⟩ := h₃
        have h₅ := Nat.le_mul_of_pos_left j hd
        have h₆ := Nat.le_of_dvd (by omega : 0 < p-1) (show d ∣ p-1 from ⟨j,hj⟩)
        have h₇ : d.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h => by
          have := Nat.le_of_dvd hd h
          omega).symm
        refine ⟨j,mem_Icc.mpr ⟨?_,by omega⟩,h₁,h₂,?_⟩
        · by_contra! hh
          rw [show j = 0 by omega,mul_zero] at hj
          omega
        · rw [show d*j+1 = p by omega]
          exact h₇.mul_dvd_of_dvd_of_dvd h₄ hm
      · intro j hj t ht
        have hj₁ := (mem_Icc.mp hj).1
        have hc : t.card ≤ x / (d*(d*j+1)) := by
          rw [← Nat.card_multiples']
          apply card_le_card
          intro m hm
          obtain ⟨h₁,h₂,h₃⟩ := ht m hm
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h₃⟩
        calc
          _ ≤ (↑(x / (d*(d*j+1))) : ℝ) := by exact_mod_cast hc
          _ ≤ (x:ℝ) / (d*(d*j+1)) := by exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=x) (n:=d*(d*j+1)))
          _ ≤ (x:ℝ) / (d^2*j) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith [(show 0 ≤ (d:ℝ) by positivity)]
          _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (harmonic_sum x) (show 0 ≤ (x:ℝ)/d^2 by positivity)).trans ?_
      exact le_of_eq (by ring)

lemma large_gcd_count {x D : ℕ} (hx : 1 ≤ x) (hD : 0 < D)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ D < m.gcd (p-1)) :
    (s.card:ℝ) ≤ x * (1 + Real.log x) * (1 / (D:ℝ)) := by
  calc
    _ ≤ ∑ d ∈ Icc (D+1) x, x * (1 + Real.log x) * (1 / (d:ℝ)^2) := by
      apply cover_count s (Icc (D+1) x) (fun d m => 1 ≤ m ∧ m ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ m.gcd (p-1) = d)
      · intro m hm
        obtain ⟨h₁,h₂,p,hp,hm,hg⟩ := hs m hm
        exact ⟨_,mem_Icc.mpr ⟨hg,(Nat.le_of_dvd h₁ (Nat.gcd_dvd_left _ _)).trans h₂⟩,
          h₁,h₂,p,hp,hm,rfl⟩
      · exact fun _ hd => multiples_progression (by have := (mem_Icc.mp hd).1;omega)
    _ ≤ _ := by
      rw [← mul_sum]
      have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
      exact mul_le_mul_of_nonneg_left (square_sum hD x) (by positivity)

lemma lattice_count {x y a p : ℕ} (hy : 1 ≤ y) (ha : 1 < a) (hp : p.Prime)
    (hp' : y < p) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧ p ∣ m ∧ a ∣ 2*m-1) :
    (s.card:ℝ) ≤ (2*(x:ℝ)/y)*(1/a) + 1 := by
  have hstep {m k : ℕ} (hm : m ∈ s) (hk : k ∈ s) (h : m < k) :
      2*m/(a*p) < 2*k/(a*p) := by
    obtain ⟨h₁,_,h₂,h₃⟩ := hs m hm
    obtain ⟨_,_,h₄,h₅⟩ := hs k hk
    have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hpa => by
      have hd := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ 2) (hpa.trans h₃)
      rw [show 2*m - (2*m-1) = 1 by omega] at hd
      exact hp.not_dvd_one hd).symm
    have hd : a*p ∣ 2*k - 2*m := by
      apply hc.mul_dvd_of_dvd_of_dvd
      · rw [show 2*k-2*m = (2*k-1)-(2*m-1) by omega]
        exact Nat.dvd_sub h₅ h₃
      · exact Nat.dvd_sub (dvd_mul_of_dvd_right h₄ 2) (dvd_mul_of_dvd_right h₂ 2)
    have hq := Nat.le_of_dvd (by omega) hd
    change 2*m/(a*p) + 1 ≤ _
    rw [← Nat.add_div_right _ (Nat.mul_pos (by omega) hp.pos)]
    exact Nat.div_le_div_right (by omega)
  have hn : s.card ≤ 2*x / (a*p) + 1 := by
    rw [← card_range (2*x / (a*p) + 1)]
    apply card_le_card_of_injOn (fun m => 2*m / (a*p))
    · intro m hm
      have h := (hs m hm).2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro m hm k hk h
      rcases lt_trichotomy m k with h'|h'|h'
      · exact ((hstep hm hk h').ne h).elim
      · exact h'
      · exact ((hstep hk hm h').ne h.symm).elim
  calc
    _ ≤ (↑(2*x/(a*p)+1):ℝ) := by exact_mod_cast hn
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_one]
      apply add_le_add_left
      refine (Nat.cast_div_le (m:=2*x) (n:=a*p)).trans ?_
      push_cast
      rw [show (2*(x:ℝ)/y)*(1/a) = 2*x/(a*y) by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr

lemma candidate_primes {a d D N : ℕ} (ha : 1 < a) (hb : a ≤ 4^N)
    (hd : 1 ≤ d) (he : d ≤ D) :
    (a^(2*d)-1).primeFactors.card ≤ 4*D*N := by
  have h₁ : 1 < a^(2*d) := Nat.one_lt_pow (by omega) ha
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ (a^(2*d)-1).primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ (a^(2*d)-1).primeFactors, p :=
      prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ a^(2*d)-1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    _ ≤ a^(2*d) := Nat.sub_le _ _
    _ ≤ (4^N)^(2*D) :=
      (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = _ := by rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul];congr 1;ring

lemma fixed_count {x y a d D N : ℕ} (hy : 1 ≤ y) (ha : 1 < a) (hb : a ≤ 4^N)
    (hd : 1 ≤ d) (he : d ≤ D) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧ a ∣ 2*m-1 ∧
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m ∧ p ∣ a^(2*d)-1) :
    (s.card:ℝ) ≤ (4*(D:ℝ)*N) * ((2*(x:ℝ)/y)*(1/a) + 1) := by
  let I := (a^(2*d)-1).primeFactors.filter (fun p => y < p)
  calc
    _ ≤ ∑ _p ∈ I, ((2*(x:ℝ)/y)*(1/a) + 1) := by
      apply cover_count s I (fun p m => 1 ≤ m ∧ m ≤ x ∧ p ∣ m ∧ a ∣ 2*m-1)
      · intro m hm
        obtain ⟨h₁,h₂,h₃,p,hp,h₄,h₅,h₆⟩ := hs m hm
        have h₇ : 1 < a^(2*d) := Nat.one_lt_pow (by omega) ha
        exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h₆,by omega⟩,h₄⟩,h₁,h₂,h₅,h₃⟩
      · intro p hp
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
        exact lattice_count hy ha (Nat.mem_primeFactors.mp h₁).1 h₂
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_filter_le _ _).trans (candidate_primes ha hb hd he)

lemma small_gcd_count {x y A D N : ℕ} (hy : 1 ≤ y) (hA : A ≤ 4^N) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ x ∧
      ∃ a : ℕ, 1 < a ∧ a ≤ A ∧ a ∣ 2*m-1 ∧
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m ∧ p ∣ a^(2*d)-1) :
    (s.card:ℝ) ≤ (D:ℝ)*(4*D*N) * ((2*(x:ℝ)/y)*(1 + Real.log A) + A) := by
  calc
    _ ≤ ∑ a ∈ Icc 2 A, (D:ℝ)*(4*D*N) * ((2*(x:ℝ)/y)*(1/a) + 1) := by
      apply cover_count s (Icc 2 A) (fun a m => 1 ≤ m ∧ m ≤ x ∧ a ∣ 2*m-1 ∧
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧
        ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m ∧ p ∣ a^(2*d)-1)
      · intro m hm
        obtain ⟨h₁,h₂,a,ha,hb,h₃,h₄⟩ := hs m hm
        exact ⟨a,mem_Icc.mpr ⟨ha,hb⟩,h₁,h₂,h₃,h₄⟩
      · intro a ha t ht
        obtain ⟨ha,hb⟩ := mem_Icc.mp ha
        calc
          _ ≤ ∑ _d ∈ Icc 1 D, (4*(D:ℝ)*N) * ((2*(x:ℝ)/y)*(1/a) + 1) := by
            apply cover_count t (Icc 1 D) (fun d m => 1 ≤ m ∧ m ≤ x ∧ a ∣ 2*m-1 ∧
              ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m ∧ p ∣ a^(2*d)-1)
            · intro m hm
              obtain ⟨h₁,h₂,h₃,d,hd,he,h₄⟩ := ht m hm
              exact ⟨d,mem_Icc.mpr ⟨hd,he⟩,h₁,h₂,h₃,h₄⟩
            · intro d hd
              obtain ⟨hd,he⟩ := mem_Icc.mp hd
              exact fixed_count hy ha (hb.trans hA) hd he
          _ = _ := by simp [Nat.card_Icc,mul_assoc]
    _ ≤ ∑ a ∈ Icc 1 A, (D:ℝ)*(4*D*N) * ((2*(x:ℝ)/y)*(1/a) + 1) := by
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
        fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
      gcongr
      exact harmonic_sum _

/-- Count the surviving constants. An m in the exceptional set is small, smooth,
has a large gcd(m,p-1), or contributes a lattice point for one of the few
prime divisors of a^(2d)-1. The bound is uniform in the two cutoffs y,D. -/
lemma obstruction_count {y D N : ℕ} (hy : 1 ≤ y) (hD : 0 < D) (hN : 1 ≤ N)
    (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ 4^N ∧
      ∃ a : ℕ, 1 < a ∧ a^2 ≤ 2*m-1 ∧ a ∣ 2*m-1 ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a ^ (2 * m.gcd (p-1)) - 1) :
    (s.card:ℝ) ≤ 2*(2:ℝ)^N +
      (2*4^N * Real.log y * (1 + Real.log y) / (N / (2:ℝ)) +
      (4^N * (1 + Real.log (4^N)) * (1 / (D:ℝ)) +
      (D:ℝ)*(4*D*N) * ((2*4^N/y)*(1 + Real.log (2*2^N)) + 2*2^N))) := by
  let x : ℕ := 4^N
  let A : ℕ := 2*2^N
  have hA : A ≤ 4^N := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hN
    rw [pow_one] at h
    rw [show (4:ℕ) = 2*2 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ h
  have hx : 1 ≤ x := by exact Nat.one_le_pow _ _ (by decide)
  let B := fun m : ℕ => 1 ≤ m ∧ m ≤ x ∧
    ∃ a : ℕ, 1 < a ∧ a ≤ A ∧ a ∣ 2*m-1 ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a ^ (2 * m.gcd (p-1)) - 1
  apply divide_count s (fun m => m ∈ Icc 1 A) (fun m => A < m ∧ B m)
  · intro m hm
    obtain ⟨h₁,h₂,a,ha,hb,hc,ht⟩ := hs m hm
    rcases le_or_gt m A with h|h
    · exact .inl (mem_Icc.mpr ⟨h₁,h⟩)
    · have he : A^2 = 4*4^N := by
        unfold A
        rw [mul_pow,← pow_mul,mul_comm N, pow_mul]
        rfl
      have hl : a ≤ A := by nlinarith [hb.trans (Nat.sub_le _ _)]
      exact .inr ⟨h,h₁,h₂,a,ha,hl,hc,ht⟩
  · intro t ht
    have he : t.card ≤ (Icc 1 A).card := card_le_card fun m hm => ht m hm
    simp only [Nat.card_Icc,Nat.add_sub_cancel,A] at he
    exact_mod_cast he
  · intro t ht
    apply divide_count t (fun m => 1 ≤ m ∧ m ≤ x ∧
      (N:ℝ)/2 ≤ Real.log m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y)
      (fun m => B m ∧ ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m)
    · intro m hm
      obtain ⟨h,hb⟩ := ht m hm
      by_cases hq : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y
      · left
        refine ⟨hb.1,hb.2.1,?_,hq⟩
        have hp : 2^N ≤ m := by unfold A at h;omega
        have hu := Real.log_le_log (show 0 < (2:ℝ)^N by positivity)
          (show (2:ℝ)^N ≤ m by exact_mod_cast hp)
        rw [Real.log_pow] at hu
        nlinarith [Real.log_two_gt_d9]
      · push Not at hq
        obtain ⟨p,hp,hpd,hq⟩ := hq
        exact .inr ⟨hb,p,hp,hq,hpd⟩
    · intro u hu
      simpa [x] using smooth_count hy (N/(2:ℝ)) (by positivity) u hu
    · intro u hu
      apply divide_count u
        (fun m => 1 ≤ m ∧ m ≤ x ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ D < m.gcd (p-1))
        (fun m => 1 ≤ m ∧ m ≤ x ∧
          ∃ a : ℕ, 1 < a ∧ a ≤ A ∧ a ∣ 2*m-1 ∧
          ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧
          ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ m ∧ p ∣ a^(2*d)-1)
      · intro m hm
        obtain ⟨⟨h₁,h₂,a,ha,hb,hc,ht⟩,p,hp,hq,hpd⟩ := hu m hm
        rcases lt_or_ge D (m.gcd (p-1)) with h|h
        · exact .inl ⟨h₁,h₂,p,hp,hpd,h⟩
        · exact .inr ⟨h₁,h₂,a,ha,hb,hc,_,Nat.gcd_pos_of_pos_left _ h₁,h,
            p,hp,hq,hpd,ht p hp hpd⟩
      · intro v hv
        simpa [x] using large_gcd_count hx hD v hv
      · intro v hv
        simpa [x,A] using small_gcd_count hy hA v hv

open Filter Topology

/- Set D=N² and y=N⁸. After division by 4^N the leading term is
256 (log N)²/N, which tends to zero. -/
set_option maxHeartbeats 1000000 in
lemma cutoff_limit :
    Tendsto (fun N : ℕ =>
      (2*(2:ℝ)^N + (2*4^N * Real.log ((N:ℝ)^8) * (1 + Real.log ((N:ℝ)^8)) / (N / (2:ℝ)) +
      (4^N * (1 + Real.log (4^N)) * (1 / (N:ℝ)^2) +
      (N:ℝ)^2*(4*N^2*N) * ((2*4^N/(N:ℝ)^8)*(1 + Real.log (2*2^N)) + 2*2^N)))) / 4^N)
      atTop (𝓝 0) := by
  have hp (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  have hl (k : ℕ) : Tendsto (fun n : ℕ => (Real.log n)^k / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := ((hp 0).const_mul 2).add (((hl 1).const_mul 32).add
    (((hl 2).const_mul 256).add ((((hi.pow 2).const_mul (1+8*Real.log 2)).add
      (hi.const_mul (Real.log 4))).add (((hi.pow 3).const_mul (8*(1+Real.log 2))).add
        ((hp 5).const_mul 8)))))
  simp only [mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (4:ℝ) = 2*2 by norm_num,mul_pow]
  push_cast
  field_simp
  ring


/- Pass from the geometric cutoffs to all natural densities. -/
set_option maxHeartbeats 1000000 in
lemma density_zero_of_test (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, 1 ≤ n → P n → ∃ a b : ℕ, 1 < a ∧ a ≤ b ∧ a*b = 2*n+1 ∧ a.Coprime b ∧
      ∀ p : ℕ, p.Prime → p ∣ n+1 → p ∣ a ^ (2 * (n+1).gcd (p-1)) - 1) :
    Tendsto (fun x : ℕ => (((Icc 1 x).filter P).card : ℝ) / x) atTop (𝓝 0) := by
  let M := fun x : ℕ => Nat.log 4 x + 1
  have hM : Tendsto M atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (4^b)] with x hx
    exact (Nat.le_log_of_pow_le (by decide) hx).trans (Nat.le_succ _)
  have hu := (cutoff_limit.comp hM).const_mul 4
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with x hx
  let N := M x
  have hN : 1 ≤ N := Nat.succ_pos _
  have ht : x < 4^N := Nat.lt_pow_succ_log_self (by decide) x
  have he : (4:ℝ)^N ≤ 4*x := by
    have hq : 4^N ≤ 4*x := by
      unfold N M
      rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 4)]
      exact Nat.pow_log_le_self _ (by omega)
    exact_mod_cast hq
  let s := (Icc 1 x).filter P
  have hs := obstruction_count (y:=N^8) (D:=N^2) (N:=N)
    (Nat.one_le_pow _ _ hN) (by positivity) hN (s.image Nat.succ) (by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
      obtain ⟨a,b,ha,hab,hb,_,hd⟩ := h n hn₁ hp
      rw [show 2*n.succ - 1 = 2*n+1 by omega]
      exact ⟨by omega,by omega,a,ha,by rw [pow_two,← hb];exact Nat.mul_le_mul_left _ hab,
        ⟨b,hb.symm⟩,hd⟩)
  rw [card_image_of_injective _ Nat.succ_injective] at hs
  push_cast at hs
  calc
    _ ≤ 4 * ((s.card:ℝ) / 4^N) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (s.card:ℝ))).trans
        (le_of_eq (by ring))
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity)) (by norm_num)

open scoped Classical in
/-- The degrees left by the modular obstruction have natural density zero. -/
theorem residual_density :
    Tendsto (fun x : ℕ => (((Icc 1 x).filter (fun n =>
      ∃ a b : ℕ, 1 < a ∧ a ≤ b ∧ a*b = 2*n+1 ∧ a.Coprime b ∧
      ∀ p : ℕ, p.Prime → p ∣ n+1 → p ∣ a ^ (2 * (n+1).gcd (p-1)) - 1)).card : ℝ) / x)
      atTop (𝓝 0) :=
  density_zero_of_test _ fun _ _ h => h

open scoped Classical in
/-- Unconditionally, S_n is irreducible over the rationals for a set of
positive degrees of natural density one. -/
theorem irreducible_density :
    Tendsto (fun x : ℕ => (((Icc 1 x).filter (fun n =>
      Irreducible ((S n).map (Int.castRingHom ℚ)))).card : ℝ) / x) atTop (𝓝 1) := by
  let P := fun n : ℕ => Irreducible ((S n).map (Int.castRingHom ℚ))
  have hz := density_zero_of_test (fun n => ¬ P n) fun _ hn => obstruction hn
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have he : (((Icc 1 x).filter P).card:ℝ) + ((Icc 1 x).filter (fun n => ¬ P n)).card = x := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not,Nat.card_Icc,Nat.add_sub_cancel]
  change 1 - _ / (x:ℝ) = (((Icc 1 x).filter P).card:ℝ) / x
  field_simp
  linarith

open NumberField

lemma int_mem_prime {R : Type} [CommRing R] {p : ℕ} (P : Ideal R)
    [P.LiesOver (Ideal.span {(p:ℤ)})] (t : ℤ) :
    (t:R) ∈ P ↔ (p:ℤ) ∣ t := by
  rw [← Ideal.mem_span_singleton, P.mem_of_liesOver (Ideal.span {(p:ℤ)})]
  simp

lemma valuation_one {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (P : Ideal R)
    [P.LiesOver (Ideal.span {(p:ℤ)})] {u : ℤ}
    (hd : (p:ℤ) ∣ u) (he : ¬ (p:ℤ)^2 ∣ u) (hu : (u:R) ∈ P^2) :
    (p:R) ∈ P^2 := by
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h₁ : (p:R) ∈ P := by
    simpa using (int_mem_prime P (p:ℤ)).mpr (dvd_refl _)
  obtain ⟨v,rfl⟩ := hd
  have h₂ : ¬ (p:ℤ) ∣ v := fun h => he (by rw [pow_two];exact mul_dvd_mul_left _ h)
  obtain ⟨a,b,hab⟩ := hp'.coprime_iff_not_dvd.mpr h₂
  have h₃ := congrArg (fun z : ℤ => (z:R)) hab
  push_cast at h₃ hu
  have h₄ : (p:R) = (a:R)*(p*p) + (b:R)*(p*v) := by
    linear_combination -(p:R)*h₃
  rw [h₄]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ hu)
  rw [pow_two]
  exact Ideal.mul_mem_mul h₁ h₁

lemma inertia_moves {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (hr : (p:𝓞 K) ∈ P^2) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ σ ∈ P.inertia (K ≃ₐ[ℚ] K) := by
  let q := Ideal.span {(p:ℤ)}
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hq : q.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hq' : q ≠ ⊥ := (Ideal.span_singleton_eq_bot.not).mpr hp'.ne_zero
  have : q.IsMaximal := hq.isMaximal hq'
  have := IsGaloisGroup.of_isFractionRing (K ≃ₐ[ℚ] K) ℤ (𝓞 K) ℚ K
  have h₁ : Ideal.map (algebraMap ℤ (𝓞 K)) q ≤ P^2 := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
    simpa using hr
  have h₂ : Nat.card (P.inertia (K ≃ₐ[ℚ] K)) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn q,
      Ideal.ramificationIdxIn_eq_ramificationIdx q P (K ≃ₐ[ℚ] K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx q P hq']
    exact (Ideal.ramificationIdx'_ne_one_iff (h₁.trans (Ideal.pow_le_self (by decide)))).mpr h₁
  by_contra! h
  apply h₂
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => Subtype.ext ?_⟩,inferInstance⟩
  have h₃ (x : ↥(P.inertia (K ≃ₐ[ℚ] K))) : x.val = 1 :=
    by_contra fun hx => h _ hx x.property
  exact (h₃ _).trans (h₃ _).symm

lemma repeats_div_derivative {R : Type} [CommRing R] [DecidableEq R] (s : Multiset R) :
    ((s - s.dedup).map fun z => X - C z).prod ∣
      derivative ((s.map fun z => X - C z).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,derivative_mul,derivative_sub,derivative_X,
      derivative_C,sub_zero,one_mul]
    by_cases ha : a ∈ s
    · rw [Multiset.dedup_cons_of_mem ha,Multiset.cons_sub_of_le _ (Multiset.dedup_le s),
        Multiset.map_cons,Multiset.prod_cons]
      apply dvd_add _ (mul_dvd_mul_left _ ih)
      have h : X-C a ∣ (s.dedup.map fun z => X-C z).prod :=
        Multiset.dvd_prod (Multiset.mem_map.mpr ⟨a,Multiset.mem_dedup.mpr ha,rfl⟩)
      obtain ⟨g,hg⟩ := h
      refine ⟨g,?_⟩
      conv_lhs => rw [← Multiset.sub_add_cancel (Multiset.dedup_le s)]
      rw [Multiset.map_add,Multiset.prod_add,hg]
      ring
    · rw [Multiset.dedup_cons_of_notMem ha,Multiset.sub_cons,Multiset.erase_cons_head]
      exact dvd_add (Multiset.prod_dvd_prod_of_le
        (Multiset.map_le_map (Multiset.sub_le_self _ _))) (dvd_mul_of_dvd_right ih _)

open scoped Classical in
lemma few_collisions {R : Type} [CommRing R] [IsDomain R] (f : R[X])
    (hm : f.Monic) (hs : f.Splits)
    (h : ∀ g : R[X], g ∣ f → g ∣ derivative f → g.natDegree ≤ 1) :
    f.natDegree ≤ f.roots.toFinset.card + 1 := by
  classical
  let s := f.roots
  have he : f = (s.map fun z => X - C z).prod := hs.eq_prod_roots_of_monic hm
  have ht := h (((s-s.dedup).map fun z => X-C z).prod)
    (by rw [he];exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.sub_le_self _ _)))
    (by rw [he];exact repeats_div_derivative _)
  rw [natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_sub (Multiset.dedup_le s)] at ht
  rw [Multiset.card_toFinset,hs.natDegree_eq_card_roots]
  exact (Nat.sub_le_iff_le_add'.mp ht)

/-- The differential identity leaves just a linear polynomial modulo S_n. -/
lemma digit_differential (n : ℕ) :
    X * (X^2-1) * derivative (S n) =
    (C (n:ℤ) * X^2 - 3*X - C ((n:ℤ)+1)) * S n +
      (C (((n:ℤ)+1)*(2*n+3)) * X + C (((n:ℤ)+1)*(2*n+1))) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [digit_step,derivative_add,derivative_C,add_zero,derivative_mul,derivative_X,
      mul_one,mul_add,← mul_assoc,ih]
    simp only [Nat.cast_succ,map_add,map_mul,map_natCast,map_ofNat,map_one]
    ring

lemma common_degree {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : ((n:R)+1) * (2*n+3) ≠ 0)
    (g : R[X]) (hg : g ∣ (S n).map (algebraMap ℤ R))
    (hd : g ∣ derivative ((S n).map (algebraMap ℤ R))) : g.natDegree ≤ 1 := by
  let φ := algebraMap ℤ R
  have h := congrArg (Polynomial.map φ) (digit_differential n)
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    ← derivative_map] at h
  have hp : g ∣ C (φ (((n:ℤ)+1)*(2*n+3))) * X + C (φ (((n:ℤ)+1)*(2*n+1))) := by
    have he : g ∣ (Polynomial.map φ X * Polynomial.map φ (X^2-1) *
        derivative ((S n).map φ)) := dvd_mul_of_dvd_right hd _
    rw [Polynomial.map_X,h] at he
    exact (dvd_add_right (dvd_mul_of_dvd_right hg _)).mp he
  have hn' : φ (((n:ℤ)+1)*(2*n+3)) ≠ 0 := by simpa [φ] using hn
  have hdeg : (C (φ (((n:ℤ)+1)*(2*n+3))) * X + C (φ (((n:ℤ)+1)*(2*n+1)))).natDegree = 1 := by
    rw [natDegree_add_C,natDegree_C_mul hn',natDegree_X]
  exact (natDegree_le_of_dvd hp (fun h0 => by rw [h0,natDegree_zero] at hdeg;contradiction)).trans
    hdeg.le

lemma integral_splitting (u : ℤ[X]) (hm : u.Monic) :
    let f := u.map (Int.castRingHom ℚ)
    (u.map (algebraMap ℤ (𝓞 f.SplittingField))).Splits := by
  intro f
  let K := f.SplittingField
  have : NumberField K := @NumberField.mk _ _ inferInstance inferInstance
  let i := algebraMap (𝓞 K) K
  have he : (u.map (algebraMap ℤ (𝓞 K))).map i =
      f.map (algebraMap ℚ K) := by
    unfold i f
    rw [Polynomial.map_map,Polynomial.map_map]
    congr 1
  have hf : (u.map (algebraMap ℤ (𝓞 K)) |>.map i).Splits := by
    rw [he]
    exact SplittingField.splits f
  apply Splits.of_splits_map_of_injective (IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K) hf
  intro a ha
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq] at ha
  have hi : IsIntegral ℤ a := by
    refine ⟨u,hm,?_⟩
    change aeval a u = 0
    rw [← eval_map_algebraMap]
    exact (mem_roots (hm.map _).ne_zero).mp ha
  exact (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp hi

lemma integral_transport (u : ℤ[X]) (hm : u.Monic) :
    let f := u.map (Int.castRingHom ℚ)
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ e : (u.rootSet (𝓞 f.SplittingField)) ≃ (f.rootSet ℂ),
      ∀ (σ : f.Gal) (x : u.rootSet (𝓞 f.SplittingField)),
        e (MulAction.toPermHom f.Gal _ σ x) = Gal.galActionHom f ℂ σ (e x) := by
  intro f
  let h : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : NumberField f.SplittingField := @NumberField.mk _ _ inferInstance inferInstance
  let i := IsScalarTower.toAlgHom ℤ (𝓞 f.SplittingField) f.SplittingField
  have he : u.rootSet f.SplittingField = f.rootSet f.SplittingField := by
    have eq : u.map (algebraMap ℤ f.SplittingField) = f.map (algebraMap ℚ f.SplittingField) := by
      unfold f
      rw [Polynomial.map_map]
      congr 1
    simp only [rootSet,aroots_def,eq]
  let j : u.rootSet (𝓞 f.SplittingField) → f.rootSet f.SplittingField := fun x =>
    ⟨i x, he ▸ rootSet_mapsTo i x.property⟩
  have hj : Function.Bijective j := by
    refine ⟨fun x y hxy => Subtype.ext
      (IsIntegralClosure.algebraMap_injective (𝓞 f.SplittingField) ℤ f.SplittingField (congrArg (fun z : f.rootSet f.SplittingField => z.val) hxy)), ?_⟩
    intro y
    have hs := (integral_splitting u hm).image_rootSet_of_map_ne_zero i (hm.map _).ne_zero
    rw [he] at hs
    have hy : y.val ∈ i '' u.rootSet (𝓞 f.SplittingField) := by rw [hs];exact y.property
    obtain ⟨a,ha,hay⟩ := hy
    exact ⟨⟨a,ha⟩,Subtype.ext hay⟩
  let e := Equiv.ofBijective j hj
  let d := Gal.rootsEquivRoots f ℂ
  refine ⟨e.trans d,?_⟩
  intro σ x
  change d (e (σ • x)) = d (σ • d.symm (d (e x)))
  exact congrArg (fun w : f.rootSet f.SplittingField => d (σ • w)) (d.symm_apply_apply (e x)).symm

lemma transport_swap {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (g : Equiv.Perm A) (h : Equiv.Perm B)
    (he : ∀ x, e (g x) = h (e x)) (hg : g = 1 ∨ g.IsSwap) (hh : h ≠ 1) :
    h.IsSwap := by
  rcases hg with rfl|⟨x,y,hxy,hg⟩
  · apply (hh _).elim
    ext z
    obtain ⟨a,rfl⟩ := e.surjective z
    exact (he a).symm
  · refine ⟨e x,e y,e.injective.ne hxy,?_⟩
    ext z
    obtain ⟨a,rfl⟩ := e.surjective z
    rw [← he,hg,Equiv.swap_apply_def,Equiv.swap_apply_def]
    simp
    split_ifs <;> rfl

lemma root_count_mod {R : Type} [CommRing R] [IsDomain R] {n p : ℕ}
    (P : Ideal R) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (hn : ¬ (p:ℤ) ∣ ((n:ℤ)+1)*(2*n+3))
    (hs : ((S n).map (algebraMap ℤ R)).Splits) :
    ((S n).rootSet R).ncard ≤ ((S n).rootSet (R ⧸ P)).ncard + 1 := by
  let i := algebraMap ℤ (R ⧸ P)
  have h₀ : ((n : R ⧸ P)+1)*(2*n+3) ≠ 0 := by
    have h : (((((n:ℤ)+1)*(2*n+3):ℤ):R)) ∉ P := (int_mem_prime P _).not.mpr hn
    have h₁ := (Ideal.Quotient.eq_zero_iff_mem (I:=P)).not.mpr h
    rw [map_intCast] at h₁
    simpa using h₁
  have ht : ((S n).map i).Splits := by
    have h := hs.map (Ideal.Quotient.mk P)
    rw [Polynomial.map_map] at h
    convert h using 2
    exact Subsingleton.elim _ _
  have hm := (digit_degree n).1
  have hc := few_collisions _ (hm.map i) ht (common_degree h₀)
  rw [hm.natDegree_map] at hc
  refine ((S n).ncard_rootSet_le R).trans ?_
  classical
  rw [rootSet_def,Set.ncard_coe_finset]
  exact hc

lemma normal_splitting {F : Type} [Field F] (f : F[X]) : Normal F f.SplittingField := by
  infer_instance


lemma derivative_product {K : Type} [Field K] (s : Multiset K) :
    ∃ (ε : ℤ) (v : K), (ε = 1 ∨ ε = -1) ∧
      (s.map (fun x =>
        eval x (derivative ((s.map fun z => X-C z).prod)))).prod = ε * v^2 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,1,Or.inl rfl,by simp⟩
  | cons a s ih =>
    let g := (s.map fun z => X-C z).prod
    obtain ⟨ε,v,hε,hv⟩ := ih
    have he : ∀ x ∈ s, eval x g = 0 := by
      intro x hx
      apply eval_eq_zero_of_dvd_of_eval_eq_zero (p:=X-C x)
      · exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
      · simp
    have h₁ : (s.map fun x => eval x (derivative ((X-C a)*g))).prod =
        (s.map fun x => (-(a-x)) * eval x (derivative g)).prod := by
      congr 1
      apply Multiset.map_congr rfl
      intro x hx
      simp [derivative_mul,he x hx]
    have h₂ : (s.map fun x => -(a-x)).prod = (-1)^s.card * g.eval a := by
      have h := Multiset.prod_map_neg (s.map fun x => a-x)
      simpa [Multiset.map_map,Function.comp_def,g,eval_multiset_prod] using h
    refine ⟨(-1)^s.card * ε,g.eval a * v,?_,?_⟩
    · rcases neg_one_pow_eq_or ℤ s.card with h|h <;> rcases hε with hε|hε <;>
        simp [h,hε]
    · rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
        h₁,Multiset.prod_map_mul,h₂]
      change (s.map fun x => eval x (derivative g)).prod = _ at hv
      rw [hv]
      change eval a (derivative ((X-C a)*g)) * _ = _
      simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
        eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,Int.cast_mul,
        Int.cast_pow,Int.cast_neg,Int.cast_one]
      ring

lemma monic_derivative_product {K : Type} [Field K] {f : K[X]}
    (hm : f.Monic) (hs : f.Splits) :
    ∃ (ε : ℤ) (v : K), (ε = 1 ∨ ε = -1) ∧
      (f.roots.map (fun x => eval x (derivative f))).prod = ε * v^2 := by
  obtain ⟨ε,v,hε,hv⟩ := derivative_product f.roots
  rw [← hs.eq_prod_roots_of_monic hm] at hv
  exact ⟨ε,v,hε,hv⟩

lemma digit_neg_one (n : ℕ) : (S n).eval (-1) = (n:ℤ)+1 := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [digit_step,eval_add,eval_mul,ih,eval_X,eval_C];push_cast;ring

lemma root_identity {K : Type} [Field K] {n : ℕ}
    {m A B t : K} (hm : m = (n:K)+1) (hA : A = 2*m+1) (hB : B = 1-2*m) (ht : A*t = B)
    {x : K} (hx : x ∈ ((S n).map (algebraMap ℤ K)).roots) :
    (0-x)*(1-x)*(-1-x)*eval x (derivative ((S n).map (algebraMap ℤ K))) =
      (m*A)*(t-x) := by
  have he := congrArg (fun f : ℤ[X] => eval x (f.map (algebraMap ℤ K))) (digit_differential n)
  have hz : eval x ((S n).map (algebraMap ℤ K)) = 0 :=
    (mem_roots ((digit_degree n).1.map _).ne_zero).mp hx
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,← derivative_map,eval_mul,
    eval_add,eval_sub,eval_pow,eval_one,eval_X,eval_C,hz,mul_zero,zero_add] at he
  subst A B m
  simp only [map_mul,map_add,map_natCast,map_one,map_ofNat] at he
  linear_combination -he - ((n:K)+1)*ht

lemma scale_product {K : Type} [Field K] {n : ℕ}
    {m A B t : K} (hm : m = (n:K)+1) (hA : A = 2*m+1) (hB : B = 1-2*m) (ht : A*t = B)
    (hs : ((S n).map (algebraMap ℤ K)).Splits) :
    let f := (S n).map (algebraMap ℤ K)
    (-B)*m^3*(f.roots.map (fun x => eval x (derivative f))).prod =
      (m*A)^n * eval t f := by
  intro f
  have hmon : f.Monic := (digit_degree n).1.map _
  have hc : f.roots.card = n := by
    rw [← hs.natDegree_eq_card_roots,(digit_degree n).1.natDegree_map,(digit_degree n).2]
  have h₀ : f.eval 0 = -B := by
    have h := eval_map_apply (p:=S n) (algebraMap ℤ K) 0
    rw [map_zero,digit_const] at h
    rw [h,hB,hm]
    simp
    ring
  have h₁ : f.eval 1 = m^2 := by
    have h := eval_map_apply (p:=S n) (algebraMap ℤ K) 1
    rw [map_one,digit_one] at h
    simpa [hm,f] using h
  have h₂ : f.eval (-1) = m := by
    have h := eval_map_apply (p:=S n) (algebraMap ℤ K) (-1)
    rw [map_neg,map_one,digit_neg_one] at h
    simpa [hm,f] using h
  have he : (f.roots.map (fun x =>
      (0-x)*(1-x)*(-1-x)*eval x (derivative f))).prod =
      (f.roots.map (fun x => (m*A)*(t-x))).prod :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun _ hx => root_identity hm hA hB ht hx)
  have hconst (a : K) : (f.roots.map fun _ => a).prod = a^n := by simp [hc]
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.prod_map_mul,
    ← hs.eval_eq_prod_roots_of_monic hmon 0, ← hs.eval_eq_prod_roots_of_monic hmon 1,
    ← hs.eval_eq_prod_roots_of_monic hmon (-1), ← hs.eval_eq_prod_roots_of_monic hmon t,
    hconst,h₀,h₁,h₂] at he
  rw [← he]
  ring

lemma critical_value {K : Type} [Field K] {n : ℕ}
    {m A B t : K} (hm : m = (n:K)+1) (hA : A = 2*m+1) (hB : B = 1-2*m) (ht : A*t = B) :
    16*m^2 * (A^n * eval t ((S n).map (algebraMap ℤ K))) =
      -2*B*(A^(n+2) - B^n) := by
  have h := congrArg (fun f : ℤ[X] => eval t (f.map (algebraMap ℤ K))) (digit_sparse n)
  have h₁ : (t-1)^2 * eval t ((S n).map (algebraMap ℤ K)) = t^(n+1)*(t+1)-2*B := by
    have h₂ : (t-1)^2 * eval t ((S n).map (algebraMap ℤ K)) =
        t^(n+1)*(t+1)-A*t-B := by
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
        Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_mul,
        eval_add,eval_sub,eval_pow,eval_one,eval_X,eval_C] at h
      simp only [map_mul,map_add,map_natCast,
        map_ofNat,map_one] at h
      rw [h,hA,hB,hm]
      ring
    rw [h₂,ht]
    ring
  have h₂ : A*(t-1) = -4*m := by rw [mul_sub,ht,hB,hA];ring
  have h₃ : A*(t+1) = 2 := by rw [mul_add,ht,hB,hA];ring
  calc
    _ = A^(n+2) * ((t-1)^2 * eval t ((S n).map (algebraMap ℤ K))) := by
      rw [show 16*m^2 = (A*(t-1))^2 by rw [h₂];ring,pow_add,mul_pow]
      ring
    _ = (A*t)^(n+1)*(A*(t+1))-2*B*A^(n+2) := by
      rw [h₁,mul_pow]
      ring
    _ = _ := by rw [ht,h₃,pow_succ];ring

/- A square root in the splitting field, with a harmless sign and square factors. -/
set_option maxHeartbeats 700000 in
theorem discriminant_square {K : Type} [Field K] [CharZero K] {n : ℕ}
    (hs : ((S n).map (algebraMap ℤ K)).Splits) :
    ∃ (ε : ℤ) (z : K), (ε = 1 ∨ ε = -1) ∧
      z^2 = (ε:K)*8*((n:K)+1)^(n+5)*((2*(n:K)+3)^(n+2) - (-(2*(n:K)+1))^n) := by
  let m := (n:K)+1
  let A := 2*m+1
  let B := 1-2*m
  let t := B/A
  have hA : A = 2*n+3 := by unfold A m;ring
  have hB : B = -(2*n+1) := by unfold B m;ring
  have h₀ : A ≠ 0 := by rw [hA];norm_cast
  have h₁ : B ≠ 0 := by rw [hB];apply neg_ne_zero.mpr;norm_cast
  have ht : A*t = B := mul_div_cancel₀ B h₀
  obtain ⟨ε,v,hε,hv⟩ := monic_derivative_product ((digit_degree n).1.map _) hs
  have h₂ := scale_product (m:=m) (A:=A) (B:=B) rfl rfl rfl ht hs
  have h₃ := critical_value (n:=n) (m:=m) (A:=A) (B:=B) rfl rfl rfl ht
  dsimp only at h₂
  rw [hv,mul_pow] at h₂
  have h₄ : 16*m^5 * ((ε:K)*v^2) = 2*m^n*(A^(n+2)-B^n) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h₁)
    linear_combination 16*m^2*h₂ + m^n*h₃
  have h₅ : (ε:K)^2 = 1 := by rcases hε with rfl|rfl <;> simp
  refine ⟨ε,8*m^5*v,hε,?_⟩
  rw [← hA,← hB]
  change _ = (ε:K)*8*m^(n+5)*(A^(n+2)-B^n)
  linear_combination 4*ε*m^5*h₄ - 64*m^10*v^2*h₅

lemma ramified_square {K : Type} [Field K] [NumberField K] {p d : ℕ} {u : ℤ}
    (hp : p.Prime) (hu : ¬ (p:ℤ) ∣ u) (P : Ideal (𝓞 K)) [hP : P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] {z : K} (he : z^2 = (p:K)^(2*d+1)*u) :
    (p:𝓞 K) ∈ P^2 := by
  let a := (p:ℤ)*u
  have h₁ : (z/(p:K)^d)^2 = (a:K) := by
    have hp' : (p:K) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [div_pow,he,pow_succ,mul_comm 2 d,pow_mul]
    unfold a
    push_cast
    field_simp
  have h₂ : IsIntegral ℤ (z/(p:K)^d) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [h₁]
    exact isIntegral_algebraMap (x:=a)
  obtain ⟨v,hv⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp h₂
  have hv' : v^2 = (a:𝓞 K) := by
    apply IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K
    rw [map_pow,hv,h₁,map_intCast]
  have hd : (p:ℤ) ∣ a := dvd_mul_right _ _
  have h₃ : ¬ (p:ℤ)^2 ∣ a := by
    rw [pow_two]
    rintro ⟨c,hc⟩
    apply hu
    refine ⟨c,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) ?_⟩
    rw [← mul_assoc,← hc]
  have h₄ : v ∈ P := hP.mem_of_pow_mem 2 (hv'.symm ▸ (int_mem_prime P a).mpr hd)
  apply valuation_one hp P hd h₃
  rw [← hv',pow_two,pow_two]
  exact Ideal.mul_mem_mul h₄ h₄

lemma square_for_odd {K : Type} [Field K] [CharZero K] {n p d : ℕ} {u : ℤ}
    (hs : ((S n).map (algebraMap ℤ K)).Splits) (hp : p.Prime)
    (hn : ¬ (p:ℤ) ∣ 2*((n:ℤ)+1)) (hu : ¬ (p:ℤ) ∣ u)
    (he : (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u) :
    ∃ (v : ℤ) (z : K), ¬ (p:ℤ) ∣ v ∧ z^2 = (p:K)^(2*d+1)*v := by
  obtain ⟨ε,z,hε,hz⟩ := discriminant_square hs
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h₁ : ¬ (p:ℤ) ∣ 2 := fun h => hn (dvd_mul_of_dvd_left h _)
  have h₂ : ¬ (p:ℤ) ∣ (n:ℤ)+1 := fun h => hn (dvd_mul_of_dvd_right h _)
  refine ⟨ε*8*((n:ℤ)+1)^(n+5)*u,z,?_,?_⟩
  · apply hp'.not_dvd_mul _ hu
    apply hp'.not_dvd_mul _ (fun h => h₂ (hp'.dvd_of_dvd_pow h))
    apply hp'.not_dvd_mul
    · rcases hε with rfl|rfl <;> simpa using hp'.not_dvd_one
    · rw [show (8:ℤ)=2^3 by decide]
      exact fun h => h₁ (hp'.dvd_of_dvd_pow h)
  · have h := congrArg (fun a : ℤ => (a:K)) he
    push_cast at h ⊢
    rw [hz,h]
    ring

/- Odd valuation of the sparse discriminant factor at a good prime forces
a nontrivial inertia subgroup. At most one pair of roots can collide. -/
set_option maxHeartbeats 1000000 in
theorem swap_of_odd_valuation {n p d : ℕ} {u : ℤ} (hp : p.Prime)
    (hn : ¬ (p:ℤ) ∣ 2*((n:ℤ)+1)) (ha : ¬ (p:ℤ) ∣ 2*(n:ℤ)+3)
    (hu : ¬ (p:ℤ) ∣ u)
    (he : (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u) :
    let f := (S n).map (Int.castRingHom ℚ)
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    letI : DecidableEq (f.rootSet ℂ) := Classical.decEq _
    ∃ σ : f.Gal, (Gal.galActionHom f ℂ σ).IsSwap := by
  intro f
  let h : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : NumberField f.SplittingField := @NumberField.mk _ _ inferInstance inferInstance
  let q := Ideal.span {(p:ℤ)}
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hq : q.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have : q.IsMaximal := hq.isMaximal ((Ideal.span_singleton_eq_bot.not).mpr hp'.ne_zero)
  obtain ⟨P,hP,hqP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S:=𝓞 f.SplittingField) q
  let i := algebraMap ℤ (𝓞 f.SplittingField)
  have hm := (digit_degree n).1
  have hs : ((S n).map i).Splits := integral_splitting (S n) hm
  have hs' : ((S n).map (algebraMap ℤ f.SplittingField)).Splits := by
    have hq := SplittingField.splits f
    unfold f at hq
    rw [Polynomial.map_map] at hq
    convert hq using 2
    exact Subsingleton.elim _ _
  obtain ⟨v,z,hv,hz⟩ := square_for_odd hs' hp hn hu he
  have hr := ramified_square hp hv P hz
  have hn' : ¬ (p:ℤ) ∣ ((n:ℤ)+1)*(2*n+3) :=
    hp'.not_dvd_mul (fun h => hn (dvd_mul_of_dvd_right h _)) ha
  have : Normal ℚ f.SplittingField := normal_splitting f
  have : IsGalois ℚ f.SplittingField := IsGalois.mk
  obtain ⟨σ,hσ,hi⟩ := inertia_moves hp P hr
  have hc := root_count_mod P hn' hs
  classical
  have hg := hs.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia P hc σ hi
  obtain ⟨e,heq⟩ := integral_transport (S n) hm
  refine ⟨σ,@transport_swap _ (f.rootSet ℂ) _ (Classical.decEq _) e _ _ (heq σ) hg ?_⟩
  intro hx
  apply hσ
  apply (Gal.galActionHom_injective f ℂ)
  exact hx.trans (map_one (Gal.galActionHom f ℂ)).symm

lemma nonsquare_factor {N : ℕ} (hN : ∀ q : ℕ, q^2 ≠ N) :
    ∃ p d u : ℕ, p.Prime ∧ ¬ p ∣ u ∧ N = p^(2*d+1)*u := by
  have h₀ : N ≠ 0 := by simpa [ne_comm] using hN 0
  by_cases h : ∀ p ∈ N.primeFactors, N.factorization p % 2 = 0
  · exfalso
    apply hN (∏ p ∈ N.primeFactors, p^(N.factorization p / 2))
    rw [← Finset.prod_pow]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h₀).symm
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (h p hp))]
  · push Not at h
    obtain ⟨p,hp,he⟩ := h
    have h₁ := (Nat.mem_primeFactors.mp hp).1
    refine ⟨p,N.factorization p/2,_,h₁,Nat.not_dvd_ordCompl h₁ h₀,?_⟩
    rw [show 2*(N.factorization p/2)+1 = N.factorization p by omega]
    exact (Nat.ordProj_mul_ordCompl_eq_self N p).symm

lemma three_factor {N : ℕ} (hN : N % 16 = 12) :
    ∃ p d u : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ u ∧ N = p^(2*d+1)*u := by
  have h₁ : N/4 % 4 = 3 := by omega
  have h₂ : ∀ q : ℕ, q^2 ≠ N/4 := by
    rintro q h
    rw [← h,Nat.pow_mod] at h₁
    have hq : q % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases q % 4 <;> norm_num at h₁
  obtain ⟨p,d,u,hp,hu,he⟩ := nonsquare_factor h₂
  have hn : p ≠ 2 := by
    intro e
    have hd : p ∣ N/4 := by rw [he];exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    rw [e] at hd
    omega
  have h₃ : ¬ p ∣ 4 := by
    rw [show 4 = 2^2 by decide]
    exact fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  refine ⟨p,d,u*4,hp,hn,fun h => (hp.dvd_mul.mp h).elim hu h₃,?_⟩
  rw [← mul_assoc,← he]
  omega

lemma fourth_class (k : ℕ) :
    ((8*k+7)^(2*k+2) - (8*k+5)^(2*k+1)) % 16 = 12 := by
  have h₀ : (8*k+5)^(2*k+1) ≤ (8*k+7)^(2*k+2) :=
    (Nat.pow_le_pow_left (by omega : 8*k+5 ≤ 8*k+7) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h₁ : (8*k+7)^(2*k+2) ≡ 17 [MOD 16] := by
    have h₂ : (8*k+7)^2 ≡ 1 [MOD 16] := by
      rw [show (8*k+7)^2 = 16*(4*k^2+7*k+3)+1 by ring]
      simp [Nat.ModEq]
    rw [show 2*k+2 = 2*(k+1) by ring,pow_mul]
    exact (h₂.pow _).trans (by rw [one_pow];decide)
  have h₂ : (8*k+5)^(2*k+1) ≡ 5 [MOD 16] := by
    rcases Nat.even_or_odd k with ⟨l,hl⟩|⟨l,hl⟩
    · have h : 8*k+5 ≡ 5 [MOD 16] := by unfold Nat.ModEq;omega
      refine (h.pow _).trans ?_
      rw [show 2*k+1 = 4*l+1 by omega,pow_add,pow_mul]
      exact ((show 5^4 ≡ 1 [MOD 16] by decide).pow l |>.mul_right _).trans (by rw [one_pow,one_mul,pow_one])
    · have h : 8*k+5 ≡ 13 [MOD 16] := by unfold Nat.ModEq;omega
      refine (h.pow _).trans ?_
      rw [show 2*k+1 = 4*l+3 by omega,pow_add,pow_mul]
      exact ((show 13^4 ≡ 1 [MOD 16] by decide).pow l |>.mul_right _).trans
        (by rw [one_pow,one_mul];decide)
  exact h₁.sub h₀ (by decide) h₂

lemma odd_valuation_even_degree {n q p d : ℕ} {u : ℤ}
    (hn : n = 2*q) (hp : p.Prime) (ho : p ≠ 2) (hu : ¬ (p:ℤ) ∣ u)
    (he : (2*(n:ℤ)+3)^(q+1) + (-(2*(n:ℤ)+1))^q = (p:ℤ)^(2*d+1)*u) :
    ∃ v : ℤ, ¬ (p:ℤ) ∣ 2*((n:ℤ)+1) ∧ ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧ ¬ (p:ℤ) ∣ v ∧
      (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*v := by
  let A := 2*(n:ℤ)+3
  let B := -(2*(n:ℤ)+1)
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hd : ¬ (p:ℤ) ∣ 2 := by
    have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr ho
    exact_mod_cast h
  have h₁ : (p:ℤ) ∣ A^(q+1) + B^q := by
    rw [show A^(q+1) + B^q = _ from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h₂ : ¬ (p:ℤ) ∣ A := by
    intro h
    have hb : (p:ℤ) ∣ B := hp'.dvd_of_dvd_pow ((dvd_add_right (dvd_pow h (by omega : q+1 ≠ 0))).mp h₁)
    exact hd (by rw [show (2:ℤ) = A+B by unfold A B;ring];exact dvd_add h hb)
  have h₃ : ¬ (p:ℤ) ∣ A^(q+1) - B^q := by
    intro h
    have h' := dvd_add h₁ h
    rw [show A^(q+1) + B^q + (A^(q+1) - B^q) = 2*A^(q+1) by ring] at h'
    exact h₂ (hp'.dvd_of_dvd_pow ((hp'.dvd_mul.mp h').resolve_left hd))
  refine ⟨u*(A^(q+1)-B^q),hp'.not_dvd_mul hd ?_,h₂,hp'.not_dvd_mul hu h₃,?_⟩
  · intro h
    apply hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h h₁ ⊢
    have ha : (A:ZMod p) = 1 := by
      rw [show A = 2*((n:ℤ)+1)+1 by unfold A;ring,Int.cast_add,Int.cast_mul,h]
      simp
    have hb : (B:ZMod p) = 1 := by
      rw [show B = 1-2*((n:ℤ)+1) by unfold B;ring,Int.cast_sub,Int.cast_mul,h]
      simp
    rw [Int.cast_add,Int.cast_pow,Int.cast_pow,ha,hb,one_pow,one_pow] at h₁
    rw [Int.cast_ofNat]
    exact (one_add_one_eq_two).symm.trans h₁
  · rw [← mul_assoc,← he,show n+2 = (q+1)*2 by omega,show n = q*2 by omega,pow_mul,pow_mul]
    unfold A B
    rw [hn,show q*2 = 2*q by omega]
    ring1

/-- For every n ≡ 2 mod 4, there is a good prime with odd valuation.
The difference of the half-powers is 12 mod 16, hence a nonsquare. -/
lemma fourth_certificate {n : ℕ} (hn : n % 4 = 2) :
    ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ 2*((n:ℤ)+1) ∧ ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧
      ¬ (p:ℤ) ∣ u ∧ (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u := by
  let k := n/4
  have he : n = 4*k+2 := by unfold k;omega
  obtain ⟨p,d,u,hp,ho,hu,h⟩ := three_factor (fourth_class k)
  have h₀ : (8*k+5)^(2*k+1) ≤ (8*k+7)^(2*k+2) :=
    (Nat.pow_le_pow_left (by omega : 8*k+5 ≤ 8*k+7) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have ht : (2*(n:ℤ)+3)^(2*k+1+1) + (-(2*(n:ℤ)+1))^(2*k+1) = (p:ℤ)^(2*d+1)*u := by
    rw [(odd_two_mul_add_one k).neg_pow,← sub_eq_add_neg]
    have h' := congrArg (fun x : ℕ => (x:ℤ)) h
    rw [Nat.cast_sub h₀] at h'
    push_cast at h'
    rw [show 2*(n:ℤ)+3 = 8*k+7 by omega,show 2*(n:ℤ)+1 = 8*k+5 by omega]
    exact h'
  obtain ⟨v,hv⟩ := odd_valuation_even_degree (by omega) hp ho
    (Int.natCast_dvd_natCast.not.mpr hu) ht
  exact ⟨p,d,v,hp,hv⟩

lemma four_consecutive (a : ℤ) : (8:ℤ) ∣ a*(a-1)*(a-2)*(a-3) := by
  have h : ∀ b : ZMod 8, b*(b-1)*(b-2)*(b-3) = 0 := by decide
  have h₁ := h a
  have h₂ : ((8:ℕ):ℤ) ∣ a*(a-1)*(a-2)*(a-3) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h₁
  exact h₂

lemma fourth_expansion (a : ℕ) (x : ℤ) :
    ∃ t : ℤ, 3*(1+2*x)^a = 3 + 6*(a:ℤ)*x + 6*a*(a-1)*x^2 +
      4*a*(a-1)*(a-2)*x^3 + 2*a*(a-1)*(a-2)*(a-3)*x^4 + 32*x^5*t := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨u,hu⟩ := four_consecutive a
    refine ⟨s*(1+2*x)+u,?_⟩
    rw [pow_succ]
    push_cast
    linear_combination (1+2*x)*hs + 4*x^5*hu

set_option maxHeartbeats 800000 in
lemma sparse_expansion (n : ℕ) :
    ∃ t : ℤ, 3*((2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n) =
      8*((n:ℤ)+1)^4 * (-1 + 2*(n+1)*((n+1)^2-4*(n+1)+5+2*t)) := by
  obtain ⟨a,ha⟩ := fourth_expansion (n+2) ((n:ℤ)+1)
  obtain ⟨b,hb⟩ := fourth_expansion n (-((n:ℤ)+1))
  refine ⟨a+b,?_⟩
  rw [show 1+2*((n:ℤ)+1) = 2*n+3 by ring] at ha
  rw [show 1+2*(-((n:ℤ)+1)) = -(2*n+1) by ring] at hb
  push_cast at ha
  linear_combination ha - hb

lemma sparse_pos (n : ℕ) :
    0 < (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n := by
  rw [sub_pos]
  calc
    _ ≤ |(-(2*(n:ℤ)+1))^n| := le_abs_self _
    _ = (2*(n:ℤ)+1)^n := by rw [abs_pow,abs_neg,abs_of_nonneg (by positivity)]
    _ ≤ (2*(n:ℤ)+3)^n := by gcongr;omega
    _ < _ := by
      apply pow_lt_pow_right₀ (by omega)
      omega

lemma split_three {m W V : ℤ} (hm : 0 < m) (hW : 0 < W) (he : 3*W = 8*m^4*V) :
    ∃ Q j s : ℤ, 0 < Q ∧ j ∣ m ∧ (s=3 ∨ s=1 ∧ (3:ℤ) ∣ m) ∧
      W = 8*m^3*j*Q ∧ V = s*Q := by
  have hv : 0 < V := by
    have h : 0 < 8*m^4*V := he ▸ (by positivity : 0 < 3*W)
    exact pos_of_mul_pos_right h (by positivity)
  by_cases h : (3:ℤ) ∣ m
  · have h' := h
    obtain ⟨j,hj⟩ := h
    refine ⟨V,j,1,hv,⟨3,by rw [hj,mul_comm]⟩,Or.inr ⟨rfl,h'⟩,?_,by ring⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    rw [he,hj]
    ring
  · have hp : Prime (3:ℤ) := by norm_num
    have hd : (3:ℤ) ∣ 8*m^4*V := he ▸ dvd_mul_right _ _
    have ha : ¬ (3:ℤ) ∣ 8*m^4 :=
      hp.not_dvd_mul (by decide) fun hh => h (hp.dvd_of_dvd_pow hh)
    obtain ⟨Q,hQ⟩ := (hp.dvd_or_dvd hd).resolve_left ha
    refine ⟨Q,m,3,by omega,dvd_refl _,Or.inl rfl,?_,hQ⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    rw [he,hQ]
    ring

lemma positive_int_square {Q : ℤ} (hQ : 0 < Q) (h : ∀ z : ℤ, z^2 ≠ Q) :
    ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ u ∧ Q = (p:ℤ)^(2*d+1)*u := by
  have h₀ : ∀ z : ℕ, z^2 ≠ Q.toNat := by
    intro z hz
    have ht := congrArg (fun x : ℕ => (x:ℤ)) hz
    rw [Nat.cast_pow,Int.toNat_of_nonneg hQ.le] at ht
    exact h _ ht
  obtain ⟨p,d,u,hp,hu,he⟩ := nonsquare_factor h₀
  refine ⟨p,d,u,hp,Int.natCast_dvd_natCast.not.mpr hu,?_⟩
  have ht := congrArg (fun x : ℕ => (x:ℤ)) he
  rw [Int.toNat_of_nonneg hQ.le] at ht
  exact_mod_cast ht

lemma odd_outside {n : ℕ} {m W Q j s t : ℤ}
    (hW : W = (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n)
    (hQ : 0 < Q) (hj : j ∣ m) (he : W = 8*m^3*j*Q)
    (hs : -1 + 2*m*t = s*Q) (hz : ∀ z : ℤ, z^2 ≠ Q) :
    ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ 2*m ∧ ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧
      ¬ (p:ℤ) ∣ u ∧ W = (p:ℤ)^(2*d+1)*u := by
  obtain ⟨p,d,u,hp,hu,hv⟩ := positive_int_square hQ hz
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h₀ : (p:ℤ) ∣ Q := by rw [hv];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h₁ : ¬ (p:ℤ) ∣ 2*m := by
    intro hd
    have h := dvd_sub (dvd_mul_of_dvd_left hd t) (dvd_mul_of_dvd_right h₀ s)
    rw [← hs,show 2*m*t - (-1+2*m*t) = 1 by ring] at h
    exact hp'.not_dvd_one h
  have h₂ : ¬ (p:ℤ) ∣ 2 := fun h => h₁ (dvd_mul_of_dvd_left h _)
  have h₃ : ¬ (p:ℤ) ∣ m := fun h => h₁ (dvd_mul_of_dvd_right h _)
  have h₄ : ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 := by
    intro hd
    have ht : (p:ℤ) ∣ W := by rw [he];exact dvd_mul_of_dvd_right h₀ _
    rw [hW] at ht
    have h' := dvd_sub (dvd_pow hd (by omega : n+2 ≠ 0)) ht
    rw [sub_sub_cancel] at h'
    have h'' := dvd_add hd (hp'.dvd_of_dvd_pow h')
    rw [show (2*(n:ℤ)+3) + (-(2*n+1)) = 2 by ring] at h''
    exact h₂ h''
  refine ⟨p,d,8*m^3*j*u,hp,h₁,h₄,?_,by rw [he,hv];ring⟩
  apply hp'.not_dvd_mul _ hu
  apply hp'.not_dvd_mul _ fun h => h₃ (h.trans hj)
  apply hp'.not_dvd_mul _ fun h => h₃ (hp'.dvd_of_dvd_pow h)
  rw [show (8:ℤ)=2^3 by decide]
  exact fun h => h₂ (hp'.dvd_of_dvd_pow h)

lemma no_minus_three {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (z : ZMod p) (hz : 3*z^2 = -1) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr h₂)
  have h3 : (3 : ZMod p) ≠ 0 := fun h => by
    rw [h,zero_mul] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have h₃ : ¬ 3 ∣ p := fun h =>
    h3 (by have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
           exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).mpr (by rw [he]))
  let x := (3*z-1)/2
  have hx : x^2+x+1 = 0 := by
    unfold x
    field_simp
    linear_combination 3*hz
  have hc : x^3 = 1 := by linear_combination (x-1)*hx
  have hu : x ≠ 0 := by intro h;rw [h] at hx;simp at hx
  by_contra h
  have h' : p = 3*(p/3)+2 := by omega
  have hf := (congrArg (fun k : ℕ => x^k) h').symm.trans (ZMod.pow_card x)
  rw [pow_add,pow_mul,hc,one_pow,one_mul] at hf
  have h₄ := mul_left_cancel₀ hu (show x*x = x*1 by rw [← pow_two,hf,mul_one])
  rw [h₄] at hx
  apply h3
  linear_combination hx

lemma square_restrictions {m : ℕ} {t z s : ℤ}
    (hs : s = 3 ∨ s = 1 ∧ (3:ℤ) ∣ m)
    (he : -1 + 2*(m:ℤ)*((m:ℤ)^2-4*m+5+2*t) = s*z^2) :
    ¬ 4 ∣ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → p % 3 = 1 := by
  have hs' : s = 3 := by
    rcases hs with h|⟨h,h₃⟩
    · exact h
    · have h₀ := congrArg (fun i : ℤ => (i:ZMod 3)) he
      rw [h] at h₀
      have h₁ : ((m:ℤ):ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₃
      simp only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_neg,Int.cast_pow,h₁,
        mul_zero,zero_mul,add_zero,one_mul] at h₀
      exact ((show ∀ y : ZMod 3, -1 ≠ y^2 by decide) z h₀).elim
  subst s
  constructor
  · rintro ⟨k,hk⟩
    have h₀ := congrArg (fun i : ℤ => (i:ZMod 8)) he
    rw [hk] at h₀
    push_cast at h₀
    have h₁ : (8:ZMod 8) = 0 := by decide
    rw [show 2*(4*(k:ZMod 8)) = 8*k by ring,h₁,zero_mul,zero_mul,add_zero] at h₀
    exact (show ∀ y : ZMod 8, -1 ≠ 3*y^2 by decide) z h₀
  · intro p hp hd h2
    apply no_minus_three hp h2 (z:ZMod p)
    have h₀ := congrArg (fun i : ℤ => (i:ZMod p)) he
    have h₁ := (ZMod.natCast_eq_zero_iff m p).mpr hd
    push_cast at h₀
    simpa [h₁] using h₀.symm

lemma residue_if_no_prime {n : ℕ}
    (h : ¬ ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ 2*((n:ℤ)+1) ∧
      ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧ ¬ (p:ℤ) ∣ u ∧
      (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u) :
    ¬ 4 ∣ n+1 ∧ ∀ p : ℕ, p.Prime → p ∣ n+1 → p ≠ 2 → p % 3 = 1 := by
  obtain ⟨t,ht⟩ := sparse_expansion n
  obtain ⟨Q,j,s,hQ,hj,hs,he,hv⟩ := split_three (by positivity) (sparse_pos n) ht
  by_cases hz : ∃ z : ℤ, z^2 = Q
  · obtain ⟨z,rfl⟩ := hz
    exact square_restrictions (m:=n+1) (t:=t) (z:=z) (s:=s) (by simpa using hs) (by simpa using hv)
  · push Not at hz
    exact (h (odd_outside rfl hQ hj he hv hz)).elim

lemma residue_product (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1) : m % 3 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · rw [he]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨a,ha⟩ := hd
    have hp' := h p hp ⟨a,ha⟩
    have ha' : a ≠ 0 := fun ea => by rw [ea,mul_zero] at ha;omega
    have hl : a < m := by rw [ha];nlinarith [hp.one_lt,Nat.pos_of_ne_zero ha']
    have hu := ih a hl (by omega) fun q hq hd => h q hq (by rw [ha];exact dvd_mul_of_dvd_right hd _)
    rw [ha,Nat.mul_mod,hp',hu]

lemma sift_modulus (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) :
    (1 + ∑ p ∈ F, 1/(p:ℝ)) * (Nat.totient (∏ p ∈ F, p) : ℝ) ≤ (∏ p ∈ F, (p:ℝ)) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hf ih =>
    have hp := hF p (mem_insert_self _ _)
    have hF' : ∀ q ∈ F, Nat.Prime q := fun _ h => hF _ (mem_insert_of_mem h)
    have hc : Nat.Coprime p (∏ q ∈ F, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun q hq => (Nat.coprime_primes hp (hF' q hq)).mpr (fun he => hf (he ▸ hq))
    rw [sum_insert hf,prod_insert hf,prod_insert hf,Nat.totient_mul hc,Nat.totient_prime hp,
      Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hF') (by positivity : 0 ≤ (p:ℝ)))
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have h₁ : 0 ≤ ∑ q ∈ F, 1/(q:ℝ) := by positivity
    field_simp
    nlinarith

lemma sift_period {x M : ℕ} (hm : 0 < M) (hx : M ≤ x) (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ≤ x ∧ M.Coprime m) :
    (s.card:ℝ)*M ≤ 2*(x:ℝ)*M.totient := by
  have h : s.card ≤ (x/M+1)*M.totient := by
    rw [Nat.totient_eq_card_coprime,← card_range (x/M+1),← card_product]
    apply card_le_card_of_injOn (fun m => (m/M,m%M))
    · intro m hm'
      obtain ⟨h₁,h₂⟩ := hs m hm'
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact h₂.gcd_eq_one
    · intro a _ b _ h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      dsimp only at h₁ h₂
      exact (Nat.mod_add_div a M).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])
  have h₁ : (x/M+1)*M ≤ 2*x := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self x M
    omega
  have h₂ : s.card*M ≤ 2*x*M.totient := by
    refine (Nat.mul_le_mul_right M h).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ h₁
  exact_mod_cast h₂

lemma finite_choice {δ : ℝ} (hδ : 0 < δ) (P : ℕ → Prop) :
    ∃ F : Finset ℕ, (∀ p ∈ F, P p) ∧
      (1 ≤ δ*(1 + ∑ p ∈ F, 1/(p:ℝ)) ∨
        ∀ G : Finset ℕ, (∀ p ∈ G, P p ∧ p ∉ F) → ∑ p ∈ G, 1/(p:ℝ) ≤ δ) := by
  by_contra! h
  have h₀ : ∀ k : ℕ, ∃ F : Finset ℕ, (∀ p ∈ F, P p) ∧ k*δ ≤ ∑ p ∈ F, 1/(p:ℝ) := by
    intro k
    induction k with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hk⟩ := ih
      obtain ⟨G,hG,hg⟩ := (h F hF).2
      have hd : Disjoint F G := disjoint_left.mpr fun p hp hq => (hG p hq).2 hp
      refine ⟨F ∪ G,fun p hp => (mem_union.mp hp).elim (hF p) (fun hg => (hG p hg).1),?_⟩
      rw [sum_union hd,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add hk hg.le
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ/δ)
  obtain ⟨F,hF,hq⟩ := h₀ k
  rw [div_lt_iff₀ hδ,div_lt_iff₀ hδ] at hk
  have h₁ := mul_le_mul_of_nonneg_right hq hδ.le
  nlinarith [(h F hF).1]

/-- Integers all of whose prime divisors are 1 mod 3 have density zero.
If many excluded primes contribute a large reciprocal sum, count coprime
residues directly. Otherwise reflect in a multiple of 3 and the finite
excluded product. Every reflected integer has a new excluded prime divisor. -/
lemma thin_residues {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∀ s : Finset ℕ,
      (∀ m ∈ s, 0 < m ∧ m ≤ x ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1) →
      (s.card:ℝ) ≤ 2*δ*x := by
  obtain ⟨F,hF,h⟩ := finite_choice hδ (fun p : ℕ => p.Prime ∧ p%3 ≠ 1)
  let M := ∏ p ∈ F, p
  have hm : 0 < M := prod_pos fun p hp => (hF p hp).1.pos
  refine ⟨3*M,?_⟩
  intro x hx s hs
  have hc (m : ℕ) (h : m ∈ s) : M.Coprime m := by
    apply Nat.Coprime.symm
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((hF p hp).1.coprime_iff_not_dvd.mpr
      fun hd => (hF p hp).2 ((hs m h).2.2 p (hF p hp).1 hd)).symm
  rcases h with h|h
  · have hb := sift_period hm (by omega : M ≤ x) s fun m hh => ⟨(hs m hh).2.1,hc m hh⟩
    have hu : (M.totient:ℝ) ≤ δ*M := by
      have h₁ := sift_modulus F (fun p hp => (hF p hp).1)
      rw [← Nat.cast_prod] at h₁
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hδ.le)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) h
    apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ) by exact_mod_cast hm)
    refine hb.trans ?_
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(x:ℝ))).trans
      (le_of_eq (by ring))
  · let N := (x/(3*M)+1)*(3*M)
    have hn : x < N := by
      unfold N
      rw [add_mul,one_mul]
      exact Nat.lt_div_mul_add (by positivity)
    have hn' : N ≤ 2*x := by
      unfold N
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self x (3*M)
      omega
    let t := s.image (fun m => N-m)
    have ht : t.card = s.card := by
      apply card_image_iff.mpr
      intro a ha b hb h
      have h₁ := (hs a ha).2.1
      have h₂ := (hs b hb).2.1
      dsimp only at h
      omega
    let G := (Icc 1 (2*x)).filter (fun p => p.Prime ∧ p%3 ≠ 1 ∧ p ∉ F)
    have hg : ∑ p ∈ G, 1/(p:ℝ) ≤ δ :=
      h G (fun p hp => by
        obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hp
        exact ⟨⟨h₁,h₂⟩,h₃⟩)
    rw [← ht]
    calc
      _ ≤ ∑ p ∈ G, (2*(x:ℝ))*(1/p) := by
        apply cover_count t G (fun p y => 0 < y ∧ y ≤ 2*x ∧ p ∣ y)
        · intro y hy
          obtain ⟨m,hm',rfl⟩ := mem_image.mp hy
          obtain ⟨h₁,h₂,h₃⟩ := hs m hm'
          have hr := residue_product m h₁ h₃
          have hd : 3 ∣ N := dvd_mul_of_dvd_right (dvd_mul_right _ M) _
          have hr' : (N-m)%3 ≠ 1 := by omega
          have hn'' : 0 < N-m := by omega
          have he := mt (residue_product _ hn'') hr'
          push Not at he
          obtain ⟨p,hp,hpm,h₄⟩ := he
          have hl := Nat.le_of_dvd hn'' hpm
          have hf : p ∉ F := by
            intro hf
            have hpM : p ∣ M := dvd_prod_of_mem (fun q => q) hf
            have hpN : p ∣ N := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpM _) _
            have hv := Nat.dvd_sub hpN hpm
            rw [show N-(N-m) = m by omega] at hv
            exact h₄ (h₃ p hp hv)
          exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,by omega⟩,hp,h₄,hf⟩,hn'',by omega,hpm⟩
        · intro p _ u hu
          have h₀ : u.card ≤ (2*x)/p := by
            rw [← Nat.card_multiples']
            apply card_le_card
            intro y hy
            obtain ⟨h₁,h₂,h₃⟩ := hu y hy
            exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h₃⟩
          refine (Nat.cast_le.mpr h₀).trans ?_
          refine (Nat.cast_div_le (m:=2*x) (n:=p)).trans ?_
          push_cast
          exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*(x:ℝ))).trans
          (le_of_eq (by ring))

lemma bad_count {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ≤ x ∧ ¬ 4 ∣ n+1 ∧ ∀ p : ℕ, p.Prime → p ∣ n+1 → p ≠ 2 → p%3 = 1) →
        (s.card:ℝ) ≤ 4*δ*((x:ℝ)+1) := by
  obtain ⟨X₀,hX⟩ := thin_residues hδ
  refine ⟨X₀,?_⟩
  intro x hx s hs
  let B := 2*δ*((x:ℝ)+1)
  rw [show 4*δ*((x:ℝ)+1) = B+B by unfold B;ring]
  let P := fun n : ℕ => n ≤ x ∧ ¬ 4 ∣ n+1 ∧
    ∀ p : ℕ, p.Prime → p ∣ n+1 → p ≠ 2 → p%3 = 1
  apply divide_count s (fun n => P n ∧ ¬ 2 ∣ n+1) (fun n => P n ∧ 2 ∣ n+1)
  · intro n hn
    by_cases h : 2 ∣ n+1
    · exact .inr ⟨hs n hn,h⟩
    · exact .inl ⟨hs n hn,h⟩
  · intro t ht
    have h := hX (x+1) (by omega) (t.image Nat.succ) (by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨⟨h₁,_,h₂⟩,h₃⟩ := ht n hn
      exact ⟨by omega,by omega,fun p hp hd => h₂ p hp hd (by rintro rfl;contradiction)⟩)
    rw [card_image_of_injective _ Nat.succ_injective,Nat.cast_succ] at h
    exact h
  · intro t ht
    have h := hX (x+1) (by omega) (t.image (fun n => (n+1)/2)) (by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := ht n hn
      refine ⟨by omega,by omega,?_⟩
      intro p hp hd
      have h₅ := (Nat.dvd_div_iff_mul_dvd h₄).mp hd
      exact h₃ p hp ((dvd_mul_left _ _).trans h₅) (by rintro rfl;exact h₂ h₅))
    have hi : Set.InjOn (fun n => (n+1)/2) (t:Set ℕ) := by
      intro a ha b hb he
      have h₁ := (ht a ha).2
      have h₂ := (ht b hb).2
      dsimp only at he
      omega
    rw [card_image_iff.mpr hi,Nat.cast_succ] at h
    exact h

lemma density_one_of_valuation (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n p d : ℕ, ∀ u : ℤ, p.Prime → (¬ (p:ℤ) ∣ 2*((n:ℤ)+1)) →
      (¬ (p:ℤ) ∣ 2*(n:ℤ)+3) → (¬ (p:ℤ) ∣ u) →
      (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u → P n) :
    Tendsto (fun x : ℕ => (((Icc 1 x).filter P).card : ℝ) / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨X₀,hX⟩ := bad_count (show 0 < ε/16 by positivity)
  filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop 1] with x hx hx'
  have h : ((((Icc 1 x).filter (fun n => ¬ P n)).card):ℝ) ≤ 4*(ε/16)*(x+1) := by
    apply hX x hx
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    refine ⟨(mem_Icc.mp hn).2,residue_if_no_prime ?_⟩
    rintro ⟨p,d,u,hp,h₁,h₂,h₃,he⟩
    exact h (hP n p d u hp h₁ h₂ h₃ he)
  have he : (((Icc 1 x).filter P).card:ℝ) + ((Icc 1 x).filter (fun n => ¬ P n)).card = x := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not,Nat.card_Icc,Nat.add_sub_cancel]
  have hx₁ : (1:ℝ) ≤ x := by exact_mod_cast hx'
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) ((Icc 1 x).filter (fun n => ¬ P n)).card]

open scoped Classical in
/-- Unconditionally, for a set of degrees of natural density one the rational
Galois group contains a transposition in its permutation action on the roots. -/
theorem transposition_density :
    Tendsto (fun x : ℕ => (((Icc 1 x).filter (fun n =>
      let f := (S n).map (Int.castRingHom ℚ)
      letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
      letI : DecidableEq (f.rootSet ℂ) := Classical.decEq _
      ∃ σ : f.Gal, (Gal.galActionHom f ℂ σ).IsSwap)).card : ℝ) / x) atTop (𝓝 1) :=
  density_one_of_valuation _ fun _ _ _ _ hp hn ha hu he => swap_of_odd_valuation hp hn ha hu he

/-- The subfamily of degrees passing the factor-constant test. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ a b : ℕ, 1 < a ∧ a ≤ b ∧ a*b = 2*n+1 ∧ a.Coprime b ∧
      ∀ p : ℕ, p.Prime → p ∣ n+1 → p ∣ a ^ (2 * (n+1).gcd (p-1)) - 1) →
    Irreducible ((S n).map (Int.castRingHom ℚ))

/-- For a composite degree, rule out nontrivial block systems on the roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
    let f := (S n).map (Int.castRingHom ℚ)
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    Irreducible f →
      MulAction.IsPreprimitive (Gal.galActionHom f ℂ).range (f.rootSet ℂ)

/-- Find a transposition in the remaining degrees where no good prime
divides the discriminant factor to an odd power. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 ≠ 2 →
    (¬ ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ 2*((n:ℤ)+1) ∧ ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧
      ¬ (p:ℤ) ∣ u ∧ (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u) →
    let f := (S n).map (Int.castRingHom ℚ)
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    letI : DecidableEq (f.rootSet ℂ) := Classical.decEq _
    Irreducible f → ∃ σ : f.Gal, (Gal.galActionHom f ℂ σ).IsSwap

theorem main : H1 → H2 → H3 → OMA.R_oeis_a218465_R1.H3 := by
  intro h1 h2 h3 n hn
  let f := (S n).map (Int.castRingHom ℚ)
  let : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : DecidableEq (f.rootSet ℂ) := Classical.decEq _
  have hi : Irreducible f := by
    by_contra h
    exact h (h1 n hn (obstruction hn h))
  let ρ := Gal.galActionHom f ℂ
  have hc : Fintype.card (f.rootSet ℂ) = n := by
    rw [card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits _)]
    exact ((digit_degree n).1.natDegree_map _).trans (digit_degree n).2
  suffices hs : Function.Surjective ρ from
    ⟨(MulEquiv.ofBijective ρ ⟨Gal.galActionHom_injective _ _, hs⟩).trans
      (Equiv.permCongrHom (Fintype.equivFinOfCardEq hc))⟩
  by_cases h : 2 ≤ n
  · have : MulAction.IsPretransitive ρ.range (f.rootSet ℂ) := by
      constructor
      intro x y
      obtain ⟨σ,hσ⟩ := (Gal.galAction_isPretransitive f ℂ hi).exists_smul_eq x y
      exact ⟨⟨ρ σ,σ,rfl⟩,hσ⟩
    have hp : MulAction.IsPreprimitive ρ.range (f.rootSet ℂ) := by
      by_cases pr : n.Prime
      · exact MulAction.IsPreprimitive.of_prime_card (by rw [Nat.card_eq_fintype_card,hc];exact pr)
      · exact h2 n h pr hi
    have hs : ∃ σ : f.Gal, (ρ σ).IsSwap := by
      by_cases he : ∃ (p d : ℕ) (u : ℤ), p.Prime ∧ ¬ (p:ℤ) ∣ 2*((n:ℤ)+1) ∧
          ¬ (p:ℤ) ∣ 2*(n:ℤ)+3 ∧ ¬ (p:ℤ) ∣ u ∧
          (2*(n:ℤ)+3)^(n+2) - (-(2*(n:ℤ)+1))^n = (p:ℤ)^(2*d+1)*u
      · obtain ⟨p,d,u,hp,hn,ha,hu,he⟩ := he
        exact swap_of_odd_valuation hp hn ha hu he
      · exact h3 n h (fun ht => he (fourth_certificate ht)) he hi
    obtain ⟨σ,hσ⟩ := hs
    exact MonoidHom.range_eq_top.mp
      (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hp _ hσ ⟨σ,rfl⟩)
  · have := (Nat.card_eq_one_iff_unique (α:=f.rootSet ℂ)).mp
      (by rw [Nat.card_eq_fintype_card,hc];omega) |>.1
    exact fun g => ⟨1,Subsingleton.elim _ _⟩

end OMA.R_oeis_a218465_R1_H3_R1
