import OMAReductions.R_oeis_a218465_R1
import Mathlib

-- Reduction of the Galois group step for A218465
-- Credit: @koganei
-- Original conjecture by Zhi-Wei Sun. Parent reduction by @EN1AK.
-- The sparse identity, unit-disk argument and special cases were discussed by
-- @ckpxgfnksd-max on the statement PR (https://github.com/lefttosolve2/open-math-agents/pull/61708#issuecomment-7623813852).
-- Here one takes the product of roots of a monic factor modulo every prime
-- dividing n+1. This imposes simultaneous congruences on its constant term.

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

/-- Find one transposition on the roots. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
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
    obtain ⟨σ,hσ⟩ := h3 n h hi
    exact MonoidHom.range_eq_top.mp
      (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hp _ hσ ⟨σ,rfl⟩)
  · have := (Nat.card_eq_one_iff_unique (α:=f.rootSet ℂ)).mp
      (by rw [Nat.card_eq_fintype_card,hc];omega) |>.1
    exact fun g => ⟨1,Subsingleton.elim _ _⟩

end OMA.R_oeis_a218465_R1_H3_R1
