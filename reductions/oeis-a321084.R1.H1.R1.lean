import OMAReductions.R_oeis_a321084_R1

/-!
# A321084, squarefreeness of a Fermat-passing prefix

@theopavlove's project note 984269 identified the Wieferich obstruction at
a repeated prime. Here we prove the full prime-power obstruction, eliminate
all primes below 3511, and compute the exact cofactor class at 3511.
The two open hypotheses ask for failure on the complementary factor.

In the 3511 case the congruence on c already ensures the Fermat test at
3511² passes: 1755 divides (3511² c−1) and 2^1755≡1 modulo 3511².
A separate certificate applying Shiu's theorem constructs arbitrarily late
prefixes in this cofactor class which pass any fixed finite list of divisor
tests. The first prefix divisible by 3511² has index 3730947; it fails
the local test. The finite-factor obstruction and reproducible searches are at
https://github.com/koganei/open-math-agents/blob/cac8eba2438e3908e0146c771b2b8bdc0c93fb5a/research/oeis-a321084-cofactors.lean .
Neither Shiu's theorem nor an experimental result is needed for this reduction.
-/

namespace OMA.R_oeis_a321084_R1_H1_R1
open Nat Finset OMA.S_oeis_a321084

/-- For the known base-two Wieferich prime 3511, reject the coprime
cofactor in its one admissible residue class. -/
def H1 : Prop :=
  ∀ n c : ℕ, 0<n → 1+S n=3511^2*c → ¬3511∣c → c%14040=3511 → 3511<c →
    ¬ 2^S n ≡ 1 [MOD c]

/-- For any larger repeated prime, retain only full Wieferich lifts and
passing prime-level cofactor tests. Exclude a Fermat pass on the factor
complementary to the full p-part. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0<n → p.Prime → 3511<p →
    let q := 1+S n
    let a := q.factorization p
    2≤a → (2^(p-1) ≡ 1 [MOD p^a]) → (2^(q/p-1) ≡ 1 [MOD p]) →
      ¬ 2^S n ≡ 1 [MOD q / p^a]

lemma S_succ (n : ℕ) : S (n+1)=S n +2^(nth Nat.Prime n-1) := sum_range_succ _ _
lemma q_succ (n : ℕ) : (1+S (n+1))=(1+S n) +2^(nth Nat.Prime n-1) := by simp [S_succ,add_assoc]

lemma exponent_form (n : ℕ) : ∃ t, S (n+1)=4*t+2 := by
  induction n with
  | zero => exact ⟨0,by norm_num [S,nth_prime_zero_eq_two]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    have hh := add_two_le_nth_prime (n+1)
    have e : nth Nat.Prime (n+1)-1 = (nth Nat.Prime (n+1)-3)+2 := by omega
    refine ⟨t+2^(nth Nat.Prime (n+1)-3),?_⟩
    rw [S_succ,ht,e,pow_add];ring

lemma order_dvd_iff {b u m : ℕ} : orderOf (b : ZMod m) ∣ u ↔ b^u ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff];push_cast;rfl

lemma lift_of_prime_power {b p s e : ℕ} (hp : p.Prime) (hbp : Nat.Coprime b p)
    (hc : p.Coprime s) (h : b^s ≡ 1 [MOD p^(e+1)]) : b^(p-1) ≡ 1 [MOD p^(e+1)] := by
  let o := orderOf (b : ZMod (p^(e+1)))
  have hs : o ∣ s := order_dvd_iff.mpr h
  have hE : o ∣ p^e*(p-1) := by
    apply order_dvd_iff.mpr
    rw [← Nat.totient_prime_pow_succ hp]
    exact Nat.ModEq.pow_totient (hbp.pow_right _)
  exact order_dvd_iff.mp (((hc.of_dvd_right hs).symm.pow_right e).dvd_of_dvd_mul_left hE)

/-- Every prime-power factor of a Fermat-passing integer divides b^(p-1)-1. -/
theorem lift_necessary {b p s e : ℕ} (hp : p.Prime) (hbp : Nat.Coprime b p)
    (hdiv : p^(e+1)∣1+s) (h : b^s ≡ 1 [MOD 1+s]) : b^(p-1) ≡ 1 [MOD p^(e+1)] := by
  have pd : p ∣ 1+s := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hdiv
  apply lift_of_prime_power hp hbp _ (h.of_dvd hdiv)
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h1 := Nat.dvd_sub pd hd
  rw [Nat.add_sub_cancel] at h1
  exact hp.not_dvd_one h1

/-- At a prime factor p, the large exponent q-1 can also be replaced
by (q/p)-1, where q = 1+s. -/
theorem factor_test {b p m : ℕ} (hp : p.Prime) (hbp : Nat.Coprime b p) (hm : 0 < m) :
    (b^(p*m-1) ≡ 1 [MOD p]) ↔ (b^(m-1) ≡ 1 [MOD p]) := by
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hbp
  have he : p*m-1=(p-1)*m+(m-1) := by
    obtain ⟨p',h⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [h,Nat.succ_sub_one,Nat.succ_mul];omega
  have red : b^(p*m-1)≡b^(m-1) [MOD p] := by
    rw [he,pow_add,pow_mul]
    simpa using (hf.pow m).mul_right (b^(m-1))
  exact ⟨fun h => red.symm.trans h,fun h => red.trans h⟩
lemma no1093 {n : ℕ} (hn : 0<n) (hp : (2^S n ≡ 1 [MOD (1+S n)])) : ¬ 1093∣(1+S n) := by
  intro hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,ht⟩ := exponent_form m
  have hr := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hd hp)
  push_cast at hr
  have he := congrArg (fun x : ZMod 1093 => x^91) hr
  simp only [one_pow,←pow_mul] at he
  have e : S (m+1)*91=182*(2*t+1) := by rw [ht];ring
  have neg : (2:ZMod 1093)^182= -1 := by decide +kernel
  rw [e,pow_mul,neg,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul] at he
  exact (by decide : (-1:ZMod 1093) ≠ 1) he

set_option maxRecDepth 16384 in
private theorem sieve_verified : (List.range 3511).all (fun p => decide (p<2 ∨ p=1093 ∨ 2^(p-1) % (p*p) ≠ 1)) = true := by decide +kernel

/-- Exhaustive prime-square modular computation, bounded strictly below
3511. Only 1093 is base-two Wieferich in this interval. -/
lemma small_wieferich (p : ℕ) (hs : p<3511) (hp : p.Prime) (he : 2^(p-1)≡1 [MOD p^2]) : p=1093 := by
  have h := List.all_eq_true.mp sieve_verified p (List.mem_range.mpr hs)
  simp only [decide_eq_true_eq] at h
  have hpos : 1 < p*p := by have := hp.two_le;nlinarith
  change 2^(p-1) % (p^2)=1 % (p^2) at he
  rw [pow_two, Nat.mod_eq_of_lt hpos] at he
  rcases h with H|H|H
  · have := hp.two_le;omega
  · exact H
  · contradiction

theorem no_small_square {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hs : p<3511) (hit : (2^S n ≡ 1 [MOD (1+S n)])) :
    ¬p^2∣(1+S n) := by
  intro hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,ht⟩ := exponent_form m
  have h2 : Nat.Coprime 2 ((1+S (m+1))) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr;rw [ht];omega
  have pd : p∣(1+S (m+1)) := (dvd_pow_self p (by decide : 2≠0)).trans hd
  have hW := lift_necessary (e:=1) hp (h2.of_dvd_right pd) hd hit
  have h1093 := small_wieferich p hs hp hW
  change p=1093 at h1093
  exact no1093 (by omega) hit (h1093 ▸ pd)

private theorem q_mod_eight (n : ℕ) : (1+S (n+2)) % 8 = 7 := by
  induction n with
  | zero => norm_num [S,Finset.sum_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
  | succ n ih =>
    have h := Nat.add_two_le_nth_prime (n+2)
    have e : nth Nat.Prime (n+2)-1=3+(nth Nat.Prime (n+2)-4) := by omega
    rw [show n+1+2=(n+2)+1 by omega,q_succ,e,pow_add,Nat.add_mod,ih]
    simp

set_option maxRecDepth 8192 in
private theorem orderChecked : (List.range 1755).all (fun i => decide (i=0 ∨ 2^i % 3511 ≠ 1)) = true := by decide +kernel

theorem order3511 {s : ℕ} (h : 2^s ≡ 1 [MOD 3511]) : 1755 ∣ s := by
  have lookup := List.all_eq_true.mp orderChecked (s%1755) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [decide_eq_true_eq] at lookup
  have H : 2^s ≡ 2^(s%1755) [MOD 3511] := by
    conv_lhs => rw [← Nat.mod_add_div s 1755]
    rw [pow_add,pow_mul]
    have period : 2^1755≡1 [MOD 3511] := by decide +kernel
    simpa only [one_pow,mul_one] using (period.pow (s/1755)).mul_left (2^(s%1755))
  exact Nat.dvd_of_mod_eq_zero (lookup.resolve_right (fun z => z (H.symm.trans h)))

private theorem cofactor_of_local {n : ℕ} (hn : 0<n) (hd : 3511^2∣(1+S n))
    (ht : 2^S n ≡ 1 [MOD 3511]) (hnot : ¬3511^3∣(1+S n)) :
    ∃ c : ℕ, (1+S n)=3511^2*c ∧ ¬3511∣c ∧ c%14040=3511 ∧ 3511<c := by
  have pd : 3511∣(1+S n) := (by decide : 3511 ∣ 3511^2).trans hd
  have horder := order3511 ht
  obtain ⟨c,hc⟩ := hd
  have hn2 : 2≤n := by
    by_contra! h
    obtain rfl : n=1 := by omega
    norm_num [S,Finset.sum_range_succ,Nat.nth_prime_zero_eq_two] at pd
  have mod8 := q_mod_eight (n-2)
  rw [show n-2+2=n by omega,hc] at mod8
  obtain ⟨w,hw⟩ := horder
  have hq := hc
  change 1+S n=3511^2*c at hq
  rw [hw] at hq
  have cop : ¬3511∣c := by
    rintro ⟨v,hv⟩
    exact hnot ⟨v,by rw [hc,hv];ring⟩
  have h8 : c ≡ 3511 [MOD 8] := by
    have h : 3511^2*c ≡ 1*c [MOD 8] := (by decide : 3511^2 ≡ 1 [MOD 8]).mul_right c
    rw [one_mul] at h
    exact h.symm.trans (show 3511^2*c ≡ 3511 [MOD 8] from mod8)
  have h1755 : c ≡ 3511 [MOD 1755] := by
    have h := (by decide : 3511^2 ≡ 1 [MOD 1755]).mul_right c
    rw [one_mul] at h
    apply h.symm.trans
    rw [← hq]
    exact (show 1+1755*w ≡ 1 [MOD 1755] by simp).trans (by decide)
  have eq : c%14040=3511 := Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 1755) |>.mp ⟨h8,h1755⟩
  refine ⟨c,hc,cop,eq,?_⟩
  by_contra! h
  have : c=3511 := (Nat.mod_eq_of_lt (lt_of_le_of_lt h (by decide : 3511<14040))).symm.trans eq
  exact cop (this ▸ dvd_refl _)
/-- A passing positive-index prefix divisible by 3511² has valuation
exactly two there. Its coprime cofactor is 3511 modulo 14040 and exceeds 3511. -/
theorem cofactor3511 {n : ℕ} (hn : 0<n) (hit : (2^S n ≡ 1 [MOD (1+S n)])) (hd : 3511^2∣(1+S n)) :
    ∃ c : ℕ, (1+S n)=3511^2*c ∧ ¬3511∣c ∧ c%14040=3511 ∧ 3511<c := by
  have pd : 3511∣(1+S n) := (by decide : 3511 ∣ 3511^2).trans hd
  apply cofactor_of_local hn hd (Nat.ModEq.of_dvd pd hit)
  intro hd3
  have h3 := lift_necessary (b:=2) (p:=3511) (e:=2) (by norm_num) (by decide) hd3 hit
  exact (by decide +kernel : ¬ 2^(3511-1) ≡ 1 [MOD 3511^3]) h3

/-- Once the Wieferich congruence holds to the full prime-power
precision, testing an exponent modulo p suffices at that precision. -/
theorem lift_sufficient {b p e s : ℕ} (hp : p.Prime)
    (lift : b^(p-1) ≡ 1 [MOD p^(e+1)]) (test : b^s ≡ 1 [MOD p]) :
    b^s ≡ 1 [MOD p^(e+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  let x := (b : ZMod (p^(e+1)))^s
  have h0 : (b : ZMod (p^(e+1)))^(p-1)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr lift
  have hx : x^(p-1)=1 := by
    dsimp [x];rw [←pow_mul,mul_comm,pow_mul,h0,one_pow]
  have hp' : (p-1).Coprime p := by
    apply Nat.Coprime.symm;apply hp.coprime_iff_not_dvd.mpr
    intro h;exact hp.not_dvd_one (by have hd := Nat.dvd_sub (dvd_refl p) h; rwa [show p-(p-1)=1 by have := hp.pos;omega] at hd)
  have hcop := (hp'.of_dvd_left (orderOf_dvd_of_pow_eq_one hx)).pow_right (e+1)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  change x=1
  rcases ZMod.eq_one_or_isUnit_sub_one (p:=p) (k:=e+1) rfl x hcop with h|h
  · exact h
  · let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
    have hi := h.map f
    have htest : (b : ZMod p)^s=1 := by
      simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr test
    have eq : f (x-1)=0 := by simp [f,x,htest]
    rw [eq] at hi
    exact (not_isUnit_zero hi).elim

/-- For the 3511 cofactor class, the complementary factor is the
only remaining Fermat test. -/
theorem test_iff_cofactor3511 {n c : ℕ} (hc : 1+S n=3511^2*c)
    (hp : ¬3511∣c) (hm : c%14040=3511) :
    (2^S n ≡ 1 [MOD 1+S n]) ↔ (2^S n ≡ 1 [MOD c]) := by
  have hmod : c ≡ 3511 [MOD 1755] :=
    (show c ≡ 3511 [MOD 14040] from hm).of_dvd (by decide)
  have h := (by decide : 3511^2 ≡ 1 [MOD 1755]).mul hmod
  rw [←hc,one_mul] at h
  have h' : 1+S n ≡ 1+0 [MOD 1755] := h.trans (by decide)
  obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h')
  have ht : 2^S n ≡ 1 [MOD 3511^2] := by
    rw [hk,pow_mul]
    simpa only [one_pow] using (by decide +kernel : 2^1755≡1 [MOD 3511^2]).pow k
  have hcop := ((show Nat.Prime 3511 by norm_num).coprime_iff_not_dvd.mpr hp).pow_left 2
  rw [hc,←Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact and_iff_right ht

/-- Once the full Wieferich lift and the reduced prime-level test pass,
testing the complementary factor is equivalent to testing q itself. -/
theorem test_iff_complement {q p : ℕ} (hq : 0<q) (hp : p.Prime) (hb : Nat.Coprime 2 p)
    (ha : 0<q.factorization p)
    (lift : 2^(p-1) ≡ 1 [MOD ordProj[p] q]) (test : 2^(q/p-1) ≡ 1 [MOD p]) :
    (2^(q-1) ≡ 1 [MOD q]) ↔ (2^(q-1) ≡ 1 [MOD ordCompl[p] q]) := by
  let a := q.factorization p
  have pd : p∣q := by simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization hq.ne').mpr (show 1≤a from ha)
  have hm := Nat.div_pos (Nat.le_of_dvd hq pd) hp.pos
  have he : a-1+1=a := by change 0<a at ha;omega
  have lift' : 2^(p-1) ≡ 1 [MOD p^(a-1+1)] := by rw [he];exact lift
  have full := lift_sufficient (e:=a-1) hp lift'
    ((factor_test hp hb hm).mpr test)
  rw [he,Nat.mul_div_cancel' pd] at full
  have co := (Nat.coprime_ordCompl hp hq.ne').pow_left a
  have both := Nat.modEq_and_modEq_iff_modEq_mul (a:=2^(q-1)) (b:=1) co
  rw [Nat.ordProj_mul_ordCompl_eq_self] at both
  exact both.symm.trans (and_iff_right full)
/-- The two subproblems together are also necessary for squarefreeness
of all passing positive prefixes. Thus the reduction is exact. -/
theorem converse (hsf : ∀ n : ℕ, 0<n → (2^S n ≡ 1 [MOD 1+S n]) → Squarefree (1+S n)) :
    H1 ∧ H2 := by
  constructor
  · intro n c hn hc hp hm _ pass
    have full := (test_iff_cofactor3511 hc hp hm).mpr pass
    have nsq := Nat.squarefree_iff_prime_squarefree.mp (hsf n hn full) 3511 (by norm_num)
    exact nsq (by rw [hc,←pow_two];exact dvd_mul_right _ _)
  · intro n p hn hp hlarge
    dsimp only
    intro ha lift test pass
    let q := 1+S n
    have hq : 0<q := by dsimp [q];omega
    have hb : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have fa : 2≤q.factorization p := ha
    have full := (test_iff_complement (q:=q) hq hp hb (by omega : 0<q.factorization p) lift test).mpr (by simpa [q] using pass)
    have nsq := Nat.squarefree_iff_prime_squarefree.mp (hsf n hn (by simpa [q] using full)) p hp
    simpa only [←pow_two] using nsq ((by simpa [pow_two] using (hp.pow_dvd_iff_le_factorization hq.ne').mpr ha))


theorem main : H1 → H2 → OMA.R_oeis_a321084_R1.H1 := by
  intro h1 h2 n hn hit
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hd : p^2 ∣ 1+S n := by simpa [pow_two] using hsq
  have pd : p ∣ 1+S n := (dvd_pow_self p (by decide : 2≠0)).trans hd
  have bound : 3511≤p := le_of_not_gt (fun h => no_small_square hn hp h hit hd)
  rcases eq_or_lt_of_le bound with he|hlt
  · subst p
    obtain ⟨c,hc,hp',hm,hc'⟩ := cofactor3511 hn hit hd
    have cd : c ∣ 1+S n := hc ▸ dvd_mul_left c _
    exact h1 n c hn hc hp' hm hc' (hit.of_dvd cd)
  · let q := 1+S n
    let a := q.factorization p
    have hq : 0<q := by dsimp [q];omega
    have ha : 2≤a := (hp.pow_dvd_iff_le_factorization hq.ne').mp hd
    have he : a-1+1=a := by omega
    have full : p^a ∣ q := Nat.ordProj_dvd q p
    have hc : (2:ℕ).Coprime p := Nat.coprime_primes Nat.prime_two hp |>.mpr (by omega)
    have lifted := lift_necessary (b:=2) (s:=S n) (e:=a-1) hp hc (he ▸ full) hit
    rw [he] at lifted
    have hm := Nat.div_pos (Nat.le_of_dvd hq pd) hp.pos
    have test := (factor_test (b:=2) hp hc hm).mp (by
      rw [Nat.mul_div_cancel' pd]
      simpa [q] using hit.of_dvd pd)
    exact h2 n p hn hp hlt ha lifted test (hit.of_dvd (Nat.div_dvd_of_dvd full))

end OMA.R_oeis_a321084_R1_H1_R1
