import Mathlib

/-!
# Prime-binary prefixes in OEIS A321084

For the first n primes, let S(n) be the sum of 2^(p−1) and q(n)=1+S(n).
Thomas Ordowski's conjecture asks whether each positive-index Fermat pass
is prime. The conjecture and the squarefreeness implication remain open.

* `pass_iff_local` replaces one Fermat test by two congruences per prime
  power of an odd positive integer. For a passing prefix, `no_small_square`
  excludes p² for every prime p<3511, including the Wieferich prime 1093.
* If 3511² divides a passing prefix, `cofactor3511` gives q=3511² c,
  with 3511 not dividing c, c>3511 and c≡3511 (mod 14040).
* `hard_cofactors` shows that prefixes with exactly these local properties
  recur beyond any bound. Every prescribed finite set of moduli can be made
  to pass the local Fermat test simultaneously at all of its members that divide q.
  This leaves open the Fermat test at the full complementary factor c.
* `long_gaps` gives arbitrarily long runs of consecutive Fermat failures,
  with one specified Fermat-number divisor per index.

The last two results take Shiu's theorem on strings of consecutive primes
as an explicit hypothesis (full modulus form in `Shiu`, its power-of-two
special case in `PrimeStrings`). The proofs below formalize the applications.
P. Shiu, Strings of congruent primes, JLMS 61 (2000), 359–373.
https://doi.org/10.1112/S0024610799007863

Prior work: https://oeis.org/A321084 records the six prime endings.
The Left to Solve root note 627637 by @nijv computed the first 367 prefixes
and observed S≡2 (mod 4). Step note 984269 by @theopavlove identified
the Wieferich necessity for a repeated prime and tested square divisibility
on the first 20,000 prefixes. The general local equivalence, sharp
3511-cofactor restriction and Shiu constructions are developed here.
https://lefttosolve.com/api/desk/board?problem=oeis-a321084.R1.H1&since=984268

Reproduce with `lake env lean <this-file>` in formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1).
-/

namespace PrimePrefix
open Nat Finset

noncomputable def S (n : ℕ) : ℕ := ∑ i ∈ range n, 2 ^ (nth Nat.Prime i-1)
noncomputable def q (n : ℕ) : ℕ := 1+S n
def passes (n : ℕ) := 2^S n ≡ 1 [MOD q n]

lemma S_succ (n : ℕ) : S (n+1)=S n +2^(nth Nat.Prime n-1) := sum_range_succ _ _
lemma q_succ (n : ℕ) : q (n+1)=q n +2^(nth Nat.Prime n-1) := by simp [q,S_succ,add_assoc]

lemma exponent_form (n : ℕ) : ∃ t, S (n+1)=4*t+2 := by
  induction n with
  | zero => exact ⟨0,by norm_num [S,nth_prime_zero_eq_two]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    have hh := add_two_le_nth_prime (n+1)
    have e : nth Nat.Prime (n+1)-1 = (nth Nat.Prime (n+1)-3)+2 := by omega
    refine ⟨t+2^(nth Nat.Prime (n+1)-3),?_⟩
    rw [S_succ,ht,e,pow_add];ring

theorem prime_passes {n : ℕ} (hn : 0<n) (hp : (q n).Prime) : passes n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,ht⟩ := exponent_form m
  have hcop : Nat.Coprime 2 (q (m+1)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    dsimp [q];rw [ht];omega
  simpa [passes,q] using Nat.ModEq.pow_card_sub_one_eq_one hp hcop

lemma fermat_half (j : ℕ) :
    (2:ZMod (fermatNumber j))^(2^j)= -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := ZMod.natCast_self (fermatNumber j)
  change ((2 ^ (2^j) + 1 : ℕ) : ZMod (fermatNumber j))=0 at h
  push_cast at h
  exact h

lemma fermat_period (j : ℕ) : (2:ℕ)^(2^(j+1))≡1 [MOD fermatNumber j] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_succ,pow_mul,fermat_half,neg_one_sq]

/-- A Fermat-number divisor excludes a positive prime-binary prefix from
the base-two Fermat test as soon as the Fermat-number index is positive. -/
theorem obstruction {n j : ℕ} (hn : 0<n) (hdiv : fermatNumber (j+1) ∣ q n) : ¬passes n := by
  intro hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,ht⟩ := exponent_form m
  have hr := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hdiv hp)
  push_cast at hr
  have hpow := congrArg (fun x : ZMod (fermatNumber (j+1)) => x^(2^j)) hr
  simp only [one_pow,←pow_mul] at hpow
  have e : S (m+1)*2^j=2^(j+1)*(2*t+1) := by rw [ht,pow_succ];ring
  rw [e,pow_mul,fermat_half,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul] at hpow
  have h2 : (2:ZMod (fermatNumber (j+1)))=0 := by linear_combination -hpow
  have hdiv2 : fermatNumber (j+1) ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by exact_mod_cast h2)
  have := Nat.le_of_dvd (by decide : 0<2) hdiv2
  have := three_le_fermatNumber (j+1)
  omega
end PrimePrefix

open Nat Finset
open scoped Function
namespace PrimePrefix

def F (i : ℕ) := fermatNumber (i+1)
def modulus (L : ℕ) := ∏ i ∈ range L,F i

lemma F_pos (i : ℕ) : 0<F i := by have := three_le_fermatNumber (i+1);unfold F;omega
lemma modulus_pos (L : ℕ) : 0 < modulus L := Finset.prod_pos (fun i _ => F_pos i)
lemma F_dvd {i L : ℕ} (hi : i<L) : F i ∣ modulus L := Finset.dvd_prod_of_mem F (mem_range.mpr hi)

lemma target_progression (L : ℕ) : ∃ R : ℕ, ∀ i<L,F i ∣ R+i := by
  let a := fun i => F i*(i+1)-i
  have co : Set.Pairwise (↑(range L) : Set ℕ) (Nat.Coprime on F) :=
    fun i _ j _ hij => coprime_fermatNumber_fermatNumber (by omega)
  let crt := chineseRemainderOfFinset a F (range L) (fun i _ => (F_pos i).ne') co
  refine ⟨crt.val,?_⟩
  intro i hi
  have hh := (crt.property i (mem_range.mpr hi)).add_right i
  have hle : i≤F i*(i+1) := by have := F_pos i;nlinarith
  have he : a i+i=F i*(i+1) := Nat.sub_add_cancel hle
  exact modEq_zero_iff_dvd.mp (hh.trans (he ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))

lemma atom_one {L i p : ℕ} (hi : i<L) (hp : 2^(L+1)∣p-1) : 2^(p-1)≡1 [MOD F i] := by
  have hle : i+2≤L+1 := by omega
  obtain ⟨t,ht⟩ := (pow_dvd_pow 2 hle).trans hp
  rw [ht,pow_mul]
  simpa [F] using (fermat_period (i+1)).pow t

lemma advance {L t W i : ℕ} (hi : i<L)
    (run : ∀ r<W,2^(L+1)∣nth Nat.Prime (t+r)-1) :
    ∀ h≤W,q (t+h)≡q t+h [MOD F i] := by
  intro h
  induction h with
  | zero => intro _; simp only [Nat.add_zero]; exact Nat.ModEq.rfl
  | succ h ih =>
    intro hw
    rw [←Nat.add_assoc,q_succ]
    exact (ih (by omega)).add (atom_one hi (run h (by omega)))

/-- Shiu's theorem on strings of consecutive primes supplies this
hypothesis, in the special case of residue 1 modulo a power of two. -/
def PrimeStrings : Prop := ∀ e W : ℕ, 2≤e → ∃ t, ∀ r<W, 2^e∣nth Nat.Prime (t+r)-1

theorem long_gaps (strings : PrimeStrings) (L lower : ℕ) :
    ∃ start, lower<start ∧ ∀ i<L, F i ∣ q (start+i) ∧ ¬ passes (start+i) ∧ ¬ (q (start+i)).Prime := by
  by_cases hL : L=0
  · exact ⟨lower+1,by omega,by omega⟩
  obtain ⟨R,hR⟩ := target_progression L
  let P := modulus L
  have hp : 0<P := modulus_pos L
  let W := lower+1+P+R+L
  obtain ⟨t,ht⟩ := strings (L+1) W (by omega)
  let base := q t+lower+1
  let offset := lower+1+(P-base%P)+R
  have hb : base%P ≤ P := (Nat.mod_lt _ hp).le
  have fill : base+(P-base%P)=(base/P+1)*P := by
    have h := Nat.mod_add_div base P
    rw [Nat.add_mul,one_mul,mul_comm (base/P) P]
    omega
  refine ⟨t+offset,by dsimp [offset];omega,?_⟩
  intro i hi
  have pos : 0<t+offset+i := by dsimp [offset];omega
  have step := advance hi ht (offset+i) (by dsimp [W,offset];omega)
  rw [←Nat.add_assoc] at step
  have identity : q t+(offset+i)=(base/P+1)*P+(R+i) := by
    rw [←fill]; dsimp [offset,base];omega
  have hd : F i ∣ q t+(offset+i) := identity ▸ dvd_add ((F_dvd hi).trans (dvd_mul_left _ _)) (hR i hi)
  have divisor := modEq_zero_iff_dvd.mp (step.trans (modEq_zero_iff_dvd.mpr hd))
  have fails := obstruction (j:=i) pos divisor
  exact ⟨divisor, fails,fun h => fails (prime_passes pos h)⟩
end PrimePrefix

open Nat
namespace PrimePrefix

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

/-- An exact local factor test, for arbitrary base and any odd or even
prime coprime to that base. Only the full multiplicity test uses p^e. -/
theorem local_equivalence {b p e m : ℕ} (hp : p.Prime) (hb : b.Coprime p)
    (hm : 0 < m) :
    (b^(p*m-1)≡1 [MOD p^(e+1)]) ↔
      (b^(m-1)≡1 [MOD p]) ∧ (b^(p-1)≡1 [MOD p^(e+1)]) := by
  have hpos : 0<p*m := Nat.mul_pos hp.pos hm
  constructor
  · intro H
    have ptest := H.of_dvd (dvd_pow_self p (Nat.succ_ne_zero e))
    refine ⟨(factor_test hp hb hm).mp ptest,?_⟩
    have hc : p.Coprime (p*m-1) := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have h1 := Nat.dvd_sub (dvd_mul_right p m) h
      rw [show p*m-(p*m-1)=1 by omega] at h1
      exact hp.not_dvd_one h1)
    exact lift_of_prime_power hp hb hc H
  · rintro ⟨test,lift⟩
    exact lift_sufficient hp lift ((factor_test hp hb hm).mpr test)


end PrimePrefix

namespace PrimePrefix
open Nat

lemma no1093 {n : ℕ} (hn : 0<n) (hp : passes n) : ¬ 1093∣q n := by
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

private def sieveOK (p : ℕ) : Bool :=
  decide (p<2 ∨ p=1093 ∨ 2^(p-1) % (p*p) ≠ 1)

set_option maxRecDepth 16384 in
private theorem sieve_verified : (List.range 3511).all sieveOK = true := by decide +kernel

/-- Exhaustive prime-square modular computation, bounded strictly below
3511. Only 1093 is base-two Wieferich in this interval. -/
lemma small_wieferich (p : ℕ) (hs : p<3511) (hp : p.Prime) (he : 2^(p-1)≡1 [MOD p^2]) : p=1093 := by
  have h := List.all_eq_true.mp sieve_verified p (List.mem_range.mpr hs)
  simp only [sieveOK,decide_eq_true_eq] at h
  have hpos : 1 < p*p := by have := hp.two_le;nlinarith
  change 2^(p-1) % (p^2)=1 % (p^2) at he
  rw [pow_two, Nat.mod_eq_of_lt hpos] at he
  rcases h with H|H|H
  · have := hp.two_le;omega
  · exact H
  · contradiction

theorem no_small_square {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hs : p<3511) (hit : passes n) :
    ¬p^2∣q n := by
  intro hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,ht⟩ := exponent_form m
  have h2 : Nat.Coprime 2 (q (m+1)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr;dsimp [q];rw [ht];omega
  have pd : p∣q (m+1) := (dvd_pow_self p (by decide : 2≠0)).trans hd
  have hW := lift_necessary (e:=1) hp (h2.of_dvd_right pd) hd hit
  have h1093 := small_wieferich p hs hp hW
  change p=1093 at h1093
  exact no1093 (by omega) hit (h1093 ▸ pd)

end PrimePrefix

open Nat Finset
namespace PrimePrefix

/-- Residue 1 case of Shiu, Strings of Congruent Primes, JLMS (2000).
The indices of nth Nat.Prime are zero-based. -/
def Shiu : Prop := ∀ M W : ℕ, 3≤M → ∃ t, ∀ r<W, M∣nth Nat.Prime (t+r)-1

/-- Every prescribed stretch of successive residues modulo any odd m
occurs arbitrarily far out among the prime-binary prefix integers. -/
theorem residue_runs (shiu : Shiu) (m r L lower : ℕ) (hm : Odd m) :
    ∃ n, lower<n ∧ ∀ i≤L, q (n+i) ≡ r+i [MOD m] := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at hm)
  have hφ := Nat.totient_pos.mpr hm0
  let W := lower+1+m+r+L
  obtain ⟨t,ht⟩ := shiu (4*m.totient) W (by omega)
  have one (j : ℕ) (hj : j<W) : 2^(nth Nat.Prime (t+j)-1)≡1 [MOD m] := by
    obtain ⟨v,hv⟩ := ((dvd_mul_left m.totient 4).trans (ht j hj))
    rw [hv,pow_mul]
    simpa using (Nat.ModEq.pow_totient hm.coprime_two_left).pow v
  have adv (j : ℕ) : j≤W → q (t+j)≡q t+j [MOD m] := by
    induction j with
    | zero => intro _;simp only [Nat.add_zero];exact Nat.ModEq.rfl
    | succ j ih =>
      intro hj;rw [←Nat.add_assoc,q_succ]
      exact (ih (by omega)).add (one j (by omega))
  let base := q t+lower+1
  let off := lower+1+(m-base%m)+r
  have fill : base+(m-base%m)=(base/m+1)*m := by
    have h := Nat.mod_add_div base m
    have hb := Nat.mod_lt base hm0
    rw [Nat.add_mul,one_mul,mul_comm (base/m) m];omega
  refine ⟨t+off,by dsimp [off];omega,?_⟩
  intro i hi
  have H := adv (off+i) (by dsimp [W,off];omega)
  rw [←Nat.add_assoc] at H
  apply H.trans
  have eq : q t+(off+i)=(base/m+1)*m+(r+i) := by
    rw [←fill];dsimp [off,base];omega
  rw [eq]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m (base/m+1))).add_right (r+i)

lemma three511_square : (2:ℕ)^1755≡1 [MOD 3511^2] := by decide +kernel

/-- For every finite list of proposed factor tests there are arbitrarily
late nonsquarefree prefixes on which every test in the list passes if its
modulus divides the prefix. This does not assert a pass modulo q itself. -/
theorem finite_factor_tests (shiu : Shiu) (D : Finset ℕ) (lower : ℕ) :
    ∃ n, lower<n ∧ 3511^2∣q n ∧ ¬ Squarefree (q n) ∧
      ∀ d∈D, d∣q n → 2^S n ≡ 1 [MOD d] := by
  classical
  let A := D.filter Odd
  let P := ∏ d ∈ A,d
  let m := (3511^2*1755)*P
  have hP : Odd P := by
    dsimp [P]
    apply Nat.coprime_two_left.mp
    apply Nat.Coprime.prod_right
    intro d hd
    exact (Finset.mem_filter.mp hd).2.coprime_two_left
  have hm : Odd m := (show Odd (3511^2*1755:ℕ) by decide).mul hP
  obtain ⟨n,hn,hr⟩ := residue_runs shiu m (3511^2) 0 lower hm
  have H : q n≡3511^2 [MOD m] := by simpa using hr 0 le_rfl
  have hd1 : 3511^2 ∣ m := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hd2 : 1755 ∣ m := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hq : 3511^2 ∣ q n := Nat.modEq_zero_iff_dvd.mp ((H.of_dvd hd1).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hcon : 1+S n≡1+0 [MOD 1755] := (H.of_dvd hd2).trans (by decide)
  obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 hcon)
  have hpass : 2^S n ≡ 1 [MOD 3511^2] := by rw [hk,pow_mul];simpa only [one_pow] using three511_square.pow k
  refine ⟨n,hn,hq,?_,?_⟩
  · intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs 3511 (by norm_num)) (by simpa [pow_two] using hq)
  · intro d hd hdq
    have hn' : 0<n := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    obtain ⟨u,hu⟩ := exponent_form j
    have hodd : Odd (q n) := by rw [hj,q,hu];exact ⟨2*u+1,by omega⟩
    have hdA : d ∈ A := Finset.mem_filter.mpr ⟨hd,hodd.of_dvd_nat hdq⟩
    have hdP : d ∣ P := Finset.dvd_prod_of_mem (fun k => k) hdA
    have hdm : d ∣ m := hdP.trans (dvd_mul_left _ _)
    have hds : d∣3511^2 := Nat.modEq_zero_iff_dvd.mp ((H.of_dvd hdm).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdq))
    exact hpass.of_dvd hds
end PrimePrefix

open Nat
namespace PrimePrefix

/-- A global Fermat pass for a positive odd integer is equivalent to
two congruences for each of its prime-power divisors. -/
theorem pass_iff_local {q : ℕ} (hq : 0 < q) (ho : Odd q) :
    (2^(q-1) ≡ 1 [MOD q]) ↔
      ∀ p e : ℕ, p.Prime → p^(e+1) ∣ q →
        (2^(q/p-1) ≡ 1 [MOD p]) ∧ (2^(p-1) ≡ 1 [MOD p^(e+1)]) := by
  have aux (p e : ℕ) (hp : p.Prime) (hd : p^(e+1) ∣ q) :
      (2^(q-1) ≡ 1 [MOD p^(e+1)]) ↔
        (2^(q/p-1) ≡ 1 [MOD p]) ∧ (2^(p-1) ≡ 1 [MOD p^(e+1)]) := by
    have pd := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
    have hb := ho.coprime_two_left.of_dvd_right pd
    have hm := Nat.div_pos (Nat.le_of_dvd hq pd) hp.pos
    simpa only [Nat.mul_div_cancel' pd] using local_equivalence (b:=2) (e:=e) hp hb hm
  constructor
  · intro h p e hp hd
    exact (aux p e hp hd).mp (h.of_dvd hd)
  · intro h
    apply (Nat.probablePrime_iff_modEq q (by decide : 1≤2)).mp
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    cases k with
    | zero => simp
    | succ e =>
      have h1 := (aux p e hp hd).mpr (h p e hp hd)
      change p^(e+1) ∣ 2^(q-1)-1
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h1.symm

end PrimePrefix

namespace PrimePrefix
open Nat

private theorem q_mod_eight (n : ℕ) : q (n+2) % 8 = 7 := by
  induction n with
  | zero => norm_num [q,S,Finset.sum_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
  | succ n ih =>
    have h := Nat.add_two_le_nth_prime (n+2)
    have e : nth Nat.Prime (n+2)-1=3+(nth Nat.Prime (n+2)-4) := by omega
    rw [show n+1+2=(n+2)+1 by omega,q_succ,e,pow_add,Nat.add_mod,ih]
    simp

private def orderCheck (i : ℕ) : Bool := decide (i=0 ∨ 2^i % 3511 ≠ 1)
set_option maxRecDepth 8192 in
private theorem orderChecked : (List.range 1755).all orderCheck = true := by decide +kernel

theorem order3511 {s : ℕ} (h : 2^s ≡ 1 [MOD 3511]) : 1755 ∣ s := by
  have lookup := List.all_eq_true.mp orderChecked (s%1755) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [orderCheck,decide_eq_true_eq] at lookup
  have H : 2^s ≡ 2^(s%1755) [MOD 3511] := by
    conv_lhs => rw [← Nat.mod_add_div s 1755]
    rw [pow_add,pow_mul]
    have period : 2^1755≡1 [MOD 3511] := by decide +kernel
    simpa only [one_pow,mul_one] using (period.pow (s/1755)).mul_left (2^(s%1755))
  exact Nat.dvd_of_mod_eq_zero (lookup.resolve_right (fun z => z (H.symm.trans h)))

private theorem cofactor_of_local {n : ℕ} (hn : 0<n) (hd : 3511^2∣q n)
    (ht : 2^S n ≡ 1 [MOD 3511]) (hnot : ¬3511^3∣q n) :
    ∃ c : ℕ, q n=3511^2*c ∧ ¬3511∣c ∧ c%14040=3511 ∧ 3511<c := by
  have pd : 3511∣q n := (by decide : 3511 ∣ 3511^2).trans hd
  have horder := order3511 ht
  obtain ⟨c,hc⟩ := hd
  have hn2 : 2≤n := by
    by_contra! h
    obtain rfl : n=1 := by omega
    norm_num [q,S,Finset.sum_range_succ,Nat.nth_prime_zero_eq_two] at pd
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
theorem cofactor3511 {n : ℕ} (hn : 0<n) (hit : passes n) (hd : 3511^2∣q n) :
    ∃ c : ℕ, q n=3511^2*c ∧ ¬3511∣c ∧ c%14040=3511 ∧ 3511<c := by
  have pd : 3511∣q n := (by decide : 3511 ∣ 3511^2).trans hd
  apply cofactor_of_local hn hd (Nat.ModEq.of_dvd pd hit)
  intro hd3
  have h3 := lift_necessary (b:=2) (p:=3511) (e:=2) (by norm_num) (by decide) hd3 hit
  exact (by decide +kernel : ¬ 2^(3511-1) ≡ 1 [MOD 3511^3]) h3

/-- The finite list may contain arbitrary composite moduli. Arbitrarily
late prefixes pass every listed divisor test while their full 3511-part
is exactly 3511², with the same cofactor class as a global pass. -/
theorem hard_cofactors (shiu : Shiu) (D : Finset ℕ) (lower : ℕ) :
    ∃ n c : ℕ, lower<n ∧ q n=3511^2*c ∧ ¬3511∣c ∧ c%14040=3511 ∧ 3511<c ∧
      (2^S n ≡ 1 [MOD 3511^2]) ∧ ∀ d∈D, d∣q n → 2^S n ≡ 1 [MOD d] := by
  obtain ⟨n,hn,hd,_,hall⟩ := finite_factor_tests shiu (insert (3511^3) (insert (3511^2) D)) lower
  have hloc := hall (3511^2) (by simp) hd
  have pd : 3511∣q n := (by decide : 3511 ∣ 3511^2).trans hd
  have hnot : ¬3511^3∣q n := by
    intro h3
    have ht := hall _ (Finset.mem_insert_self ..) h3
    have cop : Nat.Coprime 3511 (S n) := Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3511) |>.mpr (by
      intro hs
      have h := Nat.dvd_sub pd hs
      change 3511 ∣ 1 + S n - S n at h
      rw [Nat.add_sub_cancel] at h
      exact (by decide : ¬ 3511 ∣ 1) h)
    have H := lift_of_prime_power (b:=2) (p:=3511) (e:=2) (by norm_num) (by decide) cop ht
    exact (by decide +kernel : ¬ 2^(3511-1) ≡ 1 [MOD 3511^3]) H
  obtain ⟨c,hc,hp,hmod,hlt⟩ := cofactor_of_local (by omega : 0<n) hd (hloc.of_dvd (by decide : 3511∣3511^2)) hnot
  exact ⟨n,c,hn,hc,hp,hmod,hlt,hloc,fun d hd => hall d (by simp [hd])⟩
end PrimePrefix

#print axioms PrimePrefix.long_gaps
#print axioms PrimePrefix.local_equivalence
#print axioms PrimePrefix.no_small_square
#print axioms PrimePrefix.residue_runs
#print axioms PrimePrefix.pass_iff_local
#print axioms PrimePrefix.cofactor3511
#print axioms PrimePrefix.hard_cofactors
