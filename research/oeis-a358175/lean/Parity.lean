import Basic
namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset ArithmeticFunction

theorem aliquot_prime {q : ℕ} (pq : q.Prime) : aliquot q = 1 := by
  simp [aliquot,pq.properDivisors]

theorem odd_sigma (e : ℕ) : sigma 1 (2^e) % 2 = 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem odd_flip {r : ℕ} (hr : ¬2 ∣ r) (pr : r.Prime) (e : ℕ) :
    aliquot (2^(e+1)*r^2) % 2 = 1 := by
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr hr).pow_left (e+1) |>.pow_right 2
  have eq : sigma 1 (2^(e+1)*r^2) =
      aliquot (2^(e+1)*r^2) + 2^(e+1)*r^2 := by
    rw [sigma_one_apply,sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have d : 2 ∣ 2^(e+1)*r^2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have l : sigma 1 (r^2) % 2 = 1 := by
    rw [sigma_one_apply_prime_pow pr]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,pow_two]
    have m : r%2=1 := by omega
    rw [Nat.add_mod,Nat.add_mod 1 r,Nat.mul_mod,m]
  have z := congrArg (fun x => x%2) eq
  change (sigma 1 (2^(e+1))*sigma 1 (r^2)) % 2 = _ at z
  rw [Nat.mul_mod,odd_sigma,l] at z
  omega

/-- A frozen odd run must keep using primes that occurred in the initial segment. -/
theorem prime_already {i r : ℕ} (hr : r.Prime) (d : r ∣ S i)
    (odd : ¬2 ∣ S i) (odd' : ¬2 ∣ S (i+1)) (mn : r = (S i).minFac) :
    r ∈ terms i := by
  by_contra fresh
  have low := base i
  have up := greedy hr.pos fresh (shared hr.one_lt (dvd_refl _) d (by omega))
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (X i) (S i) ≠ 1 from (valid i).2.2.ne')
  have a := Nat.le_of_dvd (valid i).1 (dq.trans (Nat.gcd_dvd_left _ _))
  have b := Nat.minFac_le_of_dvd pq.two_le (dq.trans (Nat.gcd_dvd_right _ _))
  have e : X i = r := by omega
  rw [advance,e,aliquot_prime hr] at odd'
  omega

theorem prime_size {i r : ℕ} (hr : r.Prime) (mem : r ∈ terms i) : r ≤ S i+1 := by
  by_cases b : r ∈ terms 0
  · simp [terms] at b
    have := base i
    omega
  obtain ⟨j,_,l,e⟩ := interval b mem
  have ok := (valid j).2.2
  rw [e] at ok
  have d : Nat.gcd r (S j) = r :=
    (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left _ _) |>.resolve_left ok.ne'
  have v : r ∣ S j := d ▸ Nat.gcd_dvd_right r (S j)
  exact (Nat.le_of_dvd (show 0 < S j by have := base j;omega) v).trans
    ((increasing l.le).trans (Nat.le_succ _))

theorem has_large_flipper {B r : ℕ} (pr : r.Prime) (rle : r ≤ B+1)
    (odd : ¬2 ∣ r) :
    ∃ v : ℕ, 0 < v ∧ r ∣ v ∧ v ≤ 2*(B+1)^2 ∧ B < aliquot v ∧ aliquot v % 2 = 1 := by
  have pos := pr.pos
  have ex : ∃ e : ℕ, B < 2^e*r^2 :=
    ⟨B,Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by positivity))⟩
  let k := Nat.find ex
  have large : B < 2^k*r^2 := Nat.find_spec ex
  have small : 2^k*r^2 ≤ (B+1)^2 := by
    by_cases z : k=0
    · rw [z,pow_zero,one_mul]
      exact Nat.pow_le_pow_left rle _
    have w := Nat.find_min ex (show k-1 < k by omega)
    change ¬ B < 2^(k-1)*r^2 at w
    have step : 2^k*r^2 = 2*(2^(k-1)*r^2) := by
      rw [← mul_assoc,← _root_.pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [step]
    nlinarith
  have eq : 2^(k+1)*r^2 = 2*(2^k*r^2) := by rw [_root_.pow_succ',mul_assoc]
  refine ⟨2^(k+1)*r^2,by positivity,dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _,
    by omega,?_,odd_flip odd pr k⟩
  have mem : 2^k*r^2 ∈ (2^(k+1)*r^2).properDivisors := mem_properDivisors.mpr
    ⟨by rw [eq];exact dvd_mul_left _ _,by omega⟩
  exact large.trans_le (Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) mem)
end AliquotWalk
