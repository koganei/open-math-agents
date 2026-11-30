import OMAStatements.S_oeis_a217482

/-!
# A217482 via integral points on two elliptic curves

Credit: @koganei
Setting m = n + 1 converts the equation into m³ - m + 8 = 2^(j+2).
Its even and odd exponents give integral points on Cremona curves 13792c1
and 27584bd1, respectively. The two hypotheses below are consequences of
their integral-point classifications in John Cremona's ecdata tables.
-/

namespace OMA.R_oeis_a217482_R1

open OMA.S_oeis_a217482

/-- Curve 13792c1 has no integral affine points. Only the nonnegative
coordinates are needed here. -/
def H1 : Prop := ∀ u v : ℕ, v ^ 2 + u ≠ u ^ 3 + 8

/-- Modulo 3 the cubic minus its argument is zero, whereas 8 is 2.
A square cannot have residue 2. -/
lemma no_integral_point_even_case : H1 := by
  intro u v h
  have hr := congrArg (fun a : ℕ => a % 3) h
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  change (v ^ 2 + u) % 3 = (u ^ 3 + 8) % 3 at hr
  rw [Nat.add_mod, Nat.add_mod (u ^ 3) 8, Nat.pow_mod v, Nat.pow_mod u] at hr
  generalize u % 3 = a at hu hr
  generalize v % 3 = b at hv hr
  interval_cases a <;> interval_cases b <;> norm_num at hr

/-- The possible nonnegative ordinates of integral points on curve
27584bd1 with abscissa greater than 16 (ecdata, intpts.20000-29999). -/
def H2 : Prop := ∀ u v : ℕ, 16 < u → v ^ 2 + 4 * u = u ^ 3 + 64 →
    v ∈ ({148, 272, 488, 536, 1448, 3488, 23912, 49052, 16728088} : Finset ℕ)

lemma ordinate_not_power (v : ℕ)
    (hv : v ∈ ({148, 272, 488, 536, 1448, 3488, 23912, 49052, 16728088} : Finset ℕ)) :
    2 ^ Nat.log 2 v ≠ v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217482.main := by
  intro h₁ h₂ n hn j heq
  have hn7 : 7 < n := by
    by_contra! h
    interval_cases n <;> norm_num [tetra] at hn
  have hd : 6 ∣ n * (n + 1) * (n + 2) := by
    simpa [Nat.ascFactorial_succ, Nat.factorial, mul_comm, mul_left_comm, mul_assoc]
      using Nat.factorial_dvd_ascFactorial n 3
  have ht : tetra n * 6 = n * (n + 1) * (n + 2) := Nat.div_mul_cancel hd
  have hq : (3 : ℚ) * (tetra n : ℚ) + 4 = 2 * (2 : ℚ) ^ j := by linarith
  have hz : 3 * tetra n + 4 = 2 * 2 ^ j := by exact_mod_cast hq
  have hc : (n + 1) ^ 3 + 8 = 2 ^ (j + 2) + (n + 1) := by
    rw [pow_add]
    nlinarith only [ht, hz]
  rcases Nat.even_or_odd (j + 2) with ⟨h, he⟩ | ⟨h, ho⟩
  · have he' : j + 2 = h * 2 := by omega
    rw [he', pow_mul] at hc
    exact h₁ (n + 1) (2 ^ h) hc.symm
  · have ho' : j + 2 = h * 2 + 1 := by omega
    rw [ho', pow_succ (2 : ℕ) (h * 2), pow_mul] at hc
    have htwin : (2 ^ (h + 2)) ^ 2 + 4 * (2 * (n + 1)) = (2 * (n + 1)) ^ 3 + 64 := by
      rw [pow_add (2 : ℕ) h 2]
      nlinarith only [hc]
    have hv := h₂ _ _ (by omega) htwin
    exact ordinate_not_power _ hv (by rw [Nat.log_pow (by decide : 1 < 2)])

end OMA.R_oeis_a217482_R1
