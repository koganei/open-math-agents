import OMAStatements.S_mo_369172

namespace OMA.R_mo_369172_R1
open Finset OMA.S_mo_369172

/-- Spitzer's half-line factorization and first exit at the far wall,
with a decreasing boundary renewal mass for this particular jump law. -/
def H1 : Prop :=
  let h := fun (u : ℕ → ℝ) (s j : ℕ) =>
    ∑ k ∈ range (min s j+1), u (s-k)*u (j-k)
  ∀ a : ℝ, 0 < a → a < 2 → ∃ u : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ Antitone u ∧ ∀ N : ℕ,
    HasSum (exitMass a N) (1/2:ℝ) ∧ ∀ j, j ≤ 2*N →
      HasSum (fun d => exitMass a N d * h u (2*N+1+d) j)
        (h u N j - green a N j)

/-- The expected number of live times, uniformly in the interval radius. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → a < 2 → ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ N : ℕ,
    A*((N:ℝ)+1)^a ≤ ∑ j ∈ range (2*N+1), green a N j ∧
    (∑ j ∈ range (2*N+1), green a N j) ≤ B*((N:ℝ)+1)^a

/-- A deterministic transfer theorem for arbitrary arrays. Two-sided
control of total occupation and half-line comparison imply sharp bounds
on convolution with a shifted power kernel, including the first site. -/
def H3 : Prop :=
  let p := fun (n : ℕ) (x : ℝ) => ((n:ℝ)+1)^x
  let h := fun (u : ℕ → ℝ) (s j : ℕ) =>
    ∑ k ∈ range (min s j+1), u (s-k)*u (j-k)
  ∀ (b : ℝ) (u : ℕ → ℝ) (g : ℕ → ℕ → ℝ), 0 < b → b < 1 →
    (∀ k, 0 ≤ u k) → Antitone u → (∀ N j, 0 ≤ g N j) →
    (∀ N j, j ≤ 2*N → g N j ≤ h u N j ∧ (j ≤ N → h u N j/2 ≤ g N j)) →
    ∀ A B : ℝ, 0 < A → 0 < B →
    (∀ N, A*p N (2*b) ≤ ∑ j ∈ range (2*N+1), g N j ∧
        (∑ j ∈ range (2*N+1), g N j) ≤ B*p N (2*b)) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N d : ℕ,
      let s := if d ≤ N then p N (b-1)*p d (-b) else p N (2*b)*p d (-1-2*b)
      let value := ∑ j ∈ range (2*N+1), g N j * p (d+j) (-1-2*b)
      c*s ≤ value ∧ value ≤ C*s

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_369172.main := by
  intro h1 h2 h3 a ha htwo
  let b := a/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < 1 := by dsimp [b]; linarith
  have hab : 2*b=a := by dsimp [b]; ring
  obtain ⟨u,hu,anti,hf⟩ := h1 a ha htwo
  obtain ⟨A,B,hA,hB,ht⟩ := h2 a ha htwo
  let h := fun (u : ℕ → ℝ) (s j : ℕ) =>
    ∑ k ∈ range (min s j+1), u (s-k)*u (j-k)
  have hn : 0 < normConst a := by
    have hs := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(1+a) < -1 by linarith))
    have hs' : Summable (fun k : ℕ => ((k:ℝ)+1)^(-(1+a))) := by simpa using hs
    have hp := hs'.tsum_pos (fun k => Real.rpow_nonneg (by positivity) _) 0 (by positivity)
    dsimp [normConst]; positivity
  have jp (k : ℕ) : 0 ≤ jump a k := by unfold jump; split <;> positivity
  have livepos (N t j : ℕ) : 0 ≤ live a N t j := by
    induction t generalizing j with
    | zero => simp [live]; split <;> norm_num
    | succ t ih =>
      simp only [live]; split
      · exact sum_nonneg (fun i _ => mul_nonneg (ih i) (jp _))
      · exact le_rfl
  have gp (N j : ℕ) : 0 ≤ green a N j := tsum_nonneg (fun t => livepos N t j)
  have ep (N d : ℕ) : 0 ≤ exitMass a N d := sum_nonneg (fun j _ => mul_nonneg (gp _ _) (jp _))
  have sand (N j : ℕ) (hj : j ≤ 2*N) : green a N j ≤ h u N j ∧ (j ≤ N → h u N j/2 ≤ green a N j) := by
    have loss := (hf N).2 j hj
    change HasSum (fun d => exitMass a N d * h u (2*N+1+d) j) (h u N j-green a N j) at loss
    have losspos : 0 ≤ h u N j-green a N j := by
      rw [← loss.tsum_eq]
      exact tsum_nonneg (fun d => mul_nonneg (ep _ _) (sum_nonneg (fun k _ => mul_nonneg (hu _) (hu _))))
    refine ⟨by linarith,fun hnear => ?_⟩
    have comp (d : ℕ) : h u (2*N+1+d) j ≤ h u N j := by
      dsimp [h]; rw [min_eq_right (by omega : j≤2*N+1+d), min_eq_right hnear]
      exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (anti (by omega)) (hu _))
    have hh := hasSum_le (fun d => mul_le_mul_of_nonneg_left (comp d) (ep N d)) loss ((hf N).1.mul_right (h u N j))
    linarith
  obtain ⟨c,C,hc,hC,est⟩ := h3 b u (green a) hb hb' hu anti gp sand A B hA hB (by rw [hab]; exact ht)
  refine ⟨normConst a*c,normConst a*C,mul_pos hn hc,mul_pos hn hC,fun N d => ?_⟩
  let val := ∑ j ∈ range (2*N+1), green a N j * (((d+j:ℕ):ℝ)+1)^(-1-2*b)
  have he : exitMass a N d = normConst a*val := by
    dsimp [exitMass,val]
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    rw [hab]; simp only [jump,Nat.add_one_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
    rw [show -1-a= -(1+a) by ring, add_comm (d:ℝ) j]; ring
  have hh := est N d
  change _ ≤ val ∧ val ≤ _ at hh
  have prof : (if d ≤ N then ((N:ℝ)+1)^(b-1)*((d:ℝ)+1)^(-b)
     else ((N:ℝ)+1)^(2*b)*((d:ℝ)+1)^(-1-2*b)) = profile a N d := by
    unfold profile; rw [hab]; dsimp [b]; split <;> ring_nf
  change c*_ ≤ val ∧ val ≤ C*_ at hh
  rw [prof] at hh
  rw [he,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hn.le,mul_le_mul_of_nonneg_left hh.2 hn.le⟩
end OMA.R_mo_369172_R1
