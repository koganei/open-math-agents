import OMAReductions.R_mo_369172_R1

namespace Overshoot
open Finset
noncomputable def scale (k : ℕ) (p : ℝ) := ((k:ℝ)+1)^p
lemma scale_pos (k : ℕ) (p : ℝ) : 0 < scale k p := Real.rpow_pos_of_pos (by positivity) _
lemma scale_add (k : ℕ) (x y : ℝ) : scale k (x+y) = scale k x * scale k y :=
  Real.rpow_add (by positivity) _ _
lemma scale_one (k : ℕ) : scale k 1 = (k:ℝ)+1 := Real.rpow_one _
lemma scale_mono {k l : ℕ} (h : k ≤ l) {p : ℝ} (hp : 0 ≤ p) : scale k p ≤ scale l p := by
  unfold scale
  gcongr
lemma scale_anti {k l : ℕ} (h : k ≤ l) {p : ℝ} (hp : p ≤ 0) : scale l p ≤ scale k p := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
  exact_mod_cast (by omega : k+1 ≤ l+1)
lemma scale_double {j n : ℕ} (h : j ≤ 2*n+1) (p : ℝ) (hp : 0 ≤ p) :
    scale j p ≤ 2^p * scale n p := by
  rw [scale, scale, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact_mod_cast (by omega : j+1 ≤ 2*(n+1))
lemma scale_double_neg {j n : ℕ} (h : j ≤ 2*n+1) (p : ℝ) (hp : p ≤ 0) :
    2^p * scale n p ≤ scale j p := by
  rw [scale, scale, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
  exact_mod_cast (by omega : j+1 ≤ 2*(n+1))

/-- Uniform finite-sum estimate for the tail of the shifted p-series. -/
lemma tail_sum {b : ℝ} (hb : 0<b) (d m : ℕ) :
    ∑ j ∈ range m, scale (d+j) (-1-b) ≤ (1+1/b)*scale d (-b) := by
  let r : ℝ := (d:ℝ)+1
  have hr : 0<r := by dsimp [r]; positivity
  have hsum := (show AntitoneOn (fun x:ℝ => x^(-1-b)) (Set.Icc r (r+(m:ℝ))) from
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hr.trans_le hx.1) hxy (by linarith)).sum_le_integral
  have he : -1-b+1 = -b := by ring
  rw [integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m] : r ≤ r+↑m)]; simp [hr.not_ge]⟩), he] at hsum
  have hpart : ∑ j ∈ range m, scale (d+(j+1)) (-1-b) ≤ r^(-b)/b := by
    calc
      _ = ∑ j ∈ range m, (r+↑(j+1))^(-1-b) := by simp [scale,r]; congr 1; ext j; ring_nf
      _ ≤ _ := hsum
      _ ≤ _ := by have hpos := Real.rpow_pos_of_pos (show 0<r+(m:ℝ) by positivity) (-b)
                  rw [div_neg, ← neg_div]; apply (div_le_div_iff_of_pos_right hb).2; linarith
  have h0 : scale d (-1-b) ≤ scale d (-b) := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  have hle := sum_le_sum_of_subset_of_nonneg (show range m ⊆ range (m+1) by simp) (fun j _ _ => (scale_pos (d+j) (-1-b)).le)
  rw [sum_range_succ'] at hle
  simp only [Nat.add_zero] at hle
  dsimp [r] at hpart
  change _ ≤ scale d (-b)/b at hpart
  calc
    _ ≤ _ := hle
    _ ≤ scale d (-b)/b + scale d (-b) := add_le_add hpart h0
    _ = _ := by ring
lemma scale_half_neg {j n : ℕ} (h : n ≤ 2*j+1) (p : ℝ) (hp : p ≤ 0) :
    scale j p ≤ 2^(-p) * scale n p := by
  have hh := scale_double_neg h p hp
  calc
    _ = 2^(-p) * (2^p * scale j p) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : 0<(2:ℝ))]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)

lemma sum_height (m : ℕ) : ∑ j ∈ range (m+1), ((j:ℝ)+1) =
    ((m:ℝ)+1)*((m:ℝ)+2)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_power_lower {b : ℝ} (hb : b ≤ 1) (m : ℕ) :
    scale m (1+b)/2 ≤ ∑ j ∈ range (m+1), scale j b := by
  have hterm (j : ℕ) (hj : j ∈ range (m+1)) :
      ((j:ℝ)+1)*scale m (b-1) ≤ scale j b := by
    calc
      _ ≤ ((j:ℝ)+1)*scale j (b-1) :=
        mul_le_mul_of_nonneg_left (scale_anti (by simpa using hj) (by linarith)) (by positivity)
      _ = _ := by rw [← scale_one, ← scale_add]; congr 1; ring
  have hh := sum_le_sum hterm
  rw [← sum_mul, sum_height] at hh
  have e : scale m (1+b) = ((m:ℝ)+1)^2 * scale m (b-1) := by
    rw [show 1+b = 1+(1+(b-1)) by ring, scale_add, scale_add, scale_one]; ring
  rw [e]
  nlinarith [scale_pos m (b-1), mul_pos (show 0<(m:ℝ)+1 by positivity) (scale_pos m (b-1))]

open Finset OMA.S_mo_369172

lemma jump_series {a : ℝ} (ha : 0<a) :
    Summable (fun k : ℕ => scale k (-(1+a))) := by
  have h := (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow).2 (show -(1+a)< -1 by linarith))
  simpa [scale] using h
lemma norm_pos {a : ℝ} (ha : 0<a) : 0<normConst a := by
  have h := (jump_series ha).tsum_pos (fun k => (scale_pos k _).le) 0 (scale_pos 0 _)
  dsimp [normConst]; dsimp [scale] at h; positivity
lemma jump_pos_size {a : ℝ} (ha : 0<a) (k : ℕ) : 0<jump a (k+1) := by
  simp only [jump,Nat.add_one_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  exact mul_pos (norm_pos ha) (scale_pos k _)
lemma jump_nn {a : ℝ} (ha : 0<a) (k : ℕ) : 0≤jump a k := by
  cases k with
  | zero => simp [jump]
  | succ k => exact (jump_pos_size ha k).le
lemma jump_eq (a : ℝ) (k : ℕ) : jump a (k+1) = normConst a * scale k (-(1+a)) := by
  simp [jump, scale]

lemma half_jump_mass {a : ℝ} (ha : 0<a) :
    HasSum (fun k : ℕ => jump a (k+1)) (1/2:ℝ) := by
  simp_rw [jump_eq]
  have h := (jump_series ha).hasSum.mul_left (normConst a)
  have hp := (jump_series ha).tsum_pos (fun k => (scale_pos k _).le) 0 (scale_pos 0 _)
  have he : normConst a * (∑' k, scale k (-(1+a))) = 1/2 := by
    change (2*(∑' k, scale k (-(1+a))))⁻¹ * _ = _
    field_simp [hp.ne']
  rwa [he] at h

lemma live_nn {a : ℝ} (ha : 0<a) (N t j : ℕ) : 0≤live a N t j := by
  induction t generalizing j with
  | zero => simp [live]; split <;> norm_num
  | succ t ih =>
    simp only [live]
    split
    · exact sum_nonneg (fun i _ => mul_nonneg (ih i) (jump_nn ha _))
    · exact le_rfl
lemma green_nn {a : ℝ} (ha : 0<a) (N j : ℕ) : 0≤green a N j :=
  tsum_nonneg (fun t => live_nn ha N t j)
lemma exit_nn {a : ℝ} (ha : 0<a) (N d : ℕ) : 0≤exitMass a N d :=
  sum_nonneg (fun j _ => mul_nonneg (green_nn ha N j) (jump_nn ha _))

/-- Split a finite killed row into its two possible jump directions. -/
lemma row_split (a : ℝ) (N i : ℕ) (hi : i ≤ 2*N) (v : ℕ → ℝ) :
    ∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*v j =
    (∑ k ∈ range i, jump a (k+1)*v (i-(k+1))) +
    ∑ k ∈ range (2*N-i), jump a (k+1)*v (i+(k+1)) := by
  let f := fun j => jump a (Nat.dist i j)*v j
  have hsplit := sum_range_add_sum_Ico f (show i+1≤2*N+1 by omega)
  rw [← hsplit, sum_range_succ, sum_Ico_eq_sum_range]
  dsimp [f]
  simp only [Nat.dist_self, jump, if_true, zero_mul, add_zero]
  congr 1
  · rw [← sum_range_reflect (fun j => (if Nat.dist i j = 0 then 0 else normConst a * (Nat.dist i j:ℝ)^(-(1+a)))*v j) i]
    apply sum_congr rfl
    intro k hk
    have hk' : k < i := mem_range.1 hk
    have he : i-1-k = i-(k+1) := by omega
    have hd : Nat.dist i (i-1-k)=k+1 := by unfold Nat.dist; omega
    rw [hd, he]
  · rw [show 2*N+1-(i+1)=2*N-i by omega]
    apply sum_congr rfl
    intro k _
    have hd : Nat.dist i (i+1+k) = k+1 := by unfold Nat.dist; omega
    rw [hd, show i+1+k=i+(k+1) by omega]

open Finset OMA.S_mo_369172 Filter

lemma head_sum {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ range (N+1), scale k (b-1) ≤ (1+1/b)*scale N b := by
  have hn : 0<(N:ℝ)+1 := by positivity
  by_cases hp : 0 ≤ b-1
  · have hh := sum_le_sum (s := range (N+1)) (fun i hi => scale_mono (show i≤N by simpa using hi) hp)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
    have e : ((N:ℝ)+1)*scale N (b-1) = scale N b := by rw [← scale_one, ← scale_add]; congr 1; ring
    rw [e] at hh
    nlinarith [mul_nonneg (show 0 ≤ 1/b by positivity) (scale_pos N b).le]
  · have anti : AntitoneOn (fun x:ℝ => x^(b-1)) (Set.Icc 1 (1+(N:ℝ))) :=
      fun x hx _ _ h => Real.rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<1).trans_le hx.1) h (by linarith)
    have hh := anti.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith)), show b-1+1=b by ring, Real.one_rpow] at hh
    have hc : ∑ i ∈ range N, scale (i+1) (b-1) ≤ (scale N b-1)/b := by
      simpa [scale,Nat.cast_add,add_comm,add_left_comm,add_assoc] using hh
    rw [sum_range_succ']
    have he : scale 0 (b-1)=1 := by simp [scale]
    rw [he]
    have hpow : 1 ≤ scale N b := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hb.le
    have h := (le_div_iff₀ hb).1 hc
    apply (le_of_mul_le_mul_right _ hb)
    field_simp; nlinarith

lemma tail_mass {a : ℝ} (ha : 0<a) (N : ℕ) :
    1 - 2 * ∑ k ∈ range (N+1), jump a (k+1) ≤
      2*normConst a*(1+1/a)*scale N (-a) := by
  let f := fun k : ℕ => jump a (k+1)
  have hs := (half_jump_mass ha).summable
  have hshift := (summable_nat_add_iff (f:=f) (N+1)).2 hs
  have ht : ∑' i, f (i+(N+1)) ≤ normConst a*((1+1/a)*scale N (-a)) := by
    apply le_of_tendsto hshift.hasSum.tendsto_sum_nat
    apply Eventually.of_forall
    intro m
    have h := sum_le_sum (s := range m) (fun j _ => mul_le_mul_of_nonneg_left
      (scale_anti (show N+j ≤ j+(N+1) by omega) (show -1-a ≤ 0 by linarith)) (norm_pos ha).le)
    rw [← mul_sum, ← mul_sum] at h
    calc
      _ = normConst a * ∑ j ∈ range m, scale (j+(N+1)) (-1-a) := by
        simp [f,jump_eq,mul_sum,show -(1+a) = -1-a by ring]
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum ha N m) (norm_pos ha).le
  have he := hs.sum_add_tsum_nat_add (N+1)
  rw [(half_jump_mass ha).tsum_eq] at he
  dsimp [f] at ht
  linarith

lemma small_variance {a : ℝ} (ha : 0<a) (h2 : a<2) (N : ℕ) :
    ∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2 ≤
      normConst a*(1+1/(2-a))*scale N (2-a) := by
  have he (k : ℕ) : jump a (k+1)*((k:ℝ)+1)^2 = normConst a * scale k ((2-a)-1) := by
    rw [jump_eq, sq, ← scale_one, ← mul_assoc, mul_assoc (normConst a),
      ← scale_add, mul_assoc, ← scale_add]; congr 2; ring
  simp_rw [he]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (head_sum (by linarith : 0<2-a) N) (norm_pos ha).le

open Finset OMA.S_mo_369172
noncomputable def killRate (a : ℝ) (N : ℕ) :=
  normConst a * 4^(-(1+a)) * scale N (-a)
lemma killRate_pos {a : ℝ} (ha : 0<a) (N : ℕ) : 0<killRate a N :=
  mul_pos (mul_pos (norm_pos ha) (Real.rpow_pos_of_pos (by norm_num) _)) (scale_pos _ _)

lemma direction_defect {a : ℝ} (ha : 0<a) (N i : ℕ) (hi : i≤2*N) :
    (∑ k ∈ range i, jump a (k+1)) + killRate a N ≤ 1/2 := by
  let p := -(1+a)
  have hp : p≤0 := by dsimp [p]; linarith
  have bound (k : ℕ) (hk : k ∈ range (N+1)) :
      normConst a * ((4:ℝ)^p * scale N p) ≤ jump a (i+k+1) := by
    rw [jump_eq]
    apply mul_le_mul_of_nonneg_left _ (norm_pos ha).le
    dsimp [scale]
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
    exact_mod_cast (by simp_all; omega : i+k+1 ≤ 4*(N+1))
  have hh := sum_le_sum bound
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  have he : ((N:ℝ)+1)*scale N p = scale N (-a) := by rw [← scale_one, ← scale_add]; congr 1; dsimp [p]; ring
  have hlo : killRate a N ≤ ∑ k ∈ range (N+1), jump a (i+k+1) := by
    dsimp [killRate]; rw [← he]; dsimp [p] at *; linarith
  have hsum := (half_jump_mass ha).summable.sum_le_tsum (range (i+(N+1))) (fun k _ => jump_nn ha _)
  rw [(half_jump_mass ha).tsum_eq, sum_range_add] at hsum
  linarith

lemma row_defect {a : ℝ} (ha : 0<a) (N i : ℕ) (hi : i≤2*N) :
    ∑ j ∈ range (2*N+1), jump a (Nat.dist i j) ≤ 1-killRate a N := by
  have h := row_split a N i hi (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  linarith [direction_defect ha N i hi, direction_defect ha N (2*N-i) (Nat.sub_le ..), killRate_pos ha N]

noncomputable def liveMass (a : ℝ) (N t : ℕ) := ∑ j ∈ range (2*N+1), live a N t j
lemma liveMass_zero (a : ℝ) (N : ℕ) : liveMass a N 0=1 := by
  simp [liveMass,live,show N < 2*N+1 by omega]
lemma mass_succ_le {a : ℝ} (ha : 0<a) (N t : ℕ) :
    liveMass a N (t+1) ≤ liveMass a N t*(1-killRate a N) := by
  have ht : liveMass a N (t+1) = ∑ i ∈ range (2*N+1), live a N t i * ∑ j ∈ range (2*N+1), jump a (Nat.dist i j) := by
    dsimp [liveMass]; simp_rw [mul_sum]; rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    simp [live,show j≤2*N by simpa using hj]
  rw [ht,liveMass,sum_mul]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (row_defect ha N i (by simpa using hi)) (live_nn ha N t i))

lemma survival {a : ℝ} (ha : 0<a) (N : ℕ) :
    0 ≤ 1-killRate a N ∧ ∀ t, liveMass a N t ≤ (1-killRate a N)^t := by
  have hr := (sum_nonneg (s := range (2*N+1)) (fun j _ => jump_nn ha (Nat.dist N j))).trans (row_defect ha N N (by omega))
  refine ⟨hr, fun t => ?_⟩
  induction t with
  | zero => rw [liveMass_zero, pow_zero]
  | succ t ih => rw [pow_succ]; exact (mass_succ_le ha N t).trans (mul_le_mul_of_nonneg_right ih hr)

lemma summable_liveMass {a : ℝ} (ha : 0<a) (N : ℕ) : Summable (liveMass a N) :=
  (summable_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N])).of_nonneg_of_le
    (fun t => sum_nonneg (fun j _ => live_nn ha N t j)) (survival ha N).2

lemma summable_live {a : ℝ} (ha : 0<a) (N j : ℕ) (hj : j≤2*N) :
    Summable (fun t => live a N t j) :=
  (summable_liveMass ha N).of_nonneg_of_le (fun t => live_nn ha N t j)
    (fun t => single_le_sum (fun i _ => live_nn ha N t i) (show j ∈ range (2*N+1) by simpa using hj))

lemma total_upper {a : ℝ} (ha : 0<a) (N : ℕ) :
    ∑ j ∈ range (2*N+1), green a N j ≤ (normConst a * 4^(-(1+a)))⁻¹ * scale N a := by
  have he : ∑ j ∈ range (2*N+1), green a N j = ∑' t, liveMass a N t := by
    unfold green liveMass
    rw [Summable.tsum_finsetSum]
    intro j hj
    exact summable_live ha N j (by simpa using hj)
  rw [he]
  have hh := (summable_liveMass ha N).tsum_le_tsum (survival ha N).2
    (summable_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N]))
  rw [tsum_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N])] at hh
  rw [sub_sub_cancel] at hh
  refine hh.trans_eq ?_
  dsimp [killRate,scale]
  rw [Real.rpow_neg (by positivity : 0 ≤ (N:ℝ)+1) a, mul_inv_rev, inv_inv, mul_comm]

lemma green_equation {a : ℝ} (ha : 0<a) (N j : ℕ) (hj : j≤2*N) :
    green a N j = (if j=N then 1 else 0) +
      ∑ i ∈ range (2*N+1), green a N i * jump a (Nat.dist i j) := by
  have h := (summable_live ha N j hj).tsum_eq_zero_add
  rw [green,h]
  simp only [live,hj,if_true]
  rw [Summable.tsum_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro i hi
    exact ((summable_live ha N i (by simpa using hi)).hasSum.mul_right _).tsum_eq
  · intro i hi
    exact (summable_live ha N i (by simpa using hi)).mul_right _

open Finset OMA.S_mo_369172

noncomputable def parabola (N : ℕ) (x : ℝ) := (x+1)*(2*(N:ℝ)+1-x)
lemma para_center (N : ℕ) : parabola N N = ((N:ℝ)+1)^2 := by unfold parabola; ring
lemma para_upper (N : ℕ) (x : ℝ) : parabola N x ≤ ((N:ℝ)+1)^2 := by
  unfold parabola; nlinarith [sq_nonneg (x-N)]
lemma para_nn (N i : ℕ) (hi : i ≤ 2*N) : 0 ≤ parabola N i := by
  unfold parabola
  apply mul_nonneg (by positivity)
  have h : (i:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hi
  linarith
lemma para_pair (N : ℕ) (x h : ℝ) :
    parabola N (x-h) + parabola N (x+h) = 2*parabola N x - 2*h^2 := by
  unfold parabola; ring

lemma sum_peak (f : ℕ → ℝ) (k m : ℕ) (pos : ∀ i < k, 0 ≤ f i) (neg : ∀ i, k ≤ i → f i ≤ 0) :
    ∑ i ∈ range m, f i ≤ ∑ i ∈ range k, f i := by
  by_cases h : m ≤ k
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i hi _ => pos i (mem_range.1 hi)
  · have hh := sum_range_add_sum_Ico f (show k ≤ m by omega)
    have hn := sum_nonpos (s:= Ico k m) (fun i hi => neg i (mem_Ico.1 hi).1)
    linarith

lemma quadratic_row {a : ℝ} (ha : 0 < a) (N i : ℕ) (hi : i ≤ 2*N) :
    2*(∑ k ∈ range (N+1), jump a (k+1))*parabola N i -
    2*(∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2) ≤ ∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*parabola N j := by
  let f := fun k : ℕ => jump a (k+1)*parabola N ((i:ℝ)-((k:ℝ)+1))
  let g := fun k : ℕ => jump a (k+1)*parabola N ((i:ℝ)+((k:ℝ)+1))
  have hl (k : ℕ) (hk : k < i) : parabola N ((i:ℝ)-((k:ℝ)+1)) = parabola N (i-(k+1):ℕ) := by
    rw [Nat.cast_sub (by omega : k+1 ≤ i)]; push_cast; rfl
  have hr (k : ℕ) : parabola N ((i:ℝ)+((k:ℝ)+1)) = parabola N (i+(k+1):ℕ) := by
    push_cast; rfl
  have hf := sum_peak f i (N+1)
    (fun k hk => by dsimp [f]; rw [hl k hk]; exact mul_nonneg (jump_nn ha _) (para_nn _ _ (by omega)))
    (fun k hk => by dsimp [f,parabola]; apply mul_nonpos_of_nonneg_of_nonpos (jump_nn ha _)
                    have h : (i:ℝ) ≤ k := by exact_mod_cast hk
                    apply mul_nonpos_of_nonpos_of_nonneg <;> linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hg := sum_peak g (2*N-i) (N+1)
    (fun k hk => by dsimp [g]; rw [hr]; exact mul_nonneg (jump_nn ha _) (para_nn _ _ (by omega)))
    (fun k hk => by dsimp [g,parabola]; apply mul_nonpos_of_nonneg_of_nonpos (jump_nn ha _)
                    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
                    have h : 2*(N:ℝ) ≤ (i:ℝ)+k := by exact_mod_cast (show 2*N ≤ i+k by omega)
                    linarith)
  rw [row_split a N i hi]
  have he : ∑ k ∈ range i, f k = ∑ k ∈ range i, jump a (k+1)*parabola N (i-(k+1):ℕ) := by
    apply sum_congr rfl; intro k hk; dsimp [f]; rw [hl k (mem_range.1 hk)]
  rw [he] at hf
  simp only [g,hr] at hg
  have heq : ∑ k ∈ range (N+1), (f k+g k) =
      2*(∑ k ∈ range (N+1), jump a (k+1))*parabola N i -
      2*(∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2) := by
    calc
      _ = ∑ k ∈ range (N+1), (jump a (k+1)*(2*parabola N i)-2*(jump a (k+1)*((k:ℝ)+1)^2)) := by
        apply sum_congr rfl
        intro k _; dsimp [f,g]; rw [← mul_add,para_pair]; ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul,← mul_sum]; ring
  rw [← heq,sum_add_distrib]
  exact add_le_add hf (by simpa only [g,hr] using hg)

noncomputable def momentConst (a : ℝ) :=
  2*normConst a*((1+1/a)+(1+1/(2-a)))
lemma momentConst_pos {a : ℝ} (ha : 0 < a) (h2 : a < 2) : 0 < momentConst a := by
  have := norm_pos ha
  have : 0 < 2-a := by linarith
  dsimp [momentConst]; positivity

lemma barrier_defect {a : ℝ} (ha : 0 < a) (h2 : a < 2) (N i : ℕ) (hi : i ≤ 2*N) :
    parabola N i-∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*parabola N j ≤ momentConst a * scale N (2-a) := by
  have hrow := quadratic_row ha N i hi
  have ht := mul_le_mul_of_nonneg_right (tail_mass ha N) (para_nn N i hi)
  have hp := mul_le_mul_of_nonneg_left (para_upper N i)
      (show 0 ≤ 2*normConst a*(1+1/a)*scale N (-a) by have := norm_pos ha; dsimp [scale]; positivity)
  have he : scale N (-a)*((N:ℝ)+1)^2 = scale N (2-a) := by
    rw [sq, ← scale_one, ← mul_assoc, ← scale_add, ← scale_add]; congr 1; ring
  have hv := small_variance ha h2 N
  calc
    _ ≤ (2*normConst a*(1+1/a))*(scale N (-a)*((N:ℝ)+1)^2) +
             2*(normConst a*(1+1/(2-a))*scale N (2-a)) := by linarith
    _ = _ := by rw [he]; dsimp [momentConst]; ring

lemma occupation_test {a : ℝ} (ha : 0 < a) (N : ℕ) (v : ℕ → ℝ) :
    v N = ∑ i ∈ range (2*N+1), green a N i *
      (v i-∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*v j) := by
  have eq (j : ℕ) (hj : j ∈ range (2*N+1)) :
      green a N j*v j = (if j=N then v j else 0) +
        ∑ i ∈ range (2*N+1), green a N i * (jump a (Nat.dist i j)*v j) := by
    rw [green_equation ha N j (by simpa using hj), add_mul, sum_mul]
    simp only [ite_mul,one_mul,zero_mul,mul_assoc]
  have hs := sum_congr rfl eq
  rw [sum_add_distrib, sum_ite_eq', if_pos (by simp; omega : N ∈ range (2*N+1)), sum_comm] at hs
  simp_rw [mul_sub,mul_sum]
  rw [sum_sub_distrib]
  linarith

lemma total_lower {a : ℝ} (ha : 0 < a) (h2 : a < 2) (N : ℕ) :
    (momentConst a)⁻¹ * scale N a ≤ ∑ j ∈ range (2*N+1), green a N j := by
  have h := sum_le_sum (s:=range (2*N+1)) (fun i hi => mul_le_mul_of_nonneg_left
    (barrier_defect ha h2 N i (by simpa using hi)) (green_nn ha N i))
  rw [← occupation_test ha N (fun i => parabola N i), para_center, ← sum_mul] at h
  have he : scale N a*scale N (2-a) = ((N:ℝ)+1)^2 := by
    rw [← scale_add,show a+(2-a)=2 by ring]; simp [scale]
  rw [← he] at h
  apply (le_of_mul_le_mul_left _ (momentConst_pos ha h2))
  rw [← mul_assoc,mul_inv_cancel₀ (momentConst_pos ha h2).ne',one_mul]
  apply (le_of_mul_le_mul_right _ (scale_pos N (2-a)))
  linarith
end Overshoot

open Overshoot OMA.S_mo_369172 Finset in
theorem OMA.solution : OMA.R_mo_369172_R1.H2 := by
  intro a ha h2
  refine ⟨(momentConst a)⁻¹,(normConst a*4^(-(1+a)))⁻¹,
    inv_pos.2 (momentConst_pos ha h2),inv_pos.2 (mul_pos (norm_pos ha) (Real.rpow_pos_of_pos (by norm_num) _)),
    fun N => ⟨total_lower ha h2 N,total_upper ha N⟩⟩
