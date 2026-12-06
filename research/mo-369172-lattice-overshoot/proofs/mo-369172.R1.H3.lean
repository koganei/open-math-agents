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

open Finset
noncomputable def convolution (g : ℕ → ℝ) (b : ℝ) (N d : ℕ) :=
  ∑ j ∈ range (2*N+1), g j * scale (d+j) (-1-2*b)

noncomputable def shape (b : ℝ) (N d : ℕ) :=
  if d ≤ N then scale N (b-1)*scale d (-b) else scale N (2*b)*scale d (-1-2*b)

/-- A lower estimate on the right half of the interval suffices at every landing distance. -/
lemma lower_transfer {b L : ℝ} (hb : 0 < b) (h1 : b < 1) (hL : 0<L)
    (N d : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (wall : ∀ j ≤ N, L*scale N (b-1)*scale j b ≤ g j) :
    (L*2^(-1-2*b)/2)*shape b N d ≤ convolution g b N d := by
  let m := min N d
  let p := -1-2*b
  have hp : p ≤ 0 := by dsimp [p]; linarith
  let A := L*scale N (b-1)*(2^p*scale d p)
  have hA : 0 ≤ A := by dsimp [A,scale]; positivity
  have hpiece (j : ℕ) (hj : j ∈ range (m+1)) :
      A * scale j b ≤ g j*scale (d+j) p := by
    have hj' : j ≤ min N d := by simpa [m] using hj
    have hs := scale_double_neg (show d+j ≤ 2*d+1 by omega) p hp
    calc
      _ = (L * scale N (b-1) * scale j b) * (2^p * scale d p) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul (wall j (by omega)) hs (by unfold scale; positivity) (hg j)
  have hsub : range (m+1) ⊆ range (2*N+1) := by intro j; simp [m]; omega
  have hsum := sum_le_sum hpiece
  rw [← mul_sum] at hsum
  have hmain : A*(scale m (1+b)/2) ≤ convolution g b N d := by
    refine (mul_le_mul_of_nonneg_left (sum_power_lower h1.le m) hA).trans (hsum.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg (hg j) (scale_pos _ _).le)
  have prod (k : ℕ) (s t : ℝ) := (scale_add k s t).symm
  by_cases hd : d ≤ N
  · rw [shape, if_pos hd]
    dsimp [A,m,p] at hmain
    rw [min_eq_right hd] at hmain
    convert hmain using 1
    have h := prod d (-1-2*b) (1+b)
    rw [show -1-2*b+(1+b) = -b by ring] at h
    rw [← h]; ring
  · rw [shape, if_neg hd]
    dsimp [A,m,p] at hmain
    rw [min_eq_left (by omega : N ≤ d)] at hmain
    convert hmain using 1
    have h := prod N (b-1) (1+b)
    rw [show b-1+(1+b)=2*b by ring] at h
    rw [← h]; ring

lemma upper_transfer {b U T : ℝ} (hb : 0<b) (h1 : b<1) (hU : 0<U) (hT : 0<T)
    (N d : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (wall : ∀ j, 2*j ≤ N → g j ≤ U*scale N (b-1)*scale j b)
    (total : ∑ j ∈ range (2*N+1), g j ≤ T*scale N (2*b)) :
    convolution g b N d ≤ (U*(1+1/b)+T*2^(1+2*b)+T) * shape b N d := by
  let p := -1-2*b
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have h2 : 0 < (2:ℝ)^(1+2*b) := Real.rpow_pos_of_pos (by norm_num) _
  have hU' : 0 < U*(1+1/b) := by positivity
  by_cases hd : d ≤ N
  · rw [shape, if_pos hd]
    let A := U*scale N (b-1)
    let B := (2:ℝ)^(1+2*b)*scale N p
    have ha : 0 ≤ A := mul_nonneg hU.le (scale_pos _ _).le
    have hB : 0 ≤ B := mul_nonneg h2.le (scale_pos _ _).le
    have ht (j : ℕ) (_ : j ∈ range (2*N+1)) :
        g j*scale (d+j) p ≤ A*scale (d+j) (-1-b) + g j*B := by
      by_cases hj : 2*j ≤ N
      · have hn := scale_mono (show j ≤ d+j by omega) hb.le
        have he : b+p = -1-b := by dsimp [p]; ring
        have hh := mul_le_mul_of_nonneg_right ((wall j hj).trans (mul_le_mul_of_nonneg_left hn ha)) (scale_pos (d+j) p).le
        change _ ≤ A*scale (d+j) b * scale (d+j) p at hh
        rw [mul_assoc, ← scale_add, he] at hh
        linarith [mul_nonneg (hg j) hB]
      · have hh := scale_half_neg (show N ≤ 2*(d+j)+1 by omega) p hp
        change scale (d+j) p ≤ (2:ℝ)^(-p)*scale N p at hh
        rw [show -p = 1+2*b by dsimp [p]; ring] at hh
        linarith [mul_le_mul_of_nonneg_left hh (hg j), mul_nonneg ha (scale_pos (d+j) (-1-b)).le]
    have hs := sum_le_sum ht
    rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
    have htail := mul_le_mul_of_nonneg_left (tail_sum hb d (2*N+1)) ha
    have htotal := mul_le_mul_of_nonneg_right total hB
    have hid : scale N (2*b)*scale N p = scale N (-1) := by rw [← scale_add]; congr 1; dsimp [p]; ring
    have hshape : scale N (-1) ≤ scale N (b-1) * scale d (-b) := by
      calc
        _ = scale N (b-1)*scale N (-b) := by rw [← scale_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (scale_anti hd (by linarith)) (scale_pos _ _).le
    have hbig : (T*scale N (2*b))*B ≤ T*(2:ℝ)^(1+2*b)*(scale N (b-1)*scale d (-b)) := by
      calc
        _ = T*(2:ℝ)^(1+2*b)*(scale N (2*b)*scale N p) := by dsimp [B]; ring
        _ ≤ _ := by rw [hid]; exact mul_le_mul_of_nonneg_left hshape (mul_nonneg hT.le h2.le)
    calc
      _ ≤ _ := hs
      _ ≤ _ := add_le_add htail (htotal.trans hbig)
      _ ≤ _ := by dsimp [A]; nlinarith [mul_nonneg hT.le (mul_nonneg (scale_pos N (b-1)).le (scale_pos d (-b)).le)]
  · rw [shape, if_neg hd]
    have hh := sum_le_sum (s := range (2*N+1)) (fun j _ => mul_le_mul_of_nonneg_left (scale_anti (show d ≤ d+j by omega) hp) (hg j))
    rw [← sum_mul] at hh
    calc
      _ ≤ _ := hh
      _ ≤ _ := mul_le_mul_of_nonneg_right total (scale_pos d p).le
      _ ≤ _ := by
        change T * scale N (2*b) * scale d p ≤ _ * (scale N (2*b) * scale d p)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)
        linarith [mul_pos hT h2]

open Finset

/-- The half-line Green factorization written in symmetric normalization. -/
noncomputable def half (u : ℕ → ℝ) (s j : ℕ) :=
  ∑ k ∈ range (min s j+1), u (s-k)*u (j-k)

lemma half_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (s j : ℕ) : 0 ≤ half u s j :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (hu _)

lemma half_compare {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (anti : Antitone u)
    {j s t : ℕ} (hjs : j ≤ s) (hst : s ≤ t) : half u t j ≤ half u s j := by
  simp only [half, min_eq_right (hjs.trans hst), min_eq_right hjs]
  exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (anti (by omega)) (hu _))

/-- Removing the far wall costs at most half the half-line Green function on
the half of the interval facing the landing site. The weights are the exact
probabilities of exiting through the opposite wall. -/
lemma wall_sandwich {u w g : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (anti : Antitone u)
    (hw : ∀ i, 0 ≤ w i) (mass : HasSum w (1/2:ℝ)) (N j : ℕ)
    (exit : HasSum (fun d => w d * half u (2*N+1+d) j) (half u N j-g j)) :
    g j ≤ half u N j ∧ (j ≤ N → half u N j/2 ≤ g j) := by
  have he : 0 ≤ half u N j-g j := by
    rw [← exit.tsum_eq]
    exact tsum_nonneg (fun _ => mul_nonneg (hw _) (half_nonneg hu _ _))
  refine ⟨by linarith, fun hj => ?_⟩
  have h := hasSum_le (fun d => mul_le_mul_of_nonneg_left
    (half_compare hu anti hj (show N ≤ 2*N+1+d by omega)) (hw d)) exit (mass.mul_right (half u N j))
  linarith

lemma prefix_reflect (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), u (n-k) = ∑ k ∈ range (n+1), u k := by
  simpa using sum_range_reflect u (n+1)

/-- First-coordinate estimate at every site on the near half of the interval. -/
lemma half_lower {u : ℕ → ℝ} {b L : ℝ} (anti : Antitone u)
    (hl : 0 < L) (lo : ∀ k, L * scale k (b-1) ≤ u k) (N j : ℕ) (hj : j ≤ N) :
    L^2*scale N (b-1)*scale j b ≤ half u N j := by
  have hu (k : ℕ) : 0 ≤ u k := (mul_pos hl (scale_pos k _)).le.trans (lo k)
  have h := sum_le_sum (s := range (j+1)) (fun k _ =>
    mul_le_mul ((lo N).trans (anti (Nat.sub_le N k))) ((lo j).trans (anti (Nat.sub_le j k)))
      (mul_pos hl (scale_pos _ _)).le (hu (N-k)))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  rw [half, min_eq_right hj]
  calc
    _ = ((j:ℝ)+1)*(L*scale N (b-1)*(L*scale j (b-1))) := by
      have he : scale j b = ((j:ℝ)+1)*scale j (b-1) := by
        rw [← scale_one, ← scale_add]; congr 1; ring
      rw [he]; ring
    _ ≤ _ := h

lemma half_upper {u : ℕ → ℝ} {b U V : ℝ} (hb : b<1) (hU : 0<U)
    (hu : ∀ k, 0≤u k) (up : ∀ k, u k ≤ U*scale k (b-1))
    (cum : ∀ k, ∑ i ∈ range (k+1), u i ≤ V*scale k b)
    (N j : ℕ) (hj : 2*j ≤ N) :
    half u N j ≤ U*2^(1-b)*V * scale N (b-1)*scale j b := by
  let A := U * 2^(1-b)*scale N (b-1)
  have hA : 0≤A := by dsimp [A,scale]; positivity
  have ht (k : ℕ) (hk : k ∈ range (j+1)) :
      u (N-k)*u (j-k) ≤ A * u (j-k) := by
    have hk' : k≤j := by simpa using hk
    have hh := scale_half_neg (j := N-k) (n := N) (by omega) (b-1) (by linarith)
    rw [show -(b-1)=1-b by ring] at hh
    apply mul_le_mul_of_nonneg_right _ (hu _)
    calc
      _ ≤ _ := up _
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hU.le
      _ = _ := by dsimp [A]; ring
  rw [half,min_eq_right (by omega : j≤N)]
  have hs := sum_le_sum ht
  rw [← mul_sum, prefix_reflect] at hs
  calc
    _ ≤ _ := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left (cum j) hA
    _ = _ := by dsimp [A]; ring

lemma shifted_prefix (u : ℕ → ℝ) (hu : ∀ i, 0≤u i) (k M : ℕ) :
    ∑ j ∈ range M, (if k ≤ j then u (j-k) else 0) ≤ ∑ j ∈ range M, u j := by
  rw [← sum_filter]
  have he : (range M).filter (fun j => k ≤ j) = Ico k M := by ext; simp; tauto
  rw [he, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun i _ _ => hu i)

lemma half_total {u : ℕ → ℝ} (hu : ∀ k, 0≤u k) (N M : ℕ) :
    ∑ j ∈ range M, half u N j ≤ (∑ k ∈ range (N+1), u k)*(∑ j ∈ range M, u j) := by
  have hr (j : ℕ) : half u N j = ∑ k ∈ range (N+1),
      u (N-k)*(if k≤j then u (j-k) else 0) := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    have he : (range (N+1)).filter (fun k => k≤j) = range (min N j+1) := by
      ext k; simp
    rw [he]; rfl
  simp_rw [hr]
  rw [sum_comm, ← prefix_reflect u N, sum_mul]
  apply sum_le_sum
  intro k _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (shifted_prefix u hu k M) (hu (N-k))

open Finset
noncomputable def renewalSum (u : ℕ → ℝ) (N : ℕ) := ∑ j ∈ range (N+1), u j
lemma prefix_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0≤u j) (N : ℕ) : 0 ≤ renewalSum u N :=
  sum_nonneg (fun j _ => hu j)

lemma prefix_double {u : ℕ → ℝ} (hu : ∀ j, 0≤u j) (anti : Antitone u) (N : ℕ) :
    renewalSum u (2*N) ≤ 2*renewalSum u N := by
  have h := sum_le_sum (s := range (N+1)) (fun j _ => anti (show j ≤ N+1+j by omega))
  have hsub : range (2*N+1) ⊆ range ((N+1)+(N+1)) := range_mono (by omega)
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hu j)
  rw [sum_range_add u (N+1) (N+1)] at hle
  dsimp [renewalSum]; linarith

lemma triangle_identity (u : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), half u N j = ∑ i ∈ range (N+1), u i * renewalSum u i := by
  have hr (j : ℕ) : half u N j = ∑ k ∈ range (N+1),
      u (N-k)*(if k≤j then u (j-k) else 0) := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    have he : (range (N+1)).filter (fun k => k≤j) = range (min N j+1) := by ext k; simp
    rw [he]; rfl
  simp_rw [hr]
  rw [sum_comm, ← prefix_reflect (fun i => u i * renewalSum u i) N]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sum, ← sum_filter]
  have hk' : k≤N := by simpa using hk
  have he : (range (N+1)).filter (fun j => k ≤ j) = Ico k (N+1) := by ext; simp; tauto
  rw [he, sum_Ico_eq_sum_range, show N+1-k = N-k+1 by omega]
  simp [renewalSum]

lemma triangle_lower (u : ℕ → ℝ) (N : ℕ) :
    (renewalSum u N)^2 ≤ 2 * ∑ i ∈ range (N+1), u i * renewalSum u i := by
  induction N with
  | zero => simp [renewalSum]; nlinarith [sq_nonneg (u 0)]
  | succ n ih =>
    rw [sum_range_succ]
    have he : renewalSum u (n+1) = renewalSum u n+u (n+1) := sum_range_succ ..
    rw [he]
    nlinarith [sq_nonneg (u (n+1))]

lemma time_compare {u g : ℕ → ℝ} (hu : ∀ i,0 ≤ u i) (anti : Antitone u)
    (hg : ∀ i,0≤g i) (N : ℕ)
    (hi : ∀ j < 2*N+1, g j ≤ half u N j)
    (lo : ∀ j ≤ N, half u N j/2 ≤ g j) :
    (renewalSum u N)^2 ≤ 4*∑ j ∈ range (2*N+1), g j ∧
    (∑ j ∈ range (2*N+1), g j) ≤ 2*(renewalSum u N)^2 := by
  constructor
  · have hh := sum_le_sum (s := range (N+1)) (fun j hj => lo j (by simpa using hj))
    rw [← sum_div, triangle_identity] at hh
    have hsub : range (N+1) ⊆ range (2*N+1) := range_mono (by omega)
    have he := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg j)
    linarith [triangle_lower u N]
  · have hh := (sum_le_sum (s := range (2*N+1)) (fun j hj => hi j (by simpa using hj))).trans
                  (half_total hu N (2*N+1))
    change _ ≤ renewalSum u N * renewalSum u (2*N) at hh
    nlinarith [mul_le_mul_of_nonneg_left (prefix_double hu anti N) (prefix_nonneg hu N)]

lemma square_scale (n : ℕ) (b : ℝ) : scale n (2*b) = (scale n b)^2 := by
  rw [two_mul, scale_add, sq]

lemma cumulative_growth {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (b : ℝ)
    {A B : ℝ} (ha : 0<A) (hb : 0<B)
    (squares : ∀ n, A*scale n (2*b) ≤ 2*(renewalSum u n)^2 ∧
                     (renewalSum u n)^2 ≤ 4*(B*scale n (2*b))) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n, c*scale n b ≤ renewalSum u n ∧ renewalSum u n ≤ C*scale n b := by
  let c := Real.sqrt (A/2)
  let C := 2*Real.sqrt B
  have hc : 0<c := Real.sqrt_pos.2 (by positivity)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨c,C,hc,hC,fun n => ?_⟩
  have hs := squares n
  rw [square_scale] at hs
  have h1 : c^2 = A/2 := Real.sq_sqrt (by positivity)
  have h2 : C^2 = 4*B := by dsimp [C]; rw [mul_pow, Real.sq_sqrt hb.le]; ring
  constructor
  · apply (sq_le_sq₀ (mul_nonneg hc.le (scale_pos _ _).le) (prefix_nonneg hu n)).1
    rw [mul_pow,h1]; linarith [hs.1]
  · apply (sq_le_sq₀ (prefix_nonneg hu n) (mul_nonneg hC.le (scale_pos _ _).le)).1
    rw [mul_pow,h2]; linarith [hs.2]

/-- A monotone density estimate at a fixed dilation; only two-sided
power bounds on the cumulative mass are needed. -/
lemma local_growth {u : ℕ → ℝ} (anti : Antitone u) {b c C : ℝ} (hb : 0<b)
    (hc : 0<c) (hC : 0<C) (cum : ∀ n, c*scale n b ≤ renewalSum u n ∧ renewalSum u n ≤ C*scale n b) :
    ∃ L : ℝ, 0<L ∧ ∀ n, L*scale n (b-1) ≤ u n ∧ u n ≤ C*scale n (b-1) := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*C/c)^(b⁻¹))
  have hKpos : 0<(K:ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans hK
  have hpow : 2*C ≤ c*((K:ℝ)+1)^b := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (show 0≤2*C/c by positivity) _) (show (2*C/c)^(b⁻¹) ≤ (K:ℝ)+1 by linarith) hb.le
    rw [Real.rpow_inv_rpow (by positivity) hb.ne'] at h
    exact (div_le_iff₀ hc).1 h |>.trans_eq (mul_comm ..)
  refine ⟨C/(K:ℝ), by positivity, fun n => ?_⟩
  let M := n+K*(n+1)
  have hn : 0<(n:ℝ)+1 := by positivity
  have he : ((n:ℝ)+1)*scale n (b-1) = scale n b := by
    rw [← scale_one, ← scale_add]; congr 1; ring
  have hM : scale M b = ((K:ℝ)+1)^b * scale n b := by
    dsimp [M, scale]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    push_cast; congr 1; ring
  have hhigh := (cum M).1
  rw [hM] at hhigh
  have hlow : renewalSum u M ≤ C*scale n b+(K:ℝ)*((n:ℝ)+1)*u n := by
    dsimp [renewalSum,M]
    rw [show n+K*(n+1)+1=(n+1)+K*(n+1) by omega, sum_range_add]
    have h := sum_le_sum (s := range (K*(n+1))) (fun i _ => anti (show n ≤ n+1+i by omega))
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    exact add_le_add (cum n).2 h
  have hdisc := mul_le_mul_of_nonneg_right hpow (scale_pos n b).le
  have hlocal : C*scale n b ≤ (K:ℝ)*((n:ℝ)+1)*u n := by nlinarith
  rw [← he] at hlocal
  have hbound := sum_le_sum (s := range (n+1)) (fun i hi => anti (show i≤n by simpa using hi))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hbound
  have hbound' := hbound.trans (cum n).2
  rw [← he] at hbound'
  constructor
  · apply (le_of_mul_le_mul_left _ hn)
    apply (le_of_mul_le_mul_left _ hKpos)
    field_simp at *; nlinarith
  · apply (le_of_mul_le_mul_left _ hn); nlinarith
end Overshoot

open Overshoot OMA.S_mo_369172 Finset in
theorem OMA.solution : OMA.R_mo_369172_R1.H3 := by
  intro b u g hb h1 hu anti hg hsand A B hA hB ht
  change ∀ N, A*scale N (2*b) ≤ ∑ j ∈ range (2*N+1), g N j ∧
    (∑ j ∈ range (2*N+1), g N j) ≤ B*scale N (2*b) at ht
  have sqs (N : ℕ) : A * scale N (2*b) ≤ 2*(renewalSum u N)^2 ∧
      (renewalSum u N)^2 ≤ 4*(B * scale N (2*b)) := by
    have hh := time_compare hu anti (hg N) N (fun j hj => (hsand N j (by omega)).1)
      (fun j hj => (hsand N j (by omega)).2 hj)
    constructor
    · exact (ht N).1.trans hh.2
    · linarith [hh.1, (ht N).2]
  obtain ⟨c,C,hc,hC,hcum⟩ := cumulative_growth hu b hA hB sqs
  obtain ⟨L,hL,hlocal⟩ := local_growth anti hb hc hC hcum
  let lo := L^2/2
  let up := C*2^(1-b)*C
  have hlo : 0<lo := by dsimp [lo]; positivity
  have hup : 0<up := by dsimp [up]; positivity
  let lower := lo*2^(-1-2*b)/2
  let upper := up*(1+1/b)+B*2^(1+2*b)+B
  have hlow : 0<lower := by dsimp [lower]; positivity
  have hupp : 0<upper := by dsimp [upper]; positivity
  refine ⟨lower,upper,hlow,hupp,fun N d => ?_⟩
  have hlwall (j : ℕ) (hj : j≤N) :
      lo*scale N (b-1)*scale j b ≤ g N j := by
    have hlw := half_lower anti hL (fun k => (hlocal k).1) N j hj
    have hh : half u N j/2 ≤ g N j := (hsand N j (by omega)).2 hj
    dsimp [lo]; linarith
  have huwall (j : ℕ) (hj : 2*j≤N) :
      g N j ≤ up*scale N (b-1)*scale j b := by
    exact (hsand N j (by omega)).1.trans (half_upper h1 hC hu (fun k => (hlocal k).2)
      (fun k => (hcum k).2) N j hj)
  have hlow' := lower_transfer hb h1 hlo N d (g N) (hg N) hlwall
  have hupp' := upper_transfer hb h1 hup hB N d (g N) (hg N) huwall (ht N).2
  exact ⟨hlow',hupp'⟩
