import OMAStatements.S_mo_92417
import Mathlib

-- Credit: @koganei
-- Source: https://mathoverflow.net/questions/92417

/-!
# Local and Poisson-weighted return estimates

Companion to @cphysics2001's PR #192339. This proves the first question in
isolation. The second, uniform exponential assertion is false. Credit to
@jeanfelixM, desk note 1766422, for the written comparison, the marked-jump
idea and the exponential-series identity. The upper proof here uses a
different argument. Tail mass beyond the splitting point compensates for
the shift in the power-law kernel. See Law.defect and Law.local_upper.

Law.all_orders gives two-sided bounds in terms of k x^(-1-α) and the
exponential cost defined below, without any restriction on the order.
Law.weighted_ratio gives them in terms of k g₁(x). Law.ratio_from_all
deduces the first comparison in the proposed statement. The proof keeps
the cutoff n ≥ 2k. The final proof depends on these stronger theorems.
-/

namespace ReturnEst
open Finset Real OMA.S_mo_92417
open scoped Topology

structure Law (f : ℕ → ℝ) (α c C : ℝ) (N : ℕ) : Prop where
  nn : ∀ j, 0 ≤ f j
  prob : HasSum f 1
  apos : 0 < α
  alt : α < 1
  cp : 0 < c
  big : 0 < C
  np : 0 < N
  lo : ∀ j ≥ N, c * (j:ℝ)^(-(1+α)) ≤ f j
  up : ∀ j : ℕ, 0 < j → f j ≤ C * (j:ℝ)^(-(1+α))

lemma norm_law {f : ℕ → ℝ} {α : ℝ} (nn : ∀ j, 0 ≤ f j) (prob : HasSum f 1)
    (ap : 0<α) (alt : α<1)
    (tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ (-(1 + α)) ≤ f n ∧ f n ≤ C * (n : ℝ) ^ (-(1 + α))) :
    ∃ c C : ℝ, ∃ N : ℕ, Law f α c C N := by
  obtain ⟨c,C,hc,hC,N,H⟩ := tail
  refine ⟨c,C+((N:ℝ)+1)^(1+α),N+1,nn,prob,ap,alt,hc,by positivity,by omega,?_,?_⟩
  · intro j hj
    exact (H j (by omega)).1
  · intro j hj
    have jp : 0 < (j:ℝ) := by positivity
    by_cases old : N ≤ j
    · exact (H j old).2.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    · have h := prob.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ => nn i)
      rw [Finset.sum_singleton,prob.tsum_eq] at h
      apply h.trans
      rw [Real.rpow_neg jp.le,←div_eq_mul_inv,one_le_div (by positivity)]
      exact (Real.rpow_le_rpow jp.le (by exact_mod_cast (show j≤N+1 by omega)) (by positivity)).trans
        (le_add_of_nonneg_left hC.le)

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma Law.prefix_mass (L : Law f α c C N) (m : ℕ) : ∑ j ∈ range m, f j ≤ 1 := by
  simpa only [L.prob.tsum_eq] using L.prob.summable.sum_le_tsum (range m) (fun i _ => L.nn i)

lemma Law.missing (L : Law f α c C N) {m : ℕ} (hm : N ≤ m) :
    (∑ j ∈ range (m+1), f j) + (c * (2:ℝ)^(-(1+α))) * (m:ℝ)^(-α) ≤ 1 := by
  have pos := L.np.trans_le hm
  have mp : (0:ℝ) < m := by positivity
  have aa := L.apos
  have half : (c * (2:ℝ)^(-(1+α))) * (m:ℝ)^(-α) ≤ ∑ i ∈ range m, f (m+1+i) := by
    calc
      _ = ∑ _i ∈ range m, c*(2*(m:ℝ))^(-(1+α)) := by
        rw [sum_const, card_range, nsmul_eq_mul,Real.mul_rpow (by norm_num) mp.le,
          show -(1+α) = -α-1 by ring, Real.rpow_sub_one mp.ne']
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have im := mem_range.mp hi
        refine le_trans ?_ (L.lo (m+1+i) (by omega))
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (show m+1+i ≤ 2*m by omega)) (by linarith)) L.cp.le
  have p := L.prefix_mass (m+1+m)
  rw [sum_range_add] at p
  exact (add_le_add le_rfl half).trans p

lemma Law.truncated (L : Law f α c C N) {m : ℕ} (hm : 0 < m) :
    1 - C/α * (m:ℝ)^(-α) ≤ ∑ j ∈ range (m+1), f j := by
  have mp : (0:ℝ) < m := by positivity
  have ap := L.apos
  let F : ℝ → ℝ := fun x => x^(-(1+α))
  have ht : -(1+α)< -1 := by linarith
  have anti : AntitoneOn F (Set.Ici (m:ℝ)) := by
    intro x hx y _ xy
    exact Real.rpow_le_rpow_of_nonpos (mp.trans_le hx) xy (by linarith)
  have int := integrableOn_Ioi_rpow_of_lt ht mp
  have nn : ∀ t ∈ Set.Ioi (m:ℝ), 0 ≤ F t := fun t h => Real.rpow_nonneg (mp.trans h).le _
  have series : Summable (fun i : ℕ => F ↑(i+m+1)) := by
    have sm := (Real.summable_nat_rpow.mpr ht)
    simpa only [F,Nat.add_assoc] using (summable_nat_add_iff (m+1)).mpr sm
  have tail : ∑' i : ℕ, f (i+(m+1)) ≤ C/α * (m:ℝ)^(-α) := by
    calc
      _ ≤ ∑' i : ℕ, C * F ↑(i+m+1) := by
        apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr L.prob.summable) (series.mul_left C)
        intro i
        rw [←Nat.add_assoc]
        exact L.up _ (by omega)
      _ = C * ∑' i : ℕ, F ↑(i+m+1) := tsum_mul_left
      _ ≤ C * ∫ x in Set.Ioi (m:ℝ), F x := mul_le_mul_of_nonneg_left
          (AntitoneOn.tsum_comp_add_le_integral m anti int nn) L.big.le
      _ = _ := by
        unfold F
        rw [integral_Ioi_rpow_of_lt ht mp,show -(1+α)+1= -α by ring]
        ring
  have eq := L.prob.summable.sum_add_tsum_nat_add (m+1)
  rw [L.prob.tsum_eq] at eq
  linarith

lemma Law.moment (L : Law f α c C N) {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ range (m+1), (j:ℝ)*f j ≤ C*(1+1/(1-α)) * (m:ℝ)^(1-α) := by
  have mp : (0:ℝ) < m := by positivity
  have ap := L.apos
  have alt := L.alt
  have big := L.big
  have pos : 0 < 1-α := by linarith
  let F : ℝ → ℝ := fun x => x^(-α)
  have anti : AntitoneOn F (Set.Icc ((1:ℕ):ℝ) (m:ℝ)) := by
    intro x hx y _ xy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) xy (by linarith)
  have cmp := AntitoneOn.sum_le_integral_Ico hm anti
  unfold F at cmp
  rw [integral_rpow (Or.inl (by linarith : -1< -α)),Nat.cast_one,Real.one_rpow,
      show -α+1=1-α by ring] at cmp
  have scale : 1 ≤ (m:ℝ)^(1-α) := Real.one_le_rpow (by exact_mod_cast hm) pos.le
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  calc
    _ ≤ ∑ j ∈ range m, C*((j+1:ℕ):ℝ)^(-α) := by
      apply sum_le_sum
      intro j _
      have jp : 0 < ((j+1:ℕ):ℝ) := by positivity
      apply le_trans (mul_le_mul_of_nonneg_left (L.up (j+1) (by omega)) jp.le)
      rw [show -(1+α)= -α-1 by ring,Real.rpow_sub_one jp.ne']
      exact le_of_eq (by field_simp)
    _ = C * (1 + ∑ i ∈ Ico 1 m, ((i+1:ℕ):ℝ)^(-α)) := by
      rw [←mul_sum,←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
      simp
    _ ≤ C*(1+1/(1-α)) * (m:ℝ)^(1-α) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ big.le
      have aux := div_le_div_of_nonneg_right (show (m:ℝ)^(1-α)-1 ≤ (m:ℝ)^(1-α) by linarith) pos.le
      rw [add_mul,one_mul,one_div,←div_eq_inv_mul]
      exact add_le_add scale (cmp.trans aux)

end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open OMA.S_mo_92417
variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma triangle (m : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ u ∈ range (m+1), ∑ j ∈ range (u+1), F j (u-j)) =
      ∑ j ∈ range (m+1), ∑ v ∈ range (m-j+1), F j v := by
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun p => ⟨p.2,p.1-p.2⟩) (fun p => ⟨p.1+p.2,p.1⟩)
  · rintro ⟨u,j⟩ hp
    simp only [mem_sigma,mem_range] at hp ⊢
    omega
  · rintro ⟨j,v⟩ hp
    simp only [mem_sigma,mem_range] at hp ⊢
    omega
  · rintro ⟨u,j⟩ hp
    simp only [mem_sigma,mem_range] at hp
    simp [Nat.add_sub_of_le (show j ≤ u by omega)]
  · rintro ⟨j,v⟩ _
    simp
  · intro _ _
    rfl

lemma conv_nn (nn : ∀ j, 0 ≤ f j) (k n : ℕ) : 0 ≤ convolution f k n := by
  induction k generalizing n with
  | zero => simp [convolution];split <;> norm_num
  | succ k ih =>
    rw [convolution]
    exact sum_nonneg fun i _ => mul_nonneg (nn _) (ih _)

lemma conv_one (f : ℕ → ℝ) (n : ℕ) : convolution f 1 n = f n := by
  rw [show 1=0+1 by rfl,convolution]
  rw [sum_eq_single n]
  · simp [convolution]
  · intro j hj ne
    have := mem_range.mp hj
    simp [convolution,show n-j≠0 by omega]
  · simp

lemma Law.conv_mass (L : Law f α c C N) (k m : ℕ) :
    ∑ r ∈ range (m+1), convolution f k r ≤ 1 := by
  induction k generalizing m with
  | zero => simp [convolution]
  | succ k ih =>
    simp only [convolution]
    rw [triangle m (fun j v => f j * convolution f k v)]
    apply le_trans _ (L.prefix_mass (m+1))
    apply sum_le_sum
    intro j _
    rw [←mul_sum]
    exact mul_le_of_le_one_right (L.nn j) (ih (m-j))

lemma Law.conv_le (L : Law f α c C N) (k n : ℕ) : convolution f k n ≤ 1 := by
  apply le_trans _ (L.conv_mass k n)
  exact single_le_sum (f:=convolution f k) (fun i _ => conv_nn L.nn _ _) (mem_range.mpr (by omega))

/-- Count each possible position of a unique large summand. -/
lemma marked (nn : ∀ j, 0 ≤ f j) (k n m : ℕ) (sep : 2*m < n) (b : ℝ)
    (large : ∀ z : ℕ, z ≤ m → b ≤ f (n-z)) :
    ((k:ℝ)+1)*b*(∑ u ∈ range (m+1), convolution f k u) ≤ convolution f (k+1) n := by
  induction k generalizing n m with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,conv_one]
    simpa [convolution] using large 0 (Nat.zero_le _)
  | succ k ih =>
    let H := fun j => f j * convolution f (k+1) (n-j)
    have a : ((k:ℝ)+1)*b*(∑ u ∈ range (m+1), convolution f (k+1) u) ≤
        ∑ j ∈ range (m+1), H j := by
      simp only [convolution]
      rw [triangle m (fun j v => f j * convolution f k v),mul_sum]
      apply sum_le_sum
      intro j hj
      have jm := mem_range.mp hj
      rw [←mul_sum, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (nn j)
      apply ih (n-j) (m-j) (by omega)
      intro z hz
      rw [Nat.sub_sub]
      exact large _ (by omega)
    have d : b*(∑ u ∈ range (m+1), convolution f (k+1) u) ≤
        ∑ j ∈ Ico (m+1) (n+1), H j := by
      rw [mul_sum]
      have sub : (range (m+1)).image (fun u => n-u) ⊆ Ico (m+1) (n+1) := by
        intro j hj
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
        have := mem_range.mp hu
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=H) sub
        (fun _ _ _ => mul_nonneg (nn _) (conv_nn nn _ _)))
      rw [sum_image]
      · apply sum_le_sum
        intro u hu
        have := mem_range.mp hu
        dsimp [H]
        rw [Nat.sub_sub_self (by omega : u ≤ n)]
        exact mul_le_mul_of_nonneg_right (large u (by omega)) (conv_nn nn _ _)
      · intro u hu v hv eq
        have h₁ := mem_range.mp hu
        have h₂ := mem_range.mp hv
        change n-u=n-v at eq
        omega
    rw [convolution, ←sum_range_add_sum_Ico _ (by omega : m+1≤n+1),Nat.cast_succ,add_mul,one_mul,add_mul]
    exact add_le_add a d

end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417

lemma shift_kernel {x t α : ℝ} (xp : 0<x) (tp : 0≤t) (small : t ≤ x/4) (alt : α < 1) :
    (x-t)^(-(1+α)) ≤ x^(-(1+α)) * (1+8/x*t) := by
  let u := t/x
  have up : 0≤u := by unfold u; positivity
  have lo : u ≤ 1/4 := (div_le_iff₀ xp).mpr (by linarith)
  have pos : 0 < 1-u := by linarith
  have eq : x-t=x*(1-u) := by unfold u; field_simp
  rw [eq,Real.mul_rpow xp.le pos.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (Real.rpow_le_rpow_of_exponent_ge pos (by linarith)
    (show (-2:ℝ) ≤ -(1+α) by linarith))
  rw [Real.rpow_neg pos.le,Real.rpow_two,show 8/x*t=8*u by unfold u;ring,
      inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [mul_nonneg up (show 0≤6-15*u+8*u^2 by nlinarith)]

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- The mass lost by omitting large indices pays for translating the kernel. -/
lemma Law.defect (L : Law f α c C N) {m n : ℕ} (hm : N ≤ m) (hn : 0 < n)
    (small : 8*(C*(1+1/(1-α)))*(m:ℝ) ≤ c*(2:ℝ)^(-(1+α))*(n:ℝ)) :
    (∑ j ∈ range (m+1), f j*(1+8/(n:ℝ)*(j:ℝ))) ≤ 1 := by
  have mp := L.np.trans_le hm
  have mp' : (0:ℝ) < m := by positivity
  have np : (0:ℝ) < n := by positivity
  have cost : 8/(n:ℝ)*(∑ j ∈ range (m+1), (j:ℝ)*f j) ≤
      c*(2:ℝ)^(-(1+α))*(m:ℝ)^(-α) := by
    apply le_trans (mul_le_mul_of_nonneg_left (L.moment mp) (by positivity : 0 ≤ 8/(n:ℝ)))
    rw [show 1-α= -α+1 by ring,Real.rpow_add_one mp'.ne']
    calc
      _ = (8*(C*(1+1/(1-α)))*(m:ℝ)/(n:ℝ)) * (m:ℝ)^(-α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mpr small) (by positivity)
  apply le_trans _ (L.missing hm)
  apply le_trans _ (add_le_add le_rfl cost)
  rw [mul_sum,←sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun _ _ => by ring))

lemma Law.small_part (L : Law f α c C N) {k n m : ℕ} {A : ℝ} (ha : 0≤A)
    (hn : 0 < n) (cut : (m:ℝ) ≤ (n:ℝ)/4)
    (pay : (∑ j ∈ range (m+1), f j*(1+8/(n:ℝ)*(j:ℝ))) ≤ 1)
    (ih : ∀ r : ℕ, 0<r → convolution f k r ≤ A * k * (r:ℝ)^(-(1+α))) :
    ∑ j ∈ range (m+1), f j * convolution f k (n-j) ≤ A * k * (n:ℝ)^(-(1+α)) := by
  have np : (0:ℝ) < n := by positivity
  apply le_trans _ (mul_le_of_le_one_right (by positivity : 0≤A*k*(n:ℝ)^(-(1+α))) pay)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have jm := Nat.le_of_lt_succ (mem_range.mp hj)
  have jr : (j:ℝ) ≤ (n:ℝ)/4 := le_trans (by exact_mod_cast jm) cut
  have jn : j < n := by exact_mod_cast (show (j:ℝ)<n by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left (ih _ (by omega : 0<n-j)) (L.nn j))
  rw [Nat.cast_sub jn.le]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shift_kernel np (Nat.cast_nonneg j) jr L.alt) (by positivity : 0 ≤ A*k)) (L.nn j))
  exact le_of_eq (by ring)

lemma Law.large_part (L : Law f α c C N) (k n m : ℕ) {δ A : ℝ} (hd : 0 < δ)
    (cut : δ*(n:ℝ) < (m:ℝ)+1) (hn : 0 < n)
    (cost : C * δ^(-(1+α)) ≤ A) :
    ∑ j ∈ Ico (m+1) (n+1), f j * convolution f k (n-j) ≤ A * (n:ℝ)^(-(1+α)) := by
  have big := L.big
  have ap := L.apos
  have nn : 0≤A := le_trans (by positivity) cost
  have sm : (∑ j ∈ Ico (m+1) (n+1), convolution f k (n-j)) ≤ 1 := by
    have sub : Ico (m+1) (n+1) ⊆ range (n+1) := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => conv_nn L.nn _ _))
    have ref := sum_range_reflect (convolution f k) (n+1)
    rw [Nat.add_sub_cancel] at ref
    rw [ref]
    exact L.conv_mass k n
  apply le_trans _ (mul_le_of_le_one_right (by positivity : 0≤A*(n:ℝ)^(-(1+α))) sm)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have mj := (mem_Ico.mp hj).1
  have dj : δ*(n:ℝ) ≤ (j:ℝ) := le_trans cut.le (by exact_mod_cast mj)
  apply mul_le_mul_of_nonneg_right _ (conv_nn L.nn _ _)
  apply le_trans (L.up j (by omega))
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) dj (by linarith : -(1+α) ≤ 0)) big.le)
  rw [Real.mul_rpow hd.le (by positivity),←mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (by positivity)

end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417
variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- Uniform local upper bound. No restriction on the convolution order. -/
theorem Law.local_upper (L : Law f α c C N) :
    ∃ A : ℝ, 0<A ∧ ∀ k n : ℕ, 0<n → convolution f k n ≤ A*k*(n:ℝ)^(-(1+α)) := by
  let M := C*(1+1/(1-α))
  let b := c*(2:ℝ)^(-(1+α))
  let δ := min (1/4 : ℝ) (b/(8*M))
  have H := L.np
  have ap := L.apos
  have small : 0<1-α := sub_pos.mpr L.alt
  have big := L.big
  have cp := L.cp
  have mp : 0<M := by unfold M;positivity
  have bp : 0<b := by unfold b;positivity
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  let A := max (C*δ^(-(1+α))) (((N:ℝ)/δ)^(1+α))
  have ha : 0<A := lt_max_of_lt_left (by positivity)
  refine ⟨A,ha,?_⟩
  intro k
  induction k with
  | zero =>
    intro n hn
    simp [convolution,hn.ne']
  | succ k ih =>
    intro n hn
    have np : (0:ℝ)<n := by positivity
    let m := ⌊δ*(n:ℝ)⌋₊
    have ml : (m:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
    have mu : δ*(n:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
    by_cases hm : N ≤ m
    · have hq : (m:ℝ) ≤ (n:ℝ)/4 :=
        ml.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) np.le).trans (by linarith))
      have mn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
      have pay := L.defect hm hn (show 8*M*(m:ℝ) ≤ b*n from calc
        _ ≤ 8*M*(δ*n) := mul_le_mul_of_nonneg_left ml (by positivity)
        _ = (δ*(8*M))*n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 8*M)).mp
          (min_le_right _ _)) np.le)
      have ls := L.small_part ha.le hn hq pay ih
      have lg := L.large_part k n m dp mu hn (show C*δ^(-(1+α)) ≤ A from le_max_left _ _)
      rw [convolution,←sum_range_add_sum_Ico _ (Nat.succ_le_succ mn),Nat.cast_succ,mul_add,mul_one,add_mul]
      exact add_le_add ls lg
    · have low : (n:ℝ) ≤ N/δ := by
        apply (le_div_iff₀ dp).mpr
        have e : (m:ℝ)+1 ≤ N := by exact_mod_cast Nat.lt_of_not_ge hm
        linarith
      have high : (n:ℝ)^(1+α) ≤ A := (Real.rpow_le_rpow np.le low (by positivity : 0≤1+α)).trans (le_max_right _ _)
      apply (L.conv_le _ _).trans
      rw [Real.rpow_neg np.le,←div_eq_mul_inv,one_le_div (by positivity)]
      exact high.trans (le_mul_of_one_le_right ha.le (by norm_num))

end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417

variable {f : ℕ → ℝ}

/-- A truncated moment estimate using only nonnegative finite sums. -/
lemma ramp (nn : ∀ i, 0 ≤ f i) {m l : ℕ} (ml : m ≤ l) {p A : ℝ}
    (mass : ∑ j ∈ range (m+1), f j = p)
    (mean : ∑ j ∈ range (m+1), (j:ℝ)*f j ≤ A*p) (k : ℕ) (r : ℝ) (rl : r ≤ l) :
    (r-k*A)*p^k ≤ ∑ u ∈ range (l+1), convolution f k u * max (r-u) 0 := by
  have pp : 0≤p := mass ▸ sum_nonneg (fun i _ => nn i)
  induction k generalizing r with
  | zero => simp [convolution]
  | succ k ih =>
    have eq : (∑ u ∈ range (l+1), convolution f (k+1) u * max (r-u) 0) =
        ∑ j ∈ range (l+1), f j *
          ∑ v ∈ range (l-j+1), convolution f k v * max (r-j-v) 0 := by
      simp only [convolution,sum_mul,mul_sum]
      have subs (u j : ℕ) (hj : j≤u) : r - (u:ℝ) = r - j - ((u-j:ℕ):ℝ) := by
        rw [Nat.cast_sub hj]; ring
      rw [←triangle l (fun j v => f j * (convolution f k v * max (r-j-v) 0))]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro j hj
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [subs u j le,mul_assoc]
    rw [eq]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ ml))
      (fun j _ _ => mul_nonneg (nn j) (sum_nonneg fun i _ =>
        mul_nonneg (conv_nn nn _ _) (le_max_right _ _))))
    calc
      _ ≤ ((r-(k:ℝ)*A)*p - ∑ j ∈ range (m+1), (j:ℝ)*f j) * p^k := by
        rw [Nat.cast_succ,pow_succ]
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (sub_le_sub_left mean ((r-(k:ℝ)*A)*p)) (pow_nonneg pp k))
        exact le_of_eq (by ring)
      _ = ∑ j ∈ range (m+1), f j * ((r-(j:ℝ)-k*A)*p^k) := by
        conv_lhs => lhs; lhs; rhs; rw [← mass]
        rw [mul_sum,←sum_sub_distrib,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (nn j)
        have jl := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) ml
        have t := ih (r-j) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
        rw [←sum_range_add_sum_Ico _ (by omega : l-j+1≤l+1)] at t
        have z : (∑ v ∈ Ico (l-j+1) (l+1),
            convolution f k v * max (r-(j:ℝ)-v) 0) = 0 := by
          apply sum_eq_zero
          intro v hv
          have lo := (mem_Ico.mp hv).1
          have h : (l:ℝ) ≤ (j:ℝ)+v := by exact_mod_cast (show l≤j+v by omega)
          rw [max_eq_right (by linarith : r-(j:ℝ)-v ≤ 0),mul_zero]
        rw [z,add_zero] at t
        exact t

lemma lower_mass (nn : ∀ i, 0 ≤ f i) {m l : ℕ} (ml : m ≤ l) (lp : 0<l) {p A : ℝ}
    (mass : ∑ j ∈ range (m+1), f j = p)
    (mean : ∑ j ∈ range (m+1), (j:ℝ)*f j ≤ A*p) (k : ℕ) (small : (k:ℝ)*A ≤ l/2) :
    p^k / 2 ≤ ∑ u ∈ range (l+1), convolution f k u := by
  have pp : 0≤p := mass ▸ sum_nonneg (fun i _ => nn i)
  have h := ramp nn ml mass mean k l le_rfl
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<l)
  calc
    _ = ((l:ℝ)/2)*p^k := by ring
    _ ≤ ((l:ℝ)-k*A)*p^k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := h
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_comm _ (convolution f k i)]
      exact mul_le_mul_of_nonneg_left (max_le (by simp) (by positivity)) (conv_nn nn _ _)

lemma one_minus_exp {u : ℝ} (hu : 0≤u) (small : u ≤ 1/2) :
    Real.exp (-2*u) ≤ 1-u := by
  rw [show -2*u= -(2*u) by ring,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  rw [mul_comm (1-u)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u)) (by linarith : 0≤1-u))
  nlinarith

end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma Law.lower_cut (L : Law f α c C N) {k n m l : ℕ} (hk : 0 < k)
    (mp : 0 < m) (ml : m ≤ l) (sep : 2*l < n) (tail : N ≤ n-l)
    (cut : C/α * (m:ℝ)^(-α) ≤ 1/2)
    (mean : (k:ℝ) * (2*(C*(1+1/(1-α))) * (m:ℝ)^(1-α)) ≤ l/2) :
    c/2 * Real.exp (-2*((k:ℝ)*(C/α * (m:ℝ)^(-α)))) * k * (n:ℝ)^(-(1+α)) ≤
      convolution f k n := by
  obtain _ | k := k
  · omega
  have ap := L.apos
  have cp := L.cp
  have big := L.big
  have gap : 0 < 1-α := by linarith [L.alt]
  let u := C/α*(m:ℝ)^(-α)
  let M := C*(1+1/(1-α))
  let p := ∑ j ∈ range (m+1), f j
  have up : 0≤u := by unfold u; positivity
  have large : 1-u ≤ p := L.truncated mp
  have half : 1/2 ≤ p := by change u ≤ 1/2 at cut; linarith
  have mpos : 0 < M := by unfold M; positivity
  have moment : ∑ j ∈ range (m+1), (j:ℝ)*f j ≤ 2*M*(m:ℝ)^(1-α)*p := by
    apply (L.moment mp).trans
    calc
      _ = 2*M*(m:ℝ)^(1-α)*(1/2) := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left half (by positivity)
  have shift : Real.exp (-2*((↑(k+1):ℝ)*u)) ≤ p^k := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le
      ((one_minus_exp up cut).trans large) k)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_succ]
    nlinarith
  have small : (k:ℝ)*(2*M*(m:ℝ)^(1-α)) ≤ l/2 := by
    apply le_trans _ mean
    exact mul_le_mul_of_nonneg_right (by simp) (by unfold M; positivity)
  have mass := lower_mass L.nn ml (mp.trans_le ml) rfl moment k small
  have lower (z : ℕ) (hz : z ≤ l) : c*(n:ℝ)^(-(1+α)) ≤ f (n-z) := by
    apply le_trans _ (L.lo (n-z) (by omega))
    have np := L.np
    have h : 0 < n-z := by omega
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.sub_le n z) (by linarith)) cp.le
  apply le_trans _ (marked L.nn k n l sep _ lower)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right shift
    (by norm_num : (0:ℝ)≤2)).trans mass) (by positivity))
  exact le_of_eq (by unfold u; rw [Nat.cast_succ]; ring)
end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real Filter OMA.S_mo_92417
open scoped Topology

lemma choose_frac {B p : ℝ} (bp : 0<B) (pp : 0<p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ B * δ^p ≤ 1/8 := by
  let s := (1/8/B)^p⁻¹
  have sp : 0 < s := by unfold s; positivity
  refine ⟨min (1/8) s, lt_min (by norm_num) sp, min_le_left _ _, ?_⟩
  rw [mul_comm,←le_div_iff₀ bp]
  apply (Real.rpow_le_rpow (by positivity) (min_le_right _ s) pp.le).trans
  unfold s
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ pp.ne',Real.rpow_one]

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- Choose the truncation scale freely. The two constraints control spacing
and the combined truncated mean, respectively. -/
theorem Law.scale_lower (L : Law f α c C N) (B : ℝ) (bp : 0 < B) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ r : ℝ, R ≤ r → ∀ k n : ℕ, 0 < k →
      r ≤ 2*n → (k:ℝ)*r^(1-α) ≤ B*n →
      c/2 * Real.exp (-D*((k:ℝ)*r^(-α))) * k * (n:ℝ)^(-(1+α)) ≤ convolution f k n := by
  have ap := L.apos
  have cp := L.cp
  have big := L.big
  have gap := sub_pos.mpr L.alt
  let M := C*(1+1/(1-α))
  have mpos : 0<M := by unfold M; positivity
  obtain ⟨δ,dp,ds,dh⟩ := choose_frac (by positivity : 0 < 2*M*B) gap
  let D := C/α*(δ/2)^(-α)
  have pos : 0 < D := by unfold D; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((tendsto_rpow_atTop ap).eventually
    (eventually_ge_atTop (2*D)))
  refine ⟨2*D,max (max 24 (4*N:ℝ)) (max R (2/δ)),by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left (by norm_num)),?_⟩
  intro r hr k n kp rn kr
  obtain ⟨⟨large,tail⟩,hR',floor⟩ := And.imp_left (fun h => max_le_iff.mp h)
    (And.imp_right (fun h => max_le_iff.mp h) (max_le_iff.mp hr))
  have rp : 0<r := by linarith
  have np : 12 ≤ n := by exact_mod_cast (show (12:ℝ) ≤ n by linarith)
  have Nn : 2*N ≤ n := by exact_mod_cast (show 2*(N:ℝ) ≤ n by linarith)
  let m := ⌊δ*r⌋₊
  let l := n/3
  have hi : (m:ℝ) ≤ δ*r := Nat.floor_le (by positivity)
  have lo : δ/2*r ≤ (m:ℝ) := by
    have h := (div_le_iff₀ dp).mp floor
    have g : δ*r < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have mp : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) from lt_of_lt_of_le (by positivity) lo)
  have ml : 4*m ≤ n := by
    have ub := mul_le_mul_of_nonneg_right ds rp.le
    exact_mod_cast (show 4*(m:ℝ) ≤ n by linarith)
  have q : C/α*(m:ℝ)^(-α) ≤ D*r^(-α) := by
    unfold D
    rw [mul_assoc,←Real.mul_rpow (by positivity) rp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity) lo (neg_nonpos.mpr ap.le)) (by positivity)
  have cut : C/α * (m:ℝ)^(-α) ≤ 1/2 := by
    apply q.trans
    rw [Real.rpow_neg rp.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have h : 2*D ≤ r^α := hR r hR'
    linarith
  have mean : (k:ℝ) * (2*M * (m:ℝ)^(1-α)) ≤ l/2 := by
    calc
      _ ≤ (k:ℝ) * (2*M * (δ*r)^(1-α)) := by
        gcongr
      _ = (2*M*δ^(1-α))*((k:ℝ)*r^(1-α)) := by rw [Real.mul_rpow dp.le rp.le]; ring
      _ ≤ (2*M*δ^(1-α))*(B*n) := mul_le_mul_of_nonneg_left kr (by positivity)
      _ = (2*M*B*δ^(1-α))*n := by ring
      _ ≤ 1/8*(n:ℝ) := mul_le_mul_of_nonneg_right dh (by positivity)
      _ ≤ _ := by
        have e : (n:ℝ) ≤ 4*(l:ℝ) := by exact_mod_cast (show n ≤ 4*l by unfold l; omega)
        linarith
  apply le_trans _ (L.lower_cut kp mp (by unfold l; omega) (by unfold l; omega)
    (by unfold l; omega) cut mean)
  have e := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) k)
  have ex : -(2*D)*((k:ℝ)*r^(-α)) ≤ -2*((k:ℝ)*(C/α*(m:ℝ)^(-α))) := by linarith
  gcongr
end ReturnEst

namespace ReturnEst
open Real OMA.S_mo_92417

noncomputable def atom (x : ℝ) (n : ℕ) := Real.exp (-x) * x^n / n.factorial

lemma atom_nn {x : ℝ} (hx : 0≤x) (n : ℕ) : 0≤atom x n := by unfold atom; positivity

/-- The exponential-series tilt follows jeanfelixM, SharpThreshold.lean. -/
lemma atom_tilt (x s : ℝ) :
    HasSum (fun n : ℕ => Real.exp (s*n) * atom x n)
      (Real.exp (x*(Real.exp s-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (x*Real.exp s)).mul_left (Real.exp (-x))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,show -x+x*Real.exp s=x*(Real.exp s-1) by ring] at h
  refine h.congr_fun (fun n => ?_)
  rw [mul_comm s (n:ℝ),Real.exp_nat_mul,mul_pow]
  unfold atom
  ring

lemma atom_sum (x : ℝ) : HasSum (atom x) 1 := by simpa using atom_tilt x 0

lemma tails {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : ℕ → ℝ, ∃ W : ℝ, HasSum w W ∧ W ≤ 2*Real.exp (-1/10*x) ∧
    (∀ n, 0≤w n) ∧ ∀ n : ℕ, ¬(x/2 ≤ n ∧ (n:ℝ) ≤ 4*x) → atom x n ≤ w n := by
  let l (n : ℕ) := Real.exp (x/2) * (Real.exp (-1*n) * atom x n)
  let u (n : ℕ) := Real.exp (-4*x) * (Real.exp (1*n) * atom x n)
  have ln (n : ℕ) : 0 ≤ l n := by have := atom_nn hx n; unfold l; positivity
  have un (n : ℕ) : 0 ≤ u n := by have := atom_nn hx n; unfold u; positivity
  refine ⟨fun n => l n + u n,_,((atom_tilt x (-1)).mul_left (Real.exp (x/2))).add
    ((atom_tilt x 1).mul_left (Real.exp (-4*x))),?_,fun n => add_nonneg (ln n) (un n),?_⟩
  · rw [←Real.exp_add,←Real.exp_add,two_mul]
    have sm : Real.exp (-1) ≤ 2/5 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.exp_one_gt_d9]
    exact add_le_add (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith [Real.exp_one_lt_three]))
  · intro n bad
    by_cases h : x/2 ≤ (n:ℝ)
    · have large := lt_of_not_ge (fun h' => bad ⟨h,h'⟩)
      apply le_add_of_nonneg_of_le (ln n)
      unfold u
      rw [←mul_assoc,←Real.exp_add]
      exact le_mul_of_one_le_left (atom_nn hx n) (Real.one_le_exp_iff.mpr (by linarith))
    · apply le_add_of_le_of_nonneg _ (un n)
      unfold l
      rw [←mul_assoc,←Real.exp_add]
      exact le_mul_of_one_le_left (atom_nn hx n) (Real.one_le_exp_iff.mpr (by linarith))

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

noncomputable def coeff (f : ℕ → ℝ) (k n : ℕ) :=
  if 2*k ≤ n then convolution f k n else 0

lemma Law.coeff_nn (L : Law f α c C N) (k n : ℕ) : 0 ≤ coeff f k n := by
  unfold coeff; split; exact conv_nn L.nn _ _; exact le_rfl

lemma Law.coeff_le (L : Law f α c C N) (k n : ℕ) : coeff f k n ≤ 1 := by
  unfold coeff; split; exact L.conv_le _ _; exact zero_le_one

lemma Law.mix (L : Law f α c C N) {x : ℝ} (hx : 0≤x) (k : ℕ) :
    HasSum (fun n => coeff f k n * atom x n) (g f k x) := by
  have s : Summable (fun n => coeff f k n * atom x n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (L.coeff_nn k n) (atom_nn hx n))
      (fun n => mul_le_of_le_one_left (atom_nn hx n) (L.coeff_le k n)) (atom_sum x).summable
  convert s.hasSum using 1
  unfold g
  apply tsum_congr
  intro n
  unfold coeff atom
  split <;> ring

lemma Law.window (L : Law f α c C N) {x a b : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ)
    (win : ∀ n : ℕ, x/2 ≤ n → (n:ℝ) ≤ 4*x → a ≤ coeff f k n ∧ coeff f k n ≤ b) :
    a*(1-2*Real.exp (-1/10*x)) ≤ g f k x ∧ g f k x ≤ b + 2*Real.exp (-1/10*x) := by
  have nn := L.coeff_nn k
  have bound := L.coeff_le k
  have eq := L.mix hx k
  obtain ⟨w,W,hw,we,wn,bad⟩ := tails hx
  constructor
  · have h : a*1 ≤ g f k x + a*W := by
      refine hasSum_le (fun n => ?_) ((atom_sum x).mul_left a) (eq.add (hw.mul_left a))
      by_cases H : x/2 ≤ n ∧ (n:ℝ) ≤ 4*x
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
          (win n H.1 H.2).1 (atom_nn hx n)) (mul_nonneg ha (wn n))
      · exact le_add_of_nonneg_of_le (mul_nonneg (nn n) (atom_nn hx n))
          (mul_le_mul_of_nonneg_left (bad n H) ha)
    linarith [mul_le_mul_of_nonneg_left we ha]
  · apply le_trans _ (add_le_add_right we b)
    rw [←mul_one b]
    refine hasSum_le (fun n => ?_) eq (((atom_sum x).mul_left b).add hw)
    by_cases H : x/2 ≤ n ∧ (n:ℝ) ≤ 4*x
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (win n H.1 H.2).2 (atom_nn hx n)) (wn n)
    · exact le_add_of_nonneg_of_le (mul_nonneg hb (atom_nn hx n))
        ((mul_le_of_le_one_left (atom_nn hx n) (bound n)).trans (bad n H))
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417
open scoped Topology

lemma leak (p : ℝ) : ∀ᶠ x : ℝ in atTop,
    2 * Real.exp (-1/10*x) ≤ 1/2 ∧
    2 * Real.exp (-1/10*x) ≤ Real.exp (-1/20*x) * x^(-p) := by
  have e := fun s : ℝ => (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s
    (1/20) (by norm_num)).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [e 0,e p,eventually_gt_atTop (0:ℝ)] with x hx h xp
  simp only [Real.rpow_zero,one_mul] at hx h
  constructor
  · have T : Real.exp (-1/10*x) ≤ Real.exp (-1/20*x) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [show -1/10*x = -1/20*x + -1/20*x by ring,Real.exp_add,
        Real.rpow_neg xp.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ = (2*(x^p * Real.exp (-(1/20)*x))) * Real.exp (-1/20*x) := by ring_nf
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

theorem Law.g_upper (L : Law f α c C N) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0 < k →
      g f k x ≤ A*k*x^(-(1+α)) := by
  obtain ⟨A,ha,H⟩ := L.local_upper
  let U := A*(1/2:ℝ)^(-(1+α))
  have up : 0<U := by unfold U; positivity
  have ap := L.apos
  refine ⟨U+1,by positivity,?_⟩
  filter_upwards [leak (1+α),eventually_gt_atTop (0:ℝ)] with x small xp
  intro k kp
  have h := L.window xp.le le_rfl (by positivity : 0≤U*k*x^(-(1+α))) k
  refine le_trans (h ?_).2 ?_
  · intro n lo _
    have hn : 0<n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
    unfold coeff
    split
    · refine ⟨conv_nn L.nn _ _,(H k n hn).trans ?_⟩
      calc
        _ ≤ A*k*((1/2:ℝ)*x)^(-(1+α)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
        _ = _ := by unfold U; rw [Real.mul_rpow (by norm_num) xp.le]; ring
    · exact ⟨le_rfl,by positivity⟩
  · rw [add_mul,one_mul,add_mul]
    apply add_le_add le_rfl
    apply small.2.trans
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (by linarith)).trans
      (by exact_mod_cast (show 1≤k by omega))) (by positivity)

theorem Law.g_lower (L : Law f α c C N) (B : ℝ) (bp : 0<B) :
    ∃ a D R : ℝ, 0 < a ∧ 0 < D ∧ 0 < R ∧ ∀ r : ℝ, R ≤ r → ∀ x : ℝ, r ≤ x →
      ∀ k : ℕ, 0 < k → (k:ℝ)*r^(1-α) ≤ B*x →
      a * Real.exp (-D*((k:ℝ)*r^(-α))) * k * x^(-(1+α)) ≤ g f k x := by
  obtain ⟨D,R,dp,rp,H⟩ := L.scale_lower (2*B) (by positivity)
  have ap := L.apos
  have cp := L.cp
  obtain ⟨T,hT⟩ := eventually_atTop.mp (leak (1+α))
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (sub_pos.mpr L.alt)).eventually
    (eventually_ge_atTop (4*B)))
  let a := c/4*(4:ℝ)^(-(1+α))
  have ha : 0<a := by unfold a; positivity
  refine ⟨a,D,max R (max T V),ha,dp,lt_max_of_lt_left rp,?_⟩
  intro r hr x rx k kp kr
  rw [max_le_iff,max_le_iff] at hr
  have rp' := rp.trans_le hr.1
  have xp := rp'.trans_le rx
  have small : 4*(k:ℝ) ≤ x := by
    have h : 4*B ≤ r^(1-α) := hV r hr.2.2
    apply le_of_mul_le_mul_left _ bp
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)]
  let A := a*Real.exp (-D*((k:ℝ)*r^(-α)))*k*x^(-(1+α))
  have pos : 0 < A := by unfold A; positivity
  have hwin (n : ℕ) (lo : x/2 ≤ (n:ℝ)) (hi : (n:ℝ)≤4*x) :
      2*A ≤ coeff f k n ∧ coeff f k n ≤ 1 := by
    have hn : 2*k ≤ n := by exact_mod_cast (show 2*(k:ℝ) ≤ n by linarith)
    rw [coeff,if_pos hn]
    refine ⟨?_,L.conv_le _ _⟩
    have bn : (k:ℝ)*r^(1-α) ≤ 2*B*n := kr.trans (by nlinarith)
    apply le_trans _ (H r hr.1 k n kp (by linarith) bn)
    have np : 0<(n:ℝ) := by linarith
    calc
      _ = c/2*Real.exp (-D*((k:ℝ)*r^(-α)))*k*(4*x)^(-(1+α)) := by
        unfold A a
        rw [Real.mul_rpow (by norm_num) xp.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos np hi (by linarith))
        (by positivity)
  have h := (L.window xp.le (by positivity) zero_le_one k hwin).1
  apply le_trans _ h
  have e := (hT x (hr.2.1.trans rx)).1
  change A ≤ _
  nlinarith
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- Uniform across the transition to every fixed multiple of x^α. -/
theorem Law.comparison (L : Law f α c C N) (B : ℝ) (bp : 0<B) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ B*x^α →
      a*k*x^(-(1+α)) ≤ g f k x ∧ g f k x ≤ A*k*x^(-(1+α)) := by
  obtain ⟨a,D,R,ha,hd,hr,h⟩ := L.g_lower B bp
  obtain ⟨A,hA,upper⟩ := L.g_upper
  refine ⟨a*Real.exp (-D*B),A,by positivity,hA,?_⟩
  filter_upwards [eventually_ge_atTop R,upper] with x hx u
  intro k kp kb
  have xp := hr.trans_le hx
  have ks : (k:ℝ)*x^(1-α) ≤ B*x := by
    apply (mul_le_mul_of_nonneg_right kb (by positivity : 0 ≤ x^(1-α))).trans
    rw [mul_assoc,← Real.rpow_add xp,show α+(1-α) = 1 by ring,Real.rpow_one]
  have bound : (k:ℝ)*x^(-α) ≤ B := by
    rw [Real.rpow_neg xp.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact kb
  refine ⟨le_trans ?_ (h x hx x le_rfl k kp ks),u k kp⟩
  have e := mul_le_mul_of_nonpos_left bound (neg_nonpos.mpr hd.le)
  gcongr

lemma first_nn {d : ℕ} {P : Lattice d → Lattice d → ℝ} (nn : ∀ z y, 0 ≤ P z y) :
    ∀ n : ℕ, 0 ≤ firstReturn P n := by
  have h (n : ℕ) (y : Lattice d) : 0 ≤ arrival P n y := by
    induction n generalizing y with
    | zero => simp only [arrival]; split <;> norm_num
    | succ n ih =>
      rw [arrival]
      apply tsum_nonneg
      intro z
      exact mul_nonneg (by split; exact ih _; exact le_rfl) (nn z y)
  rintro (_|n)
  · simp [firstReturn]
  · exact h (n+1) 0
end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- The loss in the exponentially weighted total mass at scale t. -/
lemma Law.tilt_bound (L : Law f α c C N) {t : ℝ} (ht : (N:ℝ) ≤ t) (n : ℕ) :
    ∑ j ∈ range (n+1), f j * Real.exp (-(j:ℝ)/t) ≤
      Real.exp (-(c*(2:ℝ)^(-(1+α))/2)*t^(-α)) := by
  have np := L.np
  have tp : 0<t := lt_of_lt_of_le (by positivity) ht
  have ap := L.apos
  have cp := L.cp
  let m := ⌊t⌋₊
  have hm : N ≤ m := Nat.le_floor ht
  have mp := np.trans_le hm
  let M := n+m+1
  have le : m+1≤M := by unfold M; omega
  let w (j : ℕ) := f j * Real.exp (-(j:ℝ)/t)
  have control : c*(2:ℝ)^(-(1+α))*t^(-α) ≤ c*(2:ℝ)^(-(1+α))*(m:ℝ)^(-α) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.floor_le tp.le) (by linarith)) (by positivity)
  have low : ∑ j ∈ range (m+1), w j ≤ ∑ j ∈ range (m+1), f j := by
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (L.nn j) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) tp.le))
  have high : ∑ j ∈ Ico (m+1) M, w j ≤ (∑ j ∈ Ico (m+1) M, f j) * (1/2) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have h : t ≤ (j:ℝ) := (Nat.lt_floor_add_one t).le.trans
      (by exact_mod_cast (mem_Ico.mp hj).1)
    apply mul_le_mul_of_nonneg_left _ (L.nn j)
    apply (Real.exp_le_exp.mpr (show -(j:ℝ)/t ≤ -1 from
      (div_le_iff₀ tp).mpr (by linarith))).trans
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_two]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=w)
    (range_mono (by unfold M; omega : n+1≤M))
    (fun j _ _ => mul_nonneg (L.nn j) (Real.exp_pos _).le))
  apply le_trans _ (Real.add_one_le_exp _)
  have total := L.prefix_mass M
  rw [←sum_range_add_sum_Ico _ le] at total ⊢
  linarith [L.missing hm]

lemma Law.tilt_power (L : Law f α c C N) {t : ℝ} (ht : (N:ℝ) ≤ t) (k n : ℕ) :
    ∑ u ∈ range (n+1), convolution f k u * Real.exp (-(u:ℝ)/t) ≤
      Real.exp (-(c*(2:ℝ)^(-(1+α))/2)*t^(-α))^k := by
  induction k generalizing n with
  | zero => simp [convolution]
  | succ k ih =>
    let q := Real.exp (-(c*(2:ℝ)^(-(1+α))/2)*t^(-α))
    have qp : 0<q := Real.exp_pos _
    have split (u j : ℕ) (h : j≤u) :
        Real.exp (-(u:ℝ)/t) = Real.exp (-(j:ℝ)/t) * Real.exp (-((u-j:ℕ):ℝ)/t) := by
      rw [←Real.exp_add,Nat.cast_sub h]
      congr 1
      ring
    calc
      _ = ∑ j ∈ range (n+1), (f j*Real.exp (-(j:ℝ)/t)) *
          ∑ v ∈ range (n-j+1), convolution f k v * Real.exp (-(v:ℝ)/t) := by
        simp only [convolution,mul_sum,sum_mul]
        rw [← triangle n (fun j v => f j*Real.exp (-(j:ℝ)/t) *
            (convolution f k v * Real.exp (-(v:ℝ)/t)))]
        refine sum_congr rfl (fun u _ => sum_congr rfl (fun j hj => ?_))
        rw [split u j (Nat.le_of_lt_succ (mem_range.mp hj))]
        ring
      _ ≤ ∑ j ∈ range (n+1), (f j*Real.exp (-(j:ℝ)/t)) * q^k := by
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (n-j))
          (mul_nonneg (L.nn j) (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [←sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (L.tilt_bound ht n) (by positivity)

theorem Law.block_mass (L : Law f α c C N) {t : ℝ} (ht : (N:ℝ) ≤ t) (k n : ℕ) :
    ∑ u ∈ range (n+1), convolution f k u ≤
      Real.exp ((n:ℝ)/t - c*(2:ℝ)^(-(1+α))/2*k*t^(-α)) := by
  have np := L.np
  have tp : 0<t := lt_of_lt_of_le (by positivity) ht
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(n:ℝ)/t))
  rw [sum_mul,←Real.exp_add]
  apply le_trans _ ((L.tilt_power ht k n).trans (le_of_eq (by rw [←Real.exp_nat_mul];congr 1;ring)))
  apply sum_le_sum
  intro j hj
  have jn : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg jn) tp.le)) (conv_nn L.nn _ _)
end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma split_blocks (f : ℕ → ℝ) (i j n : ℕ) :
    convolution f (i+j) n =
      ∑ u ∈ range (n+1), convolution f i u * convolution f j (n-u) := by
  induction i generalizing n with
  | zero => simp [convolution]
  | succ i ih =>
    rw [Nat.succ_add,convolution]
    simp only [ih,convolution,mul_sum,sum_mul]
    rw [←triangle n (fun a b => f a * (convolution f i b * convolution f j (n-a-b)))]
    refine sum_congr rfl fun u _ => sum_congr rfl fun a ha => ?_
    have au := Nat.le_of_lt_succ (mem_range.mp ha)
    rw [Nat.sub_sub,Nat.add_sub_of_le au,mul_assoc]

/-- One of the two blocks has to supply at least a quarter of x.
Use the local estimate there, and the tilted total mass on the other. -/
lemma two_blocks (nn : ∀ u, 0 ≤ f u) {i j n : ℕ} {x L E : ℝ}
    (lp : 0≤L) (hn : x/2 ≤ (n:ℝ))
    (hi : ∀ u : ℕ, x/4 ≤ (u:ℝ) → convolution f i u ≤ L)
    (hj : ∀ u : ℕ, x/4 ≤ (u:ℝ) → convolution f j u ≤ L)
    (mi : ∑ u ∈ range (n+1), convolution f i u ≤ E)
    (mj : ∑ u ∈ range (n+1), convolution f j u ≤ E) :
    convolution f (i+j) n ≤ 2*L*E := by
  have rev : ∑ u ∈ range (n+1), convolution f j (n-u) ≤ E := by
    simpa using (sum_range_reflect (convolution f j) (n+1)).le.trans mj
  rw [split_blocks]
  calc
    _ ≤ ∑ u ∈ range (n+1), (L*convolution f i u+L*convolution f j (n-u)) := by
      apply sum_le_sum
      intro u hu
      have un := Nat.le_of_lt_succ (mem_range.mp hu)
      by_cases h : x/4 ≤ (u:ℝ)
      · apply le_add_of_nonneg_of_le (mul_nonneg lp (conv_nn nn _ _))
        exact mul_le_mul_of_nonneg_right (hi u h) (conv_nn nn _ _)
      · have h' : x/4 ≤ ((n-u:ℕ):ℝ) := by rw [Nat.cast_sub un]; linarith
        apply le_add_of_le_of_nonneg _ (mul_nonneg lp (conv_nn nn _ _))
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (hj (n-u) h') (conv_nn nn _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,two_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left mi lp) (mul_le_mul_of_nonneg_left rev lp)

theorem Law.blocks (L : Law f α c C N) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ x t : ℝ, 0 < x → (N:ℝ) ≤ t →
      ∀ k n : ℕ, 2 ≤ k → x/2 ≤ n → (n:ℝ) ≤ 4*x →
      convolution f k n ≤ A*k*x^(-(1+α)) *
        Real.exp (4*x/t-b*(k:ℝ)*t^(-α)) := by
  obtain ⟨A,ha,H⟩ := L.local_upper
  have ap := L.apos
  have cp := L.cp
  let b := c*(2:ℝ)^(-(1+α))/2
  let V := A*(1/4:ℝ)^(-(1+α))
  have bp : 0 < b := by unfold b; positivity
  have vp : 0 < V := by unfold V; positivity
  refine ⟨2*V,b/3,by positivity,by positivity,?_⟩
  intro x t xp ht k n hk lo hi
  have np := L.np
  have tp : 0<t := lt_of_lt_of_le (by positivity) ht
  let D := V*k*x^(-(1+α))
  let E := Real.exp (4*x/t-b/3*(k:ℝ)*t^(-α))
  have large (i : ℕ) (ik : i≤k) (u : ℕ) (xu : x/4 ≤ (u:ℝ)) : convolution f i u ≤ D := by
    have up : 0<u := by exact_mod_cast (show 0 < (u:ℝ) by linarith)
    apply (H i u up).trans
    calc
      _ ≤ A*k*((1/4:ℝ)*x)^(-(1+α)) := by
        apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = D := by unfold D V; rw [Real.mul_rpow (by norm_num) xp.le]; ring
  have mass (i : ℕ) (ik : k≤3*i) : ∑ u ∈ range (n+1), convolution f i u ≤ E := by
    apply (L.block_mass ht i n).trans
    apply Real.exp_le_exp.mpr
    apply sub_le_sub (div_le_div_of_nonneg_right hi tp.le)
    have ki : (k:ℝ) ≤ 3*(i:ℝ) := by exact_mod_cast ik
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change b/3*(k:ℝ) ≤ b*i
    nlinarith
  have h := two_blocks L.nn (by unfold D; positivity : 0≤D) lo
    (large (k/2) (by omega)) (large (k-k/2) (by omega))
    (mass (k/2) (by omega)) (mass (k-k/2) (by omega))
  rw [Nat.add_sub_of_le (by omega : k/2 ≤ k)] at h
  exact h.trans (le_of_eq (by unfold D E;ring))
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417
open scoped Topology

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma balance {x r T b α : ℝ} {k : ℕ} (xp : 0 < x) (rp : 0 < r) (tp : 0 < T)
    (eq : (k:ℝ)*r^(1-α)=x) (choice : 5 ≤ b*T^(1-α)) :
    4*x/(T*r)-b*(k:ℝ)*(T*r)^(-α) ≤ -(1/T)*(x/r) := by
  have aux : (T*r)^(-α)*(T*r) = T^(1-α)*r^(1-α) := by
    rw [←Real.rpow_add_one (by positivity),show -α+1=1-α by ring,Real.mul_rpow tp.le rp.le]
  apply le_of_mul_le_mul_right _ (mul_pos tp rp)
  rw [sub_mul,div_mul_cancel₀ _ (mul_pos tp rp).ne',mul_assoc (b*(k:ℝ)),aux]
  have e : b*(k:ℝ)*(T^(1-α)*r^(1-α)) = (b*T^(1-α))*x := by rw [←eq];ring
  rw [e,show -(1/T)*(x/r)*(T*r) = -x by field_simp]
  nlinarith

/-- In the intermediate regime, the exponential scale is x/r, with
k r^(1-α)=x. Keep the local prefactor even at the lower edge. -/
theorem Law.intermediate (L : Law f α c C N) :
    ∃ a A d D R : ℝ, 0<a ∧ 0<A ∧ 0<d ∧ 0<D ∧ 1 ≤ R ∧
    ∀ r x : ℝ, R ≤ r → r ≤ x → ∀ k : ℕ, (k:ℝ)*r^(1-α) = x →
      a*k*x^(-(1+α)) * Real.exp (-D*(x/r)) ≤ g f k x ∧
      g f k x ≤ A*k*x^(-(1+α)) * Real.exp (-d*(x/r)) := by
  obtain ⟨a,D,R,ha,hd,hr,lower⟩ := L.g_lower 1 one_pos
  obtain ⟨A,b,hA,hb,upper⟩ := L.blocks
  have ap := L.apos
  have gap := sub_pos.mpr L.alt
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (20:ℝ)).and
    ((tendsto_rpow_atTop gap).eventually (eventually_ge_atTop (5/b)))).exists
  have tp : 0<T := by linarith
  have bt : 5 ≤ b*T^(1-α) := by rw [mul_comm]; exact (div_le_iff₀ hb).mp ht
  obtain ⟨S,hs⟩ := eventually_atTop.mp (leak (1+α))
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ap).eventually
    (eventually_ge_atTop (2:ℝ)))
  let Z := max 1 (max R (max (N:ℝ) (max S V)))
  refine ⟨a,A+1,1/T,D,Z,ha,by positivity,by positivity,hd,le_max_left _ _,?_⟩
  intro r x zr rx k eq
  simp only [Z,max_le_iff] at zr
  obtain ⟨one,rr,nr,sr,vr⟩ := zr
  have rp : 0<r := by linarith
  have xp := rp.trans_le rx
  have nt : (N:ℝ) ≤ T*r := nr.trans (le_mul_of_one_le_left rp.le (by linarith))
  have ke : (k:ℝ)*r^(-α) = x/r := by
    rw [←eq,show 1-α= -α+1 by ring,Real.rpow_add_one rp.ne']
    field_simp
  have kt : 2 ≤ k := by
    have h : 2 ≤ r^α := hV r vr
    have u : 1 ≤ (k:ℝ)*r^(-α) := ke.symm ▸ (one_le_div rp).mpr rx
    rw [Real.rpow_neg rp.le,←div_eq_mul_inv,one_le_div (by positivity)] at u
    exact_mod_cast h.trans u
  have kp : 0 < k := by omega
  constructor
  · have h := lower r rr x rx k kp (by rw [eq,one_mul])
    rw [ke] at h
    exact le_trans (le_of_eq (by ring)) h
  · let E := Real.exp (-(1/T)*(x/r))
    let W := A*k*x^(-(1+α))*E
    have ep : 0<E := Real.exp_pos _
    have wp : 0<W := by unfold W; positivity
    have window (n : ℕ) (lo : x/2 ≤ n) (hi : (n:ℝ) ≤ 4*x) :
        0 ≤ coeff f k n ∧ coeff f k n ≤ W := by
      unfold coeff
      split
      · exact ⟨conv_nn L.nn _ _,(upper x (T*r) xp nt k n kt lo hi).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (balance xp rp tp eq bt)) (by positivity))⟩
      · exact ⟨le_rfl,wp.le⟩
    apply (L.window xp.le le_rfl wp.le k window).2.trans
    have et : Real.exp (-1/20*x) ≤ E := by
      apply Real.exp_le_exp.mpr
      have u : x/r ≤ x := div_le_self xp.le one
      have v : 1/T ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith [mul_le_mul v u (by positivity) (by norm_num : (0:ℝ)≤1/20)]
    have cost : 2*Real.exp (-1/10*x) ≤ E*x^(-(1+α)) :=
      (hs x (sr.trans rx)).2.trans (mul_le_mul_of_nonneg_right et (by positivity))
    calc
      _ ≤ W + E*x^(-(1+α))*(k:ℝ) := add_le_add le_rfl (cost.trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤k by omega))))
      _ = _ := by unfold W E; ring
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417

noncomputable def rate (α x : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ) / x^α)^((1-α)⁻¹)

lemma rate_parameter {x α R : ℝ} (xp : 0<x) (alt : α<1) (rp : 0<R) (k : ℕ)
    (lo : x^α ≤ (k:ℝ)) (hi : (k:ℝ) ≤ (1/R^(1-α))*x) :
    ∃ r : ℝ, R ≤ r ∧ r ≤ x ∧ (k:ℝ)*r^(1-α)=x ∧ rate α x k = x/r := by
  have gap := sub_pos.mpr alt
  have kp : 0<(k:ℝ) := lt_of_lt_of_le (by positivity) lo
  let r := (x/(k:ℝ))^((1-α)⁻¹)
  have pr : 0<r := by unfold r; positivity
  have eq : r^(1-α) = x/(k:ℝ) := Real.rpow_inv_rpow (by positivity) gap.ne'
  have small : R^(1-α) ≤ x/(k:ℝ) := by
    rw [le_div_iff₀ kp,mul_comm]
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hi
    exact hi
  have big : x/(k:ℝ) ≤ x^(1-α) := by
    rw [Real.rpow_sub xp,Real.rpow_one]
    exact div_le_div_of_nonneg_left xp.le (by positivity) lo
  refine ⟨r,?_,?_,by rw [eq,mul_div_cancel₀ _ kp.ne'],?_⟩
  · simpa only [Real.rpow_rpow_inv rp.le gap.ne'] using
      Real.rpow_le_rpow (by positivity) small (inv_nonneg.mpr gap.le)
  · simpa only [Real.rpow_rpow_inv xp.le gap.ne'] using
      Real.rpow_le_rpow (by positivity) big (inv_nonneg.mpr gap.le)
  · have e : (x/r)^(1-α) = (k:ℝ)/x^α := by
      rw [Real.div_rpow xp.le pr.le,eq,Real.rpow_sub xp,Real.rpow_one]
      field_simp
    unfold rate
    rw [←e,Real.rpow_rpow_inv (by positivity) gap.ne']

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

/-- Two-sided bounds on the full sublinear range, and even up to η x.
The constants in the exponent need not agree. -/
theorem Law.profile (L : Law f α c C N) :
    ∃ a A d D η : ℝ, 0<a ∧ 0<A ∧ 0<d ∧ 0<D ∧ 0<η ∧
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0<k → (k:ℝ) ≤ η*x →
    a*k*x^(-(1+α)) * Real.exp (-D * rate α x k) ≤ g f k x ∧
    g f k x ≤ A*k*x^(-(1+α)) * Real.exp (-d * rate α x k) := by
  obtain ⟨a,A,d,D,R,pa,pA,pd,pD,r1,h⟩ := L.intermediate
  obtain ⟨u,U,pu,pU,small⟩ := L.comparison 1 one_pos
  have rp : 0<R := by linarith
  let b := min a u
  let B := max A (U*Real.exp d)
  have pb : 0<b := lt_min pa pu
  have pB : 0<B := lt_max_of_lt_left pA
  refine ⟨b,B,d,D,1/R^(1-α),pb,pB,pd,pD,by positivity,?_⟩
  filter_upwards [small,eventually_gt_atTop (0:ℝ)] with x hx xp
  intro k kp hi
  by_cases lo : x^α ≤ (k:ℝ)
  · obtain ⟨r,rr,rx,eq,rate_eq⟩ := rate_parameter xp L.alt rp k lo hi
    obtain ⟨lb,ub⟩ := h r x rr rx k eq
    rw [rate_eq]
    have bl : b ≤ a := min_le_left _ _
    have bu : A ≤ B := le_max_left _ _
    exact ⟨le_trans (by gcongr) lb,ub.trans (by gcongr)⟩
  · have v := (lt_of_not_ge lo).le
    obtain ⟨lb,ub⟩ := hx k kp (by rw [one_mul]; exact v)
    have q0 : 0 ≤ rate α x k := by unfold rate; positivity
    have q1 : rate α x k ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr v) (inv_nonneg.mpr (sub_nonneg.mpr L.alt.le))
    have bl : b ≤ u := min_le_right _ _
    have bu : U*Real.exp d ≤ B := le_max_right _ _
    constructor
    · apply le_trans _ lb
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) q0)))
      gcongr
    · apply ub.trans
      have e : U ≤ B * Real.exp (-d * rate α x k) := by
        calc
          _ = U*Real.exp d * Real.exp (-d) := by rw [mul_assoc,←Real.exp_add];simp
          _ ≤ _ := mul_le_mul bu (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le pB.le
      calc
        _ ≤ (B*Real.exp (-d*rate α x k))*k*x^(-(1+α)) := by gcongr
        _ = _ := by ring
end ReturnEst

namespace ReturnEst
open Finset hiding convolution
open Real OMA.S_mo_92417
variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma repeated (nn : ∀ i, 0≤f i) (j k : ℕ) : (f j)^k ≤ convolution f k (k*j) := by
  induction k with
  | zero => simp [convolution]
  | succ k ih =>
    rw [pow_succ',Nat.succ_mul,convolution]
    apply le_trans _ (single_le_sum
      (f:=fun u => f u*convolution f k (k*j+j-u))
      (fun u _ => mul_nonneg (nn _) (conv_nn nn _ _)) (mem_range.mpr (by omega : j<k*j+j+1)))
    rw [Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left ih (nn _)

lemma atom_lower {x : ℝ} (xp : 0<x) {n : ℕ} (np : 0<n) :
    Real.exp (-x - (n:ℝ)*Real.log (n/x)) ≤ atom x n := by
  have ns : 0<(n:ℝ) := by positivity
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by positivity),div_pow]
  unfold atom
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le_pow n

lemma Law.single (L : Law f α c C N) {x : ℝ} (xp : 0<x) {k j : ℕ}
    (kp : 0<k) (jl : 2≤j) (jp : 0<f j) :
    Real.exp (-x - ((j:ℝ)*Real.log j-Real.log (f j))*k -
        j*(k:ℝ)*Real.log (k/x)) ≤ g f k x := by
  have p : 0<j := by omega
  have j' : 0<(j:ℝ) := by positivity
  have h := L.mix xp.le k
  have entry : coeff f k (k*j)*atom x (k*j) ≤ g f k x := by
    rw [← h.tsum_eq]
    exact h.summable.le_tsum (k*j) (fun n _ => mul_nonneg (L.coeff_nn k n) (atom_nn xp.le n))
  rw [coeff,if_pos (show 2*k ≤ k*j by rw [mul_comm];gcongr)] at entry
  apply le_trans _ entry
  apply le_trans _ (mul_le_mul (repeated L.nn j k)
    (atom_lower xp (Nat.mul_pos kp p)) (Real.exp_pos _).le (conv_nn L.nn _ _))
  conv_rhs => lhs; rw [←Real.exp_log jp,←Real.exp_nat_mul]
  rw [←Real.exp_add,Nat.cast_mul,show (k:ℝ)*j/x = j*((k:ℝ)/x) by ring,
    Real.log_mul j'.ne' (by positivity)]
  exact le_of_eq (by congr 1;ring)

lemma Law.cutoff_tilt (L : Law f α c C N) {x s : ℝ} (xp : 0<x) (sp : 0 ≤ s) (k : ℕ) :
    g f k x ≤ Real.exp (x*(Real.exp s-1)-2*k*s) := by
  rw [sub_eq_add_neg,Real.exp_add]
  refine hasSum_le (fun n => ?_) (L.mix xp.le k)
    ((atom_tilt x s).mul_right (Real.exp (-(2*k*s))))
  by_cases h : 2*k ≤ n
  · have e : 2*(k:ℝ) ≤ n := by exact_mod_cast h
    rw [mul_right_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((L.coeff_le k n).trans
      (Real.one_le_exp_iff.mpr (by nlinarith))) (atom_nn xp.le n)
  · rw [coeff,if_neg h,zero_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (atom_nn xp.le n)) (Real.exp_pos _).le

lemma Law.far (L : Law f α c C N) {x : ℝ} (xp : 0<x) (k : ℕ) (large : 3*x ≤ (k:ℝ)) :
    g f k x ≤ Real.exp (-((k:ℝ)*Real.log (k/x))) := by
  have kp : 0<(k:ℝ) := by linarith
  have high : 1 ≤ Real.log ((k:ℝ)/x) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ xp]
    nlinarith [Real.exp_one_lt_three]
  apply (L.cutoff_tilt xp (s:=Real.log ((k:ℝ)/x)) (by linarith) k).trans
  rw [Real.exp_le_exp, Real.exp_log (by positivity),mul_sub,mul_div_cancel₀ _ xp.ne']
  nlinarith
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417

/-- Dimensionless cost. The two expressions agree at k=x. -/
noncomputable def cost (α x : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ) ≤ x then rate α x k else (k:ℝ)*(1+Real.log (k/x))

lemma cost_nn {x : ℝ} (xp : 0<x) (α : ℝ) (k : ℕ) : 0 ≤ cost α x k := by
  unfold cost
  split
  · unfold rate; positivity
  · next h =>
    have : 0 ≤ Real.log ((k:ℝ)/x) := Real.log_nonneg ((one_le_div xp).mpr (le_of_not_ge h))
    positivity

lemma rate_eq {α x : ℝ} (xp : 0<x) (alt : α<1) (k : ℕ) (kp : 0<k) :
    rate α x k = (k:ℝ)*((k:ℝ)/x)^(α/(1-α)) := by
  have gap := sub_pos.mpr alt
  have p : 0<(k:ℝ) := by positivity
  unfold rate
  rw [Real.div_rpow p.le (by positivity),Real.div_rpow p.le xp.le,
    ←Real.rpow_mul xp.le,←div_eq_mul_inv]
  have e : (1-α)⁻¹ = α/(1-α)+1 := by field_simp; ring
  rw [e, Real.rpow_add_one p.ne']
  ring

lemma cost_linear {α x η : ℝ} (xp : 0<x) (ap : 0<α) (alt : α<1) (ep : 0<η)
    (es : η ≤ 1) (k : ℕ) (kp : 0<k) (high : η*x ≤ (k:ℝ)) :
    η^(α/(1-α))*k ≤ cost α x k ∧ (k:ℝ)*Real.log (k/x) ≤ cost α x k := by
  have gap := sub_pos.mpr alt
  have kp' : 0<(k:ℝ) := by positivity
  unfold cost
  split
  · next low =>
    rw [rate_eq xp alt k kp,mul_comm (η^_)]
    have neg := Real.log_nonpos (by positivity : 0 ≤ (k:ℝ)/x) ((div_le_one xp).mpr low)
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ep.le
      ((le_div_iff₀ xp).mpr high) (by positivity)) kp'.le,
      (mul_nonpos_of_nonneg_of_nonpos kp'.le neg).trans (by positivity)⟩
  · next h =>
    have logp : 0 ≤ Real.log ((k:ℝ)/x) := Real.log_nonneg ((one_le_div xp).mpr (le_of_not_ge h))
    have small : η^(α/(1-α)) ≤ 1 := Real.rpow_le_one ep.le es (by positivity)
    constructor
    · rw [mul_comm (η^_)]
      exact mul_le_mul_of_nonneg_left (by linarith) kp'.le
    · exact mul_le_mul_of_nonneg_left (by linarith) kp'.le

lemma cost_middle {α x : ℝ} (xp : 0<x) (ap : 0<α) (alt : α<1) (k : ℕ)
    (kp : 0<k) (small : (k:ℝ) ≤ 3*x) : cost α x k ≤ 9*x := by
  have gap := sub_pos.mpr alt
  have kp' : 0<(k:ℝ) := by positivity
  unfold cost
  split
  · next low =>
    rw [rate_eq xp alt k kp]
    have h := Real.rpow_le_one (by positivity : 0 ≤ (k:ℝ)/x)
      ((div_le_one xp).mpr low) (by positivity : 0 ≤ α/(1-α))
    exact (mul_le_of_le_one_right kp'.le h).trans (by linarith)
  · have le := (div_le_iff₀ xp).mpr small
    have v := Real.log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/x)
    nlinarith

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

theorem Law.linear_lower (L : Law f α c C N) {η : ℝ} (ep : 0<η) (es : η≤1) :
    ∃ D : ℝ, 0<D ∧ ∀ x : ℝ, 1≤x → ∀ k : ℕ, 0<k → η*x ≤ (k:ℝ) →
    (k:ℝ)*x^(-(1+α))*Real.exp (-D*cost α x k) ≤ g f k x := by
  let j := N+2
  have hj : 2≤j := by unfold j; omega
  have np : 0<j := by omega
  have cp := L.cp
  have jp : 0<f j := lt_of_lt_of_le (by positivity) (L.lo j (by unfold j; omega))
  let J := (j:ℝ)*Real.log j-Real.log (f j)
  let b := η^(α/(1-α))
  let K := 1/η+|J|+1
  have bp : 0<b := by unfold b; positivity
  have pk : 0<K := by unfold K; positivity
  refine ⟨K/b+j,by positivity,?_⟩
  intro x x1 k kp high
  have xp : 0<x := by linarith
  have kp' : 0<(k:ℝ) := by positivity
  have ap := L.apos
  obtain ⟨lin,log⟩ := cost_linear xp ap L.alt ep es k kp high
  have first : K*(k:ℝ) ≤ K/b*cost α x k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lin (by positivity : 0 ≤ K/b))
    change K*(k:ℝ) ≤ K/b*(b*k)
    exact le_of_eq (by field_simp)
  have xk : x ≤ 1/η*k := by rw [one_div,inv_mul_eq_div,le_div_iff₀ ep];linarith
  have base : x+J*k+k ≤ K*(k:ℝ) := by
    unfold K
    linarith [mul_le_mul_of_nonneg_right (le_abs_self J) kp'.le]
  have pre : (k:ℝ)*x^(-(1+α)) ≤ Real.exp (k:ℝ) := by
    apply (mul_le_of_le_one_right kp'.le (Real.rpow_le_one_of_one_le_of_nonpos x1
      (by linarith : -(1+α)≤0))).trans
    linarith [Real.add_one_le_exp (k:ℝ)]
  apply le_trans _ (L.single xp kp hj jp)
  apply le_trans (mul_le_mul_of_nonneg_right pre (Real.exp_pos _).le)
  rw [←Real.exp_add,Real.exp_le_exp]
  change _ ≤ -x - J*k - _
  linarith [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α:=ℝ) j)]
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417

variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma Law.beyond (L : Law f α c C N) {x : ℝ} (xp : 0<x) {d : ℝ} (ds : d≤1/4)
    (k : ℕ) (large : 3*x ≤ (k:ℝ)) :
    g f k x ≤ Real.exp (-1/10*x)*Real.exp (-d*cost α x k) := by
  have kp : 0<(k:ℝ) := by linarith
  have high : 1 ≤ Real.log ((k:ℝ)/x) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ xp]
    nlinarith [Real.exp_one_lt_three]
  apply (L.far xp k large).trans
  rw [←Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right ds (cost_nn xp α k)
  rw [cost,if_neg (show ¬ (k:ℝ) ≤ x by linarith)] at h ⊢
  nlinarith

lemma linear_balance {b T α η x : ℝ} {k : ℕ} (xp : 0<x) (tp : 0<T) (bp : 0<b)
    (choice : 5 ≤ b*η*T^(1-α)) (high : η*x ≤ (k:ℝ)) :
    4*x/T-b*k*T^(-α) ≤ -(1/T)*x := by
  apply le_of_mul_le_mul_right _ tp
  rw [sub_mul,div_mul_cancel₀ _ tp.ne',mul_assoc (b*(k:ℝ)),←Real.rpow_add_one tp.ne',
    show -α+1=1-α by ring,show -(1/T)*x*T = -x by field_simp]
  linarith [mul_le_mul_of_nonneg_right choice xp.le,
    mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ b*T^(1-α))]

theorem Law.linear_upper (L : Law f α c C N) {η : ℝ} (ep : 0<η) :
    ∃ A d : ℝ, 0<A ∧ 0<d ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, η*x ≤ (k:ℝ) →
      g f k x ≤ A*k*x^(-(1+α))*Real.exp (-d*cost α x k) := by
  obtain ⟨A,b,hA,hb,upper⟩ := L.blocks
  have gap := sub_pos.mpr L.alt
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (max 20 (N:ℝ))).and
    ((tendsto_rpow_atTop gap).eventually (eventually_ge_atTop (5/(b*η))))).exists
  obtain ⟨t20,nt⟩ := max_le_iff.mp hT
  have tp : 0<T := by linarith
  have bt : 5 ≤ b*η*T^(1-α) := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ht
  let d := 1/(9*T)
  have dp : 0<d := by unfold d; positivity
  have ds : d ≤ 1/4 := (div_le_iff₀ (by positivity : 0<9*T)).mpr (by linarith)
  refine ⟨A+1,d,by positivity,dp,?_⟩
  filter_upwards [leak (1+α),eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2/η)] with x l xp large
  intro k high
  have kt : 2 ≤ k := by
    have e := (div_le_iff₀ ep).mp large
    exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have kp : 0<k := by omega
  have one : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have absorb : 2*Real.exp (-1/10*x) ≤ x^(-(1+α)) :=
    l.2.trans (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
  by_cases far : 3*x ≤ (k:ℝ)
  · apply (L.beyond xp ds k far).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith : 1≤A+1) one))
    linarith [Real.exp_pos (-1/10*x)]
  have mid := cost_middle xp L.apos L.alt k kp (le_of_not_ge far)
  let E := Real.exp (-d*cost α x k)
  have e : Real.exp (-(1/T)*x) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left mid dp.le
    rw [show d*(9*x) = 1/T*x by unfold d; field_simp] at h
    linarith
  have le : Real.exp (-1/20*x) ≤ E := by
    apply le_trans _ e
    apply Real.exp_le_exp.mpr
    have h : 1/T ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) t20
    nlinarith
  have wp : 0<E := Real.exp_pos _
  have win (n : ℕ) (lo : x/2 ≤ n) (hi : (n:ℝ) ≤ 4*x) :
      0 ≤ coeff f k n ∧ coeff f k n ≤ A*k*x^(-(1+α))*E := by
    refine ⟨L.coeff_nn k n,?_⟩
    unfold coeff
    split
    · exact (upper x T xp nt k n kt lo hi).trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (linear_balance xp tp hb bt high)).trans e) (by positivity))
    · positivity
  apply (L.window xp.le le_rfl (by positivity) k win).2.trans
  have loss : 2*Real.exp (-1/10*x) ≤ E*x^(-(1+α))*(k:ℝ) :=
    l.2.trans ((mul_le_mul_of_nonneg_right le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) one))
  exact (add_le_add le_rfl loss).trans (le_of_eq (by unfold E;ring))
end ReturnEst

namespace ReturnEst
open Real Filter OMA.S_mo_92417
variable {f : ℕ → ℝ} {α c C : ℝ} {N : ℕ}

lemma relax {a A d D a' A' d' D' r t y : ℝ} (la : a' ≤ a) (ua : A ≤ A')
    (ld : d' ≤ d) (ud : D ≤ D') (pa : 0≤a) (pA : 0≤A') (pr : 0≤r) (pt : 0≤t)
    (h : a*t*Real.exp (-D*r) ≤ y ∧ y ≤ A*t*Real.exp (-d*r)) :
    a'*t*Real.exp (-D'*r) ≤ y ∧ y ≤ A'*t*Real.exp (-d'*r) := by
  constructor
  · apply le_trans _ h.1
    exact mul_le_mul (mul_le_mul_of_nonneg_right la pt) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ud) pr)) (Real.exp_pos _).le (mul_nonneg pa pt)
  · apply h.2.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right ua pt) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ld) pr)) (Real.exp_pos _).le (mul_nonneg pA pt)

/-- One pair of estimates uniform over all positive integer orders. -/
theorem Law.all_orders (L : Law f α c C N) :
    ∃ a A d D : ℝ, 0<a ∧ 0<A ∧ 0<d ∧ 0<D ∧
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0<k →
      a*k*x^(-(1+α))*Real.exp (-D*cost α x k) ≤ g f k x ∧
      g f k x ≤ A*k*x^(-(1+α))*Real.exp (-d*cost α x k) := by
  obtain ⟨a,A,d,D,η,pa,pA,pd,pD,pe,h⟩ := L.profile
  let ε := min η 1
  have ep : 0<ε := lt_min pe one_pos
  have es : ε ≤ 1 := min_le_right _ _
  obtain ⟨K,pK,low⟩ := L.linear_lower ep es
  obtain ⟨B,b,pB,pb,high⟩ := L.linear_upper ep
  have big : 0 < max A B := lt_max_of_lt_left pA
  refine ⟨min a 1,max A B,min d b,max D K,lt_min pa one_pos,big,
    lt_min pd pb,lt_max_of_lt_left pD,?_⟩
  filter_upwards [h,high,eventually_ge_atTop (1:ℝ)] with x u v x1
  intro k kp
  have xp : 0<x := by linarith
  have tp : 0 ≤ (k:ℝ)*x^(-(1+α)) := by positivity
  have cp := cost_nn xp α k
  rw [mul_assoc (min a 1),mul_assoc (max A B)]
  rcases le_total (k:ℝ) (ε*x) with small | large
  · have kx := small.trans (mul_le_of_le_one_left xp.le es)
    have ke := small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)
    apply relax (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
      pa.le big.le cp tp
    rw [cost,if_pos kx,←mul_assoc,←mul_assoc A]
    exact u k kp ke
  · apply relax (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      zero_le_one big.le cp tp
    rw [one_mul,←mul_assoc B]
    exact ⟨low x x1 k kp large,v k large⟩

/-- Normalize with the very same cutoff convention at order one. -/
theorem Law.weighted_ratio (L : Law f α c C N) :
    ∃ a A d D : ℝ, 0<a ∧ 0<A ∧ 0<d ∧ 0<D ∧
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 0<k →
      a*k*g f 1 x*Real.exp (-D*cost α x k) ≤ g f k x ∧
      g f k x ≤ A*k*g f 1 x*Real.exp (-d*cost α x k) := by
  obtain ⟨a,A,d,D,pa,pA,pd,pD,h⟩ := L.all_orders
  obtain ⟨u,U,pu,pU,h1⟩ := L.comparison 1 one_pos
  refine ⟨a/U,A/u,d,D,by positivity,by positivity,pd,pD,?_⟩
  filter_upwards [h,h1,eventually_ge_atTop (1:ℝ)] with x H H1 x1
  have one := H1 1 one_pos (by simpa using Real.one_le_rpow x1 L.apos.le)
  rw [Nat.cast_one,mul_one,mul_one] at one
  intro k kp
  obtain ⟨lo,hi⟩ := H k kp
  constructor
  · apply le_trans _ lo
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply le_trans (mul_le_mul_of_nonneg_left one.2 (by positivity : 0≤a/U*k))
    exact le_of_eq (by field_simp)
  · apply hi.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply le_trans _ (mul_le_mul_of_nonneg_left one.1 (by positivity : 0≤A/u*k))
    exact le_of_eq (by field_simp)

theorem Law.ratio_from_all (L : Law f α c C N) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∃ X : ℝ, 0 < X ∧ ∀ x ≥ X, ∀ k : ℕ, 0 < k → (k:ℝ) < x^α →
      a*k*g f 1 x ≤ g f k x ∧ g f k x ≤ A*k*g f 1 x := by
  obtain ⟨a,A,d,D,pa,pA,pd,pD,h⟩ := L.weighted_ratio
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  refine ⟨a*Real.exp (-D),A,by positivity,pA,max 1 X,lt_max_of_lt_left one_pos,?_⟩
  intro x hx k kp kb
  obtain ⟨x1,xx⟩ := max_le_iff.mp hx
  have xp : 0<x := by linarith
  have kx := kb.le.trans (Real.rpow_le_self_of_one_le x1 L.alt.le)
  have r : cost α x k ≤ 1 := by
    rw [cost,if_pos kx]
    exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr kb.le)
      (inv_nonneg.mpr (sub_nonneg.mpr L.alt.le))
  have nn : 0 ≤ g f 1 x := (L.mix xp.le 1).nonneg (fun n =>
    mul_nonneg (L.coeff_nn 1 n) (atom_nn xp.le n))
  obtain ⟨lo,hi⟩ := hX x xx k kp
  constructor
  · apply le_trans _ lo
    rw [show a*Real.exp (-D)*k*g f 1 x = a*k*g f 1 x*Real.exp (-D) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  · exact hi.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (cost_nn xp α k))))
end ReturnEst

theorem OMA.solution : type_of% @OMA.S_mo_92417.main := by
  intro d _ P nn _ α ap alt prob tail
  obtain ⟨c,C,N,L⟩ := ReturnEst.norm_law (ReturnEst.first_nn nn) prob ap alt tail
  exact L.ratio_from_all
