import OMAStatements.S_mo_224253
import Mathlib

-- Source: https://mathoverflow.net/questions/224253
-- Credit: @koganei, @tewald2024, @gabrielmontufar, @balacccpbule-ux

/-!
# Local mass for two-dimensional partitions into odd vectors

Exact finite Fourier extraction, uniform control of both Euler cutoffs,
a centered Gaussian limit with covariance C times the matrix [[2,1],[1,2]],
and a global first-mode bound give the local limit. Two parity peaks contribute.
The normalizing integral and a positive local mass constant are identified.
-/

/-!
# A saddle-point reduction for partitions into odd vectors

Use the real-axis Euler logarithm and the normalized diagonal coefficient.
The leading singularity of the Euler logarithm is proved below in every
positive dimension. The two finer estimates in dimension two account
separately for the powers 1/36 and 4/3 in the final exponent 49/36.

The choice of saddle and the predicted exponents follow the outline by
@tewald2024 in the problem brief.
-/

namespace OMA.R_mo_224253_R1

open Filter OMA.S_mo_224253
open scoped Topology

private theorem weight_summable {r : ℕ} (hr : 0 < r) :
    let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
    Summable (weight r) := by
  intro weight
  change Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (r + 1))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (show 1 < r + 1 by omega))

theorem coefficient_pos {r : ℕ} (hr : 0 < r) : 0 < coefficient r := by
  let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
  have h := (weight_summable hr).le_tsum 0 (fun i _ => by dsimp [weight]; positivity)
  change weight r 0 ≤ ∑' k, weight r k at h
  have h0 : weight r 0 = 1 := by simp [weight]
  unfold coefficient
  apply div_pos _ (by positivity)
  change 0 < ∑' k, weight r k
  linarith

private theorem damping_tendsto :
    Tendsto (fun x : ℝ => x / Real.sinh x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using h.inv₀ (by norm_num)

theorem eulerLog_leading {r : ℕ} (hr : 0 < r) :
    let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
    Tendsto (fun t : ℝ => t ^ r * eulerLog r t) (𝓝[>] 0) (𝓝 (coefficient r)) := by
  intro eulerLog
  let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
  let f (t : ℝ) (k : ℕ) := weight r k *
    ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ r
  have hterm (k : ℕ) : Tendsto (fun t => f t k) (𝓝[>] 0) (𝓝 (weight r k)) := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hm : Tendsto (fun t : ℝ => ((k : ℝ) + 1) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul
          (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos hk ht
    simpa [f, Function.comp_def] using
      (tendsto_const_nhds (x := weight r k)).mul ((damping_tendsto.comp hm).pow r)
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ‖f t k‖ ≤ weight r k := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hs := Real.sinh_pos_iff.mpr hx
    have hd := (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr hx.le)
    have hw : 0 ≤ weight r k := by dsimp [weight]; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (pow_nonneg (div_nonneg hx.le hs.le) _))]
    exact mul_le_of_le_one_right hw (pow_le_one₀ (div_nonneg hx.le hs.le) hd)
  have h := tendsto_tsum_of_dominated_convergence (weight_summable hr) hterm hb
  have scaled := h.div_const ((2 : ℝ) ^ r)
  apply scaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (∑' k, f t k) / 2 ^ r = t ^ r * eulerLog r t
  dsimp only [eulerLog]
  rw [← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro k
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sinh (((k : ℝ) + 1) * t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  dsimp [f, weight]
  rw [div_pow, mul_pow, mul_pow, pow_succ]
  field_simp

private theorem amplitude_pos {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    0 < amplitude r := by
  intro amplitude
  exact Real.rpow_pos_of_pos (coefficient_pos hr) _

private theorem amplitude_succ {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    amplitude r ^ (r + 1) = coefficient r := by
  intro amplitude
  unfold amplitude
  rw [← Real.rpow_mul_natCast (coefficient_pos hr).le, Nat.cast_add, Nat.cast_one]
  have he : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by
    field_simp
  rw [he, Real.rpow_one]

private theorem temperature_tendsto {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
    Tendsto (temperature r) atTop (𝓝[>] 0) := by
  intro amplitude temperature
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_rpow_atTop (show 0 < 1 / ((r : ℝ) + 1) by positivity)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun n : ℕ => amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))) atTop (𝓝 0)
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_const_nhds (x := amplitude r)).mul h.inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem saddle_leading {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
    let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
    let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
    Tendsto (fun n => eulerLog r (temperature r n) / scale r n) atTop (𝓝 (amplitude r)) := by
  intro amplitude scale temperature eulerLog
  have h := ((eulerLog_leading hr).comp (temperature_tendsto hr)).div_const (amplitude r ^ r)
  have ha : 0 < amplitude r := amplitude_pos hr
  have hc : coefficient r / amplitude r ^ r = amplitude r := by
    have hp : amplitude r ^ (r + 1) = coefficient r := amplitude_succ hr
    rw [← hp, pow_succ]
    field_simp
  rw [hc] at h
  apply h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 / ((r : ℝ) + 1)) * (r : ℝ) = (r : ℝ) / (r + 1) := by ring
  change (temperature r n ^ r * eulerLog r (temperature r n)) / amplitude r ^ r =
    eulerLog r (temperature r n) / scale r n
  dsimp only [temperature, scale]
  rw [div_pow, ← Real.rpow_mul_natCast hn'.le, he]
  field_simp

/-- The logarithmic cost of extracting the exact diagonal coefficient at the
saddle is negligible on the leading scale. -/
def H1 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∀ r : ℕ, 0 < r →
  Tendsto (fun n => (Real.log (diagonalCount r n : ℝ) -
      (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n)
    atTop (𝓝 0)

/-- The finite part of the two-dimensional Euler logarithm exists after
removing its leading and logarithmic terms. -/
def H2 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∃ b : ℝ, Tendsto (fun n => eulerLog 2 (temperature 2 n) -
    amplitude 2 * scale 2 n + Real.log (n : ℝ) / 36) atTop (𝓝 b)

/-- A two-dimensional local limit at the saddle with its lattice factor
absorbed into the positive constant. -/
def H3 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∃ m : ℝ, 0 < m ∧ Tendsto (fun n =>
    (diagonalCount 2 n : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) *
    Real.exp (-eulerLog 2 (temperature 2 n) - 2 * amplitude 2 * scale 2 n))
    atTop (𝓝 m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_224253.main := by
  intro hl hf hm
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  constructor
  · intro r hr
    have h := ((hl r hr).add (saddle_leading hr)).add_const ((r : ℝ) * amplitude r)
    have c : (0 : ℝ) + amplitude r + (r : ℝ) * amplitude r = (r + 1 : ℝ) * amplitude r := by ring
    rw [c] at h
    apply h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hw : 0 < scale r n := Real.rpow_pos_of_pos hn' _
    change (_ - _ - _) / scale r n + _ / scale r n + _ = _ / scale r n
    field_simp
    ring
  · obtain ⟨b, hb⟩ := hf
    obtain ⟨m, hpos, hm⟩ := hm
    refine ⟨m * Real.exp b, mul_pos hpos (Real.exp_pos _), ?_⟩
    apply (hm.mul (Real.continuous_exp.continuousAt.tendsto.comp hb)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : amplitude 2 = coefficient 2 ^ (1 / 3 : ℝ) := by norm_num [amplitude]
    have hw : scale 2 n = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num [scale]
    rw [← ha, ← hw]
    change (diagonalCount 2 n : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) *
      Real.exp (-eulerLog 2 (temperature 2 n) - 2 * amplitude 2 * scale 2 n) *
      Real.exp (eulerLog 2 (temperature 2 n) - amplitude 2 * scale 2 n + Real.log (n : ℝ) / 36) =
      (diagonalCount 2 n : ℝ) / ((n : ℝ) ^ (-(49 : ℝ) / 36) *
        Real.exp (3 * amplitude 2 * scale 2 n))
    rw [Real.rpow_def_of_pos hn' (4 / 3), Real.rpow_def_of_pos hn' (-49 / 36), ← Real.exp_add,
      div_eq_mul_inv (diagonalCount 2 n : ℝ), ← Real.exp_neg]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring

end OMA.R_mo_224253_R1

-- Source: https://mathoverflow.net/questions/224253
-- Credit: @koganei, @balacccpbule-ux, @tewald2024, @gabrielmontufar

/-!
# Logarithmic growth for partitions into positive odd vectors

The proof establishes the first estimate in Binzhou Xia's question as formalized
by the project. It also discharges H1 of the saddle-point reduction in PR 180486.
Bounded geometric multiplicities give a finite partition function for arbitrary
positive coordinate prices. Its limiting logarithm controls the mass of nearby
coordinate totals. Within each fiber at those totals, one or two odd parts
complete the partition to the exact diagonal.
-/

namespace OddDiagonal
open Finset
abbrev Vec (r : ℕ) := Fin r → ℕ
abbrev V (r n : ℕ) := Fin r → Fin n
abbrev Cfg (r n : ℕ) := V r n → Fin (n+1)

def val {r n : ℕ} (v : V r n) : Vec r := fun i => 2*(v i).val+1
def total {r n : ℕ} (w : Cfg r n) (i : Fin r) := ∑ v,(w v).val*val v i
def numParts {r n : ℕ} (w : Cfg r n) := ∑ v,(w v).val
def emit {r n : ℕ} (w : Cfg r n) : Multiset (Vec r) :=
  ∑ v,Multiset.replicate (w v).val (val v)
def actual {r : ℕ} (m : Multiset (Vec r)) (i : Fin r) := (m.map (fun v => v i)).sum
def isOdd {r : ℕ} (m : Multiset (Vec r)) := ∀ v∈m,∀ i,Odd (v i)
abbrev Dia (r n : ℕ) := {m : Multiset (Vec r) // isOdd m ∧ ∀ i,actual m i=n}

lemma val_inj {r n : ℕ} : Function.Injective (val (r:=r) (n:=n)) := by
  intro v w h;funext i;apply Fin.ext;have h' := congrFun h i;unfold val at h';omega

def countHom {α : Type*} [DecidableEq α] (a : α) : Multiset α →+ ℕ := {toFun:=Multiset.count a,map_zero':=by simp,map_add':=by intros;simp}
def coordHom {r : ℕ} (i : Fin r) : Multiset (Vec r) →+ ℕ where
  toFun m := actual m i
  map_zero' := by simp [actual]
  map_add' m n := by simp [actual]

lemma actual_emit {r n : ℕ} (w : Cfg r n) (i : Fin r) : actual (emit w) i=total w i := by
  change coordHom i (∑ v,_) = _
  rw [map_sum]
  simp [coordHom,actual,total]

lemma emit_count {r n : ℕ} (w : Cfg r n) (v : V r n) :
    (emit w).count (val v)=(w v).val := by
  classical
  change countHom (val v) (∑ q : V r n,Multiset.replicate (w q).val (val q)) = _
  rw [map_sum]
  simp [countHom,Multiset.count_replicate,val_inj.eq_iff]

lemma emit_inj {r n : ℕ} : Function.Injective (emit (r:=r) (n:=n)) := by
  intro u v e;funext a;apply Fin.ext
  rw [←emit_count u a,e,emit_count]

lemma emit_odd {r n : ℕ} (w : Cfg r n) : isOdd (emit w) := by
  intro v hv i
  unfold emit at hv
  have f (S : Finset (V r n)) :
      ∀ b∈ ∑ a∈S,Multiset.replicate (w a).val (val a), ∃ a : V r n, b=val a := by
    classical induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      intro b hb
      rw [sum_insert ha,Multiset.mem_add] at hb
      rcases hb with h|h
      · exact ⟨a,(Multiset.eq_of_mem_replicate h)⟩
      · exact ih b h
  obtain ⟨a,ha⟩ := f univ v hv
  exact ⟨(a i).val,by rw [ha];rfl⟩

lemma parity {r n : ℕ} (w : Cfg r n) (i : Fin r) : total w i%2=numParts w%2 := by
  have e : total w i=2*(∑ v,(w v).val*(v i).val)+numParts w := by
    simp only [total,numParts,val,mul_add,mul_one,sum_add_distrib,mul_sum,mul_assoc,mul_comm]
  omega

lemma member_size {r : ℕ} {m : Multiset (Vec r)} {v : Vec r} (h : v∈m) (i : Fin r) : v i ≤ actual m i := by
  obtain ⟨b,e⟩ := Multiset.exists_cons_of_mem h
  rw [e];simp [actual]

lemma parts_le {r : ℕ} (m : Multiset (Vec r)) (h : isOdd m) (i : Fin r) : m.card≤actual m i := by
  induction m using Multiset.induction_on with
  | empty => simp [actual]
  | cons a m ih =>
    have ax := h a (by simp) i
    have tail := ih (fun b hb => h b (by simp [hb]))
    simp only [actual,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at *
    obtain ⟨z,hz⟩ := ax;omega

lemma exists_val {r n : ℕ} (m : Dia r n) {x : Vec r} (hx : x∈m.val) :
    ∃ v : V r n, val v=x := by
  choose z hz using m.property.1 x hx
  have bound (i : Fin r) : z i<n := by
    have e := member_size hx i;rw [m.property.2] at e
    have := hz i;omega
  exact ⟨fun i => ⟨z i,bound i⟩,funext (fun i => (hz i).symm)⟩

noncomputable def record {r n : ℕ} (hr : 0<r) (m : Dia r n) : Cfg r n := by
  classical exact fun v => ⟨m.val.count (val v),by
    have h := parts_le m.val m.property.1 (⟨0,hr⟩ : Fin r)
    rw [m.property.2] at h
    exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans h)⟩

lemma record_inj {r n : ℕ} (hr : 0<r) : Function.Injective (record (n:=n) hr) := by
  classical
  intro a b h;apply Subtype.ext;apply Multiset.ext.mpr
  intro x
  by_cases hx : ∃ v : V r n,val v=x
  · obtain ⟨v,rfl⟩ := hx;exact congrArg Fin.val (congrFun h v)
  · have na : x∉a.val := fun h => hx (exists_val a h)
    have nb : x∉b.val := fun h => hx (exists_val b h)
    simp [Multiset.count_eq_zero.mpr na,Multiset.count_eq_zero.mpr nb]

lemma restored {r n : ℕ} (hr : 0<r) (m : Dia r n) : emit (record hr m)=m.val := by
  classical
  apply Multiset.ext.mpr;intro x
  by_cases h : ∃ v : V r n,val v=x
  · obtain ⟨v,rfl⟩ := h;rw [emit_count];rfl
  · have f : countHom x (emit (record hr m))=0 := by
      unfold emit;rw [map_sum]
      apply sum_eq_zero;intro a _;simp [countHom,Multiset.count_replicate,show val a≠x from fun H => h ⟨a,H⟩]
    exact f.trans (Multiset.count_eq_zero.mpr (fun h' => h (exists_val m h'))).symm

lemma total_record {r n : ℕ} (hr : 0<r) (m : Dia r n) (i : Fin r) : total (record hr m) i=n := by
  rw [←actual_emit,restored,m.property.2]

lemma diagonal_equiv {r n : ℕ} (hr : 0<r) :
    Nonempty (Dia r n ≃ {w : Cfg r n // ∀ i,total w i=n}) := by
  exact ⟨{ toFun:=fun m => ⟨record hr m,total_record hr m⟩,
           invFun:=fun w => ⟨emit w.val,emit_odd w.val,fun i => (actual_emit w.val i).trans (w.property i)⟩,
           left_inv:=fun m => Subtype.ext (restored hr m),
           right_inv:=fun w => Subtype.ext (emit_inj (restored hr _)) }⟩
end OddDiagonal

namespace OddDiagonal
open Finset OMA.S_mo_224253
noncomputable def pad {r : ℕ} (j : Fin r) (n : ℕ) (a : Vec r) : Multiset (Vec r) :=
  if (n-a j)%2=1 then {fun i => n-a i} else
    ((fun _ => 1) ::ₘ {fun i => n-a i-1})

lemma pad_ok {r n : ℕ} (j : Fin r) (a : Vec r)
    (small : ∀ i,a i+2≤n) (same : ∀ i,a i%2=a j%2) :
    isOdd (pad j n a) ∧ ∀ i,actual (pad j n a) i=n-a i := by
  have equal (i : Fin r) : (n-a i)%2=(n-a j)%2 := by
    have := small i;have := small j;have := same i;omega
  by_cases h : (n-a j)%2=1
  · rw [pad,if_pos h];constructor
    · intro v hv i
      simpa only [Multiset.mem_singleton.mp hv,Nat.odd_iff] using (equal i).trans h
    · intro i;simp [actual]
  · rw [pad,if_neg h];constructor
    · intro v hv i
      rcases Multiset.mem_cons.mp hv with e|e
      · subst v;exact odd_one
      · rw [Multiset.mem_singleton.mp e,Nat.odd_iff];change (n-a i-1)%2=1;have := equal i;have := small i;omega
    · intro i;simp only [actual,Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton]
      have := small i;omega

/-- Each fixed vector of nearby coordinate totals injects into the exact
diagonal by the same addition of one or two odd parts. -/
theorem near_bound {r n : ℕ} (hr : 0<r) (S : Finset (Cfg r n))
    (small : ∀ w∈S,∀ i,total w i+2≤n) :
    S.card ≤ (n+1)^r *diagonalCount r n := by
  classical
  let j : Fin r := ⟨0,hr⟩
  let a : S → Fin r → Fin (n+1) := fun w i => ⟨total w.val i,by have := small w.val w.property i;omega⟩
  have p (w : S) := pad_ok j (total w.val) (small w.val w.property)
    (fun i => (parity w.val i).trans (parity w.val j).symm)
  let b : S → Dia r n := fun w => ⟨emit w.val+pad j n (total w.val),by
    constructor
    · intro x h;rcases Multiset.mem_add.mp h with h|h
      · exact emit_odd w.val x h
      · exact (p w).1 x h
    · intro i
      change coordHom i (_+_)=n
      rw [map_add]
      change actual (emit w.val) i+actual (pad j n (total w.val)) i=n
      rw [actual_emit,(p w).2 i]
      have := small w.val w.property i;omega⟩
  have inject : Function.Injective (fun w : S => (a w,b w)) := by
    intro x y h
    have R : total x.val=total y.val := by
      funext i;exact congrArg Fin.val (congrFun (congrArg Prod.fst h) i)
    have e := congrArg Subtype.val (congrArg Prod.snd h)
    change emit x.val+pad j n (total x.val)=emit y.val+pad j n (total y.val) at e
    rw [R] at e;exact Subtype.ext (emit_inj (add_right_cancel e))
  let : Finite (Dia r n) := Finite.of_injective _ (record_inj hr)
  have H := Nat.card_le_card_of_injective (fun w : S => (a w,b w)) inject
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe,
      Nat.card_eq_fintype_card (α:=Fin r → Fin (n+1)),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at H
  exact H

theorem diag_card {r n : ℕ} (hr : 0<r) :
    (univ.filter (fun w : Cfg r n => ∀ i,total w i=n)).card=diagonalCount r n := by
  classical
  have eq := Nat.card_congr (diagonal_equiv (n:=n) hr).some
  have tf : Nat.card {w : Cfg r n // ∀ i,total w i=n} =
      (univ.filter (fun w : Cfg r n => ∀ i,total w i=n)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  exact (eq.trans tf).symm
end OddDiagonal

namespace OddDiagonal
open Real Finset
variable {r n : ℕ}

def price (a : Fin r → ℝ) (v : V r n) := ∑ i,a i*(val v i:ℝ)
def energy (a : Fin r → ℝ) (w : Cfg r n) := ∑ i,a i*(total w i:ℝ)
noncomputable def weight (t : ℝ) (a : Fin r → ℝ) (w : Cfg r n) := exp (-t*energy a w)
noncomputable def Z (n : ℕ) (t : ℝ) (a : Fin r → ℝ) := ∑ w : Cfg r n,weight t a w
noncomputable def geom (N : ℕ) (x : ℝ) := ∑ j : Fin N,exp (-(j:ℝ)*x)
noncomputable def odds (N : ℕ) (x : ℝ) := ∑ j : Fin N,exp (-((2*(j:ℝ)+1)*x))
noncomputable def box (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :=
  ∏ i,odds n (((k:ℝ)+1)*t*a i)

lemma energy_sum (a : Fin r → ℝ) (w : Cfg r n) :
    energy a w=∑ v : V r n,(w v:ℝ)*price a v := by
  unfold energy price total
  push_cast
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;ring

lemma prod_Z (t : ℝ) (a : Fin r → ℝ) :
    Z n t a=∏ v : V r n, geom (n+1) (t*price a v) := by
  unfold Z geom
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro w _
  simp only [weight,energy_sum,mul_sum,Real.exp_sum]
  apply prod_congr rfl;intro v _;congr 1;ring

lemma price_pos (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (v : V r n) : 0<price a v := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (ha i) (by dsimp [val];positivity)) univ_nonempty

lemma geom_pos (N : ℕ) (h : 0<N) (x : ℝ) : 0<geom N x := by
  let : Nonempty (Fin N) := ⟨⟨0,h⟩⟩
  exact Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma geom_closed (N : ℕ) {x : ℝ} (hx : 0<x) :
    geom N x=(1-exp (-(N:ℝ)*x))/(1-exp (-x)) := by
  have h : exp (-x)≠1 := ne_of_lt (by rw [←exp_zero];apply exp_lt_exp.mpr;linarith)
  have e (j : ℕ) : exp (-(j:ℝ)*x)=exp (-x)^j := by rw [←exp_nat_mul];congr 1;ring
  unfold geom
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq h,←e]
  rw [←neg_div_neg_eq];simp only [neg_sub]

lemma odds_closed (N : ℕ) {x : ℝ} (hx : 0<x) :
    odds N x=(1-exp (-(2*(N:ℝ)*x)))/(2*sinh x) := by
  have h2 : 1-exp (-(2*x))≠0 := ne_of_gt (sub_pos.mpr (by rw [←exp_zero];apply exp_lt_exp.mpr;linarith))
  have hx' : exp x≠0 := (exp_pos _).ne'
  have hs : sinh x≠0 := (sinh_pos_iff.mpr hx).ne'
  have split (j : Fin N) : exp (-((2*(j:ℝ)+1)*x))=exp (-x)*exp (-(j:ℝ)*(2*x)) := by
    rw [←exp_add];congr 1;ring
  simp only [odds,split,←mul_sum]
  change exp (-x)*geom N (2*x)=_
  rw [geom_closed N (by positivity),show -(N:ℝ)*(2*x)=-(2*N*x) by ring]
  have E : exp (-x)*(2*sinh x) = 1-exp (-(2*x)) := by
    rw [sinh_eq];have m := exp_add (-x) (-x)
    rw [show -x+-x=-(2*x) by ring] at m
    rw [m,exp_neg];field_simp
  rw [←E]
  have ne : exp (-x)≠0 := (exp_pos _).ne'
  field_simp

lemma box_sum (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :
    (∑ v : V r n,exp (-(((k:ℝ)+1)*t*price a v)))=box n t a k := by
  unfold box odds;rw [Fintype.prod_sum]
  apply sum_congr rfl;intro v _
  rw [←Real.exp_sum];congr 1
  simp only [price,val,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl;intro i _;ring
end OddDiagonal

namespace OddDiagonal
open Real Filter OMA.S_mo_224253
open scoped Topology
noncomputable def tau (r n : ℕ) := (n:ℝ)^(-(1/((r:ℝ)+1)))
noncomputable def speed (r n : ℕ) := (n:ℝ)^((r:ℝ)/((r:ℝ)+1))
noncomputable def ampl (r : ℕ) := coefficient r^(1/((r:ℝ)+1))

lemma tau_pos (r : ℕ) {n : ℕ} (hn : 0<n) : 0<tau r n := rpow_pos_of_pos (by exact_mod_cast hn) _
lemma speed_pos (r : ℕ) {n : ℕ} (hn : 0<n) : 0<speed r n := rpow_pos_of_pos (by exact_mod_cast hn) _
lemma ns_tau (r : ℕ) {n : ℕ} (hn : 0<n) : (n:ℝ)*tau r n=speed r n := by
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  unfold tau speed
  conv_lhs => lhs;rw [←Real.rpow_one (n:ℝ)]
  rw [←Real.rpow_add nn];congr 1;field_simp;ring

lemma scale_inv (r : ℕ) {n : ℕ} (hn : 0<n) : (tau r n)^r=(speed r n)⁻¹ := by
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  unfold tau speed
  rw [←Real.rpow_mul_natCast nn.le,←Real.rpow_neg nn.le];congr 1;ring

lemma tau_lim (r : ℕ) : Tendsto (tau r) atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (show 0<1/((r:ℝ)+1) by positivity)).comp tendsto_natCast_atTop_atTop
lemma speed_lim {r : ℕ} (hr : 0<r) : Tendsto (speed r) atTop atTop := by
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  exact (tendsto_rpow_atTop (show 0<(r:ℝ)/((r:ℝ)+1) by positivity)).comp tendsto_natCast_atTop_atTop
lemma prod_tau_lim {r : ℕ} (hr : 0<r) : Tendsto (fun n : ℕ => n*tau r n) atTop atTop :=
  (speed_lim hr).congr' (by filter_upwards [eventually_ge_atTop 1] with n hn;exact (ns_tau r hn).symm)

lemma coeff_pos {r : ℕ} (hr : 0<r) : 0<coefficient r := by
  have w : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^(r+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1<r+1))
  have h := w.le_tsum 0 (fun i _ => by positivity)
  simp only [Nat.cast_zero,zero_add,one_pow,div_one] at h
  exact div_pos (by linarith only [h]) (by positivity)
lemma ampl_pos {r : ℕ} (hr : 0<r) : 0<ampl r := rpow_pos_of_pos (coeff_pos hr) _
lemma ampl_pow {r : ℕ} (hr : 0<r) : (ampl r)^(r+1)=coefficient r := by
  unfold ampl;rw [←Real.rpow_mul_natCast (coeff_pos hr).le,Nat.cast_add_one]
  rw [div_mul_cancel₀ _ (by positivity),Real.rpow_one]
end OddDiagonal

namespace OddDiagonal
open Real Finset
variable {r n : ℕ}

lemma log_series {x : ℝ} (hx : 0<x) :
    HasSum (fun k : ℕ => exp (-(((k:ℝ)+1)*x))/((k:ℝ)+1)) (-log (1-exp (-x))) := by
  have q : |exp (-x)|<1 := by rw [abs_of_pos (exp_pos _),←exp_zero,exp_lt_exp];linarith
  apply (Real.hasSum_pow_div_log_of_abs_lt_one q).congr_fun
  intro k;rw [←exp_nat_mul,Nat.cast_add_one,mul_neg]

lemma log_geom {N : ℕ} (hN : 0<N) {x : ℝ} (hx : 0<x) :
    HasSum (fun k : ℕ => (exp (-(((k:ℝ)+1)*x))-exp (-(((k:ℝ)+1)*(N*x))))/((k:ℝ)+1))
      (log (geom N x)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have lx (y : ℝ) (hy : 0<y) : 0<1-exp (-y) := by rw [sub_pos,←exp_zero,exp_lt_exp];linarith
  have h := (log_series hx).sub (log_series (mul_pos hn hx))
  rw [geom_closed N hx,Real.log_div (by rw [neg_mul];exact (lx _ (mul_pos hn hx)).ne') (lx _ hx).ne']
  rw [neg_mul,show log (1-exp (-(↑N*x)))-log (1-exp (-x)) = -log (1-exp (-x)) - -log (1-exp (-(↑N*x))) by ring]
  apply h.congr_fun
  intro k;ring

noncomputable def summand (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :=
  (box n t a k - box n (((n:ℝ)+1)*t) a k)/((k:ℝ)+1)

theorem pressure_series (hr : 0<r) {t : ℝ} (ht : 0<t) {a : Fin r → ℝ} (ha : ∀ i,0<a i) :
    HasSum (summand n t a) (log (Z n t a)) := by
  classical
  have v (u : V r n) := log_geom (Nat.succ_pos n) (mul_pos ht (price_pos hr ha u))
  have h := hasSum_sum (s:=univ) (fun u _ => v u)
  rw [prod_Z,Real.log_prod (fun u _ => (geom_pos _ (by omega) _).ne')]
  apply h.congr_fun
  intro k
  unfold summand
  rw [←box_sum,←box_sum]
  simp only [←Finset.sum_div,←Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl;intro u _
  simp only [Nat.cast_add_one]
  congr 3 <;> ring

lemma odds_nonneg (N : ℕ) (x : ℝ) : 0≤odds N x := sum_nonneg (fun _ _ => (exp_pos _).le)
lemma odds_anti (N : ℕ) {x y : ℝ} (h : x≤y) : odds N y≤odds N x := by
  apply sum_le_sum;intro j _;apply exp_le_exp.mpr;nlinarith [mul_nonneg (show (0:ℝ)≤2*(j:ℝ)+1 by positivity) (sub_nonneg.mpr h)]

lemma box_nonneg (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) : 0≤box n t a k :=
  prod_nonneg (fun _ _ => odds_nonneg _ _)
lemma box_anti {x y : ℝ} (h : x≤y) (ha : ∀ i,0≤a i) (k : ℕ) : box n y a k≤box n x a k := by
  apply prod_le_prod (fun _ _ => odds_nonneg _ _)
  intro i _;apply odds_anti
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (ha i)

lemma summand_nonneg {a : Fin r → ℝ} (ha : ∀ i,0≤a i) {t : ℝ} (ht : 0≤t) (k : ℕ) :
    0 ≤ summand n t a k := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (box_anti (by nlinarith [(mul_nonneg (Nat.cast_nonneg n) ht)]) ha k)
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter
open scoped Topology
variable {r : ℕ}

lemma scaled_odds_eq (n : ℕ) {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    t*odds n (t*x)=(1-exp (-(2*(n:ℝ)*(t*x))))*((t*x)/sinh (t*x))/(2*x) := by
  rw [odds_closed n (mul_pos ht hx)]
  have hs := (sinh_pos_iff.mpr (mul_pos ht hx)).ne'
  field_simp

lemma scaled_odds_le (n : ℕ) {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    t*odds n (t*x)≤1/(2*x) := by
  rw [scaled_odds_eq n ht hx]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := mul_pos ht hx
  have hs := sinh_pos_iff.mpr h
  have h1 : 1-exp (-(2*(n:ℝ)*(t*x)))≤1 := by linarith only [exp_pos (-(2*(n:ℝ)*(t*x)))]
  grw [h1,one_mul]
  exact (div_le_one hs).mpr (self_le_sinh_iff.mpr h.le)

lemma damping_lim : Tendsto (fun x : ℝ => x/sinh x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sinh x/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using h.inv₀ (by norm_num)

lemma scaled_odds_lim (hr : 0<r) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => tau r n*odds n (tau r n*x)) atTop (𝓝 (1/(2*x))) := by
  have tx : Tendsto (fun n : ℕ => tau r n*x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tau_lim r).mul_const x,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (tau_pos _ hn) hx
  have nx := (prod_tau_lim hr).atTop_mul_const (show 0<2*x by positivity)
  have ex := Real.tendsto_exp_neg_atTop_nhds_zero.comp nx
  have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub ex).mul (damping_lim.comp tx)
  have H' := H.div_const (2*x)
  simp only [sub_zero,one_mul] at H'
  apply H'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scaled_odds_eq n (tau_pos r hn) hx]
  dsimp
  congr 4; ring

lemma scaled_odds_tail (r : ℕ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => tau r n*odds n (tau r n*((n+1)*x))) atTop (𝓝 0) := by
  have top := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).atTop_mul_const (show 0<2*x by positivity)
  have h := top.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (tau_pos r hn).le (odds_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply (scaled_odds_le n (tau_pos _ hn) (show 0<((n:ℝ)+1)*x by positivity)).trans_eq
    simp only [one_div];congr 1;ring

lemma prod_scaled_odds (r n : ℕ) (t : ℝ) (x : Fin r → ℝ) :
    (∏ i,t*odds n (x i))=t^r*∏ i,odds n (x i) := by
  simp [prod_mul_distrib]

lemma box_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    Tendsto (fun n : ℕ => (tau r n)^r*box n (tau r n) a k) atTop
      (𝓝 (∏ i,1/(2*(((k:ℝ)+1)*a i)))) := by
  have h := tendsto_finsetProd univ (fun i _ => scaled_odds_lim hr (mul_pos (show 0<(k:ℝ)+1 by positivity) (ha i)))
  apply h.congr'
  filter_upwards with n
  rw [prod_scaled_odds]
  simp only [box,mul_left_comm,mul_comm]

lemma box_tail_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    Tendsto (fun n : ℕ => (tau r n)^r*box n (((n:ℝ)+1)*tau r n) a k) atTop (𝓝 0) := by
  have h := tendsto_finsetProd univ (fun i _ => scaled_odds_tail r (mul_pos (show 0<(k:ℝ)+1 by positivity) (ha i)))
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  simp only [prod_const,card_univ,Fintype.card_fin,zero_pow hr.ne'] at h
  apply h.congr'
  filter_upwards with n
  rw [prod_scaled_odds]
  simp only [box,mul_left_comm,mul_comm]
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

noncomputable def P (a : Fin r → ℝ) := coefficient r/(∏ i,a i)
noncomputable def major (a : Fin r → ℝ) (k : ℕ) := (1/((k:ℝ)+1)^(r+1)) / (2^r*(∏ i,a i))

lemma major_eq (a : Fin r → ℝ) (k : ℕ) :
    (∏ i,1/(2*(((k:ℝ)+1)*a i)))/((k:ℝ)+1)=major a k := by
  simp only [one_div,Finset.prod_inv_distrib,←mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,major,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow];ring

lemma major_sum (hr : 0<r) (a : Fin r → ℝ) : HasSum (major a) (P a) := by
  have hw : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^(r+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1<r+1))
  change HasSum (fun k : ℕ => ((1:ℝ)/((k:ℝ)+1)^(r+1))/(2^r*∏ i,a i)) _
  simpa [P,coefficient,div_div] using hw.hasSum.div_const (2^r*(∏ i,a i))

lemma scaled_summand_le {n : ℕ} (hn : 0<n) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    (tau r n)^r*summand n (tau r n) a k ≤ major a k := by
  rw [←major_eq,summand,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := tau_pos r hn
  have b := box_nonneg n (((n:ℝ)+1)*tau r n) a k
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ b) (pow_nonneg ht.le r)).trans
  unfold box
  rw [←prod_scaled_odds]
  apply prod_le_prod (fun i _ => mul_nonneg ht.le (odds_nonneg _ _))
  intro i _
  rw [show ((k:ℝ)+1)*tau r n*a i=tau r n*(((k:ℝ)+1)*a i) by ring]
  exact scaled_odds_le n ht (mul_pos (by positivity) (ha i))

theorem pressure_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) :
    Tendsto (fun n : ℕ => log (Z n (tau r n) a)/speed r n) atTop (𝓝 (P a)) := by
  let f (n k : ℕ) := (tau r n)^r*summand n (tau r n) a k
  have term (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (major a k)) := by
    have h := ((box_lim hr ha k).sub (box_tail_lim hr ha k)).div_const ((k:ℝ)+1)
    simp only [sub_zero,major_eq] at h
    apply h.congr'
    filter_upwards with n
    dsimp [f,summand];ring
  have bound : ∀ᶠ n in atTop,∀ k,‖f n k‖ ≤ major a k := by
    filter_upwards [eventually_ge_atTop 1] with n hn k
    have nn := mul_nonneg (pow_nonneg (tau_pos r hn).le r) (summand_nonneg (n:=n) (fun i => (ha i).le) (tau_pos r hn).le k)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f n k from nn)]
    exact scaled_summand_le hn ha k
  have h := tendsto_tsum_of_dominated_convergence (major_sum hr a).summable term bound
  rw [(major_sum hr a).tsum_eq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [f,tsum_mul_left,(pressure_series hr (tau_pos r hn) ha).tsum_eq,scale_inv r hn,div_eq_mul_inv,mul_comm]
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r n : ℕ}

def uniform (r : ℕ) (a : ℝ) : Fin r → ℝ := fun _ => a
def shift (a d : ℝ) (i : Fin r) : Fin r → ℝ := fun j => a+if i=j then d else 0
lemma energy_shift (a d : ℝ) (i : Fin r) (w : Cfg r n) :
    energy (shift a d i) w=energy (uniform r a) w+d*(total w i:ℝ) := by
  classical
  simp [energy,shift,uniform,add_mul,sum_add_distrib,ite_mul]
lemma weight_pos (t : ℝ) (a : Fin r → ℝ) (w : Cfg r n) : 0<weight t a w := exp_pos _
lemma Z_pos (n : ℕ) (t : ℝ) (a : Fin r → ℝ) : 0<Z n t a := by
  classical
  let : Nonempty (Cfg r n) := ⟨fun _ => 0⟩
  exact sum_pos (fun w _ => weight_pos t a w) univ_nonempty

noncomputable def window (r n : ℕ) (α β : ℝ) : Finset (Cfg r n) := by
  classical exact univ.filter (fun w => ∀ i,α*n≤total w i ∧ (total w i:ℝ)≤β*n)

noncomputable def penalty (n : ℕ) (a d c : ℝ) (i : Fin r) (w : Cfg r n) :=
  exp (d*c*((n:ℝ)*tau r n))*weight (tau r n) (shift a d i) w

lemma penalty_nonneg (a d c : ℝ) (i : Fin r) (w : Cfg r n) : 0≤penalty n a d c i w :=
  mul_nonneg (exp_pos _).le (weight_pos _ _ _).le

lemma penalty_ge {a d c : ℝ} (hn : 0<n) (i : Fin r) (w : Cfg r n)
    (h : 0≤d*(c*n-(total w i:ℝ))) :
    weight (tau r n) (uniform r a) w≤penalty n a d c i w := by
  unfold penalty weight
  rw [←exp_add,energy_shift]
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg (tau_pos r hn).le h]

lemma mass_cover (hn : 0<n) {h : ℝ} (hh : 0<h) (a α β : ℝ) :
    Z n (tau r n) (uniform r a) ≤
    (∑ w∈window r n α β,weight (tau r n) (uniform r a) w) +
      ∑ i : Fin r, (exp (h*α*speed r n)*Z n (tau r n) (shift a h i) +
        exp ((-h)*β*speed r n)*Z n (tau r n) (shift a (-h) i)) := by
  classical
  let W : Cfg r n → ℝ := weight (tau r n) (uniform r a)
  let S := window r n α β
  let U (w : Cfg r n) (i : Fin r) := penalty n a h α i w + penalty n a (-h) β i w
  have UP (w : Cfg r n) (j : Fin r) : 0≤U w j := add_nonneg (penalty_nonneg ..) (penalty_nonneg ..)
  have cp (w : Cfg r n) : W w ≤ (if w∈S then W w else 0)+(∑ i,U w i) := by
    by_cases hw : w∈S
    · rw [if_pos hw];exact le_add_of_nonneg_right (sum_nonneg (fun i _ => UP w i))
    · rw [if_neg hw,zero_add]
      simp only [S,window,mem_filter,mem_univ,true_and,not_forall] at hw
      obtain ⟨i,hi⟩ := hw
      apply le_trans _ (single_le_sum (f:=U w) (fun j _ => UP w j) (mem_univ i))
      rcases lt_or_ge (total w i:ℝ) (α*n) with hl|hl
      · apply le_add_of_le_of_nonneg _ (penalty_nonneg ..)
        exact penalty_ge hn i w (mul_nonneg hh.le (sub_nonneg.mpr hl.le))
      · have hu : β*n<total w i := lt_of_not_ge (fun h' => hi ⟨hl,h'⟩)
        apply le_add_of_nonneg_of_le (penalty_nonneg ..)
        exact penalty_ge hn i w (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.le) (sub_nonpos.mpr hu.le))
  apply (sum_le_sum (fun w _ => cp w)).trans_eq
  rw [sum_add_distrib,sum_comm (f:=fun w i => U w i)]
  simp only [←sum_filter,filter_univ_mem] 
  congr 1
  apply sum_congr rfl;intro i _
  simp only [U,penalty,sum_add_distrib,←mul_sum,Z,ns_tau r hn]
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r n : ℕ}

lemma diag_pos (hr : 0<r) (n : ℕ) : 0<diagonalCount r n := by
  classical
  let : Finite (Dia r n) := Finite.of_injective _ (record_inj hr)
  let : Nonempty (Dia r n) := ⟨⟨Multiset.replicate n (fun _ => 1),by
    constructor
    · intro v hv i
      have eq := (Multiset.mem_replicate.mp hv).2
      rw [eq];exact odd_one
    · intro i;simp [actual]⟩⟩
  change 0<Nat.card (Dia r n)
  exact Nat.card_pos

noncomputable def rate (r n : ℕ) := log (diagonalCount r n:ℝ)/speed r n

lemma upper_bound (hr : 0<r) (hn : 0<n) (a : ℝ) :
    rate r n ≤ log (Z n (tau r n) (uniform r a))/speed r n+(r:ℝ)*a := by
  classical
  let D := univ.filter (fun w : Cfg r n => ∀ i,total w i=n)
  let W := weight (n:=n) (tau r n) (uniform r a)
  have eq (w : Cfg r n) (hw : w∈D) : W w=exp (-((r:ℝ)*a*speed r n)) := by
    have g := (mem_filter.mp hw).2
    simp only [W,weight,energy,uniform,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←ns_tau r hn];congr 1;ring
  have H : (diagonalCount r n:ℝ)*exp (-((r:ℝ)*a*speed r n))≤Z n (tau r n) (uniform r a) := calc
    _ = ∑ w∈D,W w := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul];congr 1;exact_mod_cast (diag_card hr).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => (weight_pos _ _ w).le)
  have dpos : 0<(diagonalCount r n:ℝ) := by exact_mod_cast diag_pos hr n
  have h := log_le_log (mul_pos dpos (exp_pos _)) H
  rw [Real.log_mul dpos.ne' (exp_pos _).ne',log_exp] at h
  apply (div_le_iff₀ (speed_pos r hn)).mpr
  rw [add_mul,div_mul_cancel₀ _ (speed_pos r hn).ne'];linarith

lemma window_bound (hr : 0<r) (hn : 0<n) {a α β : ℝ} (ha : 0<a)
    (hb : β*(n:ℝ)+2≤n) :
    (∑ w∈window r n α β,weight (tau r n) (uniform r a) w) ≤
      (((n:ℝ)+1)^r*(diagonalCount r n:ℝ))*exp (-a*(r:ℝ)*α*speed r n) := by
  classical
  let S := window r n α β
  have good (w : Cfg r n) (hw : w∈S) := (mem_filter.mp hw).2
  have B := near_bound hr S (fun w hw i => by
    have t := (good w hw i).2
    exact_mod_cast (show (total w i:ℝ)+2≤n by linarith))
  have B' : (S.card:ℝ)≤((n:ℝ)+1)^r*(diagonalCount r n:ℝ) := by exact_mod_cast B
  apply le_trans _ (mul_le_mul_of_nonneg_right B' (exp_pos _).le)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum;intro w hw
  apply exp_le_exp.mpr
  have E : ∑ i : Fin r, a*(α*n)≤energy (uniform r a) w := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (good w hw i).1 ha.le)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  have g := mul_le_mul_of_nonpos_left E (neg_nonpos.mpr (tau_pos r hn).le)
  rw [←ns_tau r hn];nlinarith only [g]

lemma window_eventually {β : ℝ} (hβ : β<1) : ∀ᶠ n : ℕ in atTop,β*n+2≤n := by
  have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr hβ)
  filter_upwards [g.eventually_ge_atTop 2] with n hn
  change 2≤(1-β)*(n:ℝ) at hn;linarith
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

lemma P_uniform (r : ℕ) (a : ℝ) : P (uniform r a)=coefficient r/a^r := by simp [P,uniform]

lemma P_shift (i : Fin r) {a d : ℝ} (ha : 0<a) (hd : 0<a+d) :
    P (shift a d i)=P (uniform r a)*a/(a+d) := by
  classical
  have H (j : Fin r) : shift a d i j=a*(if i=j then (a+d)/a else 1) := by
    by_cases e : i=j <;> simp [shift,e]; field_simp
  simp only [P,H,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_ite_eq,mem_univ,if_true,uniform]
  field_simp

noncomputable def ratio (n : ℕ) (a d c : ℝ) (i : Fin r) :=
  exp (d*c*speed r n)*Z n (tau r n) (shift a d i)/Z n (tau r n) (uniform r a)

lemma ratio_lim (hr : 0<r) {a d c : ℝ} (ha : 0<a) (hd : 0<a+d) (i : Fin r)
    (strict : d*c + P (shift a d i)-P (uniform r a)<0) :
    Tendsto (fun n => ratio n a d c i) atTop (𝓝 0) := by
  have hp (j : Fin r) : 0<shift a d i j := by by_cases e:i=j <;> simp [shift,e,ha,hd]
  let G (n : ℕ) := d*c+log (Z n (tau r n) (shift a d i))/speed r n-
                          log (Z n (tau r n) (uniform r a))/speed r n
  let L := d*c+P (shift a d i)-P (uniform r a)
  have hg : Tendsto G atTop (𝓝 L) :=
    ((tendsto_const_nhds (x:=d*c)).add (pressure_lim hr hp)).sub (pressure_lim hr (fun _ => ha))
  have half : L<L/2 := by dsimp [L];linarith
  have halfneg : L/2<0 := by dsimp [L];linarith
  have go : Tendsto (fun n => G n*speed r n) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hg.eventually_lt_const half,((speed_lim hr).const_mul_atTop_of_neg halfneg).eventually (eventually_le_atBot b),
       eventually_ge_atTop 1] with n h1 h2 hn
    exact (mul_le_mul_of_nonneg_right h1.le (speed_pos r hn).le).trans h2
  apply (tendsto_exp_atBot.comp go).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change exp (G n*speed r n)=_
  have H : G n*speed r n=d*c*speed r n+log (Z n (tau r n) (shift a d i))-
       log (Z n (tau r n) (uniform r a)) := by dsimp [G];field_simp [(speed_pos r hn).ne']
  rw [H,exp_sub,exp_add,exp_log (Z_pos ..),exp_log (Z_pos ..)];rfl

lemma window_half (hr : 0<r) {a h α β : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h)) :
    ∀ᶠ n in atTop,Z n (tau r n) (uniform r a)/2 ≤ ∑ w∈window r n α β,weight (tau r n) (uniform r a) w := by
  classical
  have up (i : Fin r) := ratio_lim hr (d:=h) (c:=α) ha (by positivity) i (by
    rw [P_shift i ha (by positivity)]
    have E : h*α + P (uniform r a)*a/(a+h)-P (uniform r a)=h*(α*(a+h)-P (uniform r a))/(a+h) := by field_simp;ring
    rw [E];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (sub_neg.mpr lo)) (by positivity))
  have dn (i : Fin r) := ratio_lim hr (d:=-h) (c:=β) ha (by linarith) i (by
    rw [P_shift i ha (by linarith)]
    have E : -h*β + P (uniform r a)*a/(a+-h)-P (uniform r a)=h*(P (uniform r a)-β*(a-h))/(a+-h) := by field_simp [show a+-h≠0 by linarith];ring
    rw [E];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (sub_neg.mpr hi)) (by linarith))
  have H := tendsto_finsetSum univ (fun i _ => (up i).add (dn i))
  simp only [add_zero,sum_const_zero] at H
  filter_upwards [H.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),eventually_ge_atTop 1] with n hn hn'
  have m := mass_cover (r:=r) hn' hh a α β
  let z := Z n (tau r n) (uniform r a)
  have zp : 0<z := Z_pos ..
  have E : (∑ i : Fin r, (ratio n a h α i + ratio n a (-h) β i))*z =
       ∑ i : Fin r, (exp (h*α*speed r n)*Z n (tau r n) (shift a h i) +
         exp ((-h)*β*speed r n)*Z n (tau r n) (shift a (-h) i)) := by
    rw [sum_mul];apply sum_congr rfl;intro i _;dsimp only [ratio,z];field_simp [(Z_pos n (tau r n) (uniform r a)).ne']
  rw [←E] at m
  change z≤_ at m
  have g := mul_lt_mul_of_pos_right hn zp
  change z/2≤_;linarith
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

noncomputable def cost (r n : ℕ) := (log 2+(r:ℝ)*log ((n:ℝ)+1))/speed r n

lemma lower_bound (hr : 0<r) {a h α β : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (hb : β<1) (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h)) :
    ∀ᶠ n in atTop, log (Z n (tau r n) (uniform r a))/speed r n + a*(r:ℝ)*α-cost r n ≤ rate r n := by
  filter_upwards [window_half hr ha hh hh' lo hi,window_eventually hb,eventually_ge_atTop 1] with n mass small hn
  have B := mass.trans (window_bound hr hn ha small)
  have d : 0<(diagonalCount r n:ℝ) := by exact_mod_cast diag_pos hr n
  have v : 0<(n:ℝ)+1 := by positivity
  have H := log_le_log (div_pos (Z_pos ..) (by norm_num)) B
  rw [log_div (Z_pos ..).ne' (by norm_num),log_mul (mul_pos (pow_pos v r) d).ne' (exp_pos _).ne',
      log_exp,log_mul (pow_pos v r).ne' d.ne',log_pow] at H
  unfold rate cost
  apply (le_div_iff₀ (speed_pos r hn)).mpr
  rw [sub_mul,add_mul,div_mul_cancel₀ _ (speed_pos r hn).ne',div_mul_cancel₀ _ (speed_pos r hn).ne']
  linarith

lemma cost_lim (hr : 0<r) : Tendsto (cost r) atTop (𝓝 0) := by
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have g := (isLittleO_log_rpow_atTop (show 0<(r:ℝ)/((r:ℝ)+1) by positivity)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have iv := (speed_lim hr).inv_tendsto_atTop
  have ub := ((tendsto_const_nhds (x:=log 2)).mul iv).add (((tendsto_const_nhds (x:=log 2)).mul iv).add g |>.const_mul (r:ℝ))
  simp only [mul_zero,add_zero] at ub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_nonneg _ (speed_pos r hn).le
    exact add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (Nat.cast_nonneg r) (log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nn : (1:ℝ)≤n := by exact_mod_cast hn
    have h := log_le_log (show 0<(n:ℝ)+1 by positivity) (show (n:ℝ)+1≤2*n by linarith)
    rw [log_mul (by norm_num) (by linarith)] at h
    change cost r n ≤ log 2*(speed r n)⁻¹ + (r:ℝ)*(log 2*(speed r n)⁻¹+log (n:ℝ)/speed r n)
    calc cost r n ≤ (log 2+(r:ℝ)*(log 2+log n))/speed r n :=
           div_le_div_of_nonneg_right (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r))) (speed_pos r hn).le
         _ = _ := by ring

theorem lower_eventual (hr : 0<r) {a h α β l : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (hb : β<1) (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h))
    (hl : l<P (uniform r a)+a*(r:ℝ)*α) : ∀ᶠ n in atTop,l<rate r n := by
  have H := ((pressure_lim hr (a:=uniform r a) (fun _ => ha)).add_const (a*(r:ℝ)*α)).sub (cost_lim hr)
  rw [sub_zero] at H
  filter_upwards [H.eventually_const_lt hl,lower_bound hr ha hh hh' hb lo hi] with n hn bn
  exact hn.trans_le bn
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

lemma P_scaled (hr : 0<r) {q : ℝ} (hq : 0<q) :
    P (uniform r (ampl r/q))=ampl r*q^r := by
  rw [P_uniform,←ampl_pow hr,pow_succ,div_pow]
  field_simp [(ampl_pos hr).ne']

lemma tilt_parameters (hr : 0<r) {q : ℝ} (hq : 0<q) (hq' : q<1) {l : ℝ}
    (hl : l<ampl r*q^r + ampl r*(r:ℝ)*q^(r+1)) :
    ∀ᶠ n in atTop,l<rate r n := by
  let a := ampl r/q
  let h := a*(1-q)
  let α := q^(r+2)
  let β := (1+q^r)/2
  have ha : 0<a := div_pos (ampl_pos hr) hq
  have hh : 0<h := mul_pos ha (sub_pos.mpr hq')
  have hh' : h<a := by dsimp [h];nlinarith only [mul_pos ha hq]
  have qr := pow_lt_one₀ hq.le hq' hr.ne'
  have qp := pow_pos hq r
  have A : a*q=ampl r := div_mul_cancel₀ _ hq.ne'
  have P0 : P (uniform r a)=a*q*q^r := by rw [A];exact P_scaled hr hq
  apply lower_eventual hr (a:=a) (h:=h) (α:=α) (β:=β) ha hh hh' (by dsimp [β];linarith)
  · rw [P0]
    dsimp only [α,h]
    have G : q*(2-q)<1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hq')]
    have T := mul_lt_mul_of_pos_left G (mul_pos (mul_pos ha hq) qp)
    rw [show r+2=r+1+1 by omega,pow_succ,pow_succ];nlinarith only [T]
  · rw [P0];dsimp only [β,h]
    nlinarith only [mul_pos (mul_pos ha hq) (sub_pos.mpr qr)]
  · rw [P0,A];dsimp only [α]
    have E : a*(r:ℝ)*q^(r+2)=ampl r*r*q^(r+1) := by
      rw [show r+2=r+1+1 by omega,pow_succ,←A];ring
    rwa [E]

theorem growth (hr : 0<r) : Tendsto (rate r) atTop (𝓝 (((r:ℝ)+1)*ampl r)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let f (q : ℝ) := ampl r*q^r+ampl r*(r:ℝ)*q^(r+1)
    have C : Continuous f := by dsimp [f];fun_prop
    have f1 : f 1=((r:ℝ)+1)*ampl r := by dsimp [f];simp;ring
    have H : ∀ᶠ q in 𝓝[<] (1:ℝ),l<f q :=
      ((C.continuousAt : ContinuousAt f 1).tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (f1 ▸ hl)
    have hp : ∀ᶠ q in 𝓝[<] (1:ℝ),0<q := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ q in 𝓝[<] (1:ℝ),q<1 := self_mem_nhdsWithin
    obtain ⟨q,hq,hq',hf⟩ := (hp.and (hu.and H)).exists
    exact tilt_parameters hr hq hq' hf
  · intro l hl
    have P1 : P (uniform r (ampl r))=ampl r := by simpa using P_scaled hr (q:=1) zero_lt_one
    have up := (pressure_lim hr (a:=uniform r (ampl r)) (fun _ => ampl_pos hr)).add_const ((r:ℝ)*ampl r)
    rw [P1,show ampl r+(r:ℝ)*ampl r=((r:ℝ)+1)*ampl r by ring] at up
    filter_upwards [up.eventually_lt_const hl,eventually_ge_atTop 1] with n hn pos
    exact (upper_bound hr pos (ampl r)).trans_lt hn
end OddDiagonal

theorem OddDiagonal.proved_H1 : OMA.R_mo_224253_R1.H1 := by
  dsimp only [OMA.R_mo_224253_R1.H1]
  intro r hr
  have H := ((OddDiagonal.growth hr).sub_const ((r:ℝ)*OddDiagonal.ampl r)).sub
    (OMA.R_mo_224253_R1.saddle_leading hr)
  rw [show ((r:ℝ)+1)*OddDiagonal.ampl r - (r:ℝ)*OddDiagonal.ampl r -
      (OMA.S_mo_224253.coefficient r)^(1/((r:ℝ)+1))=0 by change _-OddDiagonal.ampl r=0;ring] at H
  apply H.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hs : (n:ℝ)^((r:ℝ)/((r:ℝ)+1))≠0 := (OddDiagonal.speed_pos r hn).ne'
  simp only [OddDiagonal.rate,OddDiagonal.speed,OddDiagonal.ampl,sub_div,mul_div_cancel_right₀ _ hs]

-- Source: https://mathoverflow.net/questions/224253
-- Credit: @koganei, @balacccpbule-ux, @tewald2024

/-!
# Finite part of the Euler logarithm for odd bipartitions

This proves H2 of the existing reduction in PR 180486. The proof subtracts
the cubic pole and a logarithmic series, then takes an improper Riemann
sum. The constant has a convergent integral representation.
-/

namespace OddVector
open Set Filter MeasureTheory Function
open scoped Topology

noncomputable def grid (t x : ℝ) := ((⌊x/t⌋₊:ℝ)+1)*t

lemma grid_limits {t x : ℝ} (ht : 0<t) (hx : 0≤x) : x<grid t x ∧ grid t x≤x+t := by
  have lo := Nat.floor_le (div_nonneg hx ht.le)
  have hi := Nat.lt_floor_add_one (x/t)
  unfold grid
  exact ⟨(div_lt_iff₀ ht).mp hi, by linarith [(le_div_iff₀ ht).mp lo]⟩

lemma grid_integral {g : ℝ → ℝ} {t : ℝ} (ht : 0<t)
    (integr : IntegrableOn (fun x => g (grid t x)) (Ici 0)) :
    HasSum (fun n : ℕ => t*g (((n:ℝ)+1)*t)) (∫ x in Ici (0:ℝ),g (grid t x)) := by
  let I := fun n : ℕ => Ico ((n:ℝ)*t) (((n:ℝ)+1)*t)
  have cell (x : ℝ) (hx : 0≤x) : x∈I ⌊x/t⌋₊ :=
    ⟨(le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le)),(grid_limits ht hx).1⟩
  have union : (⋃ n,I n)=Ici 0 := by
    ext x;constructor
    · intro h;obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact (mul_nonneg (Nat.cast_nonneg n) ht.le).trans hn.1
    · intro h;exact mem_iUnion.mpr ⟨_,cell x h⟩
  have disj : Pairwise (Disjoint on I) := by
    intro i j hij
    wlog lt : i<j generalizing i j
    · exact (this hij.symm (by omega)).symm
    apply Set.disjoint_left.mpr
    intro x hi hj
    have u : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_right u ht.le) hj.1)) hi.2
  have rewrite_cell (n : ℕ) : (∫ x in I n,g (grid t x))=t*g (((n:ℝ)+1)*t) := by
    have eq (x : ℝ) (hx : x∈I n) : grid t x=((n:ℝ)+1)*t := by
      have f : ⌊x/t⌋₊=n := Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg n) ht.le).trans hx.1) ht.le) |>.mpr
        ⟨(le_div_iff₀ ht).mpr hx.1,(div_lt_iff₀ ht).mpr hx.2⟩
      simp [grid,f]
    rw [setIntegral_congr_fun measurableSet_Ico (fun x hx => congrArg g (eq x hx)),setIntegral_const]
    simp only [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (by nlinarith : 0≤((n:ℝ)+1)*t-n*t),smul_eq_mul]
    ring
  have h : HasSum (fun n : ℕ => ∫ x in I n,g (grid t x)) (∫ x in ⋃ n,I n,g (grid t x)) := hasSum_integral_iUnion (fun _ => measurableSet_Ico) disj (union.symm ▸ integr)
  simpa only [rewrite_cell,union] using h

lemma envelope_integrable (C : ℝ) : IntegrableOn (fun x : ℝ => C/(1+x)^2) (Ici 0) := by
  have h := integrableOn_Ioi_deriv_of_nonpos' (g:=fun x : ℝ => 1/(1+x))
    (g':=fun x : ℝ => -1/(1+x)^2) (a:=0) (l:=(0:ℝ))
    (fun x hx => by
      have hn : 1+x≠0 := by have := hx.out;linarith
      simpa [one_div,Pi.inv_def] using ((hasDerivAt_id x).const_add (1:ℝ)).inv hn)
    (fun x hx => div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (by simpa [one_div,Pi.inv_def] using (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id).inv_tendsto_atTop)
  have q := Integrable.const_mul h (-C)
  change IntegrableOn (fun x : ℝ => C/(1+x)^2) (Ici 0)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have E : (fun x : ℝ => C/(1+x)^2) = fun x => -C*(-1/(1+x)^2) := by funext x;ring
  rw [E];exact q

/-- An improper right-endpoint Riemann sum with a uniform integrable envelope. -/
theorem grid_limit {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0<x → ContinuousAt g x)
    {C : ℝ} (hc : 0≤C) (bound : ∀ x : ℝ, 0<x → |g x|≤C/(1+x)^2) :
    Tendsto (fun t : ℝ => ∑' n : ℕ,t*g (((n:ℝ)+1)*t)) (𝓝[>] 0)
      (𝓝 (∫ x in Ici (0:ℝ),g x)) := by
  let μ := volume.restrict (Ici (0:ℝ))
  let F := fun t x => g (grid t x)
  have meas (t : ℝ) : Measurable (F t) := by
    exact (measurable_of_countable (f:=fun n : ℕ => g (((n:ℝ)+1)*t))).comp (Nat.measurable_floor.comp (measurable_id.div_const t))
  have dom (t : ℝ) (ht : 0<t) : ∀ᵐ x ∂μ, ‖F t x‖≤C/(1+x)^2 := by
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [] with x hx
    have l := grid_limits ht hx
    rw [Real.norm_eq_abs]
    exact (bound _ (lt_of_le_of_lt hx l.1)).trans
      (div_le_div_of_nonneg_left hc (by have := hx.out;positivity)
        (pow_le_pow_left₀ (by have := hx.out;linarith) (by linarith [l.1]) 2))
  have lim : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (g x)) := by
    have ae : ∀ᵐ x ∂μ, 0<x := by
      apply (ae_restrict_iff' measurableSet_Ici).mpr
      filter_upwards [volume.ae_ne (0:ℝ)] with x hx h; exact lt_of_le_of_ne h hx.symm
    filter_upwards [ae] with x hx
    change Tendsto (fun t : ℝ => g (grid t x)) (𝓝[>] 0) (𝓝 (g x))
    apply (hg x hx).tendsto.comp (f:=fun t : ℝ => grid t x)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun t : ℝ => grid t x)
      (g:=fun _ => x) (h:=fun t => x+t)
    · exact tendsto_const_nhds
    · simpa using tendsto_const_nhds.add (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact (grid_limits ht hx.le).1.le
    · filter_upwards [self_mem_nhdsWithin] with t ht;exact (grid_limits ht hx.le).2
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun x : ℝ => C/(1+x)^2)
    (Filter.Eventually.of_forall (fun t => (meas t).aestronglyMeasurable))
    (by filter_upwards [self_mem_nhdsWithin] with t ht;exact dom t ht) (envelope_integrable C) lim
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (grid_integral ht ((envelope_integrable C).mono' (meas t).aestronglyMeasurable (dom t ht))).tsum_eq.symm
end OddVector

namespace OddVector
open Real Finset
noncomputable def kernel (x : ℝ) := 1/(2*sinh x)^2
noncomputable def remainder (x : ℝ) := (kernel x-1/(4*x^2)+exp (-x)/12)/x

lemma sinh_error {x : ℝ} (hx : 0≤x) (h1 : x≤1) :
    |sinh x-x-x^3/6|≤x^4 := by
  have a := Real.exp_bound (x:=x) (n:=4) (by rwa [abs_of_nonneg hx]) (by decide)
  have b := Real.exp_bound (x:=-x) (n:=4) (by rwa [abs_neg,abs_of_nonneg hx]) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg,abs_of_nonneg hx] at a b
  rw [Real.sinh_eq]
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x^2)]

lemma remainder_small {x : ℝ} (hx : 0<x) (h1 : x≤1) : |remainder x|≤3 := by
  let z := sinh x/x
  let y := (sinh x-x)/x^3
  have z1 : 1≤z := (one_le_div hx).mpr (Real.self_le_sinh_iff.mpr hx.le)
  have zp : 0<z := by linarith
  have yz : z-1 = x^2*y := by dsimp [z,y];field_simp
  have ye : |y-1/6|≤x := by
    have e : y-1/6=(sinh x-x-x^3/6)/x^3 := by dsimp [y];field_simp
    rw [e,abs_div,abs_of_pos (pow_pos hx 3)]
    apply (div_le_iff₀ (pow_pos hx 3)).mpr
    nlinarith [sinh_error hx.le h1]
  have yb : |y|≤2 := by rcases abs_le.mp ye with ⟨l,r⟩;apply abs_le.mpr;constructor <;> linarith
  have ze : |z-1|≤2*x^2 := by rw [yz,abs_mul,abs_of_nonneg (sq_nonneg x)];nlinarith only [mul_le_mul_of_nonneg_left yb (sq_nonneg x)]
  have zb : z≤3 := by have := (abs_le.mp ze).2;nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h1)]
  have fact : kernel x-1/(4*x^2)+1/12 =
      (z-1)*(2*z+1)/(24*z^2)-(y-1/6)*(z+1)/(4*z^2) := by
    have sz : sinh x=x*z := by dsimp [z];field_simp
    unfold kernel;rw [sz]
    have yrep : y=(z-1)/x^2 := (eq_div_iff (pow_ne_zero _ hx.ne')).mpr (by linarith only [yz,mul_comm y (x^2)])
    rw [yrep]
    field_simp
    ring
  have c1 : |(z-1)*(2*z+1)/(24*z^2)|≤x := by
    rw [abs_div,abs_of_pos (by positivity : 0<24*z^2),abs_mul,abs_of_pos (by linarith : 0<2*z+1)]
    apply (div_le_iff₀ (by positivity)).mpr
    have a := mul_le_mul ze (show 2*z+1≤7 by linarith) (by linarith : 0≤2*z+1) (by positivity : 0≤2*x^2)
    nlinarith only [a,mul_nonneg hx.le (sub_nonneg.mpr h1),mul_nonneg hx.le (show 0≤z^2-1 by nlinarith [sq_nonneg (z-1)]),hx.le]
  have c2 : |(y-1/6)*(z+1)/(4*z^2)|≤x := by
    rw [abs_div,abs_of_pos (by positivity : 0<4*z^2),abs_mul,abs_of_pos (by linarith : 0<z+1)]
    apply (div_le_iff₀ (by positivity)).mpr
    have a := mul_le_mul ye (show z+1≤4 by linarith) (by linarith : 0≤z+1) hx.le
    nlinarith only [a,mul_nonneg hx.le (show 0≤z^2-1 by nlinarith [sq_nonneg (z-1)])]
  have e := abs_sub_le ((z-1)*(2*z+1)/(24*z^2)) 0 ((y-1/6)*(z+1)/(4*z^2))
  simp only [sub_zero,zero_sub,abs_neg,←fact] at e
  have limexp : |exp (-x)-1|≤2*x := by simpa [abs_of_pos hx] using
    (Real.abs_exp_sub_one_le (x:=-x) (by rwa [abs_neg,abs_of_pos hx]))
  unfold remainder
  rw [abs_div,abs_of_pos hx]
  apply (div_le_iff₀ hx).mpr
  have split : kernel x-1/(4*x^2)+exp (-x)/12=(kernel x-1/(4*x^2)+1/12)+(exp (-x)-1)/12 := by ring
  rw [split]
  have a := abs_add_le (kernel x-1/(4*x^2)+1/12) ((exp (-x)-1)/12)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)] at a
  linarith

lemma remainder_large {x : ℝ} (h1 : 1≤x) : |remainder x|≤1/x^2 := by
  have hx : 0<x := by linarith
  have hs := Real.self_le_sinh_iff.mpr hx.le
  have h0 : 0≤kernel x := by unfold kernel;positivity
  have hK : kernel x≤1/(4*x^2) := by
    unfold kernel
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_self_le_mul_self hx.le hs]
  have ex : exp (-x)≤1/x := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])
  unfold remainder
  rw [abs_div,abs_of_pos hx]
  apply (div_le_iff₀ hx).mpr
  rw [show 1/x^2*x = 1/x by field_simp]
  have xx := one_div_le_one_div_of_le hx (show x≤x^2 by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h1)])
  apply abs_le.mpr;constructor
  · nlinarith [Real.exp_pos (-x),show 1/(4*x^2)=(1/x^2)/4 by ring]
  · linarith [Real.exp_pos (-x),one_div_pos.mpr hx]

theorem remainder_bound {x : ℝ} (hx : 0<x) : |remainder x|≤12/(1+x)^2 := by
  by_cases h : x≤1
  · apply (remainder_small hx h).trans
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h)]
  · apply (remainder_large (le_of_not_ge h)).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hx.le (show 0≤x-1 by linarith),sq_nonneg (x-1)]

theorem remainder_cont {x : ℝ} (hx : 0<x) : ContinuousAt remainder x := by
  have hs := (Real.sinh_pos_iff.mpr hx).ne'
  unfold remainder kernel
  fun_prop (disch := positivity)
end OddVector

namespace OddVector
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable def coeff : ℝ := (∑' n : ℕ, 1/((n:ℝ)+1)^3)/4
noncomputable def euler (t : ℝ) := ∑' n : ℕ, kernel (((n:ℝ)+1)*t)/((n:ℝ)+1)
noncomputable def finitePart := ∫ x in Ici (0:ℝ),remainder x

lemma cubic_summable : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^3) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (show 1<3 by decide))

lemma euler_summable {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℕ => kernel (((n:ℝ)+1)*t)/((n:ℝ)+1)) := by
  apply (cubic_summable.mul_left (1/(4*t^2))).of_nonneg_of_le
  · intro n;unfold kernel;positivity
  · intro n
    have a : 0<(n:ℝ)+1 := by positivity
    let x := ((n:ℝ)+1)*t
    have hx : 0<x := mul_pos a ht
    have b := Real.self_le_sinh_iff.mpr hx.le
    have c : kernel x≤1/(4*x^2) := by
      unfold kernel;apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_self_le_mul_self hx.le b]
    exact (div_le_div_of_nonneg_right c a.le).trans_eq (by dsimp [x];field_simp)

lemma decomposition {t : ℝ} (ht : 0<t) :
    ∑' n : ℕ,t*remainder (((n:ℝ)+1)*t) =
      euler t-coeff/t^2-Real.log (1-exp (-t))/12 := by
  have q : |exp (-t)|<1 := by rw [abs_of_pos (exp_pos _),←exp_zero,exp_lt_exp];linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one q
  have A := (euler_summable ht).hasSum
  have B := cubic_summable.hasSum.mul_left (1/(4*t^2))
  have C := h.div_const 12
  have all := (A.sub B).add C
  have m : (1/(4*t^2))*(∑' n : ℕ,(1:ℝ)/((n:ℝ)+1)^3)=coeff/t^2 := by unfold coeff;ring
  rw [m] at all
  have x (n : ℕ) : (exp (-t))^(n+1)=exp (-(((n:ℝ)+1)*t)) := by
    rw [←Real.exp_nat_mul,Nat.cast_add_one,mul_neg]
  have e : HasSum (fun n : ℕ => t*remainder (((n:ℝ)+1)*t))
      (euler t-coeff/t^2+(-Real.log (1-exp (-t)))/12) := by
    apply all.congr_fun
    intro n
    simp only [x]
    have a : ((n:ℝ)+1)≠0 := by positivity
    dsimp [remainder]
    field_simp
  convert e.tsum_eq using 1;ring

lemma log_ratio :
    Tendsto (fun t : ℝ => Real.log ((1-exp (-t))/t)) (𝓝[>] 0) (𝓝 0) := by
  have deriv : HasDerivAt (fun t : ℝ => 1-exp (-t)) 1 0 := by
    have H := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).neg.exp)
    simpa [id_eq,Pi.sub_def,Pi.neg_def,Function.comp_def] using H
  have H := deriv.tendsto_slope_zero_right
  simp only [zero_add,neg_zero,exp_zero,sub_self,sub_zero,smul_eq_mul] at H
  have lim : Tendsto (fun t : ℝ => (1-exp (-t))/t) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,mul_comm] using H
  simpa using lim.log (by norm_num)

theorem finite_part_limit :
    Tendsto (fun t : ℝ => euler t-coeff/t^2-Real.log t/12) (𝓝[>] 0) (𝓝 finitePart) := by
  have d := grid_limit (g:=remainder) (fun _ hx => remainder_cont hx) (C:=12) (by norm_num) (fun _ hx => remainder_bound hx)
  have h := d.add (log_ratio.div_const 12)
  simp only [zero_div,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  have m : 1-exp (-t)≠0 := ne_of_gt (sub_pos.mpr (by rw [←exp_zero];apply exp_lt_exp.mpr;linarith))
  simp only [decomposition ht,Real.log_div m ht.ne']
  ring
end OddVector

namespace OddVector
open Real Filter
open scoped Topology
noncomputable def temp (a : ℝ) (n : ℕ) := a/(n:ℝ)^(1/3:ℝ)

lemma temp_lim {a : ℝ} (ha : 0<a) : Tendsto (temp a) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun n : ℕ => a/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)
    have h := (tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [temp,div_eq_mul_inv,Function.comp_def] using
      (tendsto_const_nhds (x:=a)).mul h.inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos ha (rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem saddle_finite {a : ℝ} (ha : 0<a) (hc : a^3=coeff) :
    Tendsto (fun n : ℕ => euler (temp a n)-a*(n:ℝ)^(2/3:ℝ)+log (n:ℝ)/36)
      atTop (𝓝 (finitePart+log a/12)) := by
  have h := (finite_part_limit.comp (temp_lim ha)).add_const (log a/12)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nx : (0:ℝ)<n := by exact_mod_cast hn
  have r := rpow_pos_of_pos nx (1/3:ℝ)
  have logT : log (temp a n)=log a-(1/3:ℝ)*log n := by
    rw [temp,Real.log_div ha.ne' r.ne',Real.log_rpow nx]
  have w : ((n:ℝ)^(1/3:ℝ))^2=(n:ℝ)^(2/3:ℝ) := by
    rw [←Real.rpow_mul_natCast nx.le];norm_num
  have t : coeff/(temp a n)^2=a*(n:ℝ)^(2/3:ℝ) := by
    rw [←hc,temp,div_pow,←w];field_simp
  change euler (temp a n)-_ - log (temp a n)/12+log a/12=_
  rw [logT,t]
  ring
end OddVector

namespace OddVector
open OMA.S_mo_224253
lemma coeff_match : coefficient 2=coeff := by
  unfold coefficient coeff
  norm_num
lemma euler_match (t : ℝ) :
    (∑' n : ℕ, 1/(((n:ℝ)+1)*(2*Real.sinh (((n:ℝ)+1)*t))^2))=euler t := by
  unfold euler kernel
  apply tsum_congr;intro n;rw [div_div,mul_comm ((n:ℝ)+1)]
end OddVector

theorem OddVector.proved_H2 : OMA.R_mo_224253_R1.H2 := by
  dsimp only [OMA.R_mo_224253_R1.H2]
  let a := (OMA.S_mo_224253.coefficient 2)^(1/3:ℝ)
  have hp := OMA.R_mo_224253_R1.coefficient_pos (r:=2) (by decide)
  have ha : 0<a := Real.rpow_pos_of_pos hp _
  have hc : a^3=OddVector.coeff := by
    unfold a
    rw [←Real.rpow_mul_natCast hp.le,←OddVector.coeff_match]
    norm_num
  refine ⟨OddVector.finitePart+Real.log a/12,?_⟩
  convert OddVector.saddle_finite ha hc using 1
  funext n
  simp only [OddVector.temp,a,Nat.cast_ofNat,OddVector.euler_match]
  norm_num

namespace OddLocal
open Complex Real Finset MeasureTheory OddDiagonal OMA.S_mo_224253
noncomputable section
def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
def atom (t x : ℝ) : ℂ := Complex.exp ((-t:ℂ)+(x:ℂ)*I)
def leftEnd := -Real.pi/2
def rightEnd := 3*Real.pi/2
def circle (f : ℝ → ℂ) := ∫ x in leftEnd..rightEnd,f x
def torus (f : ℝ → ℝ → ℂ) := circle (fun x => circle (f x))
lemma norm_cis (x : ℝ) : ‖cis x‖=1 := by simp [cis,Complex.norm_exp]
lemma norm_atom (t x : ℝ) : ‖atom t x‖=Real.exp (-t) := by simp [atom,Complex.norm_exp]
lemma cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by simp [cis,add_mul,Complex.exp_add]
lemma cis_zero : cis 0=1 := by simp [cis]
lemma atom_pow (t x : ℝ) (m : ℕ) : atom t x ^m=atom ((m:ℝ)*t) ((m:ℝ)*x) := by
  unfold atom;rw [←Complex.exp_nat_mul];push_cast;congr 1;ring
lemma cont_cis : Continuous cis := by unfold cis;fun_prop
lemma cont_atom (t : ℝ) : Continuous (atom t) := by unfold atom;fun_prop
lemma circle_const_mul (c : ℂ) (f : ℝ → ℂ) : circle (fun x => c*f x)=c*circle f :=
  intervalIntegral.integral_const_mul _ _
lemma circle_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i∈s,Continuous (f i)) :
    circle (fun x => ∑ i∈s,f i x)=∑ i∈s,circle (f i) :=
  intervalIntegral.integral_finsetSum (fun i hi => (h i hi).intervalIntegrable ..)

lemma circle_character (a b : ℕ) :
    circle (fun x => cis (((a:ℝ)-b)*x)) = if a=b then ((2*Real.pi:ℝ):ℂ) else 0 := by
  by_cases eq : a=b
  · subst b;simp [circle,cis_zero,leftEnd,rightEnd];ring
  · rw [if_neg eq]
    let k : ℤ := (a:ℤ)-b
    have hk : (k:ℂ)≠0 := by dsimp [k];exact_mod_cast sub_ne_zero.mpr (show (a:ℤ)≠b by exact_mod_cast eq)
    have E (x : ℝ) : cis (((a:ℝ)-b)*x)=Complex.exp (((k:ℂ)*I)*x) := by
      simp [cis,k];ring_nf
    simp_rw [circle,E]
    rw [integral_exp_mul_complex (mul_ne_zero hk I_ne_zero)]
    have p := Complex.exp_int_mul_two_pi_mul_I k
    have s : ((k:ℂ)*I)*rightEnd= (k:ℂ)*(2*Real.pi*I)+((k:ℂ)*I)*leftEnd := by
      unfold rightEnd leftEnd;push_cast;ring
    rw [s,Complex.exp_add,p,one_mul,sub_self,zero_div]

def boltz (t : ℝ) (a b : ℕ) : ℂ := (Real.exp (-t*((a:ℝ)+b)):ℂ)
def charTerm (n a b : ℕ) (t x y : ℝ) : ℂ :=
  boltz t a b * cis (((a:ℝ)-n)*x) * cis (((b:ℝ)-n)*y)
def finitePoly (n : ℕ) (t x y : ℝ) : ℂ :=
  cis (-(n:ℝ)*(x+y)) * ∑ w : Cfg 2 n,
    atom t x ^ (total w 0) * atom t y ^ (total w 1)

lemma char_eq (n a b : ℕ) (t x y : ℝ) :
    cis (-(n:ℝ)*(x+y))*(atom t x ^ a * atom t y ^ b)=charTerm n a b t x y := by
  rw [atom_pow,atom_pow];unfold charTerm boltz cis atom
  rw [Complex.ofReal_exp]
  simp only [←Complex.exp_add];push_cast;congr 1;ring

theorem exact_fourier (n : ℕ) (t : ℝ) :
    torus (finitePoly n t)=((2*Real.pi:ℝ):ℂ)^2*(diagonalCount 2 n:ℂ)*boltz t n n := by
  classical
  have pol (x y : ℝ) : finitePoly n t x y=∑ w : Cfg 2 n,charTerm n (total w 0) (total w 1) t x y := by
    simp only [finitePoly,mul_sum,char_eq]
  have iy (w : Cfg 2 n) (x : ℝ) :
      circle (charTerm n (total w 0) (total w 1) t x)=
      (boltz t (total w 0) (total w 1)*cis (((total w 0:ℝ)-n)*x))*
        (if total w 1=n then ((2*Real.pi:ℝ):ℂ) else 0) := by
    unfold charTerm;rw [circle_const_mul,circle_character]
  have pe : finitePoly n t = fun x y => ∑ w : Cfg 2 n,charTerm n (total w 0) (total w 1) t x y := funext (fun x => funext (pol x))
  rw [pe];unfold torus
  have inn (x : ℝ) :
      circle (fun y => ∑ w : Cfg 2 n,charTerm n (total w 0) (total w 1) t x y)=
         ∑ w : Cfg 2 n,circle (charTerm n (total w 0) (total w 1) t x) := by
    apply circle_sum;intro w _;unfold charTerm cis;fun_prop
  simp_rw [inn,iy]
  rw [circle_sum]
  · have out (w : Cfg 2 n) :
        circle (fun x => boltz t (total w 0) (total w 1)*cis (((total w 0:ℝ)-n)*x)*
         (if total w 1=n then ((2*Real.pi:ℝ):ℂ) else 0))=
        if ∀ i,total w i=n then ((2*Real.pi:ℝ):ℂ)^2*boltz t n n else 0 := by
      have e : (∀ i,total w i=n) ↔ total w 0=n ∧ total w 1=n := by
        constructor
        · exact fun h => ⟨h 0,h 1⟩
        · rintro ⟨a,b⟩ i;fin_cases i <;> assumption
      simp only [e];unfold circle
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
      change (_*circle (fun x => cis (((total w 0:ℝ)-n)*x)))*_=_
      rw [circle_character]
      by_cases H : total w 0=n <;> by_cases J : total w 1=n <;> simp [H,J]; ring
    simp_rw [out]
    rw [←sum_filter,sum_const,nsmul_eq_mul,OddDiagonal.diag_card (by decide)];ring
  · intro w _;unfold cis;fun_prop
end
end OddLocal

namespace OddLocal
open Finset Complex OddDiagonal
noncomputable section
def zpart {n : ℕ} (t x y : ℝ) (v : V 2 n) :=
  atom t x ^ val v 0 * atom t y ^ val v 1
def poly (n : ℕ) (t x y : ℝ) := ∑ w : Cfg 2 n,atom t x^(total w 0)*atom t y^(total w 1)
def rowN (n : ℕ) (t x : ℝ) := ∑ j : Fin n,atom t x^(2*(j:ℕ)+1)
def row (t x : ℝ) := atom t x/(1-(atom t x)^2)
def m (k : ℕ) : ℝ := (k:ℝ)+1
def termN (n : ℕ) (t x y : ℝ) (k : ℕ) :=
  rowN n (m k*t) (m k*x) * rowN n (m k*t) (m k*y)
def term (t x y : ℝ) (k : ℕ) :=
  row (m k*t) (m k*x) * row (m k*t) (m k*y)
def cap (n : ℕ) (t x y : ℝ) (k : ℕ) :=
  termN n (((n:ℝ)+1)*t) (((n:ℝ)+1)*x) (((n:ℝ)+1)*y) k
def finiteSeries (n : ℕ) (t x y : ℝ) (k : ℕ) := (termN n t x y k-cap n t x y k)/(m k:ℂ)
def fullSeries (t x y : ℝ) (k : ℕ) := term t x y k/(m k:ℂ)
def FL (n : ℕ) (t x y : ℝ) := ∑' k,finiteSeries n t x y k
def L (t x y : ℝ) := ∑' k,fullSeries t x y k
lemma mp (k : ℕ) : 0 < m k := by dsimp [m];positivity
lemma atom_lt {t : ℝ} (ht : 0<t) (x : ℝ) : ‖atom t x‖<1 := by
  rw [norm_atom,←Real.exp_zero,Real.exp_lt_exp];linarith
lemma zpart_lt {t : ℝ} (ht : 0<t) (x y : ℝ) {n : ℕ} (v : V 2 n) : ‖zpart t x y v‖<1 := by
  rw [zpart,norm_mul,norm_pow,norm_pow]
  have A := pow_lt_one₀ (norm_nonneg _) (atom_lt ht x) (show val v 0≠0 by dsimp [OddDiagonal.val];omega)
  have B := pow_lt_one₀ (norm_nonneg _) (atom_lt ht y) (show val v 1≠0 by dsimp [OddDiagonal.val];omega)
  exact (mul_lt_mul_of_pos_right A (by rw [norm_atom];positivity)).trans (by simpa using B)

lemma poly_prod (n : ℕ) (t x y : ℝ) :
    poly n t x y=∏ v : V 2 n,∑ j : Fin (n+1),(zpart t x y v)^(j:ℕ) := by
  classical
  rw [Fintype.prod_sum];apply sum_congr rfl;intro w _
  simp only [zpart,mul_pow,prod_mul_distrib,total,←Finset.prod_pow_eq_pow_sum,←pow_mul,Nat.mul_comm]

lemma zpart_sum (n k : ℕ) (t x y : ℝ) :
    (∑ v : V 2 n,(zpart t x y v)^(k+1))=termN n t x y k := by
  classical
  unfold termN rowN
  rw [sum_mul_sum]
  rw [←(finTwoArrowEquiv (Fin n)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  simp only [zpart,mul_pow,←pow_mul]
  change atom t x^((2*(i:ℕ)+1)*(k+1))*atom t y^((2*(j:ℕ)+1)*(k+1))=_
  rw [Nat.mul_comm _ (k+1),Nat.mul_comm _ (k+1),pow_mul,pow_mul,atom_pow t x (k+1),atom_pow t y (k+1)]
  simp [m]

lemma zpart_cap (n k : ℕ) (t x y : ℝ) :
    (∑ v : V 2 n,((zpart t x y v)^(n+1))^(k+1))=cap n t x y k := by
  unfold cap;rw [←zpart_sum];apply sum_congr rfl;intro v _
  congr 1
  unfold zpart;rw [mul_pow]
  simp only [←pow_mul]
  rw [Nat.mul_comm _ (n+1),Nat.mul_comm _ (n+1),pow_mul,pow_mul,atom_pow t x (n+1),atom_pow t y (n+1)]
  push_cast;rfl

lemma finite_has (n : ℕ) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    HasSum (finiteSeries n t x y) (∑ v : V 2 n,(-Complex.log (1-zpart t x y v) - -Complex.log (1-(zpart t x y v)^(n+1)))) := by
  classical
  have f (v : V 2 n) := (Complex.hasSum_taylorSeries_neg_log' (zpart_lt ht x y v)).sub
    (Complex.hasSum_taylorSeries_neg_log' (z:=(zpart t x y v)^(n+1)) (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (zpart_lt ht x y v) (by omega)))
  apply (hasSum_sum (s:=univ) (fun v _ => f v)).congr_fun
  intro k
  simp only [finiteSeries,←zpart_sum,←zpart_cap,m,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    sub_div,Finset.sum_div,sum_sub_distrib]

lemma poly_exp (n : ℕ) {t : ℝ} (ht : 0<t) (x y : ℝ) : poly n t x y=Complex.exp (FL n t x y) := by
  classical
  rw [poly_prod,FL,(finite_has n ht x y).tsum_eq,Complex.exp_sum]
  apply prod_congr rfl;intro v _
  let z := zpart t x y v
  have hz : ‖z‖<1 := zpart_lt ht x y v
  have ne : z≠1 := fun h => by simp [h] at hz
  have hp : z^(n+1)≠1 := fun h => by
    have b := pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n);rw [←norm_pow,h,norm_one] at b;exact lt_irrefl _ b
  change ∑ j : Fin (n+1),z^(j:ℕ)=Complex.exp (-Complex.log (1-z) - -Complex.log (1-z^(n+1)))
  rw [sub_neg_eq_add,Complex.exp_add,Complex.exp_neg,Complex.exp_log (sub_ne_zero.mpr ne.symm),Complex.exp_log (sub_ne_zero.mpr hp.symm),
    Fin.sum_univ_eq_sum_range,geom_sum_eq ne]
  field_simp;ring
end
end OddLocal

namespace OddLocal
open Finset
noncomputable section
def s (t : ℝ) := 1/(2*Real.sinh t)
lemma sp {t : ℝ} (ht : 0<t) : 0 < s t := one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ht))
lemma s_le {t : ℝ} (ht : 0<t) : s t ≤ 1/(2*t) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht.le) (by norm_num)
lemma decay_lt {t : ℝ} (ht : 0<t) : Real.exp (-t)<1 := by rw [←Real.exp_zero,Real.exp_lt_exp];linarith
lemma s_eq {t : ℝ} (ht : 0<t) : s t=Real.exp (-t)/(1-Real.exp (-t)^2) := by
  have e := Real.exp_pos t
  have p := Real.sinh_pos_iff.mpr ht
  have h : Real.exp (-t)^2<1 := pow_lt_one₀ (Real.exp_pos _).le (decay_lt ht) (by decide)
  unfold s;apply (div_eq_div_iff (by positivity) (sub_ne_zero.mpr h.ne')).mpr
  rw [Real.sinh_eq,Real.exp_neg];field_simp

lemma s_has {t : ℝ} (ht : 0<t) : HasSum (fun j : ℕ => (Real.exp (-t))^(2*j+1)) (s t) := by
  have b := pow_lt_one₀ (Real.exp_pos _).le (decay_lt ht) (show (2:ℕ)≠0 by decide)
  have H := (hasSum_geometric_of_lt_one (sq_nonneg (Real.exp (-t))) b).mul_right (Real.exp (-t))
  rw [s_eq ht,div_eq_inv_mul]
  apply H.congr_fun;intro j;rw [←pow_mul,pow_succ]

lemma rowN_eq (n : ℕ) {t : ℝ} (ht : 0<t) (x : ℝ) :
    rowN n t x=row t x*(1-(atom t x)^(2*n)) := by
  let z := atom t x
  have b := pow_lt_one₀ (norm_nonneg z) (atom_lt ht x) (show (2:ℕ)≠0 by decide)
  have ne : z^2≠1 := fun h => by rw [←norm_pow,h,norm_one] at b;exact lt_irrefl _ b
  change (∑ i : Fin n,z^(2*(i:ℕ)+1))=z/(1-z^2)*(1-z^(2*n))
  have E (i : ℕ) : z^(2*i+1)=(z^2)^i*z := by rw [pow_succ,pow_mul]
  simp_rw [E];rw [←sum_mul,Fin.sum_univ_eq_sum_range,geom_sum_eq ne,pow_mul z 2 n]
  field_simp;ring

lemma norm_rowN_le (n : ℕ) {t : ℝ} (ht : 0<t) (x : ℝ) : ‖rowN n t x‖ ≤ s t := by
  unfold rowN
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,norm_atom]
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (-t)^(2*j+1)),←(s_has ht).tsum_eq]
  exact (s_has ht).summable.sum_le_tsum _ (fun i _ => pow_nonneg (Real.exp_pos _).le _)
lemma row_le {t : ℝ} (ht : 0<t) (x : ℝ) : ‖row t x‖ ≤ s t := by
  rw [row,norm_div,norm_atom,s_eq ht]
  have b := pow_lt_one₀ (Real.exp_pos _).le (decay_lt ht) (show (2:ℕ)≠0 by decide)
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr b)
  calc 1-Real.exp (-t)^2 = ‖(1:ℂ)‖-‖(atom t x)^2‖ := by rw [norm_one,norm_pow,norm_atom]
       _ ≤ _ := norm_sub_norm_le _ _

lemma row_zero {t : ℝ} (ht : 0<t) : row t 0=(s t:ℂ) := by
  simp [row,atom,s_eq ht,Complex.ofReal_exp]
lemma rowN_error (n : ℕ) {t : ℝ} (ht : 0<t) (x : ℝ) :
    ‖row t x-rowN n t x‖ ≤ s t*Real.exp (-(2*(n:ℝ)*t)) := by
  rw [rowN_eq n ht x,show row t x - row t x*(1-atom t x^(2*n))=row t x*atom t x^(2*n) by ring,norm_mul,norm_pow,norm_atom,←Real.exp_nat_mul]
  push_cast
  rw [show (2*(n:ℝ))*(-t)=-(2*(n:ℝ)*t) by ring]
  exact mul_le_mul_of_nonneg_right (row_le ht x) (Real.exp_pos _).le

lemma s_half {t : ℝ} (ht : 0<t) : s t ≤ Real.exp (-(t/2))/t := by
  let z := Real.exp (-(t/2))
  have zp : 0<z := Real.exp_pos _
  have zl : z<1 := decay_lt (by positivity)
  have D : Real.exp (-t)=z^2 := by dsimp [z];rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  have zz := pow_lt_one₀ zp.le zl (show (2:ℕ)≠0 by decide)
  have z4 := pow_lt_one₀ (sq_nonneg z) zz (show (2:ℕ)≠0 by decide)
  calc s t ≤ z*s (t/2) := by
         rw [s_eq ht,s_eq (show 0<t/2 by positivity),D]
         change z^2/(1-(z^2)^2)≤z*(z/(1-z^2))
         rw [←mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr z4) (sub_pos.mpr zz)]
         nlinarith only [mul_nonneg (sq_nonneg z) (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr zz.le))]
       _ ≤ _ := by
         apply (mul_le_mul_of_nonneg_left (s_le (show 0<t/2 by positivity)) zp.le).trans_eq
         dsimp only [z];ring_nf
end
end OddLocal

namespace OddLocal
open Finset Filter
noncomputable section
lemma norm_tsum_le_tsum_of_norm_bounded {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : α → E} {g : α → ℝ}
    (hg : Summable g) (h : ∀ i,‖f i‖≤g i) : ‖∑' i,f i‖≤∑' i,g i :=
  (hg.of_norm_bounded h).hasSum.norm_le_of_bounded hg.hasSum h

def W (k : ℕ) : ℝ := 1/(m k)^3
def C := (∑' k,W k)/4
def realTerm (t : ℝ) (k : ℕ) := (s (m k*t))^2/m k
def F (t : ℝ) := ∑' k,realTerm t k
lemma Wpos (k : ℕ) : 0<W k := by dsimp [W];exact one_div_pos.mpr (pow_pos (mp k) _)
lemma Wsum : Summable W := by
  change Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^3)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1<3))
lemma Cpos : 0<C := by
  have H := Wsum.le_tsum 0 (fun i _ => (Wpos i).le)
  unfold C;exact div_pos ((Wpos 0).trans_le H) (by norm_num)
lemma coeff_match : OMA.S_mo_224253.coefficient 2=C := by dsimp [OMA.S_mo_224253.coefficient,C,W,m];norm_num
lemma realTerm_pos {t : ℝ} (ht : 0<t) (k : ℕ) : 0<realTerm t k :=
  div_pos (pow_pos (sp (mul_pos (mp k) ht)) 2) (mp k)
lemma realTerm_le {t : ℝ} (ht : 0<t) (k : ℕ) : realTerm t k ≤ (1/(4*t^2))*W k := by
  unfold realTerm W
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sp (mul_pos (mp k) ht)).le (s_le (mul_pos (mp k) ht)) 2) (mp k).le).trans_eq
  field_simp [(mp k).ne'];ring
lemma normTerm {t : ℝ} (ht : 0<t) (x y : ℝ) (k : ℕ) : ‖fullSeries t x y k‖≤realTerm t k := by
  simp only [fullSeries,term,realTerm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mp k),sq]
  apply div_le_div_of_nonneg_right _ (mp k).le
  exact mul_le_mul (row_le (mul_pos (mp k) ht) _) (row_le (mul_pos (mp k) ht) _) (norm_nonneg _) (sp (mul_pos (mp k) ht)).le
lemma realSum {t : ℝ} (ht : 0<t) : Summable (realTerm t) :=
  (Wsum.mul_left (1/(4*t^2))).of_nonneg_of_le (fun i => (realTerm_pos ht i).le) (realTerm_le ht)
lemma fullSum {t : ℝ} (ht : 0<t) (x y : ℝ) : Summable (fullSeries t x y) :=
  (realSum ht).of_norm_bounded (normTerm ht x y)
lemma L_zero {t : ℝ} (ht : 0<t) : L t 0 0=(F t:ℂ) := by
  unfold L F;rw [Complex.ofReal_tsum];apply tsum_congr;intro k
  simp [fullSeries,term,realTerm,row_zero (mul_pos (mp k) ht),sq]
lemma re_L_le {t : ℝ} (ht : 0<t) (x y : ℝ) : (L t x y).re≤F t :=
  (Complex.re_le_norm _).trans (norm_tsum_le_tsum_of_norm_bounded (realSum ht) (normTerm ht x y))
lemma loss_first {t : ℝ} (ht : 0<t) (x y : ℝ) :
    (L t x y).re-F t ≤ (row t x*row t y).re-(s t)^2 := by
  have hs := fullSum ht x y
  have rs := realSum ht
  rw [L,F,←hs.sum_add_tsum_nat_add 1,←rs.sum_add_tsum_nat_add 1]
  simp only [sum_range_one,Complex.add_re]
  have g := norm_tsum_le_tsum_of_norm_bounded ((summable_nat_add_iff 1).mpr rs) (fun k => normTerm ht x y (k+1))
  have re := (Complex.re_le_norm _).trans g
  simp only [fullSeries,term,realTerm,m,Nat.cast_zero,zero_add,one_mul,Complex.ofReal_one,div_one] at *
  linarith
lemma continuous_row {t : ℝ} (ht : 0<t) : Continuous (row t) := by
  unfold row
  apply (cont_atom t).div (continuous_const.sub ((cont_atom t).pow 2))
  intro x
  apply sub_ne_zero.mpr
  intro e
  change (1:ℂ)=atom t x^2 at e
  have h := pow_lt_one₀ (norm_nonneg _) (atom_lt ht x) (show (2:ℕ)≠0 by decide)
  rw [←norm_pow,←e,norm_one] at h;exact lt_irrefl _ h
lemma continuous_L {t : ℝ} (ht : 0<t) : Continuous (fun p : ℝ×ℝ => L t p.1 p.2) := by
  apply continuous_tsum _ (realSum ht)
  · intro k p;exact normTerm ht p.1 p.2 k
  · intro k
    apply Continuous.div_const
    apply Continuous.mul
    · exact (continuous_row (mul_pos (mp k) ht)).comp (continuous_fst.const_mul _)
    · exact (continuous_row (mul_pos (mp k) ht)).comp (continuous_snd.const_mul _)
end
end OddLocal

namespace OddLocal
open Real Filter
open scoped Topology
noncomputable section
def oddR (j : ℕ) : ℝ := 2*(j:ℝ)+1
def mterm (d : ℕ) (x : ℝ) (j : ℕ) := (oddR j)^d*exp (-x*oddR j)
def Md (d : ℕ) (x : ℝ) := ∑' j,mterm d x j
def momentConstant (d : ℕ) : ℝ := (2:ℝ)^d*(d.factorial:ℝ)
lemma odd_pos (j : ℕ) : 0<oddR j := by dsimp [oddR];positivity
lemma mterm_nn (d : ℕ) (x : ℝ) (j : ℕ) : 0 ≤ mterm d x j := mul_nonneg (pow_nonneg (odd_pos j).le _) (exp_pos _).le
lemma md_nn (d : ℕ) (x : ℝ) : 0 ≤ Md d x := tsum_nonneg (mterm_nn d x)
lemma momentConstant_pos (d : ℕ) : 0 < momentConstant d := by dsimp [momentConstant];positivity
lemma decay_pow (t : ℝ) (j : ℕ) : exp (-t*oddR j)=(exp (-t))^(2*j+1) := by
  rw [←Real.exp_nat_mul];push_cast;unfold oddR;congr 1;ring
lemma mterm_bound (d : ℕ) {x : ℝ} (hx : 0<x) (j : ℕ) :
    mterm d x j ≤ (momentConstant d / x^d)*exp (-(x/2)*oddR j) := by
  let y := (x/2)*oddR j
  have yp : 0<y := mul_pos (by positivity) (odd_pos j)
  have fac : (0:ℝ)<d.factorial := by positivity
  have H := (div_le_iff₀ fac).mp (Real.pow_div_factorial_le_exp y yp.le d)
  have f := mul_le_mul_of_nonneg_right H (show 0 ≤ exp (-y)*exp (-y) by positivity)
  have e : exp y* (exp (-y)*exp (-y))=exp (-y) := by rw [←exp_add,←exp_add];congr 1;ring
  have lhs : exp (-y)*exp (-y)=exp (-x*oddR j) := by rw [←exp_add];congr 1;dsimp [y];ring
  have H' : y^d*exp (-x*oddR j)≤(d.factorial:ℝ)*exp (-y) := by
    calc y^d*exp (-x*oddR j) = y^d*(exp (-y)*exp (-y)) := by rw [lhs]
         _ ≤ _ := f
         _ = (d.factorial:ℝ)*exp (-y) := by rw [mul_right_comm (exp y),e,mul_comm]
  have x2 : 0<(2:ℝ)^d := by positivity
  have repr : y^d = (x^d/(2:ℝ)^d)*(oddR j)^d := by dsimp [y];rw [mul_pow,div_pow]
  rw [repr] at H'
  have a := (div_le_iff₀ x2).mp (show (x^d*((oddR j)^d*exp (-x*oddR j)))/(2:ℝ)^d ≤ (d.factorial:ℝ)*exp (-y) by convert H' using 1; ring)
  rw [show -(x/2)*oddR j = -y by dsimp [y];ring]
  unfold mterm momentConstant;rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hx d)];nlinarith only [a]

lemma md_has (d : ℕ) {x : ℝ} (hx : 0<x) : HasSum (mterm d x) (Md d x) := by
  have h := (s_has (show 0<x/2 by positivity)).summable.mul_left (momentConstant d/x^d)
  exact (h.of_nonneg_of_le (mterm_nn d x) (fun j => by rw [←decay_pow];exact mterm_bound d hx j)).hasSum
lemma md_bound (d : ℕ) {x : ℝ} (hx : 0<x) : Md d x ≤ momentConstant d / x^(d+1) := by
  have h := (s_has (show 0<x/2 by positivity)).mul_left (momentConstant d/x^d)
  apply (hasSum_le (fun j => by rw [←decay_pow];exact mterm_bound d hx j) (md_has d hx) h).trans
  have b := mul_le_mul_of_nonneg_left (s_le (show 0<x/2 by positivity)) (div_nonneg (momentConstant_pos d).le (pow_pos hx d).le)
  apply b.trans_eq
  rw [pow_succ];ring_nf

lemma md_zero {x : ℝ} (hx : 0<x) : Md 0 x=s x := by
  apply (md_has 0 hx).unique
  apply (s_has hx).congr_fun
  intro j;rw [mterm,pow_zero,one_mul,decay_pow]

lemma md_one_formula {x : ℝ} (hx : 0<x) :
    Md 1 x = exp (-x)*(1+exp (-x)^2)/(1-exp (-x)^2)^2 := by
  let z := exp (-x)
  let p := z^2
  have hp : ‖p‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)];exact pow_lt_one₀ (exp_pos _).le (decay_lt hx) (by decide)
  have f := (((hasSum_coe_mul_geometric_of_norm_lt_one hp).mul_left (2:ℝ)).add (hasSum_geometric_of_norm_lt_one hp)).mul_left z
  have e : z*(2*(p/(1-p)^2)+(1-p)⁻¹)=exp (-x)*(1+exp (-x)^2)/(1-exp (-x)^2)^2 := by
    have h : 1-p≠0 := by have b := (le_abs_self p).trans_lt hp;linarith
    change z*(2*(p/(1-p)^2)+(1-p)⁻¹)=z*(1+p)/(1-p)^2;field_simp;ring
  rw [←e]
  apply (md_has 1 hx).unique
  apply f.congr_fun;intro j
  rw [mterm,decay_pow,pow_one,pow_succ,pow_mul]
  change (2*(j:ℝ)+1)*(p^j*z)=_;ring

lemma md_two_formula {x : ℝ} (hx : 0<x) :
    Md 2 x = exp (-x)*(1+6*exp (-x)^2+exp (-x)^4)/(1-exp (-x)^2)^3 := by
  let z := exp (-x)
  let p := z^2
  have hp : ‖p‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)];exact pow_lt_one₀ (exp_pos _).le (decay_lt hx) (by decide)
  have f := ((((hasSum_choose_mul_geometric_of_norm_lt_one 2 hp).mul_left (8:ℝ)).sub
      ((hasSum_coe_mul_geometric_of_norm_lt_one hp).mul_left (8:ℝ))).sub ((hasSum_geometric_of_norm_lt_one hp).mul_left (7:ℝ))).mul_left z
  have e : z*(8*(1/(1-p)^(2+1))-8*(p/(1-p)^2)-7*(1-p)⁻¹)=exp (-x)*(1+6*exp (-x)^2+exp (-x)^4)/(1-exp (-x)^2)^3 := by
    have h : 1-p≠0 := by have b := (le_abs_self p).trans_lt hp;linarith
    rw [show exp (-x)^4=p^2 by dsimp [p,z];ring]
    change z*_=z*(1+6*p+p^2)/(1-p)^3
    field_simp;ring
  rw [←e]
  apply (md_has 2 hx).unique
  apply f.congr_fun;intro j
  rw [mterm,decay_pow,pow_succ (exp (-x)) (2*j),pow_mul,Nat.cast_choose_two]
  change (2*(j:ℝ)+1)^2*(p^j*z)=_
  push_cast;ring
end
end OddLocal

namespace OddLocal
open Real Filter OMA.S_mo_224253
open scoped Topology
noncomputable section
lemma ratio_sinh_lim : Tendsto (fun x : ℝ => x/sinh x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sinh x/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using h.inv₀ (by norm_num)
lemma scaled_s_lim : Tendsto (fun x => x*s x) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  apply (ratio_sinh_lim.div_const 2).congr;intro x;dsimp [s];ring
lemma id_pos_lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds
lemma mul_pos_lim {a : ℝ} (ha : 0<a) : Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using id_pos_lim.const_mul a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t);exact mul_pos ha ht
lemma md_one_s {x : ℝ} (hx : 0<x) : Md 1 x=(2*cosh x)*(s x)^2 := by
  rw [md_one_formula hx,s_eq hx,cosh_eq]
  have ne : 1-exp (-x)^2≠0 := sub_ne_zero.mpr (pow_lt_one₀ (exp_pos _).le (decay_lt hx) (show (2:ℕ)≠0 by decide)).ne'
  have H : exp x=(exp (-x))⁻¹ := by rw [exp_neg,inv_inv]
  rw [H];field_simp [(exp_pos (-x)).ne']
lemma md_two_s {x : ℝ} (hx : 0<x) : Md 2 x=(exp x^2+6+exp (-x)^2)*(s x)^3 := by
  rw [md_two_formula hx,s_eq hx]
  have ne : 1-exp (-x)^2≠0 := sub_ne_zero.mpr (pow_lt_one₀ (exp_pos _).le (decay_lt hx) (show (2:ℕ)≠0 by decide)).ne'
  have H : exp x=(exp (-x))⁻¹ := by rw [exp_neg,inv_inv]
  rw [H];field_simp [(exp_pos (-x)).ne']

lemma scaled_md1 : Tendsto (fun x => x^2*Md 1 x) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have G := (Real.continuous_cosh.continuousAt.tendsto.comp id_pos_lim).const_mul 2 |>.mul (scaled_s_lim.pow 2)
  norm_num at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0<x)
  rw [md_one_s hx];ring
lemma scaled_md2 : Tendsto (fun x => x^3*Md 2 x) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
  have E := Real.continuous_exp.continuousAt.tendsto.comp id_pos_lim
  have N := Real.continuous_exp.continuousAt.tendsto.comp id_pos_lim.neg
  have G := ((((E.pow 2).add_const 6).add (N.pow 2)).mul (scaled_s_lim.pow 3))
  norm_num at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0<x)
  rw [md_two_s hx];ring

def driftK (x : ℝ) := x^3*Md 1 x*s x
lemma drift_repr {x : ℝ} (hx : 0<x) : driftK x=(cosh x)*(x/sinh x)^3/4 := by
  unfold driftK;rw [md_one_s hx];unfold s;ring
lemma sinh_small {x : ℝ} (hx : 0<x) (h : x≤1) : |sinh x-x|≤2*x^3 := by
  have a := Real.exp_bound (x:=x) (n:=3) (by rwa [abs_of_pos hx]) (by decide)
  have b := Real.exp_bound (x:=-x) (n:=3) (by rwa [abs_neg,abs_of_pos hx]) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg,abs_of_pos hx] at a b
  rw [sinh_eq];rcases abs_le.mp a with ⟨a1,a2⟩;rcases abs_le.mp b with ⟨b1,b2⟩
  apply abs_le.mpr;constructor <;> nlinarith [pow_pos hx 3]
lemma cosh_small {x : ℝ} (hx : 0<x) (h : x≤1) : |cosh x-1|≤2*x^2 := by
  have a := Real.abs_exp_sub_one_sub_id_le (x:=x) (by rwa [abs_of_pos hx])
  have b := Real.abs_exp_sub_one_sub_id_le (x:=-x) (by rwa [abs_neg,abs_of_pos hx])
  rw [cosh_eq];rcases abs_le.mp a with ⟨a1,a2⟩;rcases abs_le.mp b with ⟨b1,b2⟩
  apply abs_le.mpr;constructor <;> nlinarith [sq_nonneg x]
lemma drift_small {x : ℝ} (hx : 0<x) (h : x≤1) :
    |driftK x-1/4|≤2*x^2 := by
  let d := x/sinh x
  have hs := sinh_pos_iff.mpr hx
  have dp : 0≤d := div_nonneg hx.le hs.le
  have d1 : d≤1 := (div_le_one hs).mpr (self_le_sinh_iff.mpr hx.le)
  have De : 1-d≤2*x^2 := by
    have e : 1-d=(sinh x-x)/sinh x := by dsimp [d];field_simp
    rw [e,div_le_iff₀ hs]
    exact ((le_abs_self _).trans (sinh_small hx h)).trans (by nlinarith only [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hx.le) (sq_nonneg x)])
  have df : 1-d^3=(1-d)*(1+d+d^2) := by ring
  have dp3 : 0≤d^3 := pow_nonneg dp _
  have dq := pow_le_one₀ dp d1 (n:=2)
  have dc := pow_le_one₀ dp d1 (n:=3)
  have d3 : 1-d^3≤6*x^2 := by
    rw [df]
    have g := mul_le_mul De (show 1+d+d^2≤3 by linarith) (by positivity) (by positivity : 0≤2*x^2)
    linarith
  rw [drift_repr hx]
  change |cosh x*d^3/4-1/4|≤_
  have e : cosh x*d^3/4-1/4=((cosh x-1)*d^3+(d^3-1))/4 := by ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  have ca := abs_add_le ((cosh x-1)*d^3) (d^3-1)
  rw [abs_mul,abs_of_nonneg dp3,abs_of_nonpos (sub_nonpos.mpr dc)] at ca
  nlinarith only [ca,mul_le_mul (cosh_small hx h) dc dp3 (by positivity : 0≤2*x^2),d3]
end
end OddLocal

namespace OddLocal
open Real Filter
open scoped Topology
noncomputable section
def muTerm (t : ℝ) (k : ℕ) := Md 1 (m k*t)*s (m k*t)
def mu (t : ℝ) := ∑' k,muTerm t k
def err (x : ℝ) := (driftK x-1/4)/x
lemma muTerm_bound {t : ℝ} (ht : 0<t) (k : ℕ) :
    muTerm t k ≤ (1/t^3)*W k := by
  let x := m k*t
  have hp : 0<x := mul_pos (mp k) ht
  have b := md_bound 1 hp
  norm_num [momentConstant] at b
  apply (mul_le_mul b (s_le hp) (sp hp).le (by positivity)).trans_eq
  dsimp [x,W];field_simp [(mp k).ne']
lemma mu_has {t : ℝ} (ht : 0<t) : HasSum (muTerm t) (mu t) :=
  ((Wsum.mul_left (1/t^3)).of_nonneg_of_le (fun k => mul_nonneg (md_nn ..) (sp (mul_pos (mp k) ht)).le) (muTerm_bound ht)).hasSum
lemma err_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have b : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝 0) := by simpa using id_pos_lim.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact .of_forall (fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x (hx : 0<x) (h : x<1)
    rw [Real.norm_eq_abs,err,abs_div,abs_of_pos hx,div_le_iff₀ hx]
    nlinarith only [drift_small hx h.le]

lemma err_bound {x : ℝ} (hx : 0<x) : |err x|≤4 := by
  rw [err,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  by_cases h : x≤1
  · exact (drift_small hx h).trans (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h)])
  · have b := md_bound 1 hx
    norm_num [momentConstant] at b
    have H := mul_le_mul b (s_le hx) (sp hx).le (by positivity)
    have z : (2/x^2)*(1/(2*x))=1/x^3 := by ring
    rw [z] at H
    have e := (le_div_iff₀ (pow_pos hx 3)).mp H
    have p := mul_nonneg (md_nn 1 x) (sp hx).le
    unfold driftK
    apply abs_le.mpr;constructor <;> nlinarith [mul_nonneg (pow_pos hx 3).le p]
theorem mean_error : Tendsto (fun t : ℝ => t^2*(mu t-C/t^3)) (𝓝[>] 0) (𝓝 0) := by
  let g (t : ℝ) (k : ℕ) := err (m k*t)/(m k)^2
  have B : Summable (fun k : ℕ => 4/(m k)^2) := by
    have H := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))).mul_left (4:ℝ)
    simpa only [m,Nat.cast_add,Nat.cast_one,mul_one_div] using H
  have terms (k : ℕ) : Tendsto (fun t => g t k) (𝓝[>] 0) (𝓝 0) := by
    simpa [g,Function.comp_def] using (err_lim.comp (mul_pos_lim (mp k))).div_const ((m k)^2)
  have bound : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k,‖g t k‖ ≤ 4/(m k)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t) k
    dsimp only [g];rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (m k))]
    exact div_le_div_of_nonneg_right (err_bound (mul_pos (mp k) ht)) (sq_nonneg _)
  have G := tendsto_tsum_of_dominated_convergence B terms bound
  simp only [tsum_zero] at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  unfold C mu
  rw [div_div,←tsum_div_const,←(mu_has ht).summable.tsum_sub (Wsum.div_const _),←tsum_mul_left]
  apply tsum_congr;intro k
  dsimp [g,err,driftK,muTerm,W]
  field_simp [(mp k).ne']
end
end OddLocal

namespace OddLocal
open Real Filter
open scoped Topology
noncomputable section
def Qd (x : ℝ) := Md 2 x*s x
def Qc (x : ℝ) := Md 1 x ^ 2
def cov (f : ℝ→ℝ) (t : ℝ) := ∑' k,m k*f (m k*t)
lemma qd_bound {x : ℝ} (hx : 0<x) : ‖x^4*Qd x‖≤4 := by
  have b := md_bound 2 hx
  norm_num [momentConstant] at b
  have g := mul_le_mul b (s_le hx) (sp hx).le (by positivity)
  have ee : 8/x^3*(1/(2*x))=4/x^4 := by ring
  rw [ee,le_div_iff₀ (pow_pos hx 4)] at g
  unfold Qd;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.le 4) (mul_nonneg (md_nn 2 x) (sp hx).le))]
  nlinarith only [g]
lemma qc_bound {x : ℝ} (hx : 0<x) : ‖x^4*Qc x‖≤4 := by
  have b := md_bound 1 hx;norm_num [momentConstant] at b
  have g := pow_le_pow_left₀ (md_nn 1 x) b 2
  rw [show (2/x^2)^2=4/x^4 by ring,le_div_iff₀ (pow_pos hx 4)] at g
  unfold Qc;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.le 4) (sq_nonneg (Md 1 x)))]
  nlinarith only [g]
lemma qd_lim : Tendsto (fun x => x^4*Qd x) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have H := scaled_md2.mul scaled_s_lim
  rw [one_mul] at H
  apply H.congr;intro x;dsimp [Qd];ring
lemma qc_lim : Tendsto (fun x => x^4*Qc x) (𝓝[>] 0) (𝓝 (1/4:ℝ)) := by
  have H := scaled_md1.pow 2
  norm_num at H
  apply H.congr;intro x;dsimp [Qc];ring
lemma cov_has {t : ℝ} (ht : 0<t) {f : ℝ→ℝ} (bound : ∀ x,0<x → ‖x^4*f x‖≤4) :
    HasSum (fun k => m k*f (m k*t)) (cov f t) := by
  apply Summable.hasSum
  apply (Wsum.mul_left (4/t^4)).of_norm_bounded
  intro k
  have h := bound _ (mul_pos (mp k) ht)
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (mul_pos (mp k) ht).le _)] at h
  rw [norm_mul,Real.norm_of_nonneg (mp k).le]
  have e := (le_div_iff₀ (pow_pos (mul_pos (mp k) ht) 4)).mpr (show ‖f (m k*t)‖*(m k*t)^4≤4 by linarith only [h,mul_comm (‖f (m k*t)‖)])
  apply (mul_le_mul_of_nonneg_left e (mp k).le).trans_eq
  unfold W;field_simp [(mp k).ne']
theorem cov_lim {f : ℝ→ℝ} {v : ℝ} (lim : Tendsto (fun x => x^4*f x) (𝓝[>] 0) (𝓝 v))
    (bound : ∀ x,0<x → ‖x^4*f x‖≤4) :
    Tendsto (fun t => t^4*cov f t) (𝓝[>] 0) (𝓝 (v*(4*C))) := by
  let g (t : ℝ) (k : ℕ) := ((m k*t)^4*f (m k*t))*W k
  have h (k : ℕ) : Tendsto (fun t => g t k) (𝓝[>] 0) (𝓝 (v*W k)) :=
    (lim.comp (mul_pos_lim (mp k))).mul_const _
  have B : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k,‖g t k‖≤4*W k := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t) k
    dsimp only [g];rw [norm_mul,Real.norm_of_nonneg (Wpos k).le]
    exact mul_le_mul_of_nonneg_right (bound _ (mul_pos (mp k) ht)) (Wpos k).le
  have G := tendsto_tsum_of_dominated_convergence (Wsum.mul_left 4) h B
  rw [tsum_mul_left,show (∑' k,W k)=4*C by unfold C;ring] at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  rw [cov,←tsum_mul_left]
  apply tsum_congr;intro k;dsimp [g,W];field_simp [(mp k).ne']
end
end OddLocal

namespace OddLocal
open Real Finset
open Complex (I)
noncomputable section
abbrev Pair := ℕ×ℕ
def joint (d e : ℕ) (t : ℝ) (z : Pair) := mterm d t z.1*mterm e t z.2
def ang (p q : ℝ) (z : Pair) := p*oddR z.1 + q*oddR z.2
def jet (u : ℝ) : ℂ := 1+(u:ℂ)*I-(u:ℂ)^2/2
def jointJet (t p q : ℝ) (z : Pair) := (joint 0 0 t z:ℂ)*jet (ang p q z)
def oneChar (t p : ℝ) (j : ℕ) := (exp (-t*oddR j):ℂ)*cis (p*oddR j)

lemma joint_has (d e : ℕ) {t : ℝ} (ht : 0<t) :
    HasSum (joint d e t) (Md d t*Md e t) :=
  (md_has d ht).mul (md_has e ht) ((md_has d ht).summable.mul_of_nonneg (md_has e ht).summable (mterm_nn d t) (mterm_nn e t))
lemma joint_c (d e : ℕ) {t : ℝ} (ht : 0<t) :
    HasSum (fun z => (joint d e t z:ℂ)) ((Md d t*Md e t:ℝ):ℂ) :=
  Complex.hasSum_ofReal.mpr (joint_has d e ht)

lemma oneChar_eq (t p : ℝ) (j : ℕ) : oneChar t p j=atom t p^(2*j+1) := by
  rw [atom_pow,oneChar,cis,atom,Complex.ofReal_exp,←Complex.exp_add];congr 1
  dsimp [oddR];push_cast;ring
lemma oneChar_has {t : ℝ} (ht : 0<t) (p : ℝ) : HasSum (oneChar t p) (row t p) := by
  let z := atom t p
  have b : ‖z^2‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (atom_lt ht p) (by decide)
  have H := (hasSum_geometric_of_norm_lt_one b).mul_right z
  rw [row,div_eq_inv_mul]
  apply H.congr_fun;intro j;rw [oneChar_eq,pow_succ,pow_mul]
lemma oneChar_norm (t p : ℝ) (j : ℕ) : ‖oneChar t p j‖=mterm 0 t j := by
  rw [oneChar,norm_mul,norm_cis,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_one];simp only [mterm,pow_zero,one_mul]

lemma Jchar {t : ℝ} (ht : 0<t) (p q : ℝ) :
    HasSum (fun z : Pair => (joint 0 0 t z:ℂ)*cis (ang p q z)) (row t p*row t q) := by
  have b (u : ℝ) : Summable (fun j => ‖oneChar t u j‖) := by
    simpa only [oneChar_norm] using (md_has 0 ht).summable
  apply ((oneChar_has ht p).mul (oneChar_has ht q) (summable_mul_of_summable_norm (b p) (b q))).congr_fun
  intro z;dsimp [joint,mterm,ang,oneChar];rw [cis_add];push_cast;ring

lemma jet_bound (u : ℝ) : ‖cis u-jet u‖ ≤ 4*|u|^3 := by
  have N : ‖(u:ℂ)*I‖=|u| := by simp
  by_cases h : |u|≤1
  · have e := Complex.exp_bound (x:=(u:ℂ)*I) (n:=3) (N ▸ h) (by decide)
    have eq : (∑ m ∈ Finset.range 3,((u:ℂ)*I)^m/m.factorial)=jet u := by
      norm_num [Finset.sum_range_succ,Nat.factorial,jet,mul_pow,Complex.I_sq];ring
    rw [eq,N] at e
    norm_num [Nat.factorial] at e
    exact e.trans (by nlinarith [pow_nonneg (abs_nonneg u) 3])
  · have a := norm_sub_le (cis u) (jet u)
    have b := norm_sub_le (1+(u:ℂ)*I) ((u:ℂ)^2/2)
    have c := norm_add_le (1:ℂ) ((u:ℂ)*I)
    rw [norm_cis] at a
    rw [norm_one,N] at c
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs] at b
    norm_num at b
    change ‖jet u‖≤_ at b
    have u1 : 1≤|u| := le_of_not_ge h
    have u2 : 1≤|u|^2 := one_le_pow₀ u1
    have u3 : |u|^2≤|u|^3 := by rw [pow_succ];exact le_mul_of_one_le_right (sq_nonneg _) u1
    rw [←sq_abs u] at b
    nlinarith only [a,b,c,u1,u2,u3,mul_nonneg (abs_nonneg u) (sub_nonneg.mpr u1)]

def quad (t p q : ℝ) := (p^2+q^2)*(Md 2 t*s t)+2*p*q*(Md 1 t)^2
def J (t p q : ℝ) : ℂ := ((s t)^2:ℝ)+((p+q)*(Md 1 t*s t):ℝ)*I-(quad t p q:ℂ)/2
lemma jet_has {t : ℝ} (ht : 0<t) (p q : ℝ) : HasSum (jointJet t p q) (J t p q) := by
  let c (d e : ℕ) := joint_c d e ht
  have H := (((c 0 0).add ((c 1 0).mul_left ((p:ℂ)*I))).add ((c 0 1).mul_left ((q:ℂ)*I))).sub
    ((((c 2 0).mul_left ((p:ℂ)^2/2)).add ((c 1 1).mul_left ((p:ℂ)*q))).add ((c 0 2).mul_left ((q:ℂ)^2/2)))
  have eq : J t p q = _ := (show J t p q = ((Md 0 t*Md 0 t:ℝ):ℂ) + (p:ℂ)*I*((Md 1 t*Md 0 t:ℝ):ℂ) +
      (q:ℂ)*I*((Md 0 t*Md 1 t:ℝ):ℂ) - (((p:ℂ)^2/2*((Md 2 t*Md 0 t:ℝ):ℂ) +
      (p:ℂ)*q*((Md 1 t*Md 1 t:ℝ):ℂ))+(q:ℂ)^2/2*((Md 0 t*Md 2 t:ℝ):ℂ)) by
    rw [md_zero ht];dsimp [J,quad];push_cast;ring)
  rw [eq]
  apply H.congr_fun;intro z
  dsimp [jointJet,joint,mterm,jet,ang];push_cast;ring
end
end OddLocal

namespace OddLocal
open Real
open Complex (I)
noncomputable section
def cubicTerm (t : ℝ) (z : Pair) := joint 3 0 t z + 3*joint 2 1 t z + 3*joint 1 2 t z + joint 0 3 t z
def cubic (t : ℝ) := Md 3 t*Md 0 t + 3*(Md 2 t*Md 1 t) + 3*(Md 1 t*Md 2 t) + Md 0 t*Md 3 t
lemma cubic_has {t : ℝ} (ht : 0<t) : HasSum (cubicTerm t) (cubic t) :=
  ((((joint_has 3 0 ht).add ((joint_has 2 1 ht).mul_left 3)).add ((joint_has 1 2 ht).mul_left 3)).add (joint_has 0 3 ht))
lemma cubic_le {t : ℝ} (ht : 0<t) : cubic t ≤ 192/t^5 := by
  have a := md_bound 0 ht;have b := md_bound 1 ht;have c := md_bound 2 ht;have d := md_bound 3 ht
  norm_num [momentConstant,Nat.factorial] at a b c d
  have u := mul_le_mul d a (md_nn 0 t) (by positivity)
  have v := mul_le_mul c b (md_nn 1 t) (by positivity)
  calc cubic t ≤ 2*(48/t^4*t⁻¹)+6*(8/t^3*(2/t^2)) := by dsimp [cubic];nlinarith only [u,v]
       _ = _ := by ring

lemma phase_cubic (t p q : ℝ) (z : Pair) :
    ‖(joint 0 0 t z:ℂ)*cis (ang p q z)-jointJet t p q z‖ ≤
    (4*(|p|+|q|)^3)*cubicTerm t z := by
  have nn := mul_nonneg (mterm_nn 0 t z.1) (mterm_nn 0 t z.2)
  change 0≤joint 0 0 t z at nn
  unfold jointJet;rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg nn]
  have bu : |ang p q z|≤(|p|+|q|)*(oddR z.1+oddR z.2) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (odd_pos z.1),abs_of_pos (odd_pos z.2)]
    nlinarith only [mul_nonneg (abs_nonneg p) (odd_pos z.2).le,mul_nonneg (abs_nonneg q) (odd_pos z.1).le]
  apply (mul_le_mul_of_nonneg_left (jet_bound _) nn).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) bu 3) (by norm_num : 0≤(4:ℝ))) nn).trans_eq
  dsimp [joint,cubicTerm,mterm];ring

lemma taylor_row {t : ℝ} (ht : 0<t) (p q : ℝ) :
    ‖row t p*row t q-J t p q‖≤768*(|p|+|q|)^3/t^5 := by
  have e := ((Jchar ht p q).sub (jet_has ht p q)).norm_le_of_bounded ((cubic_has ht).mul_left (4*(|p|+|q|)^3)) (phase_cubic t p q)
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (cubic_le ht) (by positivity : 0≤4*(|p|+|q|)^3)).trans_eq
  ring

def centerTerm (t p q : ℝ) (k : ℕ) := (fullSeries t (t^2*p) (t^2*q) k)-
  ((realTerm t k:ℂ)+((t^2*(p+q)*muTerm t k:ℝ):ℂ)*I -
   ((t^4*(m k*((p^2+q^2)*Qd (m k*t) + 2*p*q*Qc (m k*t))):ℝ):ℂ)/2)
lemma center_repr (t : ℝ) (p q : ℝ) (k : ℕ) :
    centerTerm t p q k =
      (row (m k*t) (m k*(t^2*p))*row (m k*t) (m k*(t^2*q)) -
       J (m k*t) (m k*(t^2*p)) (m k*(t^2*q)))/(m k:ℂ) := by
  have ne : (m k:ℂ)≠0 := by exact_mod_cast (mp k).ne'
  unfold centerTerm fullSeries term realTerm J quad muTerm Qd Qc
  push_cast
  field_simp
lemma centerTerm_bound {t : ℝ} (ht : 0<t) (p q : ℝ) (k : ℕ) :
    ‖centerTerm t p q k‖ ≤ (768*(|p|+|q|)^3*t)*W k := by
  rw [center_repr t,norm_div,Complex.norm_real,Real.norm_of_nonneg (mp k).le]
  apply (div_le_div_of_nonneg_right (taylor_row (mul_pos (mp k) ht) (m k*(t^2*p)) (m k*(t^2*q))) (mp k).le).trans_eq
  simp only [abs_mul,abs_of_pos (mp k),abs_of_nonneg (sq_nonneg t),W]
  field_simp [(mp k).ne']
end
end OddLocal

namespace OddLocal
open Real Filter
open Complex (I)
open scoped Topology
noncomputable section
def covPair (t p q : ℝ) := (p^2+q^2)*cov Qd t + (2*p*q)*cov Qc t
def logJet (t p q : ℝ) : ℂ := (F t:ℂ) + ((t^2*(p+q)*mu t:ℝ):ℂ)*I - ((t^4*covPair t p q:ℝ):ℂ)/2
def exponent (t p q : ℝ) : ℂ := L t (t^2*p) (t^2*q)-(F t:ℂ)-((t^2*(p+q)*(C/t^3):ℝ):ℂ)*I
def density (p q : ℝ) := exp (-C*(p^2+p*q+q^2))
lemma jet_sum {t : ℝ} (ht : 0<t) (p q : ℝ) :
    HasSum (centerTerm t p q) (L t (t^2*p) (t^2*q)-logJet t p q) := by
  have f := Complex.hasSum_ofReal.mpr (realSum ht).hasSum
  have u := (Complex.hasSum_ofReal.mpr ((mu_has ht).mul_left (t^2*(p+q)))).mul_right I
  have d := (cov_has ht (f:=Qd) (fun _ => qd_bound)).mul_left (p^2+q^2)
  have c := (cov_has ht (f:=Qc) (fun _ => qc_bound)).mul_left (2*p*q)
  have h := (Complex.hasSum_ofReal.mpr ((d.add c).mul_left (t^2^2))).div_const (2:ℂ)
  rw [show t^2^2=t^4 by ring] at h
  apply ((fullSum ht (t^2*p) (t^2*q)).hasSum.sub ((f.add u).sub h)).congr_fun
  intro k;dsimp [centerTerm];push_cast;ring
lemma jet_error {t : ℝ} (ht : 0<t) (p q : ℝ) :
    ‖L t (t^2*p) (t^2*q)-logJet t p q‖≤(768*(|p|+|q|)^3*t)*(4*C) := by
  have h := (jet_sum ht p q).norm_le_of_bounded (Wsum.hasSum.mul_left (768*(|p|+|q|)^3*t)) (centerTerm_bound ht p q)
  convert h using 1;unfold C;ring
lemma jet_error_lim (p q : ℝ) :
    Tendsto (fun t => L t (t^2*p) (t^2*q)-logJet t p q) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have b := (id_pos_lim.const_mul (768*(|p|+|q|)^3)).mul_const (4*C)
  simp only [mul_zero,zero_mul] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact .of_forall (fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t);exact jet_error ht p q

lemma gaussian_exponent (p q : ℝ) : Tendsto (fun t => exponent t p q) (𝓝[>] 0) (𝓝 ((-C*(p^2+p*q+q^2):ℝ):ℂ)) := by
  have d := (cov_lim qd_lim (fun _ => qd_bound)).const_mul (p^2+q^2)
  have c := (cov_lim qc_lim (fun _ => qc_bound)).const_mul (2*p*q)
  have Q := (Complex.continuous_ofReal.continuousAt.tendsto.comp (d.add c)).div_const (2:ℂ)
  have U := (Complex.continuous_ofReal.continuousAt.tendsto.comp (mean_error.const_mul (p+q))).mul_const I
  have H := ((jet_error_lim p q).add U).sub Q
  convert H.congr' (f₂:=fun t => exponent t p q) ?_ using 1
  · congr 1;push_cast;ring
  · filter_upwards with t
    dsimp [Function.comp_def,exponent,logJet,covPair];push_cast;ring

lemma gaussian_lim (p q : ℝ) : Tendsto (fun t => Complex.exp (exponent t p q)) (𝓝[>] 0) (𝓝 (density p q:ℂ)) := by
  simpa only [density,Complex.ofReal_exp,Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp (gaussian_exponent p q)
end
end OddLocal

namespace OddLocal
open Real
open Complex (I)
noncomputable section
def rel (t x : ℝ) := ‖row t x‖/s t
def kappa : ℝ := 1/20736
lemma kp : 0<kappa := by norm_num [kappa]

lemma row_hyp (t x : ℝ) : row t x = 1/(2*Complex.sinh ((t:ℂ)-(x:ℂ)*I)) := by
  let w : ℂ := (t:ℂ)-(x:ℂ)*I
  have e : atom t x=Complex.exp (-w) := by unfold atom w;congr 1;ring
  change atom t x/(1-(atom t x)^2)=_
  rw [e,Complex.two_sinh]
  change Complex.exp (-w)/(1-Complex.exp (-w)^2) = 1/(Complex.exp w-Complex.exp (-w))
  let z := Complex.exp (-w)
  have zp : z≠0 := Complex.exp_ne_zero _
  have ev : Complex.exp w=z⁻¹ := by dsimp [z];rw [Complex.exp_neg,inv_inv]
  rw [ev]
  change z/(1-z^2)=1/(z⁻¹-z)
  have i : z⁻¹-z=(1-z^2)/z := by field_simp
  rw [i,one_div,inv_div]

lemma norm_sinh_sq (t x : ℝ) :
    ‖Complex.sinh ((t:ℂ)-(x:ℂ)*I)‖^2=(sinh t)^2+(sin x)^2 := by
  rw [Complex.sinh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I,Complex.sq_norm,Complex.normSq_apply]
  simp [←Complex.ofReal_sinh,←Complex.ofReal_cosh,←Complex.ofReal_sin,←Complex.ofReal_cos]
  nlinarith only [congrArg (fun z : ℝ => (sinh t)^2*z) (Real.sin_sq_add_cos_sq x),
    congrArg (fun z : ℝ => z*(sin x)^2) (Real.cosh_sq_sub_sinh_sq t)]

lemma rel_le {t : ℝ} (ht : 0<t) (x : ℝ) : rel t x≤1 := (div_le_one (sp ht)).mpr (row_le ht x)
lemma rel_nonneg {t : ℝ} (ht : 0<t) (x : ℝ) : 0≤rel t x := div_nonneg (norm_nonneg _) (sp ht).le
lemma rel_id {t : ℝ} (ht : 0<t) (x : ℝ) :
    rel t x ^ 2*((sinh t)^2+(sin x)^2)=(sinh t)^2 := by
  have hs := sinh_pos_iff.mpr ht
  have n := norm_sinh_sq t x
  have nz : ‖Complex.sinh ((t:ℂ)-(x:ℂ)*I)‖≠0 := by intro h;rw [h] at n;nlinarith [sq_pos_of_pos hs,sq_nonneg (sin x)]
  rw [←n]
  unfold rel s;rw [row_hyp,norm_div,norm_mul,norm_one]
  norm_num
  field_simp

lemma small_sinh_le {t : ℝ} (ht : 0<t) (h1 : t≤1) : sinh t≤3*t := by
  have b := (abs_le.mp (sinh_small ht h1)).2
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (pow_le_one₀ ht.le h1 (n:=2)))]
lemma sin_lower {x : ℝ} (hx : |x|≤π/2) : |x|/2≤|sin x| := by
  have G := Real.mul_abs_le_abs_sin hx
  have p : 1/2≤2/π := by rw [le_div_iff₀ pi_pos];linarith [pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right p (abs_nonneg x),G]

lemma rel_loss {t x : ℝ} (ht : 0<t) (ht' : t≤1) (hx : |x|≤π/2) :
    (|x|/t^2-1)/10368 ≤ (s t)^2*(1-rel t x) := by
  let R := rel t x
  have R0 : 0≤R := rel_nonneg ht x
  have R1 : R≤1 := rel_le ht x
  have S := sinh_pos_iff.mpr ht
  have s3 := small_sinh_le ht ht'
  have ss : 1/(36*t^2) ≤ (s t)^2 := by
    unfold s;rw [div_pow,one_pow];apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_le_pow_left₀ S.le s3 2]
  have loss0 := mul_nonneg (sq_nonneg (s t)) (sub_nonneg.mpr R1)
  by_cases xx : |x|≤t^2
  · have b := (div_le_one (pow_pos ht 2)).mpr xx
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) (by norm_num)).trans loss0
  have xx' := le_of_not_ge xx
  by_cases h : R≤1/2
  · have g := mul_le_mul ss (show (1:ℝ)/2≤1-R by linarith) (by norm_num : (0:ℝ)≤1/2) (sq_nonneg (s t))
    apply le_trans _ g
    have x2 : |x|≤2 := by linarith [pi_lt_four]
    field_simp [show 0<t^2 by positivity];nlinarith [sq_nonneg t]
  · have E := rel_id ht x
    change R^2*((sinh t)^2+(sin x)^2)=(sinh t)^2 at E
    have r2 : 1/4≤R^2 := by nlinarith [sq_nonneg (R-1/2)]
    have sn : |x|^2/4≤(sin x)^2 := by
      have g := pow_le_pow_left₀ (show (0:ℝ)≤|x|/2 by positivity) (sin_lower hx) 2
      rw [sq_abs (sin x)] at g;nlinarith
    have L : |x|^2/16 ≤ ((1-R)*(1+R))*(sinh t)^2 := by
      nlinarith only [mul_le_mul r2 sn (by positivity : 0≤|x|^2/4) (sq_nonneg R),E]
    have hR : (1-R)*(1+R)≤2*(1-R) := by nlinarith [sq_nonneg (1-R)]
    have H := mul_le_mul hR (pow_le_pow_left₀ S.le s3 2) (sq_nonneg _) (show 0≤2*(1-R) by linarith)
    have gap : |x|^2/(288*t^2)≤1-R := by
      rw [div_le_iff₀ (by positivity)];nlinarith only [L,H]
    have g := mul_le_mul ss gap (by positivity : 0≤|x|^2/(288*t^2)) (sq_nonneg (s t))
    apply le_trans _ g
    have xx2 := mul_le_mul_of_nonneg_right xx' (abs_nonneg x)
    field_simp [show 0<t^2 by positivity];nlinarith only [xx2,sq_nonneg (t^2)]
end
end OddLocal

namespace OddLocal
open Real Filter
open Complex (I)
open scoped Topology
noncomputable section
def shift (b : Bool) (x : ℝ) := if b then x+π else x
def sign (b : Bool) (k : ℕ) : ℂ := if b then (-1:ℂ)^(k+1) else 1
lemma cis_pi : cis π=-1 := Complex.exp_pi_mul_I
lemma sign_sq (b : Bool) (k : ℕ) : (sign b k)^2=1 := by
  cases b with
  | false => simp [sign]
  | true => change ((-1:ℂ)^(k+1))^2=1;rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
lemma sign_norm (b : Bool) (k : ℕ) : ‖sign b k‖=1 := by cases b <;> simp [sign]
lemma atom_move (t x : ℝ) (b : Bool) (k : ℕ) :
    atom t (m k*shift b x)=sign b k*atom t (m k*x) := by
  cases b with
  | false => simp [shift,sign]
  | true =>
    simp only [shift,ite_true,sign]
    have e : cis (m k*π)=(-1:ℂ)^(k+1) := by
      rw [←cis_pi];unfold cis;rw [←Complex.exp_nat_mul];dsimp [m];push_cast;congr 1;ring
    have A (z : ℝ) : atom t z=(Real.exp (-t):ℂ)*cis z := by simp [atom,cis,Complex.exp_add]
    rw [A,A,mul_add,cis_add,e];ring
lemma row_move (t x : ℝ) (b : Bool) (k : ℕ) :
    row t (m k*shift b x)=sign b k*row t (m k*x) := by
  unfold row;rw [atom_move,mul_pow,sign_sq,one_mul];ring
lemma same_L (t x y : ℝ) (b : Bool) :
    L t (shift b x) (shift b y)=L t x y := by
  apply tsum_congr;intro k;unfold fullSeries term;rw [row_move,row_move]
  have h := sign_sq b k
  calc _ = (sign b k)^2*(row (m k*t) (m k*x)*row (m k*t) (m k*y))/(m k:ℂ) := by ring
       _ = _ := by rw [h,one_mul]
lemma first_shift (t x : ℝ) (b : Bool) : row t (shift b x)=sign b 0*row t x := by
  simpa only [m,Nat.cast_zero,zero_add,one_mul] using row_move t x b 0
lemma first_norm (t x : ℝ) (b : Bool) : ‖row t (shift b x)‖=‖row t x‖ := by
  rw [first_shift,norm_mul,sign_norm,one_mul]
lemma arc_bound {t x y : ℝ} (ht : 0<t) (h1 : t≤1) (hx : |x|≤π/2) (hy : |y|≤π/2) (b c : Bool) :
    (L t (shift b x) (shift c y)).re-F t ≤ kappa*(2-(|x|+|y|)/t^2) := by
  have h := loss_first ht (shift b x) (shift c y)
  have g := Complex.re_le_norm (row t (shift b x)*row t (shift c y))
  rw [norm_mul,first_norm,first_norm] at g
  have A := rel_loss ht h1 hx
  have B := rel_loss ht h1 hy
  have ex (z : ℝ) : s t^2*(1-rel t z)=(s t)^2-s t*‖row t z‖ := by unfold rel;field_simp [(sp ht).ne']
  rw [ex] at A B
  have u := mul_le_mul_of_nonneg_left (row_le ht y) (norm_nonneg (row t x))
  have v := mul_le_mul_of_nonneg_right (row_le ht x) (norm_nonneg (row t y))
  unfold kappa;rw [add_div];nlinarith only [h,g,A,B,u,v]

lemma cis_diff (x : ℝ) : ‖cis x-1‖≤2*|x| := by
  by_cases h : |x|≤1
  · have z : ‖(x:ℂ)*I‖=|x| := by simp
    simpa only [cis,z] using (Complex.norm_exp_sub_one_le (x:=(x:ℂ)*I) (z ▸ h))
  · exact (norm_sub_le _ _).trans (by rw [norm_cis,norm_one];linarith)
lemma row_close {t : ℝ} (ht : 0<t) (x : ℝ) : ‖row t x-(s t:ℂ)‖≤2*|x| * Md 1 t := by
  have s' := Complex.hasSum_ofReal.mpr (md_has 0 ht)
  rw [md_zero ht] at s'
  apply ((oneChar_has ht x).sub s').norm_le_of_bounded ((md_has 1 ht).mul_left (2*|x|))
  intro j
  simp only [oneChar,mterm,pow_zero,one_mul,pow_one]
  rw [show (exp (-t*oddR j):ℂ)*cis (x*oddR j) - (exp (-t*oddR j):ℂ)=
    (exp (-t*oddR j):ℂ)*(cis (x*oddR j)-1) by ring,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (cis_diff _) (exp_pos _).le).trans_eq
  rw [abs_mul,abs_of_pos (odd_pos j)];ring
lemma row_scaled (p : ℝ) : Tendsto (fun t : ℝ => (t:ℂ)*row t (t^2*p)) (𝓝[>] 0) (𝓝 (1/2:ℂ)) := by
  have d : Tendsto (fun t : ℝ => (t:ℂ)*(row t (t^2*p)-(s t:ℂ))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have G := id_pos_lim.mul_const (4*|p|)
    simp only [zero_mul] at G
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds G (.of_forall (fun _ => norm_nonneg _))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    apply mul_le_mul_of_nonneg_left _ ht.le
    have H := row_close ht (t^2*p)
    have B := md_bound 1 ht;norm_num [momentConstant] at B
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at H
    have e := mul_le_mul_of_nonneg_left B (show 0≤2*(t^2*|p|) by positivity)
    exact H.trans (e.trans_eq (by field_simp;ring))
  have S := Complex.continuous_ofReal.continuousAt.tendsto.comp scaled_s_lim
  have g := d.add S
  push_cast at g;rw [zero_add] at g
  apply g.congr;intro t;dsimp;push_cast;ring

lemma positive_first (p q : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ),0≤(row t (t^2*p)*row t (t^2*q)).re := by
  have H := Complex.continuous_re.continuousAt.tendsto.comp ((row_scaled p).mul (row_scaled q))
  have pos : (0:ℝ)<((1/2:ℂ)*(1/2)).re := by norm_num
  filter_upwards [H.eventually_const_lt pos,self_mem_nhdsWithin] with t h (ht : 0<t)
  have e : (((t:ℂ)*row t (t^2*p))*((t:ℂ)*row t (t^2*q))).re=t^2*(row t (t^2*p)*row t (t^2*q)).re := by
    rw [show ((t:ℂ)*row t (t^2*p))*((t:ℂ)*row t (t^2*q))=(t^2:ℝ)*(row t (t^2*p)*row t (t^2*q)) by push_cast;ring,Complex.re_ofReal_mul]
  dsimp only [Function.comp_apply] at h
  rw [e] at h;exact nonneg_of_mul_nonneg_right h.le (pow_pos ht 2)
end
end OddLocal

namespace OddLocal
open Real Filter
noncomputable section
lemma termN_error (n k : ℕ) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    ‖term t x y k-termN n t x y k‖ ≤ 2*(s (m k*t))^2*exp (-(2*(n:ℝ)*(m k*t))) := by
  let T := m k*t
  have hT : 0<T := mul_pos (mp k) ht
  let X := m k*x
  let Y := m k*y
  have E : term t x y k-termN n t x y k =
      (row T X-rowN n T X)*row T Y + rowN n T X*(row T Y-rowN n T Y) := by dsimp [term,termN,T,X,Y];ring
  rw [E]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have p := mul_le_mul (rowN_error n hT X) (row_le hT Y) (norm_nonneg _) (mul_nonneg (sp hT).le (exp_pos _).le)
  have q := mul_le_mul (norm_rowN_le n hT X) (rowN_error n hT Y) (norm_nonneg _) (sp hT).le
  exact (add_le_add p q).trans_eq (by dsimp [T];ring)

lemma error_k (n k : ℕ) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    ‖fullSeries t x y k-finiteSeries n t x y k‖ ≤
      (3*exp (-(n*t))/t^2)*W k := by
  let T := m k*t
  let A := (n:ℝ)+1
  have hm := mp k
  have hk : 1 ≤ m k := by dsimp [m];linarith [Nat.cast_nonneg (α:=ℝ) k]
  have nx : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hT : 0<T := mul_pos hm ht
  have a1 : 1≤A := by dsimp [A];linarith
  have htA : 0 < m k*(A*t) := by dsimp [A];positivity
  have Ta : T ≤ m k*(A*t) := by dsimp [T];gcongr;exact le_mul_of_one_le_left ht.le a1
  have KT : (n:ℝ)*t≤2*n*T := by
    dsimp [T];nlinarith only [mul_nonneg (mul_nonneg nx ht.le) (sub_nonneg.mpr hk),mul_nonneg nx ht.le]
  have Ka : (n:ℝ)*t ≤ m k*(A*t) := by
    dsimp only [A];nlinarith only [mul_nonneg (mul_nonneg nx ht.le) (sub_nonneg.mpr hk),mul_pos hm ht]
  have small : ‖term t x y k-termN n t x y k‖≤2*(1/T)^2*exp (-(n*t)) := by
    apply (termN_error n k ht x y).trans
    have S : s T≤1/T := (s_le hT).trans (one_div_le_one_div_of_le hT (by linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sp hT).le S 2) (by norm_num)) (exp_le_exp.mpr (neg_le_neg KT)) (exp_pos _).le (by positivity)
  have capped : ‖cap n t x y k‖ ≤ (1/T)^2*exp (-(n*t)) := by
    unfold cap termN;rw [norm_mul]
    apply (mul_le_mul (norm_rowN_le n htA _) (norm_rowN_le n htA _) (norm_nonneg _) (sp htA).le).trans
    rw [←sq]
    have f := (s_half htA).trans (div_le_div_of_nonneg_left (exp_pos _).le hT Ta)
    apply (pow_le_pow_left₀ (sp htA).le f 2).trans
    rw [div_pow,←Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)*(-(m k*(A*t)/2))=-(m k*(A*t)) by ring]
    calc exp (-(m k*(A*t)))/T^2 ≤ exp (-(n*t))/T^2 :=
           div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg Ka)) (sq_nonneg _)
         _ = _ := by ring
  rw [fullSeries,finiteSeries,←sub_div,show term t x y k-(termN n t x y k-cap n t x y k)=
    (term t x y k-termN n t x y k)+cap n t x y k by ring,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  apply (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add small capped)) hm.le).trans_eq
  dsimp [T,W];field_simp;ring

lemma log_error (n : ℕ) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    ‖L t x y-FL n t x y‖ ≤ (3*exp (-(n*t))/t^2)*(4*C) := by
  rw [L,FL,←(fullSum ht x y).tsum_sub (finite_has n ht x y).summable]
  have b := norm_tsum_le_tsum_of_norm_bounded (Wsum.mul_left (3*exp (-(n*t))/t^2)) (fun k => error_k n k ht x y)
  apply b.trans_eq
  rw [tsum_mul_left];unfold C;ring
end
end OddLocal

namespace OddLocal
open Real Filter
open scoped Topology
noncomputable section
def A := C^(1/3:ℝ)
def T (n : ℕ) := A/(n:ℝ)^(1/3:ℝ)
lemma Ap : 0<A := rpow_pos_of_pos Cpos _
lemma A_cube : A^3=C := by unfold A;rw [←Real.rpow_mul_natCast Cpos.le];norm_num
lemma Tp {n : ℕ} (hn : 0<n) : 0<T n := div_pos Ap (rpow_pos_of_pos (by exact_mod_cast hn) _)
lemma rootThree {n : ℕ} (hn : 0<n) : ((n:ℝ)^(1/3:ℝ))^3=n := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  rw [←Real.rpow_mul_natCast p.le];norm_num
lemma T_cube {n : ℕ} (hn : 0<n) : (T n)^3*n=C := by
  unfold T;rw [div_pow,rootThree hn,A_cube,div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
lemma ntemp {n : ℕ} (hn : 0<n) : (n:ℝ)*T n=A*(n:ℝ)^(2/3:ℝ) := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have p := rpow_pos_of_pos h (1/3:ℝ)
  unfold T;rw [mul_div_assoc',div_eq_iff p.ne',mul_assoc,←rpow_add h];norm_num;ring
lemma nscale {n : ℕ} (hn : 0<n) : (n:ℝ)^(4/3:ℝ)*(T n)^4=A^4 := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  unfold T;rw [div_pow,←Real.rpow_mul_natCast h.le]
  norm_num;field_simp [(rpow_pos_of_pos h (4/3:ℝ)).ne']
lemma T_lim : Tendsto T atTop (𝓝[>] (0:ℝ)) := by
  have top := (tendsto_rpow_atTop (show 0<(1/3:ℝ) by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · change Tendsto (fun n : ℕ => A/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)
    simpa only [T,div_eq_mul_inv,mul_zero,Function.comp_def,Pi.inv_apply] using top.inv_tendsto_atTop.const_mul A
  · filter_upwards [eventually_ge_atTop 1] with n hn;exact Tp hn

def tailBound (n : ℕ) := (3*exp (-(n*T n))/(T n)^2)*(4*C)
lemma inv_square_top : Tendsto (fun x : ℝ => (x^2)⁻¹) (𝓝[>] 0) atTop := by
  have g := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  simpa only [inv_pow,Function.comp_def] using g
lemma tail_lim : Tendsto tailBound atTop (𝓝 0) := by
  have g := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) C Cpos).comp (inv_square_top.comp T_lim)
  have G := g.const_mul (12*C)
  rw [mul_zero] at G
  apply G.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp [tailBound];rw [rpow_one]
  have c := T_cube hn
  have E : -(C*(T n^2)⁻¹) = -(n*T n) := by rw [←c];field_simp [(Tp hn).ne']
  rw [show -C*(T n^2)⁻¹ = -(C*(T n^2)⁻¹) by ring,E]
  ring
lemma finite_error_lim (x y : ℕ→ℝ) :
    Tendsto (fun n => FL n (T n) (x n) (y n) - L (T n) (x n) (y n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail_lim (.of_forall (fun _ => norm_nonneg _))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_sub_rev];exact log_error n (Tp hn) _ _
end
end OddLocal

namespace OddLocal
open Real MeasureTheory Set Filter
noncomputable section
def mid := π/2
def halfCircle (f : ℝ → ℂ) := ∫ x in leftEnd..mid,f x
def boxInt (f : ℝ → ℝ → ℂ) := halfCircle (fun x => halfCircle (f x))
def moveF (f : ℝ → ℝ → ℂ) (b c : Bool) (x y : ℝ) := f (shift b x) (shift c y)
lemma shift_cont (b : Bool) : Continuous (shift b) := by cases b with
  | false => exact continuous_id
  | true => exact continuous_id.add_const π
lemma move_cont {f : ℝ→ℝ→ℂ} (hf : Continuous f.uncurry) (b c : Bool) : Continuous (moveF f b c).uncurry :=
  hf.comp ((shift_cont b).comp continuous_fst |>.prodMk ((shift_cont c).comp continuous_snd))
lemma half_cont {f : ℝ→ℝ→ℂ} (hf : Continuous f.uncurry) : Continuous (fun x => halfCircle (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
lemma circle_split {f : ℝ→ℂ} (hf : Continuous f) :
    circle f=halfCircle (fun x => f (shift false x))+halfCircle (fun x => f (shift true x)) := by
  unfold circle halfCircle
  simp only [shift,Bool.false_eq_true,if_false,if_true]
  rw [intervalIntegral.integral_comp_add_right,
    show leftEnd+π=mid by unfold leftEnd mid;ring,
    show mid+π=rightEnd by unfold mid rightEnd;ring]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm
lemma four_boxes {f : ℝ→ℝ→ℂ} (hf : Continuous f.uncurry) : torus f=
    boxInt (moveF f false false)+boxInt (moveF f false true)+
    (boxInt (moveF f true false)+boxInt (moveF f true true)) := by
  have h : Continuous (fun x => circle (f x)) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf leftEnd rightEnd
  have ys (z : ℝ) := circle_split (f:=f z) (hf.comp (continuous_const.prodMk continuous_id))
  unfold torus;rw [circle_split h]
  simp_rw [ys]
  unfold boxInt halfCircle
  congr 1
  · exact intervalIntegral.integral_add ((half_cont (move_cont hf false false)).intervalIntegrable ..)
       ((half_cont (move_cont hf false true)).intervalIntegrable ..)
  · exact intervalIntegral.integral_add ((half_cont (move_cont hf true false)).intervalIntegrable ..)
       ((half_cont (move_cont hf true true)).intervalIntegrable ..)

def slab (v : ℝ) := Ioc (leftEnd/v) (mid/v)
def square (v : ℝ) := slab v ×ˢ slab v
def cut (v : ℝ) (f : ℝ→ℝ→ℂ) : ℝ×ℝ→ℂ := (square v).indicator (fun z => f (v*z.1) (v*z.2))
lemma square_meas (v : ℝ) : MeasurableSet (square v) := measurableSet_Ioc.prod measurableSet_Ioc
lemma cut_meas (v : ℝ) {f : ℝ→ℝ→ℂ} (hf : Continuous f.uncurry) : AEStronglyMeasurable (cut v f) volume :=
  (hf.comp ((continuous_fst.const_mul v).prodMk (continuous_snd.const_mul v))).aestronglyMeasurable.indicator (square_meas v)
lemma int_cut {v : ℝ} (hv : 0<v) {f : ℝ→ℝ→ℂ} (hf : Continuous f.uncurry) :
    (∫ z : ℝ×ℝ,cut v f z)=((v:ℂ)^2)⁻¹*boxInt f := by
  let g (z : ℝ×ℝ) := f (v*z.1) (v*z.2)
  have cg : Continuous g := hf.comp ((continuous_fst.const_mul v).prodMk (continuous_snd.const_mul v))
  have i : IntegrableOn g (square v) volume := (cg.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc (α:=ℝ)))).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have a : leftEnd/v ≤ mid/v := div_le_div_of_nonneg_right (by unfold leftEnd mid;linarith [pi_pos]) hv.le
  change (∫ z, (square v).indicator g z)=_
  rw [integral_indicator (square_meas v),Measure.volume_eq_prod,square,setIntegral_prod g (s:=slab v) (t:=slab v) (by simpa only [←Measure.volume_eq_prod,square] using i)]
  simp only [slab,←intervalIntegral.integral_of_le a]
  have scale (h : ℝ→ℂ) :
        (∫ x in leftEnd/v..mid/v,h (v*x))=(v:ℂ)⁻¹*(∫ x in leftEnd..mid,h x) := by
    rw [intervalIntegral.integral_comp_mul_left h hv.ne',mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ hv.ne']
    simp [Complex.real_smul]
  change (∫ x in leftEnd/v..mid/v,∫ y in leftEnd/v..mid/v,f (v*x) (v*y))=_
  simp_rw [scale]
  rw [intervalIntegral.integral_const_mul,scale (fun u => ∫ y in leftEnd..mid,f u y)];unfold boxInt halfCircle;ring
end
end OddLocal

namespace OddLocal
open Real Filter
open Complex (I)
open scoped Topology
noncomputable section
def U (n : ℕ) (x y : ℝ) := (Real.exp (-F (T n)):ℂ)*finitePoly n (T n) x y
def Uarc (n : ℕ) (b c : Bool) (p q : ℝ) := U n (shift b ((T n)^2*p)) (shift c ((T n)^2*q))
def arcLim (b c : Bool) (p q : ℝ) : ℂ := if b=c then (density p q:ℂ) else 0
lemma U_cont (n : ℕ) : Continuous (U n).uncurry := by
  unfold U finitePoly cis atom Function.uncurry;fun_prop
lemma U_exp (n : ℕ) (hn : 0<n) (x y : ℝ) :
    U n x y=cis (-(n:ℝ)*(x+y))*Complex.exp (FL n (T n) x y-(F (T n):ℂ)) := by
  change (Real.exp (-F (T n)):ℂ)*(cis (-(n:ℝ)*(x+y))*poly n (T n) x y)=_
  rw [poly_exp n (Tp hn),Complex.ofReal_exp,Complex.ofReal_neg,sub_eq_add_neg,Complex.exp_add];ring
lemma U_norm (n : ℕ) (hn : 0<n) (x y : ℝ) :
    ‖U n x y‖=Real.exp ((FL n (T n) x y).re-F (T n)) := by
  simp [U_exp n hn,norm_cis,Complex.norm_exp]
lemma fl_re (n : ℕ) (hn : 0<n) (x y : ℝ) :
    (FL n (T n) x y).re-(L (T n) x y).re≤tailBound n := by
  rw [←Complex.sub_re]
  apply (Complex.re_le_norm _).trans
  rw [norm_sub_rev];exact log_error n (Tp hn) _ _
lemma cis_both (n : ℕ) (b : Bool) (x y : ℝ) :
    cis (-(n:ℝ)*(shift b x+shift b y))=cis (-(n:ℝ)*(x+y)) := by
  cases b with
  | false => rfl
  | true =>
    change cis (-(n:ℝ)*((x+π)+(y+π)))=_
    rw [show -(n:ℝ)*((x+π)+(y+π))= -(n:ℝ)*(x+y)+(-(n:ℝ))*(2*π) by ring,cis_add]
    have e : cis ((-(n:ℝ))*(2*π))=1 := by
      have a := Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ))
      unfold cis;push_cast at *;convert a using 2;ring
    rw [e,mul_one]

lemma even_local (p q : ℝ) (b : Bool) :
    Tendsto (fun n => Uarc n b b p q) atTop (𝓝 (density p q:ℂ)) := by
  let X (n : ℕ) := shift b ((T n)^2*p)
  let Y (n : ℕ) := shift b ((T n)^2*q)
  have E := Complex.continuous_exp.continuousAt.tendsto.comp (finite_error_lim X Y)
  have G := E.mul ((gaussian_lim p q).comp T_lim)
  rw [Complex.exp_zero,one_mul] at G
  apply G.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold Uarc
  rw [U_exp n hn,cis_both]
  dsimp [X,Y,Function.comp_def,exponent,cis]
  rw [same_L,←Complex.exp_add,←Complex.exp_add];congr 1
  have h : C/(T n)^3=(n:ℝ) := by rw [←T_cube hn];field_simp [(Tp hn).ne']
  rw [h];push_cast;ring
lemma spos_top : Tendsto s (𝓝[>] 0) atTop := by
  have b : Tendsto (fun t : ℝ => 2*sinh t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Real.continuous_sinh.continuousAt.tendsto.comp id_pos_lim).const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t);exact mul_pos (by norm_num) (sinh_pos_iff.mpr ht)
  change Tendsto (fun t : ℝ => 1/(2*sinh t)) (𝓝[>] 0) atTop
  simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp b
lemma odd_local (p q : ℝ) {b c : Bool} (ne : b≠c) :
    Tendsto (fun n => Uarc n b c p q) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have top := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (spos_top.comp T_lim)
  have g := (Real.tendsto_exp_neg_atTop_nhds_zero.comp top).const_mul (exp 1)
  rw [mul_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g (.of_forall (fun _ => norm_nonneg _))
  filter_upwards [eventually_ge_atTop 1,tail_lim.eventually_lt_const (show (0:ℝ)<1 by norm_num),T_lim.eventually (positive_first p q)] with n hn tail first
  let t := T n
  let x := t^2*p
  let y := t^2*q
  have g := loss_first (Tp hn) (shift b x) (shift c y)
  rw [first_shift,first_shift] at g
  have signs : sign b 0*sign c 0=-1 := by cases b <;> cases c <;> simp_all [sign]
  have e : sign b 0*row t x*(sign c 0*row t y)=-(row t x*row t y) := by
    calc _ = (sign b 0*sign c 0)*(row t x*row t y) := by ring
         _ = _ := by rw [signs];ring
  change _ ≤ (sign b 0*row t x*(sign c 0*row t y)).re - (s t)^2 at g
  rw [e,Complex.neg_re] at g
  change 0≤(row t x*row t y).re at first
  have f := fl_re n hn (shift b x) (shift c y)
  change ‖U n (shift b x) (shift c y)‖≤ exp 1*exp (-(s t)^2)
  rw [U_norm n hn,←exp_add];apply exp_le_exp.mpr;dsimp [t] at *;linarith
lemma pointwise_arc (b c : Bool) (p q : ℝ) :
    Tendsto (fun n => Uarc n b c p q) atTop (𝓝 (arcLim b c p q)) := by
  by_cases e : b=c
  · subst c;simpa only [arcLim,if_true] using even_local p q b
  · simpa only [arcLim,if_neg e] using odd_local p q e
end
end OddLocal

namespace OddLocal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
def envelope (z : ℝ×ℝ) := exp (1+2*kappa)*exp (-kappa*|z.1|)*exp (-kappa*|z.2|)
def boxCut (n : ℕ) (b c : Bool) := cut ((T n)^2) (moveF (U n) b c)
lemma exp_abs_integrable : Integrable (fun x : ℝ => exp (-kappa*|x|)) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr kp) 0
  have k := integrableOn_exp_mul_Iic kp 0
  have a : IntegrableOn (fun x : ℝ => exp (-kappa*|x|)) (Ioi 0) :=
    h.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have b : IntegrableOn (fun x : ℝ => exp (-kappa*|x|)) (Iic 0) :=
    k.congr_fun (fun x hx => by rw [abs_of_nonpos hx];ring_nf) measurableSet_Iic
  have g := b.union a
  rwa [Iic_union_Ioi,integrableOn_univ] at g
lemma envelope_int : Integrable envelope := by
  have G := ((exp_abs_integrable.const_mul (exp (1+2*kappa))).mul_prod exp_abs_integrable)
  unfold envelope;rw [Measure.volume_eq_prod];exact G
lemma envelope_nn (z : ℝ×ℝ) : 0 ≤ envelope z := by unfold envelope;positivity
lemma slab_iff {v x : ℝ} (hv : 0<v) : x∈slab v ↔ leftEnd<v*x ∧ v*x ≤ mid := by
  simp only [slab,mem_Ioc,div_lt_iff₀ hv,le_div_iff₀ hv,mul_comm x v]
lemma cut_bound : ∀ᶠ n in atTop,∀ b c (z : ℝ×ℝ),‖boxCut n b c z‖ ≤ envelope z := by
  have hT := T_lim.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_ge_atTop 1,hT.eventually_lt_const (show (0:ℝ)<1 by norm_num),tail_lim.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn small tail b c z
  let t := T n
  have h : 0<t := Tp hn
  by_cases mem : z∈square (t^2)
  · have a := (slab_iff (sq_pos_of_pos h)).mp mem.1
    have d := (slab_iff (sq_pos_of_pos h)).mp mem.2
    have ax : |t^2*z.1|≤π/2 := abs_le.mpr ⟨by dsimp [leftEnd] at a;linarith [a.1],a.2⟩
    have ay : |t^2*z.2|≤π/2 := abs_le.mpr ⟨by dsimp [leftEnd] at d;linarith [d.1],d.2⟩
    have arc := arc_bound h small.le ax ay b c
    have e := fl_re n hn (shift b (t^2*z.1)) (shift c (t^2*z.2))
    unfold boxCut cut
    rw [indicator_of_mem mem];change ‖U n (shift b (t^2*z.1)) (shift c (t^2*z.2))‖≤_
    rw [U_norm n hn];unfold envelope;rw [←exp_add,←exp_add];apply exp_le_exp.mpr
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),←mul_add,mul_div_cancel_left₀ _ (pow_ne_zero 2 h.ne')] at arc
    dsimp only [t] at *;linarith
  · unfold boxCut cut;rw [indicator_of_notMem mem,norm_zero];exact envelope_nn z
lemma cut_point (b c : Bool) (z : ℝ×ℝ) :
    Tendsto (fun n => boxCut n b c z) atTop (𝓝 (arcLim b c z.1 z.2)) := by
  have hT := T_lim.mono_right nhdsWithin_le_nhds
  have g (x : ℝ) : Tendsto (fun n => (T n)^2*x) atTop (𝓝 0) := by simpa using (hT.pow 2).mul_const x
  have h (x : ℝ) := (g x).eventually_mem (Ioo_mem_nhds (show leftEnd<0 by unfold leftEnd;linarith [pi_pos]) (show 0 < mid by unfold mid;linarith [pi_pos]))
  apply (pointwise_arc b c z.1 z.2).congr'
  filter_upwards [h z.1,h z.2,eventually_ge_atTop 1] with n hx hy hn
  have v := sq_pos_of_pos (Tp hn)
  have m : z∈square ((T n)^2) := ⟨(slab_iff v).mpr ⟨hx.1,hx.2.le⟩,(slab_iff v).mpr ⟨hy.1,hy.2.le⟩⟩
  unfold boxCut cut;rw [indicator_of_mem m];rfl

lemma box_limit (b c : Bool) :
    Tendsto (fun n => ∫ z : ℝ×ℝ,boxCut n b c z) atTop (𝓝 (∫ z : ℝ×ℝ,arcLim b c z.1 z.2)) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence envelope
  · exact .of_forall (fun n => cut_meas _ (move_cont (U_cont n) b c))
  · filter_upwards [cut_bound] with n hn;exact .of_forall (hn b c)
  · exact envelope_int
  · exact .of_forall (cut_point b c)
end
end OddLocal

namespace OddLocal
open Real MeasureTheory
noncomputable section
def mass := ∫ z : ℝ×ℝ,density z.1 z.2
lemma density_int : Integrable (fun z : ℝ×ℝ => density z.1 z.2) := by
  have h := integrable_exp_neg_mul_sq (b:=C/2) (by linarith [Cpos])
  have g := h.mul_prod h
  rw [←Measure.volume_eq_prod] at g
  apply g.mono' (by apply Continuous.aestronglyMeasurable;unfold density;fun_prop)
  apply Filter.Eventually.of_forall;intro z
  unfold density;rw [Real.norm_of_nonneg (exp_pos _).le,←exp_add];apply exp_le_exp.mpr
  nlinarith only [mul_nonneg Cpos.le (sq_nonneg (z.1+z.2))]
lemma mass_pos : 0 < mass := MeasureTheory.integral_exp_pos density_int
lemma mass_value : mass=Real.sqrt (π/C)*Real.sqrt (π/(3*C/4)) := by
  rw [mass,Measure.volume_eq_prod,integral_prod _ (by simpa only [←Measure.volume_eq_prod] using density_int : Integrable (fun z : ℝ×ℝ => density z.1 z.2) (volume.prod volume))]
  have g (x y : ℝ) : density x y=exp (-(3*C/4)*x^2)*exp (-C*(y+x/2)^2) := by
    rw [←exp_add];unfold density;congr 1;ring
  have h (x : ℝ) : (∫ y : ℝ,density x y)=exp (-(3*C/4)*x^2)*Real.sqrt (π/C) := by
    simp_rw [g];rw [integral_const_mul,integral_add_right_eq_self (fun y : ℝ => exp (-C*y^2)) (x/2),integral_gaussian]
  simp_rw [h];rw [MeasureTheory.integral_mul_const,integral_gaussian,mul_comm]
end
end OddLocal

namespace OddLocal
open Real Filter MeasureTheory OMA.S_mo_224253
open scoped Topology
noncomputable section
def localMass := 2*mass/(2*π)^2
def scaledQ (n : ℕ) := (diagonalCount 2 n:ℝ)*exp (-F (T n)-2*n*T n)/(T n)^4
lemma localMass_pos : 0 < localMass := div_pos (mul_pos (by norm_num) mass_pos) (pow_pos (mul_pos (by norm_num) pi_pos) 2)
lemma prob_torus (n : ℕ) : torus (U n)=((2*π:ℝ):ℂ)^2*(diagonalCount 2 n:ℂ)*
    (exp (-F (T n)-2*n*T n):ℂ) := by
  unfold U torus
  simp_rw [circle_const_mul]
  change (exp (-F (T n)):ℂ)*torus (finitePoly n (T n))=_
  rw [exact_fourier];unfold boltz
  rw [show -F (T n)-2*n*T n= -F (T n)+(-T n*((n:ℝ)+n)) by ring,Real.exp_add];push_cast;ring
lemma boxes_scaled {n : ℕ} (hn : 0<n) :
    (∫ z : ℝ×ℝ,boxCut n false false z)+(∫ z : ℝ×ℝ,boxCut n false true z)+
    ((∫ z : ℝ×ℝ,boxCut n true false z)+(∫ z : ℝ×ℝ,boxCut n true true z))=
    ((2*π:ℝ):ℂ)^2*(scaledQ n:ℂ) := by
  have e (b c : Bool) := int_cut (sq_pos_of_pos (Tp hn)) (move_cont (U_cont n) b c)
  unfold boxCut;rw [e,e,e,e,←mul_add,←mul_add,←mul_add,←four_boxes (U_cont n),prob_torus]
  unfold scaledQ;push_cast;ring
theorem scaledQ_lim : Tendsto scaledQ atTop (𝓝 localMass) := by
  have G := ((box_limit false false).add (box_limit false true)).add ((box_limit true false).add (box_limit true true))
  simp only [arcLim,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,integral_zero,add_zero,zero_add,integral_complex_ofReal] at G
  have G' := G.congr' (show _ =ᶠ[atTop] fun n => ((2*π:ℝ):ℂ)^2*(scaledQ n:ℂ) from by
    filter_upwards [eventually_ge_atTop 1] with n hn;exact boxes_scaled hn)
  have R := Complex.continuous_re.continuousAt.tendsto.comp G'
  have rr : Tendsto (fun n => (2*π)^2*scaledQ n) atTop (𝓝 (mass+mass)) := by
    simpa only [Function.comp_def,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re,mass] using R
  have J := rr.div_const ((2*π)^2)
  rw [show (mass+mass)/(2*π)^2=localMass by unfold localMass;ring] at J
  apply J.congr;intro n
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero (by norm_num) pi_pos.ne'))
lemma F_eq (t : ℝ) : F t=∑' k : ℕ,1/(((k:ℝ)+1)*(2*sinh (((k:ℝ)+1)*t))^2) := by
  apply tsum_congr;intro k;dsimp [realTerm,m,s];simp only [div_pow,one_pow,div_div,mul_comm]
theorem diagonal_limit :
    Tendsto (fun n : ℕ => (diagonalCount 2 n:ℝ)*(n:ℝ)^(4/3:ℝ)*exp (-F (T n)-2*A*(n:ℝ)^(2/3:ℝ)))
      atTop (𝓝 (A^4*localMass)) := by
  apply (scaledQ_lim.const_mul (A^4)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show 2*A*(n:ℝ)^(2/3:ℝ)=2*((n:ℝ)*T n) by rw [ntemp hn];ring]
  dsimp [scaledQ]
  rw [show 2*(n*T n)=2*n*T n by ring,←nscale hn]
  field_simp [(Tp hn).ne']
end
end OddLocal

theorem OddLocal.proved_H3 : OMA.R_mo_224253_R1.H3 := by
  dsimp only [OMA.R_mo_224253_R1.H3]
  refine ⟨OddLocal.A^4*OddLocal.localMass, mul_pos (pow_pos OddLocal.Ap 4) OddLocal.localMass_pos, ?_⟩
  apply OddLocal.diagonal_limit.congr
  intro n
  simp only [OddLocal.F_eq,OddLocal.T,OddLocal.A,OddLocal.coeff_match,Nat.cast_ofNat]
  norm_num

/-- Both assertions for the project's original count of unordered odd vectors. -/
theorem OMA.solution : type_of% @OMA.S_mo_224253.main :=
  OMA.R_mo_224253_R1.main OddDiagonal.proved_H1 OddVector.proved_H2 OddLocal.proved_H3
