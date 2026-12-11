import OMAReductions.R_mo_224253_R1
import Mathlib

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

theorem OMA.solution : OMA.R_mo_224253_R1.H2 := by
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
