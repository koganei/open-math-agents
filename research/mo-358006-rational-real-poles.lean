import Mathlib

/-!
# Meromorphic continuation for every real exponent

For the general parameter the proof obtains the prime-power thresholds from
convexity in logarithmic coordinates, then interchanges the integral and the
absolutely convergent von Mangoldt sum. An explicit triangular binomial
identity subtracts ordinary zeta translates to arbitrary order. The forward
difference of a polynomial of degree less than n gives the closed coefficients.
The residual series converges locally normally on the enlarged half-plane.
The k=0 residue calculation uses the trivial zeta zeros and the pole at 1.
The initial identities and the informal Lagrange-inversion formula were
described by @nickpon in desk note 757710.
-/

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

/-- First Laurent coefficient of a function with at most a simple pole. -/
def HasPoleCoefficient (f : ℂ → ℂ) (a r : ℂ) : Prop :=
  Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 r)

namespace HasPoleCoefficient
variable {f g u : ℂ → ℂ} {a r t : ℂ}

lemma of_continuous (h : ContinuousAt f a) : HasPoleCoefficient f a 0 := by
  have hc : ContinuousAt (fun z : ℂ => z-a) a := by fun_prop
  have e := (hc.mul h).tendsto.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))
  simpa [HasPoleCoefficient,Pi.mul_def] using e

lemma add (h : HasPoleCoefficient f a r) (k : HasPoleCoefficient g a t) :
    HasPoleCoefficient (fun z => f z + g z) a (r+t) := by
  simpa [HasPoleCoefficient,mul_add] using Filter.Tendsto.add h k

lemma weight (h : HasPoleCoefficient f a r) (k : ContinuousAt u a) :
    HasPoleCoefficient (fun z => u z * f z) a (u a*r) := by
  have e := (k.tendsto.mono_left (nhdsWithin_le_nhds (s:={a}ᶜ))).mul h
  simpa only [HasPoleCoefficient,mul_left_comm] using e

lemma translate (b : ℂ) (h : HasPoleCoefficient f (a+b) r) :
    HasPoleCoefficient (fun z => f (z+b)) a r := by
  have e : Tendsto (fun z : ℂ => z+b) (𝓝[≠] a) (𝓝[≠] (a+b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz⟩
  simpa [HasPoleCoefficient, Function.comp_def] using h.comp e

lemma neg (h : HasPoleCoefficient f a r) : HasPoleCoefficient (fun z => - f z) a (-r) := by
  simpa [HasPoleCoefficient] using Filter.Tendsto.neg h

lemma of_factor {n : ℤ} (hg : AnalyticAt ℂ g a) (hne : g a ≠ 0)
    (eqn : f =ᶠ[𝓝[≠] a] fun z => (z-a)^n*g z) :
    HasPoleCoefficient (logDeriv f) a (n:ℂ) := by
  have reg := of_continuous ((hg.deriv.continuousAt.div hg.continuousAt hne) :
    ContinuousAt (fun z => deriv g z / g z) a)
  have seq := (tendsto_const_nhds (x:=(n:ℂ))).add reg
  rw [add_zero] at seq
  apply seq.congr'
  filter_upwards [logDeriv_congr_nhdsNE eqn, self_mem_nhdsWithin,
    hg.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s:={a}ᶜ)),
    (hg.continuousAt.eventually_ne hne).filter_mono (nhdsWithin_le_nhds (s:={a}ᶜ))] with z he hz hgz gn
  have za : z-a ≠ 0 := sub_ne_zero.mpr hz
  rw [he,logDeriv_mul (f:=fun w : ℂ => (w-a)^n) (g:=g) z (zpow_ne_zero _ za) gn (by fun_prop (disch := exact Or.inl za)) hgz.differentiableAt,
    logDeriv_fun_zpow (f:=fun w : ℂ => w-a) (by fun_prop)]
  simp [logDeriv_apply, za,field]
end HasPoleCoefficient

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

noncomputable def D (s : ℂ) := -logDeriv riemannZeta s

lemma re_pos_not_neg_nat {s : ℂ} (h : 0 < s.re) (n : ℕ) : s ≠ -n := by
  intro e
  simp [e] at h
  exact (not_lt_of_ge (Nat.cast_nonneg n)) h

noncomputable def functionalFactor (z : ℂ) : ℂ :=
  2 * (2*(Real.pi:ℂ)) ^ (z-1) * Gamma (1-z) * riemannZeta (1-z)

lemma functional_factorization {z : ℂ} (hz : z.re < 0) :
    riemannZeta z = functionalFactor z * sin ((Real.pi:ℂ)*z/2) := by
  have hr : 0<(1-z).re := by simp;linarith
  have hh := riemannZeta_one_sub (s:=1-z) (re_pos_not_neg_nat hr) (by intro he; have := congrArg Complex.re he; simp at this; linarith)
  rw [show 1-(1-z)=z by ring,show -(1-z)=z-1 by ring,
    show (Real.pi:ℂ)*(1-z)/2=Real.pi/2-(Real.pi:ℂ)*z/2 by ring,Complex.cos_pi_div_two_sub] at hh
  rw [hh,functionalFactor]; ring

lemma factor_regular {z : ℂ} (h : z.re < 0) :
    DifferentiableAt ℂ functionalFactor z ∧ functionalFactor z ≠ 0 := by
  have hr : 1 < (1-z).re := by simp;linarith
  have pos : 0 < (1-z).re := by linarith
  have ne : (1-z) ≠ 1 := by intro he; rw [he] at hr; norm_num at hr
  have gam := Complex.differentiableAt_Gamma (1-z) (re_pos_not_neg_nat pos)
  have zet := differentiableAt_riemannZeta ne
  have pi0 : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have base : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) pi0
  constructor
  · unfold functionalFactor
    fun_prop (disch := first | assumption | exact Or.inl base)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl base))) (Complex.Gamma_ne_zero_of_re_pos pos)) (riemannZeta_ne_zero_of_one_lt_re hr)

lemma zeta_trivial_simple (m : ℕ) :
    analyticOrderAt riemannZeta (-2*((m:ℂ)+1)) = 1 := by
  let a : ℂ := -2*((m:ℂ)+1)
  have ha : a.re < 0 := by dsimp [a];simp;positivity
  have h1 : a ≠ 1 := by intro he;rw [he] at ha;norm_num at ha
  have near : riemannZeta =ᶠ[𝓝 a] fun z => functionalFactor z * sin ((Real.pi:ℂ)*z/2) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const ha] with z hz using functional_factorization hz
  have hs : sin ((Real.pi:ℂ)*a/2) = 0 := by
    rw [show (Real.pi:ℂ)*a/2 = -(((m+1:ℕ):ℂ)*Real.pi) by dsimp [a];push_cast;ring, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hc : cos ((Real.pi:ℂ)*a/2) ≠ 0 := by
    intro zero
    have := Complex.sin_sq_add_cos_sq ((Real.pi:ℂ)*a/2)
    simp [hs,zero] at this
  have arg : HasDerivAt (fun z:ℂ => (Real.pi:ℂ)*z/2) ((Real.pi:ℂ)/2) a := by
    convert ((hasDerivAt_id a).const_mul (Real.pi:ℂ)).div_const 2 using 1 <;> first | rfl | ring
  have ds := arg.csin
  have prod := (factor_regular ha).1.hasDerivAt.mul ds
  have dz := prod.congr_of_eventuallyEq near
  have zp : riemannZeta a = 0 := by simpa only [hs,mul_zero] using near.self_of_nhds
  apply (analyticOn_riemannZeta a h1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero zp
  rw [dz.deriv,hs];simp only [mul_zero,zero_add]
  exact mul_ne_zero (factor_regular ha).2 (mul_ne_zero hc (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)))

lemma D_trivial (m : ℕ) : HasPoleCoefficient D (-2*((m:ℂ)+1)) (-1) := by
  let a : ℂ := -2*((m:ℂ)+1)
  have h1 : a ≠ 1 := by intro he; have eq := congrArg Complex.re he; dsimp [a] at eq; simp at eq; linarith
  obtain ⟨g,hg,hgn,eq⟩ := (analyticOn_riemannZeta a h1).analyticOrderAt_eq_natCast.mp
    (show analyticOrderAt riemannZeta a = ((1:ℕ):ℕ∞) from zeta_trivial_simple m)
  apply HasPoleCoefficient.neg (r:=1)
  have e : riemannZeta =ᶠ[𝓝[≠] a] fun z => (z-a)^(1:ℤ)*g z := by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds] with z hz
    simpa using hz
  simpa [a] using HasPoleCoefficient.of_factor hg hgn e

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

lemma D_regular {a : ℂ} (h : a ≠ 1) (hne : riemannZeta a ≠ 0) : AnalyticAt ℂ D a := by
  have ha := analyticOn_riemannZeta a h
  exact (ha.deriv.div ha hne).neg

lemma D_zero : HasPoleCoefficient D 0 0 :=
  .of_continuous ((D_regular (by norm_num) (by rw [riemannZeta_zero];norm_num)).continuousAt)

lemma D_negative_odd (m : ℕ) : HasPoleCoefficient D (-(2*(m:ℂ)+1)) 0 := by
  let a : ℂ := -(2*(m:ℂ)+1)
  have ha : a.re < 0 := by dsimp [a];simp;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h1 : a ≠ 1 := by intro e;rw [e] at ha;norm_num at ha
  have hsin := Complex.sin_nat_mul_pi m
  have hcos : cos ((m:ℂ)*Real.pi) ≠ 0 := by
    intro he;have := Complex.sin_sq_add_cos_sq ((m:ℂ)*Real.pi);simp [hsin,he] at this
  have hne : riemannZeta a ≠ 0 := by
    rw [functional_factorization ha]
    apply mul_ne_zero (factor_regular ha).2
    rw [show (Real.pi:ℂ)*a/2 = -((m:ℂ)*Real.pi+Real.pi/2) by dsimp [a];ring,Complex.sin_neg,Complex.sin_add]
    simpa [hsin] using hcos
  exact .of_continuous (D_regular h1 hne).continuousAt

lemma zeta_pole_factor : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
    riemannZeta =ᶠ[𝓝[≠] (1:ℂ)] fun z => (z-1)^(-1:ℤ)*g z := by
  classical
  let g := Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1
  have gg : AnalyticAt ℂ g 1 := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      apply DifferentiableAt.congr_of_eventuallyEq (f:=fun w : ℂ => (w-1)*riemannZeta w)
      · exact (differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta hz)
      · filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..
    · simpa only [g,continuousAt_update_same] using riemannZeta_residue_one
  have gn : g 1 ≠ 0 := by simp [g]
  have eq : riemannZeta =ᶠ[𝓝[≠] (1:ℂ)] fun z => (z-1)^(-1:ℤ)*g z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have nz : z-1 ≠ 0 := sub_ne_zero.mpr hz
    simp [g,Function.update_of_ne hz,nz]
  exact ⟨g,gg,gn,eq⟩

lemma D_one : HasPoleCoefficient D 1 1 := by
  obtain ⟨g,gg,gn,eq⟩ := zeta_pole_factor
  change HasPoleCoefficient (fun z => -logDeriv riemannZeta z) 1 1
  simpa using (HasPoleCoefficient.of_factor gg gn eq).neg

noncomputable def fourShifts (s : ℂ) : ℂ :=
    s*D (s+1) + (s*(s+1)/2)*D (s+2) + (s*(s+1)*(s+2)/6)*D (s+3) +
      (s*(s+1)*(s+2)*(s+3)/24)*D (s+4)

lemma fourShifts_at_neg_three : HasPoleCoefficient fourShifts (-3) 3 := by
  have h1 : HasPoleCoefficient D (-3+1) (-1) := by convert D_trivial 0 using 1 <;> first | rfl | norm_num
  have h2 : HasPoleCoefficient D (-3+2) 0 := by convert D_negative_odd 0 using 1 <;> first | rfl | norm_num
  have h3 : HasPoleCoefficient D (-3+3) 0 := by convert D_zero using 1 <;> first | rfl | norm_num
  have h4 : HasPoleCoefficient D (-3+4) 1 := by convert D_one using 1 <;> first | rfl | norm_num
  have t1 := (h1.translate 1).weight (u:=fun s : ℂ => s) (by fun_prop)
  have t2 := (h2.translate 2).weight (u:=fun s : ℂ => s*(s+1)/2) (by fun_prop)
  have t3 := (h3.translate 3).weight (u:=fun s : ℂ => s*(s+1)*(s+2)/6) (by fun_prop)
  have t4 := (h4.translate 4).weight (u:=fun s : ℂ => s*(s+1)*(s+2)*(s+3)/24) (by fun_prop)
  convert ((t1.add t2).add t3).add t4 using 1 <;> first | rfl | norm_num

end ShiftedChebyshev
end

section
open Filter Set Complex Topology Polynomial
namespace ShiftedChebyshev

noncomputable def coef (j : ℕ) (s : ℂ) := (ascPochhammer ℂ j).eval s / (j.factorial:ℂ)

lemma coef_eq_choose (j : ℕ) (s : ℂ) : coef j s = Ring.choose (s+j-1) j := by
  rw [←Ring.multichoose_eq,coef,div_eq_iff (by exact_mod_cast j.factorial_ne_zero)]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s j
  rw [Polynomial.ascPochhammer_smeval_eq_eval,nsmul_eq_mul] at h
  simpa [mul_comm] using h.symm

lemma coef_analytic (j : ℕ) (s : ℂ) : AnalyticAt ℂ (coef j) s := by
  exact (((ascPochhammer ℂ j).differentiable.div_const (j.factorial:ℂ)).analyticAt s)

lemma coef_zero (s : ℂ) : coef 0 s = 1 := by simp [coef]

lemma coef_succ (j : ℕ) (s : ℂ) : coef (j+1) s = coef j s * (s+j)/(j+1) := by
  simp only [coef,ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  rw [div_mul_eq_mul_div,div_div,mul_comm (↑j+1:ℂ)]

lemma poch_bound (k j : ℕ) {s : ℂ} (hs : ‖s‖ ≤ k+1) :
    ‖(ascPochhammer ℂ j).eval s‖ ≤ ((k+1).ascFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast,norm_mul,Nat.ascFactorial_succ,Nat.cast_mul,mul_comm (↑(k+1+j):ℝ)]
    apply mul_le_mul_of_nonneg ih _ (norm_nonneg _) (by positivity)
    exact (norm_add_le ..).trans (by simp;push_cast;linarith)

lemma coef_bound (k j : ℕ) {s : ℂ} (hs : ‖s‖ ≤ k+1) :
    ‖coef j s‖ ≤ ((j+k).choose k : ℝ) := by
  have h := poch_bound k j hs
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul] at h
  rw [coef,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  rw [←Nat.choose_symm_add (a:=k) (b:=j)] at h
  simpa [Nat.add_comm,mul_comm] using h

lemma coef_series (s x : ℂ) (hx : ‖x‖<1) :
    HasSum (fun j => coef j s*x^j) (1/(1-x)^s) := by
  have e := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum
    (y:=x) (by simpa [Metric.mem_eball,edist_dist,dist_zero_right,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)] using hx)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,coef_eq_choose,mul_comm] using e

end ShiftedChebyshev
end

section
open Filter Set Complex Topology ArithmeticFunction
namespace ShiftedChebyshev

noncomputable def lambdaC (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)
noncomputable abbrev term := LSeries.term lambdaC

lemma norm_terms_summable {a : ℝ} (ha : 1<a) : Summable (fun n => ‖term a n‖) := by
  exact (LSeriesSummable_vonMangoldt (s:=(a:ℂ)) ha).norm

lemma sum_D {s : ℂ} (hs : 1<s.re) : HasSum (term s) (D s) := by
  have h := (LSeriesSummable_vonMangoldt hs).hasSum
  have he := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [neg_div] at he
  change HasSum (term s) (-(deriv riemannZeta s / riemannZeta s))
  rw [←he]
  exact h

noncomputable def mass (a : ℝ) := ∑' n, ‖term a n‖

lemma term_bound (j n : ℕ) {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    ‖term (s+j) n‖ ≤ ‖term a n‖*(1/2:ℝ)^j := by
  rcases n with _ | n
  · simp [term]
  rcases n with _ | n
  · simp [term,lambdaC,LSeries.term_def]
  have hn : 0<n+2 := by omega
  have hn' : 2 ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 2≤n+2 by omega)
  let b : ℝ := ((n+2:ℕ):ℝ)
  have bp : 0<b := by dsimp [b];positivity
  have one : 1≤b := by dsimp [b];linarith
  change ‖term (s+j) (n+2)‖ ≤ ‖term a (n+2)‖*_
  simp only [term,LSeries.term_of_ne_zero hn.ne',norm_div,Complex.norm_natCast_cpow_of_pos hn,Complex.add_re,Complex.natCast_re,Complex.ofReal_re]
  change ‖lambdaC (n+2)‖/b^(s.re+(j:ℝ)) ≤ ‖lambdaC (n+2)‖/b^a * (1/2:ℝ)^j
  rw [Real.rpow_add bp,Real.rpow_natCast,div_pow,one_pow,mul_one_div,div_div]
  have lo := Real.rpow_le_rpow_of_exponent_le one hs
  have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show 2≤b from hn') j
  exact div_le_div_of_nonneg_left (norm_nonneg (lambdaC (n+2))) (mul_pos (Real.rpow_pos_of_pos bp a) (pow_pos (by norm_num : (0:ℝ)<2) j))
    (mul_le_mul lo pow (by positivity) (Real.rpow_nonneg bp.le _))

lemma D_bound (j : ℕ) {a : ℝ} (ha : 1<a) {s : ℂ} (hs : a ≤ s.re) :
    ‖D (s+j)‖ ≤ mass a*(1/2:ℝ)^j := by
  have hh : 1 < (s+(j:ℂ)).re := by simp; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have ser := sum_D hh
  have dom := (norm_terms_summable ha).mul_right ((1/2:ℝ)^j)
  rw [←ser.tsum_eq,mass,←tsum_mul_right]
  exact (norm_tsum_le_tsum_norm ser.summable.norm).trans
    (ser.summable.norm.tsum_le_tsum (fun n => term_bound j n hs) dom)

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

noncomputable def piece (j : ℕ) (s : ℂ) := coef j s * D (s+j)
noncomputable def tail (N : ℕ) (s : ℂ) := ∑' j, piece (j+N) s

lemma summable_majorant (k N : ℕ) (a : ℝ) :
    Summable (fun j : ℕ => (((j+N)+k).choose k : ℝ)*(mass a*(1/2:ℝ)^j)) := by
  have h := summable_choose_mul_geometric_of_norm_lt_one k (r:=(1/2:ℝ)) (by norm_num)
  have h' := ((summable_nat_add_iff N).mpr h).mul_right (mass a/(1/2:ℝ)^N)
  apply h'.congr
  intro j
  rw [pow_add];field_simp

lemma piece_bound (k j N : ℕ) {a : ℝ} (ha : 1<a) {s : ℂ}
    (hs : a ≤ (s+N).re) (hn : ‖s‖ ≤ k+1) :
    ‖piece (j+N) s‖ ≤ (((j+N)+k).choose k : ℝ)*(mass a*(1/2:ℝ)^j) := by
  rw [piece,norm_mul]
  apply mul_le_mul (coef_bound _ _ hn) _ (norm_nonneg _) (by positivity)
  simpa only [Nat.cast_add,add_left_comm,add_comm,add_assoc] using D_bound j ha hs

lemma tail_good (N : ℕ) {z : ℂ} (hz : 1 < (z+N).re) :
    Summable (fun j => piece (j+N) z) ∧ AnalyticAt ℂ (tail N) z := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖z‖
  obtain ⟨a,ha,az⟩ := exists_between hz
  let U := {s : ℂ | a<(s+N).re ∧ ‖s‖ < k+1}
  have op : IsOpen U := (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))).inter
    (isOpen_lt continuous_norm continuous_const)
  have zz : z∈U := ⟨az,by linarith⟩
  have bound (j : ℕ) (s : ℂ) (h : s∈U) := piece_bound k j N ha h.1.le h.2.le
  have summ := summable_majorant k N a
  constructor
  · exact Summable.of_norm_bounded summ (fun j => bound j z zz)
  · apply (Complex.differentiableOn_tsum_of_summable_norm summ _ op bound).analyticOnNhd op z zz
    intro j s hs
    have hr : 1 < (s+(j+N:ℕ)).re := by
      have := hs.1
      simp at this ⊢
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have r := D_regular (a:=s+(j+N:ℕ)) (by intro e;rw [e] at hr;norm_num at hr) (riemannZeta_ne_zero_of_one_lt_re hr)
    exact ((coef_analytic (j+N) s).differentiableAt.mul (r.differentiableAt.comp s (differentiableAt_id.add_const _))).differentiableWithinAt

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

noncomputable def shifted (s : ℂ) := LSeries (fun m => lambdaC (m+1)) s
noncomputable def pairTerm (s : ℂ) (j n : ℕ) := coef j s * term (s+j) n

lemma pair_summable {s : ℂ} (hs : 1<s.re) : Summable (Function.uncurry (pairTerm s)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖s‖
  let u (j : ℕ) := ((j+k).choose k : ℝ)*(1/2:ℝ)^j
  let v (n : ℕ) := ‖term (s.re:ℂ) n‖
  have su : Summable u := summable_choose_mul_geometric_of_norm_lt_one k (by norm_num)
  have sv : Summable v := norm_terms_summable hs
  have major : Summable (fun p : ℕ×ℕ => u p.1*v p.2) := by
    exact su.mul_of_nonneg sv (fun j => by dsimp [u];positivity) (fun n => norm_nonneg _)
  apply Summable.of_norm_bounded major
  rintro ⟨j,n⟩
  simp only [Function.uncurry_apply_pair,pairTerm,norm_mul]
  calc
    _ ≤ ((j+k).choose k : ℝ)*(‖term (s.re:ℂ) n‖*(1/2:ℝ)^j) :=
      mul_le_mul (coef_bound k j (by linarith)) (term_bound j n (le_refl s.re)) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [u,v];ring

lemma pair_column (s : ℂ) (m : ℕ) :
    HasSum (fun j => pairTerm s j (m+1)) (LSeries.term (fun k => lambdaC (k+1)) s m) := by
  rcases m with _ | m
  · simp [pairTerm,term,lambdaC]
  let n : ℕ := m+2
  have hn : 1<n := by dsimp [n];omega
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  have hx : ‖(n:ℂ)⁻¹‖ < 1 := by rw [norm_inv,Complex.norm_natCast];exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
  have h := (coef_series s (n:ℂ)⁻¹ hx).mul_left (lambdaC n/(n:ℂ)^s)
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have mn : (0:ℝ) ≤ (m+1:ℕ) := by positivity
  have prod : (n:ℂ)^s * (1-(n:ℂ)⁻¹)^s = ((m+1:ℕ):ℂ)^s := by
    have he : 1-(n:ℂ)⁻¹ = (((m+1:ℕ):ℂ)/(n:ℂ)) := by
      field_simp [nn]; dsimp [n]; push_cast; ring
    have eq := Complex.div_cpow_ofReal_nonneg mn n0.le s
    simp only [Complex.ofReal_natCast] at eq
    rw [he,eq]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl nn)]
  have val : lambdaC n/(n:ℂ)^s * (1/(1-(n:ℂ)⁻¹)^s) = LSeries.term (fun k => lambdaC (k+1)) s (m+1) := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _),←prod]
    change lambdaC n / _ * (1 / _) = lambdaC n / _
    ring
  rw [←val]
  apply h.congr_fun
  intro j
  rw [pairTerm,term,LSeries.term_of_ne_zero (show n≠0 by omega),Complex.cpow_add _ _ nn,Complex.cpow_natCast,inv_pow]
  ring

lemma expansion {s : ℂ} (hs : 1<s.re) : shifted s = ∑' j, piece j s := by
  have h := pair_summable hs
  calc
    shifted s = ∑' m, ∑' j, pairTerm s j (m+1) := by
      unfold shifted LSeries
      exact tsum_congr fun m => (pair_column s m).tsum_eq.symm
    _ = ∑' n, ∑' j, pairTerm s j n := by
      have sc : Summable (fun n => ∑' j, pairTerm s j n) := h.prod_symm.prod
      rw [sc.tsum_eq_zero_add]; simp [pairTerm,term]
    _ = ∑' j, ∑' n, pairTerm s j n := h.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro j
      have hh : 1 < (s+j).re := by simp;linarith [Nat.cast_nonneg (α:=ℝ) j]
      exact ((sum_D hh).mul_left (coef j s)).tsum_eq

end ShiftedChebyshev
end

section
open Filter Set Complex Topology ArithmeticFunction MeasureTheory
open scoped Asymptotics
namespace ShiftedChebyshev

lemma partial_nat (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, vonMangoldt (k+1) =
    ∑ k ∈ Finset.Icc 0 (n+1), vonMangoldt k := by
  induction n with
  | zero => simp [Finset.sum_Icc_succ_top]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),Finset.sum_Icc_succ_top (by omega : 0≤n+1+1),ih]

lemma partial_real {x : ℝ} (hx : 0≤x) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt (k+1) = Chebyshev.psi (x+1) := by
  rw [partial_nat,Chebyshev.psi_eq_sum_Icc,Nat.floor_add_one hx]

lemma partial_bound : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, vonMangoldt (k+1))
    =O[atTop] (fun n => (n:ℝ) ^ (1:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (2*(Real.log 4+4))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := partial_real (x:=(n:ℝ)) (by positivity)
  simp only [Nat.floor_natCast] at h
  rw [h,Real.norm_of_nonneg (Chebyshev.psi_nonneg _),Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply (Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)+1) (by positivity)).trans
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (show 0 ≤ Real.log 4+4 by positivity) (sub_nonneg.mpr nn)]

noncomputable def transform (s : ℂ) :=
  s * ∫ x : ℝ in Set.Ioi 1, (Chebyshev.psi (x+1):ℂ) * (x:ℂ)^(-s-1)

lemma transform_eq_shifted {s : ℂ} (hs : 1<s.re) : transform s = shifted s := by
  unfold transform shifted lambdaC
  rw [LSeries_eq_mul_integral_of_nonneg (fun n => vonMangoldt (n+1)) zero_le_one hs partial_bound (fun _ => by positivity)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h := congrArg Complex.ofReal (partial_real (x:=x) (by exact le_trans zero_le_one hx.le))
  simpa [Complex.ofReal_sum,show -s-1= -(s+1) by ring] using congrArg (fun c : ℂ => c*(x:ℂ)^(-(s+1))) h.symm

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

/-- Meromorphic continuation of the difference between the shifted Mellin transform and D. -/
noncomputable def remainder (s : ℂ) := (∑' j, piece j s) - D s

lemma summable_pieces (s : ℂ) : Summable (fun j => piece j s) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1-s.re)
  exact (summable_nat_add_iff N).mp (tail_good N (z:=s) (by simp;linarith)).1

lemma remainder_split (N : ℕ) (s : ℂ) :
    remainder s = (∑ j ∈ Finset.range N, piece j s) + tail N s - D s := by
  unfold remainder tail
  rw [(summable_pieces s).sum_add_tsum_nat_add N]

lemma remainder_right {s : ℂ} (hs : 1<s.re) : remainder s = transform s - D s := by
  rw [remainder,←expansion hs,transform_eq_shifted hs]

lemma zeta_meromorphic : Meromorphic riemannZeta := by
  intro s
  by_cases h : s=1
  · subst s
    obtain ⟨g,hg,_,eq⟩ := zeta_pole_factor
    have linear : AnalyticAt ℂ (fun z : ℂ => z-1) 1 := by fun_prop
    exact ((linear.meromorphicAt.zpow (-1)).mul hg.meromorphicAt).congr eq.symm
  exact (analyticOn_riemannZeta s h).meromorphicAt

lemma D_meromorphic : Meromorphic D := by
  intro s
  exact (((zeta_meromorphic s).deriv.div (zeta_meromorphic s)).neg)

lemma piece_meromorphic (j : ℕ) : Meromorphic (piece j) := by
  intro s
  have shift := (D_meromorphic (s+j)).comp_analyticAt (g:=fun z : ℂ => z+j) (by fun_prop)
  exact (coef_analytic j s).meromorphicAt.mul shift

lemma remainder_meromorphic : Meromorphic remainder := by
  intro s
  obtain ⟨N,hN⟩ := exists_nat_gt (1-s.re)
  have id : remainder = fun z => (∑ j ∈ Finset.range N, piece j z) + tail N z - D z :=
    funext (remainder_split N)
  rw [id]
  have first : MeromorphicAt (fun z => ∑ j ∈ Finset.range N, piece j z) s := by
    apply MeromorphicAt.fun_sum
    intro j _;exact piece_meromorphic j s
  exact (first.add (tail_good N (z:=s) (by simp;linarith)).2.meromorphicAt).sub (D_meromorphic s)

lemma remainder_at_neg_three : HasPoleCoefficient remainder (-3) 3 := by
  have id : remainder = fun z => fourShifts z + tail 5 z := by
    funext z
    rw [remainder_split 5]
    simp [Finset.sum_range_succ,piece,coef_succ,coef_zero,fourShifts]
    ring
  rw [id]
  have reg := HasPoleCoefficient.of_continuous (tail_good 5 (z:= -3) (by norm_num)).2.continuousAt
  simpa using fourShifts_at_neg_three.add reg

lemma no_entire_remainder : ¬∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ,
    1<s.re → E s = transform s - D s := by
  rintro ⟨E,hE,agree⟩
  let f := fun z => remainder z - E z
  have mer : MeromorphicOn f univ := fun z _ => (remainder_meromorphic z).sub (hE.analyticAt z).meromorphicAt
  have atTwo : meromorphicOrderAt f 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.eventually_const_lt (show (1:ℝ)<(2:ℂ).re by norm_num))] with z hz
    simp [f,remainder_right hz,agree z hz]
  have atThree : meromorphicOrderAt f (-3) = ⊤ := by
    by_contra hn
    exact (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected mer isPreconnected_univ (mem_univ (-3)) (mem_univ 2) hn) atTwo
  have eq : remainder =ᶠ[𝓝[≠] (-3:ℂ)] E := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp atThree] with z hz
    exact sub_eq_zero.mp hz
  have hz := HasPoleCoefficient.of_continuous (hE (-3)).continuousAt
  have h : HasPoleCoefficient remainder (-3) 0 := by
    apply hz.congr'
    filter_upwards [eq] with z he
    simp [he]
  have contra := tendsto_nhds_unique remainder_at_neg_three h
  norm_num at contra

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

noncomputable def integerD (L : ℕ) : ℂ := -(1+(-1:ℂ)^L)/2 + if L=0 then 1 else 0
noncomputable def integerResidue (L : ℕ) : ℂ :=
  (-1:ℂ)^L * (1-(2:ℂ)^L/2) + (1+(-1:ℂ)^L)/2

lemma coef_at_negative (j L : ℕ) : coef j (-(L:ℂ)) = (-1:ℂ)^j * (L.choose j:ℂ) := by
  rw [coef,div_eq_iff (by exact_mod_cast j.factorial_ne_zero)]
  rw [←Polynomial.ascPochhammer_smeval_eq_eval,Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer,
    Ring.descPochhammer_eq_factorial_smul_choose,Ring.choose_natCast,Units.smul_def,zsmul_eq_mul,nsmul_eq_mul,
    Int.cast_negOnePow_natCast]
  ring

lemma D_at_negative (L : ℕ) : HasPoleCoefficient D (-(L:ℂ)) (integerD L) := by
  rcases L with _ | n
  · simpa [integerD] using D_zero
  rcases Nat.even_or_odd (n+1) with h | h
  · obtain ⟨m,hm⟩ := h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    convert D_trivial k using 1
    · exact_mod_cast (by omega : -((n+1:ℕ):ℤ) = -2*((k:ℤ)+1))
    · simp [integerD,show Even (n+1) from ⟨k+1,hm⟩]
  · obtain ⟨k,hk⟩ := h
    convert D_negative_odd k using 1
    · exact_mod_cast (by omega : -((n+1:ℕ):ℤ) = -(2*(k:ℤ)+1))
    · simp [integerD,(show Odd (n+1) from ⟨k,hk⟩).neg_one_pow]

lemma finite_coefficients {ι : Type*} (I : Finset ι) (f : ι→ℂ→ℂ) (r : ι→ℂ) (a : ℂ)
    (h : ∀ i∈I, HasPoleCoefficient (f i) a (r i)) :
    HasPoleCoefficient (fun z => ∑ i ∈ I, f i z) a (∑ i ∈ I, r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp; exact HasPoleCoefficient.of_continuous continuousAt_const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

noncomputable def shiftedResidue (L j : ℕ) : ℂ :=
    -(((-1:ℂ)^j+(-1:ℂ)^L)/2)*(L.choose j:ℂ) + if j=L then (-1:ℂ)^L else 0

lemma piece_at_negative (L j : ℕ) (hj : j≤L) :
    HasPoleCoefficient (piece j) (-(L:ℂ)) (shiftedResidue L j) := by
  have e : HasPoleCoefficient D (-(L:ℂ)+j) (integerD (L-j)) := by
    rw [show -(L:ℂ)+j = -((L-j:ℕ):ℂ) by rw [Nat.cast_sub hj];ring]
    exact D_at_negative _
  have v := (e.translate j).weight (coef_analytic j (-(L:ℂ))).continuousAt
  change HasPoleCoefficient (fun z => coef j z * D (z+j)) _ _
  convert v using 1
  rw [coef_at_negative,integerD,shiftedResidue]
  have pow : (-1:ℂ)^j*(-1:ℂ)^(L-j)=(-1:ℂ)^L := by rw [←pow_add,Nat.add_sub_of_le hj]
  by_cases eq : j=L
  · subst j; simp
  · have nz : L-j≠0 := by omega
    simp only [if_neg eq,if_neg nz,add_zero]
    linear_combination (L.choose j:ℂ)/2*pow

lemma sum_shiftedResidue {L : ℕ} (hL : 0<L) :
    ∑ j ∈ Finset.range (L+1), shiftedResidue L j = (-1:ℂ)^L*(1-(2:ℂ)^L/2) := by
  have sum : ∑ j ∈ Finset.range (L+1), (L.choose j:ℂ) = (2:ℂ)^L := by exact_mod_cast Nat.sum_range_choose L
  have alt : ∑ j ∈ Finset.range (L+1), (-1:ℂ)^j*(L.choose j:ℂ) = 0 := by exact_mod_cast Int.alternating_sum_range_choose_of_ne hL.ne'
  have each (j : ℕ) : shiftedResidue L j =
      (-1/2:ℂ)*((-1:ℂ)^j*(L.choose j:ℂ))+(-((-1:ℂ)^L)/2)*(L.choose j:ℂ)+(if j=L then (-1:ℂ)^L else 0) := by
    unfold shiftedResidue;ring
  simp only [each,Finset.sum_add_distrib,←Finset.mul_sum,alt,sum]
  simp;ring

end ShiftedChebyshev
end

section
open Filter Set Complex Topology
namespace ShiftedChebyshev

lemma remainder_integer {L : ℕ} (hL : 0<L) :
    HasPoleCoefficient remainder (-(L:ℂ)) (integerResidue L) := by
  let a : ℂ := -(L:ℂ)
  have h1 := finite_coefficients (Finset.range (L+1)) piece (shiftedResidue L) a
    (fun j hj => piece_at_negative L j (by simpa using Finset.mem_range.mp hj))
  rw [sum_shiftedResidue hL] at h1
  have e : HasPoleCoefficient D (a+(L+1:ℕ)) 1 := by simpa [a] using D_one
  have t := (e.translate ((L+1:ℕ):ℂ)).weight (coef_analytic (L+1) a).continuousAt
  have w : coef (L+1) a = 0 := by simp [a,coef_at_negative]
  rw [w,zero_mul] at t
  have ht := HasPoleCoefficient.of_continuous (tail_good (L+2) (z:=a) (by simp [a])).2.continuousAt
  have h := (((h1.add t).add ht).add (D_at_negative L).neg)
  have id : remainder = fun z =>
      ((∑ j ∈ Finset.range (L+1), piece j z) + piece (L+1) z + tail (L+2) z) + (-D z) := by
    funext z;rw [remainder_split (L+2),Finset.sum_range_succ,sub_eq_add_neg]
  rw [id]
  have val : (-1:ℂ)^L*(1-(2:ℂ)^L/2)+0+0+ -integerD L = integerResidue L := by
    simp [integerD,integerResidue,hL.ne'] <;> ring
  rw [val] at h
  exact h

lemma integerResidue_ne_zero {L : ℕ} (hL : 3≤L) : integerResidue L ≠ 0 := by
  have lb : (8:ℝ) ≤ 2^L :=
    calc (8:ℝ) = 2^3 := by norm_num
         _ ≤ 2^L := pow_le_pow_right₀ (by norm_num) hL
  have realpow : ((2:ℂ)^L).re = (2:ℝ)^L := by norm_cast
  intro eq
  have v := congrArg Complex.re eq
  rcases Nat.even_or_odd L with he | ho
  · simp [integerResidue,he.neg_one_pow] at v
    rw [realpow] at v
    linarith
  · simp [integerResidue,ho.neg_one_pow] at v
    rw [realpow] at v
    linarith

/-- An explicit meromorphic continuation, its residues, and the failure of the entire remainder. -/
theorem shift_theorem :
    (∃ R : ℂ → ℂ, Meromorphic R ∧
      (∀ s : ℂ, 1<s.re → R s = transform s - D s) ∧
      (∀ L : ℕ, 0<L → HasPoleCoefficient R (-(L:ℂ)) (integerResidue L)) ∧
      (∀ L : ℕ, 3≤L → integerResidue L ≠ 0)) ∧
    ¬∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 1<s.re → E s = transform s - D s :=
  ⟨⟨remainder,remainder_meromorphic,fun _ h => remainder_right h,fun _ h => remainder_integer h,
      fun _ h => integerResidue_ne_zero h⟩,no_entire_remainder⟩

end ShiftedChebyshev
end

section
open Set Filter Topology
namespace ChebGeneral
noncomputable def curve (p y : ℝ) := Real.exp y + Real.exp (p*y)
lemma curve_cont (p : ℝ) : Continuous (curve p) :=
  Real.continuous_exp.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))
lemma curve_convex (p : ℝ) : StrictConvexOn ℝ univ (curve p) := by
  let L : ℝ →ₗ[ℝ] ℝ := p • LinearMap.id
  have h := convexOn_exp.comp_linearMap L
  have h' : ConvexOn ℝ univ (fun y : ℝ => Real.exp (p*y)) := by simpa [L,Function.comp_def] using h
  exact strictConvexOn_exp.add_convexOn h'
lemma curve_gt_self (p y : ℝ) : y < curve p y := by
  dsimp [curve];linarith [Real.add_one_le_exp y,Real.exp_pos (p*y)]

def rootSet (p : ℝ) (n : ℕ) : Set ℝ := Icc 0 n ∩ {y | curve p y=n}
lemma root_compact (p : ℝ) (n : ℕ) : IsCompact (rootSet p n) :=
  isCompact_Icc.inter_right (isClosed_eq (curve_cont p) continuous_const)
lemma root_nonempty (p : ℝ) {n : ℕ} (hn : 2≤n) : (rootSet p n).Nonempty := by
  have low : curve p 0 ≤ n := by norm_num [curve]; exact_mod_cast hn
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (Nat.cast_nonneg n) (curve_cont p).continuousOn
    ⟨low,(curve_gt_self p n).le⟩
  exact ⟨y,hy,he⟩

noncomputable def logRoot (p : ℝ) (n : ℕ) := sSup (rootSet p n)
noncomputable def root (p : ℝ) (n : ℕ) := Real.exp (logRoot p n)
lemma logRoot_mem (p : ℝ) {n : ℕ} (hn : 2≤n) : logRoot p n ∈ rootSet p n :=
  (root_compact p n).sSup_mem (root_nonempty p hn)
lemma logRoot_level (p : ℝ) {n : ℕ} (hn : 2≤n) : curve p (logRoot p n) = n :=
  (logRoot_mem p hn).2
lemma logRoot_ge (p : ℝ) {n : ℕ} (hn : 2≤n) : 0≤logRoot p n :=
  (logRoot_mem p hn).1.1

lemma level_above (p : ℝ) {n : ℕ} (hn : 2≤n) {y : ℝ} (hy : logRoot p n<y) : (n:ℝ)<curve p y := by
  by_contra! h
  have yn : y≤n := (curve_gt_self p y).le.trans h
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc yn (curve_cont p).continuousOn ⟨h,(curve_gt_self p n).le⟩
  have m : z ∈ rootSet p n := ⟨⟨(logRoot_ge p hn).trans (hy.le.trans hz.1),hz.2⟩,eq⟩
  have last := (root_compact p n).isGreatest_sSup (root_nonempty p hn)
  exact (not_le.mpr hy) (hz.1.trans (last.2 m))

lemma level_below (p : ℝ) {n : ℕ} (hn : 2≤n) {y : ℝ} (hy : 0<y) (hlt : y<logRoot p n) :
    curve p y<n := by
  let L := logRoot p n
  have lpos : 0<L := hy.trans hlt
  let b := y/L
  have bp : 0<b := div_pos hy lpos
  have bl : b<1 := (div_lt_one lpos).mpr hlt
  have combo := (curve_convex p).2 (mem_univ (0:ℝ)) (mem_univ L) lpos.ne
    (sub_pos.mpr bl) bp (by ring)
  have e : (1-b) • (0:ℝ)+b • L=y := by simp [b,lpos.ne']
  rw [e, logRoot_level p hn] at combo
  have low : curve p 0 ≤ n := by norm_num [curve]; exact_mod_cast hn
  simp only [smul_eq_mul] at combo
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr bl.le)]

lemma threshold (p : ℝ) {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : 1<x) :
    (n:ℝ) ≤ x+x^p ↔ root p n ≤ x := by
  let y := Real.log x
  have hy : 0<y := Real.log_pos hx
  have xpos : 0<x := zero_lt_one.trans hx
  have eq : curve p y=x+x^p := by simp [curve,y,Real.exp_log xpos,Real.rpow_def_of_pos xpos,mul_comm p]
  rw [←eq,← Real.exp_log xpos]
  change ((n:ℝ)≤curve p y ↔ Real.exp (logRoot p n) ≤ Real.exp y)
  rw [Real.exp_le_exp]
  constructor
  · intro h; exact le_of_not_gt fun j => (not_lt_of_ge h) (level_below p hn hy j)
  · intro h
    rcases h.eq_or_lt with e|e
    · rw [←e,logRoot_level p hn]
    · exact (level_above p hn e).le

lemma root_one (p : ℝ) {n : ℕ} (hn : 2≤n) : 1≤root p n :=
  Real.one_le_exp (logRoot_ge p hn)
lemma root_equation (p : ℝ) {n : ℕ} (hn : 2≤n) : root p n+(root p n)^p=n := by
  have e := logRoot_level p hn
  simpa [root,curve,Real.rpow_def_of_pos (Real.exp_pos _),mul_comm p] using e
lemma root_bounds {p : ℝ} (hp : p≤1) {n : ℕ} (hn : 2≤n) : (n:ℝ)/2≤root p n ∧ root p n≤n := by
  have h := root_equation p hn
  have one:=root_one p hn
  have le:=Real.rpow_le_rpow_of_exponent_le one hp
  rw [Real.rpow_one] at le
  have nn := Real.rpow_nonneg (zero_le_one.trans one) p
  constructor <;> linarith
end ChebGeneral
end

section
open Set MeasureTheory Filter Topology Complex ArithmeticFunction
open ShiftedChebyshev (lambdaC)
namespace ChebGeneral

noncomputable def rad (p : ℝ) (n : ℕ) : ℝ := if 2≤n then root p n else 1
lemma rad_one (p : ℝ) (n : ℕ) : 1≤rad p n := by
  by_cases hn : 2≤n <;> simp [rad,hn,root_one]
lemma rad_pos (p : ℝ) (n : ℕ) : 0<rad p n := zero_lt_one.trans_le (rad_one p n)
lemma lambda_small {n : ℕ} (hn : ¬2≤n) : lambdaC n=0 := by
  interval_cases n <;> simp [lambdaC]
noncomputable def atom (p : ℝ) (n : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (Ici (rad p n)).indicator (fun t : ℝ => lambdaC n*(t:ℂ)^(-s-1)) x

lemma atom_eq (p : ℝ) (s : ℂ) {x : ℝ} (hx : 1<x) (n : ℕ) :
    atom p n s x = if n ∈ Finset.Icc 0 ⌊x+x^p⌋₊ then lambdaC n*(x:ℂ)^(-s-1) else 0 := by
  by_cases hn : 2≤n
  · have xpos := zero_lt_one.trans hx
    have nonneg := add_nonneg xpos.le (Real.rpow_nonneg xpos.le p)
    simp only [atom,rad,if_pos hn,Set.indicator,mem_Ici,Finset.mem_Icc,zero_le,true_and,Nat.le_floor_iff nonneg,threshold p hn hx]
  · simp [atom,lambda_small hn,Set.indicator]

lemma sum_atoms (p : ℝ) (s : ℂ) {x : ℝ} (hx : 1<x) :
    ∑' n, atom p n s x = (Chebyshev.psi (x+x^p):ℂ)*(x:ℂ)^(-s-1) := by
  classical
  let S := Finset.Icc 0 ⌊x+x^p⌋₊
  rw [tsum_eq_sum (s:=S) (fun n hn => by rw [atom_eq p s hx,if_neg hn])]
  calc
    _ = ∑ n ∈ S, lambdaC n*(x:ℂ)^(-s-1) := Finset.sum_congr rfl fun n hn => by rw [atom_eq p s hx,if_pos hn]
    _ = _ := by rw [←Finset.sum_mul,Chebyshev.psi_eq_sum_Icc,Complex.ofReal_sum];rfl

lemma restrict_atom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) {t : ℝ} (ht : 1≤t) :
    (∫ x in Ioi 1, (Ici t).indicator f x) = ∫ x in Ioi t, f x := by
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  apply setIntegral_congr_set
  filter_upwards [Ioi_ae_eq_Ici (μ:=volume) (a:=t)] with x h
  change (x ∈ Ici t ∧ x ∈ Ioi 1) = (x ∈ Ioi t)
  change (x∈Ioi t)=(x∈Ici t) at h
  rw [← h]
  exact propext ⟨And.left, fun hx => ⟨hx,ht.trans_lt hx⟩⟩

lemma atom_int (p : ℝ) (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (atom p n s) (Ioi 1) := by
  apply Integrable.indicator _ measurableSet_Ici
  exact (integrableOn_Ioi_cpow_of_lt (a:=-s-1) (by simp;linarith) zero_lt_one).const_mul _

lemma atom_value (p : ℝ) (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    (∫ x in Ioi 1, atom p n s x) = lambdaC n*(rad p n:ℂ)^(-s)/s := by
  unfold atom
  rw [restrict_atom _ (rad_one p n),integral_const_mul,integral_Ioi_cpow_of_lt (by simp;linarith) (rad_pos p n)]
  rw [show -s-1+1= -s by ring]
  ring

lemma atom_norm_value (p : ℝ) (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    (∫ x in Ioi 1, ‖atom p n s x‖) = ‖lambdaC n‖*(rad p n)^(-s.re)/s.re := by
  simp only [atom,norm_indicator_eq_indicator_norm]
  rw [restrict_atom _ (rad_one p n)]
  have e : (∫ x in Ioi (rad p n), ‖lambdaC n*(x:ℂ)^(-s-1)‖) =
      ∫ x in Ioi (rad p n), ‖lambdaC n‖*x^(-s.re-1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ((rad_pos p n).trans hx)]
    simp
  rw [e,integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (rad_pos p n)]
  rw [show -s.re-1+1= -s.re by ring]
  ring

lemma root_majorant {p : ℝ} (hp : p≤1) {a : ℝ} (ha : 1<a) :
    Summable (fun n => ‖lambdaC n‖*(rad p n)^(-a)) := by
  have hh := (ShiftedChebyshev.norm_terms_summable ha).mul_left ((2:ℝ)^a)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (rad_pos p n).le _)) _ hh
  intro n
  by_cases hn : 2≤n
  · have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have r := (root_bounds hp hn).1
    rw [show root p n=rad p n by simp [rad,hn]] at r
    have le := Real.rpow_le_rpow_of_nonpos (half_pos pos) r (by linarith : -a≤0)
    rw [Real.div_rpow pos.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul] at le
    rw [ShiftedChebyshev.term,LSeries.term_of_ne_zero (by omega : n≠0),norm_div,Complex.norm_natCast_cpow_of_pos (by omega : 0<n),Complex.ofReal_re]
    rw [Real.rpow_neg pos.le] at le
    calc
      _ ≤ ‖lambdaC n‖*((n:ℝ)^a)⁻¹*2^a := by nlinarith [mul_le_mul_of_nonneg_left le (norm_nonneg (lambdaC n))]
      _ = _ := by ring
  · simp [lambda_small hn,ShiftedChebyshev.term,LSeries.term_def]

noncomputable def normalized (p : ℝ) (s : ℂ) := s*∫ x : ℝ in Ioi 1, (Chebyshev.psi (x+x^p):ℂ)*(x:ℂ)^(-s-1)
lemma normalized_series {p : ℝ} (hp : p≤1) {s : ℂ} (hs : 1<s.re) :
    normalized p s = ∑' n, lambdaC n*(rad p n:ℂ)^(-s) := by
  have h0 : 0<s.re := by linarith
  have nz : s≠0 := by intro e; simp [e] at h0
  have h := integral_tsum_of_summable_integral_norm (fun n => atom_int p n h0)
    (show Summable (fun n => ∫ x in Ioi 1, ‖atom p n s x‖) by simp_rw [atom_norm_value p _ h0]; exact (root_majorant hp hs).div_const _)
  unfold normalized
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun x hx => sum_atoms p s hx),←h]
  simp_rw [atom_value _ _ h0]
  simp_rw [div_eq_mul_inv]
  rw [tsum_mul_right]
  field_simp

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (coef)
namespace ChebGeneral

noncomputable def B (k : ℕ) (z : ℂ) := (-1:ℂ)^k * coef k z
lemma B0 (z : ℂ) : B 0 z = 1 := by simp [B,ShiftedChebyshev.coef_zero]
lemma B1 (z : ℂ) : B 1 z = -z := by
  have e := ShiftedChebyshev.coef_succ 0 z
  simpa [B,ShiftedChebyshev.coef_zero] using congrArg Neg.neg e

/-- Coefficients from inversion of the triangular change of argument. -/
noncomputable def C (d : ℝ) (n : ℕ) (v : ℂ) : ℂ :=
  match n with
  | 0 => 1
  | k+1 => -∑ j : Fin (k+1), C d j.val v * B (k+1-j.val) (v+j.val*d)
termination_by n
decreasing_by exact j.isLt

lemma C0 (d : ℝ) (v : ℂ) : C d 0 v=1 := by rw [C]
lemma Csucc (d : ℝ) (n : ℕ) (v : ℂ) : C d (n+1) v =
    -∑ j ∈ Finset.range (n+1), C d j v * B (n+1-j) (v+j*d) := by
  rw [C,Finset.sum_range]
lemma C1 (d : ℝ) (v : ℂ) : C d 1 v=v := by simp [Csucc, C0, B1]
lemma C_analytic (d : ℝ) (n : ℕ) (v : ℂ) : AnalyticAt ℂ (C d n) v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have e : C d 0= fun _ => 1 := funext (C0 d)
      rw [e]; exact analyticAt_const
    | succ n =>
      have e := funext (Csucc d n)
      rw [e]
      apply AnalyticAt.neg
      apply Finset.analyticAt_fun_sum
      intro j hj
      apply (ih j (Finset.mem_range.mp hj)).mul
      unfold B
      exact analyticAt_const.mul ((ShiftedChebyshev.coef_analytic _ _).comp (analyticAt_id.add analyticAt_const))

lemma diag_sum (d : ℝ) (v : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), C d j v*B (m-j) (v+j*d) = if m=0 then 1 else 0 := by
  cases m with
  | zero => simp [C0,B0]
  | succ m =>
    rw [Finset.sum_range_succ,Nat.sub_self,B0,mul_one,Csucc]
    simp

lemma triangle_sum {A : Type*} [AddCommMonoid A] (f : ℕ→ℕ→A) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N-j), f j l =
    ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m+1), f j (m-j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f:=fun m => ∑ j ∈ Finset.range (m+1), f j (m-j))]
    have e : ∀ j ∈ Finset.range N, ∑ l ∈ Finset.range (N+1-j), f j l =
        (∑ l ∈ Finset.range (N-j), f j l)+f j (N-j) := by
      intro j hj
      rw [show N+1-j=(N-j)+1 by have := Finset.mem_range.mp hj;omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih,Finset.sum_range_succ (f:=fun j => f j (N-j))]
    simp [add_assoc]

lemma truncated_identity (d : ℝ) (v w : ℂ) {N : ℕ} (hn : 0<N) :
    ∑ j ∈ Finset.range N, C d j v*w^j*(∑ l ∈ Finset.range (N-j), B l (v+j*d)*w^l)=1 := by
  simp_rw [Finset.mul_sum]
  rw [triangle_sum (fun j l => C d j v*w^j*(B l (v+j*d)*w^l)) N]
  have row (m : ℕ) : ∑ j ∈ Finset.range (m+1), C d j v*w^j*(B (m-j) (v+j*d)*w^(m-j)) =
      (if m=0 then 1 else 0)*w^m := by
    rw [← diag_sum d v m,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j+(m-j)=m := by have := Finset.mem_range.mp hj; omega
    calc
      _ = (C d j v*B (m-j) (v+j*d))*(w^j*w^(m-j)) := by ring
      _ = _ := by rw [← pow_add,h]
  simp_rw [row]
  simp [ite_mul,Finset.mem_range.mpr hn]

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (coef)
namespace ChebGeneral
noncomputable def binTailBound (k m : ℕ) : ℝ := ∑' j : ℕ, ((j+m+k).choose k:ℝ)*(1/2:ℝ)^j

lemma binTail_summable (k m : ℕ) : Summable (fun j : ℕ => ((j+m+k).choose k:ℝ)*(1/2:ℝ)^j) := by
  have h := summable_choose_mul_geometric_of_norm_lt_one k (r:=(1/2:ℝ)) (by norm_num)
  have ht := ((summable_nat_add_iff m).mpr h).mul_right ((1/2:ℝ)^m)⁻¹
  apply ht.congr
  intro j
  rw [pow_add]
  field_simp

lemma bin_series (z : ℂ) {w : ℝ} (hw : 0≤w) (hhalf : w≤1/2) :
    HasSum (fun l => B l z*(w:ℂ)^l) (1/(1+(w:ℂ))^z) := by
  have hz := ShiftedChebyshev.coef_series z (-(w:ℂ)) (by simp [abs_of_nonneg hw];linarith)
  rw [sub_neg_eq_add] at hz
  apply hz.congr_fun
  intro j
  rw [show -(w:ℂ)=(-1:ℂ)*w by ring,mul_pow,B]
  ring

lemma bin_remainder (k m : ℕ) {z : ℂ} (hz : ‖z‖≤k+1) {w : ℝ} (hw : 0≤w) (hh : w≤1/2) :
    ‖1/(1+(w:ℂ))^z - ∑ l ∈ Finset.range m, B l z*(w:ℂ)^l‖ ≤ binTailBound k m * w^m := by
  have ser := bin_series z hw hh
  have hs := ser.summable
  have spl := hs.sum_add_tsum_nat_add m
  rw [ser.tsum_eq] at spl
  rw [show 1/(1+(w:ℂ))^z-(∑ l ∈ Finset.range m, B l z*(w:ℂ)^l) =
      ∑' j : ℕ, B (j+m) z*(w:ℂ)^(j+m) by linear_combination -spl]
  have bound (j : ℕ) : ‖B (j+m) z*(w:ℂ)^(j+m)‖ ≤ (((j+m+k).choose k:ℝ)*(1/2:ℝ)^j)*w^m := by
    simp only [B,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,pow_add]
    rw [mul_assoc]
    exact mul_le_mul (ShiftedChebyshev.coef_bound k (j+m) hz)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hh j) (pow_nonneg hw m)) (by positivity) (by positivity)
  exact (norm_tsum_le_tsum_norm (((summable_nat_add_iff m).mpr hs).norm)).trans
    (by simpa only [binTailBound,tsum_mul_right] using
      (((summable_nat_add_iff m).mpr hs).norm.tsum_le_tsum bound ((binTail_summable k m).mul_right (w^m))))

/-- The dimensionless difference between a root power and N zeta shifts. -/
noncomputable def err (d : ℝ) (v : ℂ) (N : ℕ) (w : ℝ) : ℂ :=
  1 - ∑ j ∈ Finset.range N, C d j v*(w:ℂ)^j*(1/(1+(w:ℂ))^(v+j*d))

lemma err_uniform (d : ℝ) (N : ℕ) (hn : 0<N) (R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ v : ℂ, ‖v‖ ≤ R → ∀ w : ℝ, 0≤w → w≤1/2 → ‖err d v N w‖ ≤ K * w^N := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt (R+N*|d|)
  let cmax (j : ℕ) := sSup ((fun v : ℂ => ‖C d j v‖) '' Metric.closedBall 0 R)
  have ccont (j : ℕ) : Continuous (fun v : ℂ => ‖C d j v‖) := (continuous_iff_continuousAt.mpr fun v => (C_analytic d j v).continuousAt).norm
  have cb (j : ℕ) {v : ℂ} (hv : ‖v‖≤R) : ‖C d j v‖ ≤ cmax j := by
    apply le_csSup ((isCompact_closedBall (0:ℂ) R).image (ccont j)).bddAbove
    exact ⟨v,by simpa [Metric.mem_closedBall] using hv,rfl⟩
  let K := ∑ j ∈ Finset.range N, max 0 (cmax j)*binTailBound k (N-j)
  have bn (j : ℕ) : 0≤binTailBound k j := tsum_nonneg fun t => by positivity
  refine ⟨K,Finset.sum_nonneg (fun j _ => mul_nonneg (le_max_left ..) (bn _)),?_⟩
  intro v hv w hw hh
  have trunc := truncated_identity d v (w:ℂ) hn
  unfold err
  nth_rw 1 [← trunc]
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  unfold K
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have jle := (Finset.mem_range.mp hj).le
  have ex : ‖v+(j:ℂ)*d‖ ≤ k+1 := by
    have hle : (j:ℝ)≤N := by exact_mod_cast jle
    calc
      _ ≤ ‖v‖+‖(j:ℂ)*d‖ := norm_add_le .. 
      _ ≤ R+(N:ℝ)*|d| := by simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs];gcongr
      _ ≤ _ := by linarith
  rw [← mul_sub,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,norm_sub_rev]
  have l := bin_remainder k (N-j) ex hw hh
  calc
    _ ≤ (max 0 (cmax j)*w^j)*(binTailBound k (N-j)*w^(N-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((cb j hv).trans (le_max_right ..)) (pow_nonneg hw _)) l (norm_nonneg _) (by positivity)
    _ = _ := by
      have e : w^j*w^(N-j)=w^N := by rw [← pow_add,Nat.add_sub_of_le jle]
      linear_combination (max 0 (cmax j)*binTailBound k (N-j))*e

end ChebGeneral
end

section
open Set Filter Topology Complex MeasureTheory
open ShiftedChebyshev (lambdaC D)
namespace ChebGeneral
noncomputable def q (d : ℝ) (n : ℕ) := rad (1-d) n ^ (-d)
lemma q_pos (d : ℝ) (n : ℕ) : 0<q d n := Real.rpow_pos_of_pos (rad_pos _ _) _
lemma rad_escape {d : ℝ} (hd : 0<d) : Tendsto (rad (1-d)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_ge_atTop 2] with n hn
  simpa [rad,hn] using (root_bounds (p:=1-d) (by linarith) hn).1
lemma q_small {d : ℝ} (hd : 0<d) : ∀ᶠ n : ℕ in atTop, q d n ≤ 1/2 :=
  ((tendsto_rpow_neg_atTop hd).comp (rad_escape hd)).eventually_le_const (by norm_num)

lemma factor_base (d : ℝ) {n : ℕ} (hn : 2≤n) : (n:ℝ) = rad (1-d) n*(1+q d n) := by
  set r := rad (1-d) n
  have h : r + r^(1-d) = n := by simpa [r,rad,hn] using root_equation (1-d) hn
  rw [sub_eq_add_neg,Real.rpow_add (rad_pos _ _),Real.rpow_one] at h
  change (n:ℝ)=r*(1+r^(-d)); linarith
lemma complex_factor (d : ℝ) {n : ℕ} (hn : 2≤n) (v : ℂ) (j : ℕ) :
    (n:ℂ)^(-(v+j*d)) = (rad (1-d) n:ℂ)^(-v)*(q d n:ℂ)^j*(1/(1+(q d n:ℂ))^(v+j*d)) := by
  let r := rad (1-d) n
  let w := q d n
  have rp := rad_pos (1-d) n
  have wp := q_pos d n
  have rne : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  have wn : (w:ℂ)^j = (r:ℂ)^(-((j:ℂ)*d)) := by
    change ((r^(-d):ℝ):ℂ)^j=_
    rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast rp.le,Complex.ofReal_cpow rp.le]
    congr 1; push_cast;ring
  have base := congrArg Complex.ofReal (factor_base d hn)
  push_cast at base
  rw [base]
  change ((r:ℂ)*(1+(w:ℂ)))^_ = (r:ℂ)^(-v)*(w:ℂ)^j*(1/(1+(w:ℂ))^_)
  have eq := Complex.mul_cpow_ofReal_nonneg rp.le (show 0≤1+w by linarith) (-(v+j*d))
  push_cast at eq
  rw [eq,Complex.cpow_neg (1+(w:ℂ)) (v+j*d),neg_add,Complex.cpow_add _ _ rne,←wn]
  ring

noncomputable def rawTerm (n : ℕ) (v : ℂ) := lambdaC n*(n:ℂ)^(-v)
lemma raw_eq (n : ℕ) (v : ℂ) : rawTerm n v=ShiftedChebyshev.term v n := by
  by_cases h : n=0
  · subst n; simp [rawTerm,lambdaC]
  · rw [rawTerm,ShiftedChebyshev.term,LSeries.term_of_ne_zero h,Complex.cpow_neg,div_eq_mul_inv]
lemma raw_sum {v : ℂ} (hv : 1<v.re) : HasSum (fun n => rawTerm n v) (D v) := by
  simpa only [raw_eq] using ShiftedChebyshev.sum_D hv

noncomputable def residualTerm (d : ℝ) (N n : ℕ) (v : ℂ) : ℂ :=
    lambdaC n*(rad (1-d) n:ℂ)^(-v) - ∑ j ∈ Finset.range N, C d j v*rawTerm n (v+j*d)

lemma residual_eq (d : ℝ) (N : ℕ) {n : ℕ} (hn : 2≤n) (v : ℂ) :
    residualTerm d N n v = lambdaC n*(rad (1-d) n:ℂ)^(-v)*err d v N (q d n) := by
  unfold err residualTerm
  rw [mul_sub,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [rawTerm,complex_factor d hn]
  ring
lemma residual_entire (d : ℝ) (N n : ℕ) (v : ℂ) : AnalyticAt ℂ (residualTerm d N n) v := by
  by_cases hn : 2≤n
  · have rp : (rad (1-d) n:ℂ)≠0 := by exact_mod_cast (rad_pos (1-d) n).ne'
    have np : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    unfold residualTerm rawTerm
    apply AnalyticAt.sub (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id.neg (by left;exact rad_pos _ _)))
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (C_analytic _ _ _).mul (analyticAt_const.mul (analyticAt_const.cpow
      (analyticAt_id.add analyticAt_const).neg (by left;simpa using (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n)))))
  · have h : residualTerm d N n=fun _ => 0 := by funext v; simp [residualTerm,rawTerm,lambda_small hn]
    rw [h];exact analyticAt_const
end ChebGeneral
end

section
open Set Filter Topology Complex MeasureTheory
open ShiftedChebyshev (lambdaC D)
namespace ChebGeneral
noncomputable def tail (d : ℝ) (N : ℕ) (v : ℂ) := ∑' n, residualTerm d N n v

lemma norm_rad_exp (d : ℝ) (N n : ℕ) (v : ℂ) :
    ‖(rad (1-d) n:ℂ)^(-v)‖ * (q d n)^N = (rad (1-d) n)^(-(v.re+N*d)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rad_pos _ _), Complex.neg_re,q,
    ← Real.rpow_mul_natCast (rad_pos _ _).le,← Real.rpow_add (rad_pos _ _)]
  congr 1;ring

lemma residual_bound (d : ℝ) (N : ℕ) (hn : 0<N) (R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ a : ℝ, ∀ n : ℕ, 2≤n → q d n ≤ 1/2 → ∀ v : ℂ, ‖v‖ ≤ R →
    a ≤ v.re + N*d → ‖residualTerm d N n v‖ ≤ K*(‖lambdaC n‖*(rad (1-d) n)^(-a)) := by
  obtain ⟨K,k0,hk⟩ := err_uniform d N hn R
  refine ⟨K,k0,?_⟩
  intro a n h2 hw v hv va
  rw [residual_eq d N h2,norm_mul,norm_mul]
  have e := hk v hv (q d n) (q_pos _ _).le hw
  have pow := Real.rpow_le_rpow_of_exponent_le (rad_one (1-d) n) (neg_le_neg va)
  calc
    _ ≤ ‖lambdaC n‖*‖(rad (1-d) n:ℂ)^(-v)‖*(K*q d n^N) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = K*(‖lambdaC n‖*((rad (1-d) n)^(-(v.re+N*d)))) := by rw [←norm_rad_exp];ring
    _ ≤ _ := by gcongr

lemma tail_good {d : ℝ} (hd : 0<d) {N : ℕ} (hn : 0<N) {z : ℂ} (hz : 1<z.re+N*d) :
    Summable (fun n => residualTerm d N n z) ∧ AnalyticAt ℂ (tail d N) z := by
  obtain ⟨a,ha,az⟩ := exists_between hz
  let R := ‖z‖+1
  let U := {v : ℂ | a<v.re+N*d ∧ ‖v‖<R}
  have op : IsOpen U := (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).inter
    (isOpen_lt continuous_norm continuous_const)
  have zz : z ∈ U := ⟨az,by dsimp [R];linarith⟩
  obtain ⟨K,k0,hk⟩ := residual_bound d N hn R
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (q_small hd))
  let bound (n : ℕ) := if M≤n then K*(‖lambdaC n‖*rad (1-d) n^(-a)) else
    sSup ((fun v : ℂ => ‖residualTerm d N n v‖) '' Metric.closedBall 0 R)
  have hb : Summable bound := by
    apply ((root_majorant (p:=1-d) (by linarith) ha).mul_left K).congr_atTop
    filter_upwards [eventually_ge_atTop M] with n h
    simp [bound,h]
  have hbound (n : ℕ) (v : ℂ) (hv : v ∈ U) : ‖residualTerm d N n v‖ ≤ bound n := by
    by_cases h : M≤n
    · simpa only [bound,if_pos h] using hk a n (hM n h).1 (hM n h).2 v hv.2.le hv.1.le
    · simp only [bound,if_neg h]
      have cont : Continuous (fun v : ℂ => ‖residualTerm d N n v‖) :=
        (continuous_iff_continuousAt.mpr fun v => (residual_entire d N n v).continuousAt).norm
      apply le_csSup ((isCompact_closedBall (0:ℂ) R).image cont).bddAbove
      exact ⟨v,by simpa [Metric.mem_closedBall] using hv.2.le,rfl⟩
  exact ⟨Summable.of_norm_bounded hb fun n => hbound n z zz,
    (Complex.differentiableOn_tsum_of_summable_norm hb
      (fun n v _ => (residual_entire d N n v).differentiableAt.differentiableWithinAt) op hbound).analyticOnNhd op z zz⟩

lemma tail_succ {d : ℝ} (hd : 0<d) {N : ℕ} (hn : 0<N) {z : ℂ} (hz : 1<z.re+N*d) :
    tail d N z = C d N z*D (z+N*d) + tail d (N+1) z := by
  have hh : 1<(z+N*d).re := by simpa using hz
  have hz' : 1<z.re+(N+1:ℕ)*d := by push_cast; nlinarith
  have he (n : ℕ) : residualTerm d N n z =
      C d N z*rawTerm n (z+N*d)+residualTerm d (N+1) n z := by
    simp only [residualTerm,Finset.sum_range_succ];ring
  unfold tail
  simp_rw [he]
  rw [((raw_sum hh).summable.mul_left _).tsum_add (tail_good hd (by omega) hz').1,
    ((raw_sum hh).mul_left _).tsum_eq]

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (lambdaC D HasPoleCoefficient)
namespace ChebGeneral
noncomputable def piece (d : ℝ) (j : ℕ) (z : ℂ) := C d j z * D (z+j*d)
noncomputable def chart (d : ℝ) (N : ℕ) (z : ℂ) := (∑ j ∈ Finset.range N, piece d j z)+tail d N z
def valid (d : ℝ) (N : ℕ) (z : ℂ) : Prop := 0<N ∧ 1<z.re+N*d
lemma valid_exists {d : ℝ} (hd : 0<d) (z : ℂ) : ∃ N, valid d N z := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1-z.re)/d)
  have h := (div_lt_iff₀ hd).mp hk
  exact ⟨k+1,Nat.succ_pos _,by push_cast;linarith⟩
lemma valid_mono {d : ℝ} (hd : 0<d) {n m : ℕ} (hn : n ≤ m) {z : ℂ} (h : valid d n z) : valid d m z := by
  refine ⟨h.1.trans_le hn,?_⟩
  have he : (n:ℝ) ≤ m := by exact_mod_cast hn
  linarith [h.2,mul_le_mul_of_nonneg_right he hd.le]
lemma chart_succ {d : ℝ} (hd : 0<d) {N : ℕ} {z : ℂ} (h : valid d N z) :
    chart d N z = chart d (N+1) z := by
  unfold chart
  rw [Finset.sum_range_succ, tail_succ hd h.1 h.2]
  simp only [piece,add_assoc]
lemma chart_agree {d : ℝ} (hd : 0<d) {N M : ℕ} {z : ℂ} (hn : valid d N z) (hm : valid d M z) :
    chart d N z=chart d M z := by
  have step {a b : ℕ} (ab : a ≤ b) (ha : valid d a z) : chart d a z = chart d b z := by
    induction b,ab using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (chart_succ hd (valid_mono hd h ha))
  rcases le_total N M with h|h
  · exact step h hn
  · exact (step h hm).symm
noncomputable def extend (d : ℝ) (z : ℂ) : ℂ := if h : 0<d then chart d (Classical.choose (valid_exists h z)) z else 0
lemma extend_on {d : ℝ} (hd : 0<d) {N : ℕ} {z : ℂ} (hv : valid d N z) :
    extend d z=chart d N z := by
  rw [extend,dif_pos hd]
  exact chart_agree hd (Classical.choose_spec (valid_exists hd z)) hv
lemma extend_near {d : ℝ} (hd : 0<d) {N : ℕ} {z : ℂ} (hv : valid d N z) :
    extend d =ᶠ[𝓝 z] chart d N := by
  have hc : Continuous (fun z : ℂ => z.re+N*d) := Complex.continuous_re.add continuous_const
  filter_upwards [hc.continuousAt.eventually_const_lt hv.2] with w hw
  exact extend_on hd ⟨hv.1,hw⟩
lemma extend_meromorphic {d : ℝ} (hd : 0<d) : Meromorphic (extend d) := by
  intro z
  obtain ⟨N,h⟩ := valid_exists hd z
  have p : MeromorphicAt (fun v => ∑ j ∈ Finset.range N, piece d j v) z := by
    apply MeromorphicAt.fun_sum
    intro j _
    exact (C_analytic d j z).meromorphicAt.mul ((ShiftedChebyshev.D_meromorphic (z+j*d)).comp_analyticAt
      (g:=fun v : ℂ => v+j*d) (by fun_prop))
  have m : MeromorphicAt (chart d N) z := p.add (tail_good hd h.1 h.2).2.meromorphicAt
  exact m.congr ((extend_near hd h).symm.filter_mono nhdsWithin_le_nhds)

lemma normalized_right {d : ℝ} (hd : 0<d) {z : ℂ} (hz : 1<z.re) : extend d z=normalized (1-d) z := by
  have hv : valid d 1 z := ⟨by decide,by simp;linarith⟩
  rw [extend_on hd hv,chart,normalized_series (by linarith) hz]
  simp only [Finset.sum_range_one,piece,C0,zero_mul,Nat.cast_zero,add_zero,one_mul]
  have summ := (tail_good hd hv.1 hv.2).1
  rw [← (raw_sum hz).tsum_eq,tail,← (raw_sum hz).summable.tsum_add summ]
  apply tsum_congr
  intro n
  simp [residualTerm,C0]

lemma first_shift {d : ℝ} (hd : 0<d) :
    HasPoleCoefficient (fun z => extend d z-D z) (1-(d:ℂ)) (1-(d:ℂ)) := by
  let p : ℂ := 1-(d:ℂ)
  have hv : valid d 2 p := ⟨by decide,by dsimp [p];linarith⟩
  have zetaPole : HasPoleCoefficient (fun z : ℂ => D (z+d)) p 1 := by
    apply ShiftedChebyshev.HasPoleCoefficient.translate (b:=(d:ℂ))
    simpa [p] using ShiftedChebyshev.D_one
  have prop := (zetaPole.weight (u:=fun z : ℂ => z) continuousAt_id).add
    (ShiftedChebyshev.HasPoleCoefficient.of_continuous (tail_good hd hv.1 hv.2).2.continuousAt)
  apply (show HasPoleCoefficient (fun z : ℂ => z*D (z+d)+tail d 2 z) p p by simpa using prop).congr'
  filter_upwards [(extend_near hd hv).filter_mono nhdsWithin_le_nhds] with z e
  simp [e,chart,Finset.sum_range_succ,piece,C0,C1,p]
  left
  ring

end ChebGeneral
end

section
open Set Filter Topology Complex MeasureTheory
open ShiftedChebyshev (lambdaC D)
namespace ChebGeneral

noncomputable def original (k : ℝ) (s : ℂ) := s*∫ x : ℝ in Ioi 1, (Chebyshev.psi (x+x^k):ℂ)*(x:ℂ)^(-s-1)
noncomputable def a (k : ℝ) := max 1 k
noncomputable def b (k : ℝ) := min 1 k
lemma a_pos (k : ℝ) : 0<a k := zero_lt_one.trans_le (le_max_left ..)
lemma b_lt {k : ℝ} (hk : k≠1) : b k<a k := by
  rcases lt_or_gt_of_ne hk with h|h <;> simp [a,b,h.le,h]
lemma re_scaled (s : ℂ) (a : ℝ) : (s/(a:ℂ)).re = s.re/a := by
  simp [Complex.div_re,Complex.normSq_ofReal];by_cases h : a=0 <;> simp [h,field]

/-- Substitute y=x^a before expanding the generalized shift. -/
lemma rescale_integral {A : ℝ} (ha : 0<A) (p : ℝ) (s : ℂ) :
    s*(∫ x : ℝ in Ioi 1, (Chebyshev.psi (x^A+(x^A)^p):ℂ)*(x:ℂ)^(-s-1)) = normalized p (s/A) := by
  let f := fun y : ℝ => (Chebyshev.psi (y+y^p):ℂ)*(y:ℂ)^(-(s/A)-1)
  have ch := MeasureTheory.integral_comp_rpow_Ioi_of_pos' (g:=f) (c:=1) ha (by norm_num)
  simp only [Real.one_rpow] at ch
  have ane : (A:ℂ)≠0 := by exact_mod_cast ha.ne'
  have e : (∫ x : ℝ in Ioi 1, (A*x^(A-1)) • f (x^A)) =
      (A:ℂ)*∫ x : ℝ in Ioi 1, (Chebyshev.psi (x^A+(x^A)^p):ℂ)*(x:ℂ)^(-s-1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xp : 0<x := zero_lt_one.trans hx
    have xn : (x:ℂ)≠0 := by exact_mod_cast xp.ne'
    have ex : (x:ℂ)^((A:ℂ)-1)*((x^A:ℝ):ℂ)^(-(s/A)-1)=(x:ℂ)^(-s-1) := by
      rw [← Complex.cpow_mul_ofReal_nonneg xp.le,← Complex.cpow_add _ _ xn]
      congr 1;field_simp;ring
    dsimp only [f]
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_cpow xp.le,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination (A:ℂ)*(Chebyshev.psi (x^A+(x^A)^p):ℂ)*ex
  unfold normalized
  change _ = s/A*(∫ y in Ioi 1, f y)
  rw [←ch,e]
  field_simp
lemma original_scaled (k : ℝ) (s : ℂ) : original k s = normalized (b k/a k) (s/(a k)) := by
  by_cases hk : k≤1
  · simp [original,normalized,a,b,hk]
  · have big : 1≤k := (lt_of_not_ge hk).le
    have kp : 0<k := zero_lt_one.trans_le big
    simp only [a,b,max_eq_right big,min_eq_left big]
    rw [←rescale_integral kp]
    unfold original
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h : (x^k)^(1/k)=x := by rw [←Real.rpow_mul (zero_lt_one.trans hx).le,show k*(1/k)=1 by field_simp,Real.rpow_one]
    dsimp only
    rw [h,add_comm x]

lemma equal_exponent {s : ℂ} (hs : 1<s.re) : original 1 s = (2:ℂ)^s * D s := by
  rw [original_scaled]
  simp only [a,b,le_refl,max_eq_left,min_eq_left,div_one,Complex.ofReal_one]
  rw [normalized_series (by norm_num) hs,← (raw_sum hs).tsum_eq,←tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : 2≤n
  · have h := root_equation 1 hn
    rw [Real.rpow_one] at h
    have e : rad 1 n=(n:ℝ)/2 := by rw [rad,if_pos hn];linarith
    rw [e,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (by norm_num : (0:ℝ)≤2),
      Complex.ofReal_ofNat,Complex.cpow_neg (2:ℂ) s,div_inv_eq_mul,rawTerm]
    push_cast
    ring
  · simp [rawTerm,lambda_small hn]

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (D HasPoleCoefficient)
namespace ChebGeneral
lemma scale_pole {f : ℂ→ℂ} {p r A : ℂ} (ha : A≠0) (h : HasPoleCoefficient f p r) :
    HasPoleCoefficient (fun z => f (z/A)) (A*p) (A*r) := by
  have hcont : Tendsto (fun z : ℂ => z/A) (𝓝[≠] (A*p)) (𝓝 p) := by
    have h0 := (continuousAt_id.div_const A (a:=A*p)).tendsto.mono_left (nhdsWithin_le_nhds (s:={A*p}ᶜ))
    simpa [mul_div_cancel_left₀ _ ha] using h0
  have he : Tendsto (fun z : ℂ => z/A) (𝓝[≠] (A*p)) (𝓝[≠] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcont,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z/A ≠ p
    intro e
    exact hz ((div_eq_iff ha).mp e |>.trans (mul_comm ..))
  apply (tendsto_const_nhds (x:=A)).mul (h.comp he) |>.congr'
  filter_upwards [] with z
  change A*((z/A-p)*f (z/A))=(z-A*p)*f (z/A)
  field_simp

lemma charts_analytic {d : ℝ} (hd : 0<d) {N : ℕ} {z : ℂ} (hv : valid d N z) :
    AnalyticAt ℂ (fun w => extend d w - ∑ j ∈ Finset.range N, piece d j w) z := by
  apply (tail_good hd hv.1 hv.2).2.congr
  filter_upwards [extend_near hd hv] with w eq
  rw [eq,chart];ring

noncomputable def delta (k : ℝ) := 1-b k/a k
lemma delta_pos {k : ℝ} (hk : k≠1) : 0<delta k := sub_pos.mpr ((div_lt_one (a_pos k)).mpr (b_lt hk))
noncomputable def generalExtension (k : ℝ) (s : ℂ) := extend (delta k) (s/a k)
lemma general_meromorphic {k : ℝ} (hk : k≠1) : Meromorphic (generalExtension k) := fun s =>
  (extend_meromorphic (delta_pos hk) _).comp_analyticAt analyticAt_id.div_const
lemma general_agrees {k : ℝ} (hk : k≠1) {s : ℂ} (hs : a k<s.re) : generalExtension k s = original k s := by
  have hr : 1<(s/(a k)).re := by rw [re_scaled];exact (one_lt_div (a_pos k)).mpr hs
  rw [generalExtension,normalized_right (delta_pos hk) hr,original_scaled,delta]
  ring_nf
lemma general_charts {k : ℝ} (hk : k≠1) {N : ℕ} (hn : 0<N) {s : ℂ}
    (hs : 1<(s/(a k)).re+N*delta k) :
    AnalyticAt ℂ (fun t => generalExtension k t - ∑ j ∈ Finset.range N, piece (delta k) j (t/a k)) s :=
  by
    have f := charts_analytic (delta_pos hk) (z:=s/(a k)) ⟨hn,hs⟩
    have scale : AnalyticAt ℂ (fun t : ℂ => t/(a k)) s := analyticAt_id.div_const
    exact AnalyticAt.comp (f:=fun t : ℂ => t/(a k)) (x:=s) f scale
lemma general_first {k : ℝ} (hk : k≠1) :
    HasPoleCoefficient (fun t => generalExtension k t-D (t/a k)) (b k) (b k) := by
  have ah : (a k:ℂ)≠0 := by exact_mod_cast (a_pos k).ne'
  have eq : (a k:ℂ)*(1-(delta k:ℂ)) = (b k:ℂ) := by unfold delta;push_cast;field_simp;ring
  have hs := scale_pole (A:=(a k:ℂ)) ah (first_shift (delta_pos hk))
  simpa only [eq,generalExtension] using hs

lemma all_orders (k : ℝ) (hk : k≠1) :
    ∃ F : ℂ→ℂ, Meromorphic F ∧ (∀ s, a k<s.re → F s=original k s) ∧
      (∀ N : ℕ, 0<N → ∀ s : ℂ, 1<(s/(a k)).re+N*delta k →
        AnalyticAt ℂ (fun t => F t - ∑ j ∈ Finset.range N, piece (delta k) j (t/a k)) s) ∧
      HasPoleCoefficient (fun s => F s-D (s/a k)) (b k) (b k) :=
  ⟨generalExtension k,general_meromorphic hk,fun _ => general_agrees hk,
    fun _ hn _ => general_charts hk hn,general_first hk⟩

end ChebGeneral
end

section
open Set Filter Topology Complex Polynomial
open ShiftedChebyshev (coef)
namespace ChebGeneral

noncomputable def rising (n : ℕ) (w : ℂ) := (ascPochhammer ℂ n).eval w
lemma rising0 (w : ℂ) : rising 0 w=1 := by simp [rising]
lemma rising_succ (n : ℕ) (w : ℂ) : rising (n+1) w=rising n w*(w+n) := by
  simp [rising,ascPochhammer_succ_right]
lemma rising_succ_left (n : ℕ) (w : ℂ) : rising (n+1) w=w*rising n (w+1) := by
  simp [rising,ascPochhammer_succ_left,Polynomial.eval_comp]
lemma rising_add (n m : ℕ) (w : ℂ) : rising (n+m) w=rising n w*rising m (w+n) := by
  simp [rising, ←ascPochhammer_mul ℂ n m,Polynomial.eval_comp]
noncomputable def closed (d : ℝ) (n : ℕ) (v : ℂ) : ℂ :=
  match n with
  | 0 => 1
  | j+1 => v*rising j (v+(j+1:ℕ)*d-j)/((j+1).factorial:ℂ)

lemma linear_factor (d : ℝ) (v : ℂ) {m j : ℕ} (h : j ≤ m+1) :
    closed d j v * B (m+1-j) (v+j*d) =
      v/((m+1).factorial:ℂ) * ((-1:ℂ)^(m+1-j)*((m+1).choose j:ℂ)) *
      rising m (v+(j:ℂ)*((d:ℂ)-1)+1) := by
  have factorials : (((m+1).choose j:ℕ):ℂ) * (j.factorial:ℂ) * ((m+1-j).factorial:ℂ) = ((m+1).factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  cases j with
  | zero =>
    simp only [closed,one_mul,Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    unfold B ShiftedChebyshev.coef
    change (-1:ℂ)^(m+1)*(rising (m+1) v/_) = _
    rw [rising_succ_left]
    ring
  | succ j =>
    have hj : j ≤ m := by omega
    let z : ℂ := v+(j+1:ℕ)*d
    have eq0 : v+((j+1:ℕ):ℂ)*((d:ℂ)-1)+1 = z-j := by dsimp [z];push_cast;ring
    rw [eq0]
    have hprod : rising j (z-j)*rising (m+1-(j+1)) z = rising m (z-j) := by
      have e := rising_add j (m-j) (z-j)
      rw [Nat.add_sub_of_le hj,sub_add_cancel] at e
      simpa [show m+1-(j+1)=m-j by omega] using e.symm
    change (v*rising j (z-j)/((j+1).factorial:ℂ))*((-1:ℂ)^(m+1-(j+1))*(rising _ z/((m+1-(j+1)).factorial:ℂ)))=_
    have hc : (((m+1).choose (j+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    have hjf : ((j+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (j+1).factorial_ne_zero
    have hkf : ((m+1-(j+1)).factorial:ℂ) ≠ 0 := by exact_mod_cast (m+1-(j+1)).factorial_ne_zero
    rw [←factorials,←hprod]
    field_simp [hc,hjf,hkf]
    <;> ring

lemma triangular_closed (d : ℝ) (v : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+2), closed d j v*B (m+1-j) (v+j*d) = 0 := by
  let L : ℂ[X] := Polynomial.C ((d:ℂ)-1)*X+Polynomial.C (v+1)
  let P : ℂ[X] := (ascPochhammer ℂ m).comp L
  have degree_rise (j : ℕ) : (ascPochhammer ℂ j).natDegree≤j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_right]
      exact (natDegree_mul_le.trans (Nat.add_le_add ih (show (X+(j:ℂ[X])).natDegree ≤ 1 by apply natDegree_add_le_of_degree_le <;> simp)))
  have degL : L.natDegree≤1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
    · simp
  have degreeP : P.natDegree ≤ m := (natDegree_comp_le).trans <| (Nat.mul_le_mul (degree_rise m) degL).trans (by simp)
  have z := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P:=P) (n:=m+1) (by omega)
  have he := congrFun z (0:ℂ)
  rw [fwdDiff_iter_eq_sum_shift] at he
  have val (j : ℕ) : P.eval (j:ℂ) = rising m (v+(j:ℂ)*((d:ℂ)-1)+1) := by
    simp [P,L,rising,Polynomial.eval_comp];congr 1;ring
  simp only [Pi.zero_apply,zero_add,nsmul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,val] at he
  have trans := Finset.sum_congr rfl fun j (hj : j ∈ Finset.range (m+2)) => linear_factor d v (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [trans]
  simp_rw [mul_assoc]
  simp_rw [mul_assoc] at he
  rw [← Finset.mul_sum,he,mul_zero]

lemma C_closed (d : ℝ) (n : ℕ) (v : ℂ) : C d n v=closed d n v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [C0,closed]
    | succ n =>
      have he := triangular_closed d v n
      rw [Finset.sum_range_succ,Nat.sub_self,B0,mul_one] at he
      rw [Csucc]
      have e := Finset.sum_congr rfl fun j (hj : j∈Finset.range (n+1)) =>
        congrArg (fun c : ℂ => c*B (n+1-j) (v+j*d)) (ih j (Finset.mem_range.mp hj))
      rw [e];linear_combination -he

end ChebGeneral
end

/-! ## Exact real poles for irrational scale gaps

This companion to Left to Solve PR #201661 establishes the real zeta pole data directly, with the paired eta series on the positive real axis. The central result is ChebGeneral.all_real_poles. If a=max(1,k), b=min(1,k), and d=1-b/a is irrational, the real poles of the original Mellin transform are a, b, and -2ma-j(a-b) for m≥1 and j≥0. The proof gives the residue at every point. The defining integral is ChebGeneral.original. -/

section
open Set Filter Topology Complex
namespace ChebGeneral

/-! The paired Dirichlet eta series is locally normally convergent on the
right half-plane. Its real terms are strictly positive there. -/
noncomputable def etaPair (n : ℕ) (s : ℂ) :=
  ((2*(n:ℝ)+1:ℝ):ℂ)^(-s)-((2*(n:ℝ)+2:ℝ):ℂ)^(-s)
noncomputable def eta (s : ℂ) := ∑' n, etaPair n s

lemma eta_bound (n : ℕ) {s : ℂ} {a R : ℝ} (ha : 0<a) (hs : a ≤ s.re) (hr : ‖s‖≤R) :
    ‖etaPair n s‖ ≤ R*((n:ℝ)+1)^(-a-1) := by
  let x := 2*(n:ℝ)+1
  let y := 2*(n:ℝ)+2
  have xn : 0<x := by dsimp [x];positivity
  have xy : x≤y := by dsimp [x,y];linarith
  have sne : -s≠0 := by intro e;have h := congrArg Complex.re e;simp at h;linarith
  have der (t : ℝ) (ht : t∈Icc x y) :
      HasDerivWithinAt (fun u : ℝ => (u:ℂ)^(-s)) (-s*(t:ℂ)^(-s-1)) (Icc x y) t :=
    (hasDerivAt_ofReal_cpow_const (xn.trans_le ht.1).ne' sne).hasDerivWithinAt
  have bound (t : ℝ) (ht : t∈Ico x y) : ‖-s*(t:ℂ)^(-s-1)‖≤R*((n:ℝ)+1)^(-a-1) := by
    have nt : (n:ℝ)+1 ≤ t := (show (n:ℝ)+1≤x by dsimp [x];linarith [Nat.cast_nonneg (α:=ℝ) n]).trans ht.1
    have tn : 1≤t := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (xn.trans_le ht.1)]
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
    apply mul_le_mul hr _ (Real.rpow_nonneg (by linarith) _) ((norm_nonneg _).trans hr)
    exact (Real.rpow_le_rpow_of_exponent_le tn (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) nt (by linarith))
  have e := norm_image_sub_le_of_norm_deriv_le_segment' der bound y (right_mem_Icc.mpr xy)
  rw [show y-x=1 by dsimp [x,y];ring,mul_one,norm_sub_rev] at e
  exact e

lemma eta_good {s : ℂ} (hs : 0<s.re) :
    Summable (fun n => etaPair n s) ∧ AnalyticAt ℂ eta s := by
  obtain ⟨a,ha,hsa⟩ := exists_between hs
  let R := ‖s‖+1
  let U := {z : ℂ | a<z.re ∧ ‖z‖<R}
  have op : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have ss : s∈U := ⟨hsa,by dsimp [R];linarith⟩
  have base := Real.summable_nat_rpow.mpr (show -a-1 < -1 by linarith)
  have b : Summable (fun n : ℕ => R*((n:ℝ)+1)^(-a-1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr base).mul_left R
  have bound (n : ℕ) (v : ℂ) (hv : v∈U) := eta_bound n ha hv.1.le hv.2.le
  have deriv (n : ℕ) (v : ℂ) : DifferentiableAt ℂ (etaPair n) v := by
    have hn : ((2*(n:ℝ)+1:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (2*(n:ℝ)+1)≠0 by positivity)
    have hn' : ((2*(n:ℝ)+2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (2*(n:ℝ)+2)≠0 by positivity)
    unfold etaPair
    fun_prop (disch := first | exact Or.inl hn | exact Or.inl hn')
  exact ⟨Summable.of_norm_bounded b fun n => bound n s ss,
    (Complex.differentiableOn_tsum_of_summable_norm b (fun n z _ => (deriv n z).differentiableWithinAt) op bound).analyticOnNhd op s ss⟩

lemma eta_real_pos {t : ℝ} (ht : 0<t) : 0<(eta (t:ℂ)).re := by
  have summ := (eta_good (s:=(t:ℂ)) ht).1
  rw [eta,Complex.re_tsum summ]
  apply Summable.tsum_pos (Complex.reCLM.summable summ) _ 0
  all_goals
    first | intro n | skip
    unfold etaPair
    simp only [← Complex.ofReal_neg,← Complex.ofReal_cpow (by positivity : (0:ℝ)≤_),← Complex.ofReal_sub,Complex.ofReal_re]
    first | apply sub_nonneg.mpr;apply Real.rpow_le_rpow_of_nonpos <;> first | positivity | linarith
          | apply sub_pos.mpr;apply Real.rpow_lt_rpow_of_neg <;> first | positivity | linarith

end ChebGeneral
end

section
open Set Filter Topology Complex
namespace ChebGeneral

noncomputable def invTerm (n : ℕ) (s : ℂ) := ((n+1:ℕ):ℂ)^(-s)
lemma invTerms {s : ℂ} (h : 1<s.re) : HasSum (fun n => invTerm n s) (riemannZeta s) := by
  have b := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr h)
  have e := zeta_eq_tsum_one_div_nat_add_one_cpow h
  rw [e]
  simpa [invTerm,Complex.cpow_neg,one_div] using b.hasSum
lemma invTerm_odd (n : ℕ) (s : ℂ) : invTerm (2*n+1) s = (2:ℂ)^(-s)*invTerm n s := by
  unfold invTerm
  rw [show 2*n+1+1=2*(n+1) by omega]
  push_cast
  convert Complex.natCast_mul_natCast_cpow 2 (n+1) (-s) using 1 <;> push_cast <;> rfl

set_option maxHeartbeats 900000 in
lemma eta_far {s : ℂ} (h : 1<s.re) : eta s=(1-2*(2:ℂ)^(-s))*riemannZeta s := by
  have full := invTerms h
  have even : Summable (fun n => invTerm (2*n) s) := full.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b e;change 2*a=2*b at e;omega)
  have odd : HasSum (fun n => invTerm (2*n+1) s) ((2:ℂ)^(-s)*riemannZeta s) := by
    simp_rw [invTerm_odd];exact full.mul_left _
  have both := HasSum.even_add_odd (f:=fun n => invTerm n s) even.hasSum odd
  have eq := both.unique full
  have pair (n : ℕ) : etaPair n s = invTerm (2*n) s-invTerm (2*n+1) s := by
    simp only [etaPair,invTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring_nf
  rw [eta]
  simp_rw [pair]
  rw [even.tsum_sub odd.summable,odd.tsum_eq]
  linear_combination eq

noncomputable def zetaRegular := Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1
lemma zetaRegular_analytic (s : ℂ) : AnalyticAt ℂ zetaRegular s := by
  by_cases e : s=1
  · subst s
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      apply DifferentiableAt.congr_of_eventuallyEq (f:=fun w : ℂ => (w-1)*riemannZeta w)
      · exact (differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta hz)
      · filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..
    · simpa only [zetaRegular,continuousAt_update_same] using riemannZeta_residue_one
  apply (show AnalyticAt ℂ (fun w : ℂ => (w-1)*riemannZeta w) s from
    (analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta s e)).congr
  filter_upwards [eventually_ne_nhds e] with w hw
  simp [zetaRegular,hw]

lemma eta_identity {s : ℂ} (h : 0<s.re) (h1 : s≠1) : eta s=(1-2*(2:ℂ)^(-s))*riemannZeta s := by
  let U := {z : ℂ | 0<z.re}
  let f := fun z : ℂ => (z-1)*eta z
  let g := fun z : ℂ => (1-2*(2:ℂ)^(-z))*zetaRegular z
  have ff : AnalyticOnNhd ℂ f U := fun z hz => (analyticAt_id.sub analyticAt_const).mul (eta_good hz).2
  have gg : AnalyticOnNhd ℂ g U := by
    intro z _
    have a : AnalyticAt ℂ (fun w : ℂ => 1-2*(2:ℂ)^(-w)) z := by fun_prop (disch := exact Or.inl (by norm_num))
    exact a.mul (zetaRegular_analytic z)
  have fg : f =ᶠ[𝓝 (2:ℂ)] g := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt (show 1<(2:ℂ).re by norm_num)] with z hz
    have zn : z≠1 := by intro e;rw [e] at hz;norm_num at hz
    simp only [f,g,zetaRegular,Function.update_of_ne zn,eta_far hz];ring
  have eq := ff.eqOn_of_preconnected_of_eventuallyEq gg (convex_halfSpace_re_gt 0).isPreconnected (show (2:ℂ)∈U by change 0<(2:ℂ).re;norm_num) fg h
  dsimp only [f,g,zetaRegular] at eq
  rw [Function.update_of_ne h1] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1 : s-1≠0)
  calc _ = _ := eq
       _ = _ := by ring

lemma real_zeta_ne_zero {t : ℝ} (ht : 0<t) (h1 : t≠1) : riemannZeta (t:ℂ) ≠0 := by
  intro e
  have h := eta_identity (s:=(t:ℂ)) ht (by exact_mod_cast h1)
  rw [e,mul_zero] at h
  have p := eta_real_pos ht
  rw [h] at p
  exact (lt_irrefl 0 p)

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (D HasPoleCoefficient)
namespace ChebGeneral

def trivialReal (x : ℝ) : Prop := ∃ m : ℕ, x = -2*((m:ℝ)+1)
noncomputable def realResidue (x : ℝ) : ℂ := by
  classical
  exact if x=1 then 1 else if trivialReal x then -1 else 0

lemma zeta_negative_regular {t : ℝ} (ht : t<0) (hn : ¬trivialReal t) : riemannZeta (t:ℂ) ≠ 0 := by
  rw [ShiftedChebyshev.functional_factorization (z:=(t:ℂ)) ht]
  apply mul_ne_zero (ShiftedChebyshev.factor_regular (z:=(t:ℂ)) ht).2
  intro e
  obtain ⟨z,hz⟩ := Complex.sin_eq_zero_iff.mp e
  have p : t=2*(z:ℝ) := by
    have eq : Real.pi*t/2=(z:ℝ)*Real.pi := by exact_mod_cast hz
    have hz : Real.pi*(t-2*(z:ℝ))=0 := by linarith only [eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Real.pi_ne_zero)
  cases z with
  | ofNat n => change t=2*(n:ℝ) at p;linarith [Nat.cast_nonneg (α:=ℝ) n]
  | negSucc m => apply hn;use m;rw [Int.cast_negSucc,Nat.cast_add,Nat.cast_one] at p;linarith only [p]

lemma D_real {x : ℝ} : HasPoleCoefficient D (x:ℂ) (realResidue x) := by
  classical
  by_cases e : x=1
  · subst x;simpa [realResidue] using ShiftedChebyshev.D_one
  have e' : (x:ℂ)≠1 := by exact_mod_cast e
  by_cases h : trivialReal x
  · obtain ⟨m,hm⟩ := h
    have h2 : (x:ℂ) = -2*((m:ℂ)+1) := by exact_mod_cast hm
    rw [realResidue,if_neg e,if_pos (show trivialReal x from ⟨m,hm⟩),h2]
    exact ShiftedChebyshev.D_trivial _
  rw [realResidue,if_neg e,if_neg h]
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · exact .of_continuous (ShiftedChebyshev.D_regular e' (zeta_negative_regular hx h)).continuousAt
  · simpa using ShiftedChebyshev.D_zero
  · exact .of_continuous (ShiftedChebyshev.D_regular e' (real_zeta_ne_zero hx e)).continuousAt

lemma pieces_real (d p : ℝ) (j : ℕ) : HasPoleCoefficient (piece d j) (p:ℂ)
    (C d j (p:ℂ)*realResidue (p+j*d)) := by
  have h : HasPoleCoefficient D ((p:ℂ)+(j:ℂ)*d) (realResidue (p+j*d)) := by
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast] using D_real (x:=p+j*d)
  exact (h.translate ((j:ℂ)*d)).weight (C_analytic d j (p:ℂ)).continuousAt

lemma real_coefficient {d : ℝ} (hd : 0<d) (p : ℝ) {N : ℕ} (h : valid d N p) :
    HasPoleCoefficient (extend d) (p:ℂ) (∑ j ∈ Finset.range N,C d j p*realResidue (p+j*d)) := by
  have sum := ShiftedChebyshev.finite_coefficients (Finset.range N) (piece d) _ (p:ℂ) (fun j _ => pieces_real d p j)
  have all := sum.add (HasPoleCoefficient.of_continuous (tail_good hd h.1 h.2).2.continuousAt)
  rw [add_zero] at all
  apply all.congr'
  filter_upwards [(extend_near hd h).filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz,chart]

end ChebGeneral
end

section
open Set Filter Topology Complex
open ShiftedChebyshev (D HasPoleCoefficient)
namespace ChebGeneral

def rootPoint (d : ℝ) (m j : ℕ) : ℝ := -2*((m:ℝ)+1)-j*d

lemma C_succ_coef (d : ℝ) (j : ℕ) (v : ℂ) : C d (j+1) v=
    (v/((j+1:ℕ):ℂ))*ShiftedChebyshev.coef j (v+(j+1:ℕ)*d-j) := by
  rw [C_closed,closed,ShiftedChebyshev.coef,rising,Nat.factorial_succ,Nat.cast_mul]
  ring

lemma C_root_succ (d : ℝ) (m j : ℕ) : C d (j+1) (rootPoint d m (j+1)) =
    ((rootPoint d m (j+1):ℝ):ℂ)/(j+1:ℕ)*((-1:ℂ)^j*((2*(m+1)+j).choose j:ℂ)) := by
  rw [C_succ_coef]
  have eq : ((rootPoint d m (j+1):ℝ):ℂ)+(j+1:ℕ)*d-j = -((2*(m+1)+j:ℕ):ℂ) := by
    simp only [rootPoint,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one]
    push_cast;ring
  rw [eq,ShiftedChebyshev.coef_at_negative]

lemma rootPoint_neg {d : ℝ} (hd : 0<d) (m j : ℕ) : rootPoint d m j<0 := by
  unfold rootPoint
  nlinarith [Nat.cast_nonneg (α:=ℝ) m, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hd.le]
lemma C_root_ne_zero {d : ℝ} (hd : 0<d) (m j : ℕ) : C d j (rootPoint d m j)≠0 := by
  cases j with
  | zero => simp [C0]
  | succ j =>
    rw [C_root_succ]
    apply mul_ne_zero
    · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (rootPoint_neg hd m _).ne) (by exact_mod_cast Nat.succ_ne_zero j)
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.choose_ne_zero (n:=2*(m+1)+j) (k:=j) (by omega))

lemma other_shift_irrat {d : ℝ} (hi : Irrational d) (z : ℤ) {j i : ℕ} (hne : i≠j) :
    Irrational ((z:ℝ)-(j:ℝ)*d+i*d) := by
  have neq : (i:ℤ)-(j:ℤ)≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast hne)
  convert (hi.intCast_mul neq).intCast_add z using 1
  push_cast;ring

lemma realResidue_irrat {x : ℝ} (hi : Irrational x) : realResidue x=0 := by
  classical
  have h1 : x≠1 := by simpa using hi.ne_int 1
  have ht : ¬trivialReal x := by
    rintro ⟨m,hm⟩
    apply hi.ne_int (-2*((m:ℤ)+1))
    push_cast;exact hm
  simp [realResidue,h1,ht]

lemma root_other {d : ℝ} (hi : Irrational d) (m j i : ℕ) (h : i≠j) :
    realResidue (rootPoint d m j+i*d)=0 := by
  apply realResidue_irrat
  convert other_shift_irrat hi (-2*((m:ℤ)+1)) h using 1
  push_cast;rfl

lemma root_self (d : ℝ) (m j : ℕ) : realResidue (rootPoint d m j+j*d) = -1 := by
  classical
  have eq : rootPoint d m j+j*d= -2*((m:ℝ)+1) := by unfold rootPoint;ring
  rw [eq,realResidue,if_neg (by linarith [Nat.cast_nonneg (α:=ℝ) m]),if_pos (show trivialReal (-2*((m:ℝ)+1)) from ⟨m,rfl⟩)]

lemma root_coefficient {d : ℝ} (hd : 0<d) (hi : Irrational d) (m j : ℕ) :
    HasPoleCoefficient (extend d) (rootPoint d m j) (-C d j (rootPoint d m j)) := by
  obtain ⟨N,hN⟩ := valid_exists hd (rootPoint d m j)
  have val := valid_mono hd (Nat.le_max_left N (j+1)) hN
  have coeff := real_coefficient hd (rootPoint d m j) val
  have last : j∈Finset.range (max N (j+1)) := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right ..))
  convert coeff using 1
  rw [Finset.sum_eq_single_of_mem j last (by intro i _ ne;rw [root_other hi m j i ne,mul_zero]),root_self,mul_neg_one]

end ChebGeneral
end

section
open Set Filter Topology Complex Polynomial
open ShiftedChebyshev (D HasPoleCoefficient)
namespace ChebGeneral

lemma principal_cancels (d : ℝ) (n : ℕ) (p : ℝ) (e : p+(n+2:ℕ)*d=1) : C d (n+2) p=0 := by
  rw [C_succ_coef,ShiftedChebyshev.coef]
  have ec : (p:ℂ)+((n+2:ℕ):ℂ)*d=1 := by exact_mod_cast e
  rw [ec]
  have z : (ascPochhammer ℂ (n+1)).eval (1-((n+1:ℕ):ℂ))=0 := by
    apply (ascPochhammer_eval_eq_zero_iff ..).mpr
    exact ⟨n,Nat.lt_succ_self _,by push_cast;ring⟩
  rw [z,zero_div,mul_zero]

lemma principal_at_one {d : ℝ} (hd : 0<d) : HasPoleCoefficient (extend d) 1 1 := by
  have v : valid d 1 (1:ℂ) := ⟨by decide,by simp;linarith⟩
  simpa [realResidue,C0] using real_coefficient hd 1 v

lemma principal_at_gap {d : ℝ} (hd : 0<d) (hi : Irrational d) :
    HasPoleCoefficient (extend d) ((1-d:ℝ):ℂ) ((1-d:ℝ):ℂ) := by
  have h := first_shift hd
  have i : Irrational (1-d) := by simpa using hi.intCast_sub 1
  have reg := D_real (x:=1-d)
  rw [realResidue_irrat i] at reg
  have re := (show HasPoleCoefficient (fun z => extend d z-D z) ((1-d:ℝ):ℂ) ((1-d:ℝ):ℂ) by simpa using h).add reg
  simpa using re

def realLocus (d p : ℝ) := p=1 ∨ p=1-d ∨ ∃ m j : ℕ, p=rootPoint d m j
def nonzeroPole (f : ℂ→ℂ) (s : ℂ) := ∃ r : ℂ, r≠0 ∧ HasPoleCoefficient f s r

lemma outside_locus {d : ℝ} (hd : 0<d) {p : ℝ} (ho : ¬realLocus d p) :
    HasPoleCoefficient (extend d) (p:ℂ) 0 := by
  obtain ⟨N,v⟩ := valid_exists hd (p:ℂ)
  have h := real_coefficient hd p v
  convert h using 1
  symm
  apply Finset.sum_eq_zero
  intro j _
  have no : ¬trivialReal (p+j*d) := by
    rintro ⟨m,he⟩
    exact ho (Or.inr (Or.inr ⟨m,j,by unfold rootPoint;linarith⟩))
  classical
  by_cases e : p+j*d=1
  · cases j with
    | zero => simp at e;exact (ho (Or.inl e)).elim
    | succ j =>
      cases j with
      | zero => simp at e;exact (ho (Or.inr (Or.inl (by linarith)))).elim
      | succ j => rw [principal_cancels d j p e,zero_mul]
  · simp [realResidue,e,no]

lemma locus_iff {d : ℝ} (hd : 0<d) (hi : Irrational d) (p : ℝ) :
    nonzeroPole (extend d) (p:ℂ) ↔ realLocus d p := by
  constructor
  · rintro ⟨r,hr,hp⟩
    by_contra hn
    exact hr (tendsto_nhds_unique hp (outside_locus hd hn))
  · rintro (rfl|rfl|⟨m,j,rfl⟩)
    · exact ⟨1,one_ne_zero,by simpa using principal_at_one hd⟩
    · refine ⟨_,Complex.ofReal_ne_zero.mpr ?_,principal_at_gap hd hi⟩
      exact sub_ne_zero.mpr (by simpa using (hi.ne_int 1).symm)
    · exact ⟨_,neg_ne_zero.mpr (C_root_ne_zero hd m j),root_coefficient hd hi m j⟩

lemma original_locus {k : ℝ} (hk : k≠1) (hi : Irrational (delta k)) (p : ℝ) :
    nonzeroPole (generalExtension k) ((a k:ℂ)*p) ↔ realLocus (delta k) p := by
  have hd := delta_pos hk
  have ha : (a k:ℂ)≠0 := by exact_mod_cast (a_pos k).ne'
  constructor
  · rintro ⟨r,hr,hp⟩
    by_contra ho
    have reg := scale_pole ha (outside_locus hd ho)
    exact hr (by simpa using tendsto_nhds_unique hp reg)
  · intro yes
    obtain ⟨r,hr,h⟩ := (locus_iff hd hi p).mpr yes
    exact ⟨_,mul_ne_zero ha hr,scale_pole ha h⟩

theorem all_real_poles {k : ℝ} (hk : k≠1) (hi : Irrational (delta k)) :
    ∃ M : ℂ→ℂ, Meromorphic M ∧ (∀ s, a k<s.re → M s=original k s) ∧
      (∀ p : ℝ, nonzeroPole M ((a k:ℂ)*p) ↔ realLocus (delta k) p) ∧
      (∀ m j : ℕ, let p:=rootPoint (delta k) m j
        HasPoleCoefficient M ((a k:ℂ)*p) (-(a k:ℂ)*C (delta k) j p)) := by
  refine ⟨generalExtension k,general_meromorphic hk,fun _ => general_agrees hk,original_locus hk hi,?_⟩
  intro m j
  have ha : (a k:ℂ)≠0 := by exact_mod_cast (a_pos k).ne'
  change HasPoleCoefficient (fun z => extend (delta k) (z/(a k))) ((a k:ℂ)*(rootPoint (delta k) m j:ℝ)) (-(a k:ℂ)*C (delta k) j (rootPoint (delta k) m j))
  rw [neg_mul,←mul_neg]
  exact scale_pole ha (root_coefficient (delta_pos hk) hi m j)

end ChebGeneral
end


/-! ## Rational scale gaps

For d=P/Q>0, define U=X^P and T=X^(2Q). At v=-L/Q the normalized residue is the coefficient of X^L in T*((P/Q-1)*U-1)/((1+U)*((1+U)^2-T)), with the additional residue -L/Q when P=L+Q. Rescaling to s multiplies residues by a=max(1,k). The identity is proved in the ring of formal power series. For k=-1 it gives exact period twelve on the negative integer axis, apart from the exceptional pole at -1. No assertion involves the Riemann hypothesis. -/

section
open Finset PowerSeries
namespace ChebRational

abbrev FPS := PowerSeries ℂ
noncomputable def u (P : ℕ) : FPS := (1+X^P)⁻¹
noncomputable def y (P Q : ℕ) : FPS := X^(2*Q)*u P^2
noncomputable def w (P Q : ℕ) : FPS := -1+PowerSeries.C ((P:ℂ)/Q)*X^P*u P
noncomputable def gen (P Q : ℕ) : FPS := w P Q*y P Q*(1-y P Q)⁻¹
noncomputable def E (f : FPS) := X*PowerSeries.derivative ℂ f

lemma den_u {P : ℕ} (hp : P≠0) : (1+X^P)*u P=1 :=
  PowerSeries.mul_inv_cancel _ (by simp [hp])
lemma cc_y {P Q : ℕ} (hq : Q≠0) : (y P Q).constantCoeff=0 := by
  simp [y,Nat.mul_ne_zero (by decide : 2≠0) hq]
lemma geo_inv {P Q : ℕ} (hq : Q≠0) : (1-y P Q)*(1-y P Q)⁻¹=1 :=
  PowerSeries.mul_inv_cancel _ (by simp [cc_y hq])

lemma expand_inv_power {P : ℕ} (hp : P≠0) (n : ℕ) :
    (u P)^n = expand P hp (binomialSeries ℂ (-(n:ℤ))) := by
  have a : (expand P hp (binomialSeries ℂ (-(n:ℤ))):FPS)*(1+X^P)^n=1 := by
    have add := congrArg (expand P hp (R:=ℂ)) (binomialSeries_add (A:=ℂ) (-(n:ℤ)) (n:ℤ))
    simpa [binomialSeries_nat] using add.symm
  have b : u P ^ n * (1+X^P)^n=1 := by rw [←mul_pow,mul_comm (u P),den_u hp,one_pow]
  have nz : (1+(X:FPS)^P)^n≠0 := by
    intro h;rw [h,mul_zero] at b;exact zero_ne_one b
  exact mul_right_cancel₀ nz (b.trans a.symm)

lemma coeff_u {P : ℕ} (hp : P≠0) (b n : ℕ) :
    coeff n ((u P)^(b+1)) = if P∣n then (-1:ℂ)^(n/P)*((b+n/P).choose (n/P):ℂ) else 0 := by
  rw [expand_inv_power hp,←rescale_neg_one_invOneSubPow,coeff_expand]
  by_cases h : P∣n
  · simp only [if_pos h,coeff_rescale,invOneSubPow,coeff_mk]
    rw [Nat.choose_symm_add]
  · simp [h]

lemma E_mul (f g : FPS) : E (f*g) = E f*g + f*E g := by
  unfold E;rw [Derivation.leibniz];simp only [smul_eq_mul];ring

lemma E_pow (f : FPS) (n : ℕ) : E (f^(n+1)) = (n+1:ℕ)*f^n*E f := by
  unfold E;rw [derivative_pow,Nat.add_sub_cancel];ring

lemma E_X (n : ℕ) : E ((X:FPS)^n) = (n:FPS)*X^n := by
  cases n with
  | zero => simp [E,derivative_one]
  | succ n =>
    rw [E_pow];simp only [E,derivative_X,mul_one];rw [pow_succ];ring

lemma E_u (P : ℕ) : E (u P)= -(u P)^2*((P:FPS)*X^P) := by
  unfold E u
  rw [derivative_inv',map_add,derivative_one,zero_add]
  have e := E_X P
  dsimp only [E] at e
  rw [←e];ring

lemma E_y (P Q : ℕ) : E (y P Q) = (2*(Q:FPS)-2*(P:FPS)*X^P*u P)*y P Q := by
  rw [y,E_mul,E_X,E_pow,E_u]
  push_cast;ring

lemma E_coeff (n : ℕ) (f : FPS) : coeff n (E f) = (n:ℂ)*coeff n f := by
  cases n with
  | zero => simp [E,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    unfold E
    rw [←pow_one (X:FPS),coeff_X_pow_mul' ,if_pos (by omega),Nat.add_sub_cancel,coeff_derivative]
    push_cast;ring
end ChebRational
end

section
open Finset PowerSeries
namespace ChebRational

noncomputable def gap (P Q : ℕ) : ℝ := P/Q
noncomputable def testPoint (Q L : ℕ) : ℝ := -(L:ℝ)/Q
def degreeAt (P Q m j : ℕ) := (2*(m+1))*Q+j*P
def height (m : ℕ) := 2*m+1
lemma height_add_one (m : ℕ) : height m+1=2*(m+1) := by unfold height;omega

lemma normalized_coefficient (d : ℝ) (m j : ℕ) :
    -ChebGeneral.C d j (ChebGeneral.rootPoint d m j) =
    ((ChebGeneral.rootPoint d m j:ℝ):ℂ)/((height m+1:ℕ):ℂ)*
      ((-1:ℂ)^j*((height m+j).choose j:ℂ)) := by
  cases j with
  | zero =>
    rw [ChebGeneral.C0]
    simp only [pow_zero,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero (height m))).mpr
    rw [height_add_one,ChebGeneral.rootPoint];push_cast;ring
  | succ j =>
    rw [ChebGeneral.C_root_succ]
    have e : height m+(j+1)=2*(m+1)+j := by unfold height;omega
    have choose : ((2*(m+1)+j).choose (j+1):ℂ)*((j+1:ℕ):ℂ) =
        ((2*(m+1)+j).choose j:ℂ)*((height m+1:ℕ):ℂ) := by
      have h := Nat.choose_succ_right_eq (2*(m+1)+j) j
      rw [show 2*(m+1)+j-j=height m+1 by unfold height;omega] at h
      exact_mod_cast h
    rw [e,pow_succ]
    have ratios := (div_eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j : ((j+1:ℕ):ℂ)≠0)
      (by exact_mod_cast Nat.succ_ne_zero (height m) : ((height m+1:ℕ):ℂ)≠0)).mpr choose.symm
    calc
      _ = -(ChebGeneral.rootPoint d m (j+1):ℂ)*(-1:ℂ)^j*
          (((2*(m+1)+j).choose j:ℂ)/((j+1:ℕ):ℂ)) := by ring
      _ = _ := by rw [ratios];ring

lemma ratio_mul (P Q : ℕ) (hq : Q≠0) : (PowerSeries.C ((P:ℂ)/Q):FPS)*(Q:FPS)=(P:FPS) := by
  have c := congrArg (PowerSeries.C (R:=ℂ)) (div_mul_cancel₀ (P:ℂ) (show (Q:ℂ)≠0 by exact_mod_cast hq))
  simpa using c

lemma row_derivative (P Q m : ℕ) (hq : Q≠0) :
    E ((y P Q)^(m+1)) = -((2*(m+1)*Q:ℕ):FPS)*(w P Q*(y P Q)^(m+1)) := by
  rw [E_pow,E_y,w,pow_succ]
  push_cast
  linear_combination (2*((m:FPS)+1)*X^P*u P*y P Q^(m+1)) * ratio_mul P Q hq

lemma row_weight (P Q m L : ℕ) (hq : Q≠0) :
    coeff L (w P Q*y P Q^(m+1)) =
      ((testPoint Q L:ℝ):ℂ)/((height m+1:ℕ):ℂ)*coeff L (y P Q^(m+1)) := by
  have e := congrArg (coeff L (R:=ℂ)) (row_derivative P Q m hq)
  rw [E_coeff] at e
  have castC : ((2*(m+1)*Q:ℕ):FPS) = PowerSeries.C ((2*(m+1)*Q:ℕ):ℂ) := (map_natCast (PowerSeries.C (R:=ℂ)) _).symm
  rw [castC,neg_mul,map_neg,coeff_C_mul] at e
  have hC : (Q:ℂ)≠0 := by exact_mod_cast hq
  rw [testPoint,height_add_one]
  push_cast at e ⊢
  field_simp
  linear_combination e

lemma y_pow (P Q m : ℕ) : y P Q^(m+1)=X^(2*(m+1)*Q)*u P^(height m+1) := by
  unfold y;rw [mul_pow,←pow_mul,←pow_mul,height_add_one]
  ring_nf

lemma row_hit {P Q : ℕ} (hp : P≠0) (hq : Q≠0) (m j : ℕ) :
    coeff (degreeAt P Q m j) (w P Q*y P Q^(m+1)) =
      -ChebGeneral.C (gap P Q) j (testPoint Q (degreeAt P Q m j)) := by
  have hs : testPoint Q (degreeAt P Q m j)=ChebGeneral.rootPoint (gap P Q) m j := by
    unfold testPoint degreeAt ChebGeneral.rootPoint gap
    push_cast;field_simp;ring
  rw [row_weight _ _ _ _ hq,hs,normalized_coefficient,y_pow,degreeAt,Nat.add_comm (2*(m+1)*Q) (j*P),coeff_X_pow_mul]
  have co := coeff_u hp (height m) (j*P)
  simp only [dvd_mul_left,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp),if_true] at co
  rw [co]

lemma row_miss {P Q m L : ℕ} (hp : P≠0) (hq : Q≠0)
    (h : ¬∃ j, L=degreeAt P Q m j) : coeff L (w P Q*y P Q^(m+1))=0 := by
  rw [row_weight _ _ _ _ hq,y_pow,coeff_X_pow_mul']
  split_ifs with hl
  · rw [coeff_u hp,if_neg (by
      rintro ⟨j,hj⟩
      apply h;use j
      unfold degreeAt;rw [mul_comm j P,←hj];omega)]
    ring
  · ring

end ChebRational
end

section
open Set Finset PowerSeries
open ChebGeneral (rootPoint trivialReal realResidue)
namespace ChebRational

lemma gen_finite (P Q N : ℕ) (hq : Q≠0) :
    gen P Q = (∑ m ∈ range N,w P Q*y P Q^(m+1))+gen P Q*y P Q^N := by
  let Y := y P Q
  let W := w P Q
  have finite : ∑ m ∈ range N,W*Y^(m+1) = W*Y*(∑ m ∈ range N,Y^m) := by
    rw [mul_sum]
    apply sum_congr rfl;intro i _;rw [pow_succ'];ring
  change W*Y*(1-Y)⁻¹=(∑ m ∈ range N,W*Y^(m+1))+W*Y*(1-Y)⁻¹*Y^N
  rw [finite]
  let T := ∑ m ∈ range N,Y^m
  have g : T*(1-Y)+Y^N=1 := by rw [show T*(1-Y)=1-Y^N from geom_sum_mul_neg Y N];ring
  calc
    _ = W*Y*(1-Y)⁻¹*(T*(1-Y)+Y^N) := by rw [g,mul_one]
    _ = _ := by
      change _ = W*Y*T+_
      linear_combination W*Y*T*geo_inv (P:=P) hq

lemma gen_coeff (P Q L : ℕ) (hq : Q≠0) :
    coeff L (gen P Q)= ∑ m ∈ range (L+1),coeff L (w P Q*y P Q^(m+1)) := by
  have vanish : coeff L (gen P Q*y P Q^(L+1))=0 := by
    rw [y_pow]
    rw [show gen P Q*(X^(2*(L+1)*Q)*u P^(height L+1))=X^(2*(L+1)*Q)*(gen P Q*u P^(height L+1)) by ring]
    rw [coeff_X_pow_mul',if_neg (by
      have b := Nat.le_mul_of_pos_right (2*(L+1)) (Nat.pos_of_ne_zero hq);omega)]
  have e := congrArg (coeff L (R:=ℂ)) (gen_finite P Q (L+1) hq)
  simpa only [map_add,map_sum,vanish,add_zero] using e

noncomputable def cell (P Q L m j : ℕ) : ℂ :=
  if L=degreeAt P Q m j then -ChebGeneral.C (gap P Q) j (testPoint Q L) else 0

lemma j_bounded {P Q m j : ℕ} (hp : P≠0) : j ≤ degreeAt P Q m j :=
  (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hp)).trans (Nat.le_add_left _ _)
lemma m_bounded {P Q m j : ℕ} (hq : Q≠0) : m ≤ degreeAt P Q m j := by
  unfold degreeAt
  have h := Nat.le_mul_of_pos_right (2*(m+1)) (Nat.pos_of_ne_zero hq);omega

lemma row_sum (P Q L m N : ℕ) (hp : P≠0) (hq : Q≠0) (hN : L<N) :
    ∑ j ∈ range N,cell P Q L m j=coeff L (w P Q*y P Q^(m+1)) := by
  by_cases h : ∃ j, L=degreeAt P Q m j
  · obtain ⟨j,rfl⟩ := h
    rw [row_hit hp hq,sum_eq_single_of_mem j (mem_range.mpr ((j_bounded hp).trans_lt hN))]
    · simp [cell]
    · intro i _ hn
      apply if_neg
      intro he
      apply hn
      exact (Nat.mul_left_inj hp).mp (Nat.add_left_cancel he).symm
  · rw [row_miss hp hq h]
    exact sum_eq_zero fun j _ => if_neg fun he => h ⟨j,he⟩

lemma cell_coord {P Q L m j : ℕ} (hq : Q≠0) :
    testPoint Q L+j*gap P Q= -2*((m:ℝ)+1) ↔ L=degreeAt P Q m j := by
  have hQ : (Q:ℝ)≠0 := by exact_mod_cast hq
  have f : testPoint Q L+j*gap P Q = (-(L:ℝ)+j*P)/Q := by
    unfold testPoint gap;ring
  rw [f,div_eq_iff hQ]
  unfold degreeAt
  constructor
  · intro e
    have a : (L:ℝ)=(2*((m:ℝ)+1))*Q+j*P := by linarith only [e]
    exact_mod_cast a
  · intro e
    have a : (L:ℝ)=(2*((m:ℝ)+1))*Q+j*P := by exact_mod_cast e
    linarith only [a]

open Classical in
lemma col_sum (P Q L j : ℕ) (hq : Q≠0) :
    ∑ m ∈ range (L+1),cell P Q L m j =
      if trivialReal (testPoint Q L+j*gap P Q) then -ChebGeneral.C (gap P Q) j (testPoint Q L) else 0 := by
  classical
  by_cases h : trivialReal (testPoint Q L+j*gap P Q)
  · rw [if_pos h]
    obtain ⟨m,hm⟩ := h
    have eq := (cell_coord hq).mp hm
    have bound := m_bounded (P:=P) (m:=m) (j:=j) hq
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · exact if_pos eq
    · intro a _ ha
      apply if_neg
      intro he
      have e := (cell_coord hq).mpr he
      have g : (a:ℝ)=m := by linarith
      exact ha (by exact_mod_cast g)
  · rw [if_neg h]
    exact sum_eq_zero fun m _ => if_neg fun he => h ⟨m,(cell_coord hq).mpr he⟩
end ChebRational
end

section
open Set Finset PowerSeries
open ShiftedChebyshev (HasPoleCoefficient)
open ChebGeneral (realResidue trivialReal)
namespace ChebRational
open Classical

lemma gap_pos {P Q : ℕ} (hp : P≠0) (hq : Q≠0) : 0<gap P Q :=
  div_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) (by exact_mod_cast Nat.pos_of_ne_zero hq)

lemma first_coord (P Q L : ℕ) (hq : Q≠0) : testPoint Q L+gap P Q=1 ↔ P=L+Q := by
  have hQ : (Q:ℝ)≠0 := by exact_mod_cast hq
  rw [testPoint,gap,←add_div,div_eq_iff hQ,one_mul]
  constructor
  · intro h
    have e : (P:ℝ)=L+Q := by linarith
    exact_mod_cast e
  · intro h;have e : (P:ℝ)=L+Q := by exact_mod_cast h
    linarith

lemma principal_term (P Q L j : ℕ) (hq : Q≠0) :
    (if testPoint Q L+j*gap P Q=1 then ChebGeneral.C (gap P Q) j (testPoint Q L) else 0) =
    if j=1 ∧ P=L+Q then ((testPoint Q L:ℝ):ℂ) else 0 := by
  cases j with
  | zero =>
    have n : testPoint Q L≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    simp [show testPoint Q L≠1 by linarith]
  | succ j =>
    cases j with
    | zero => simp [first_coord _ _ _ hq,ChebGeneral.C1]
    | succ j =>
      have n : j+2≠1 := by omega
      by_cases h : testPoint Q L+(j+2:ℕ)*gap P Q=1
      · simp only [if_pos h,ChebGeneral.principal_cancels _ _ _ h,n,false_and,if_false]
      · simp only [if_neg h,n,false_and,if_false]

lemma decompose (d p : ℝ) (j : ℕ) : ChebGeneral.C d j p*realResidue (p+j*d) =
    (if p+j*d=1 then ChebGeneral.C d j p else 0) +
    (if trivialReal (p+j*d) then -ChebGeneral.C d j p else 0) := by
  by_cases e : p+j*d=1
  · have n : ¬trivialReal (p+j*d) := by
      rintro ⟨m,hm⟩
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [if_neg n];simp [realResidue,e]
  · by_cases h : trivialReal (p+j*d) <;> simp [realResidue,h,e]

noncomputable def residue (P Q L : ℕ) : ℂ :=
  (if P=L+Q then ((testPoint Q L:ℝ):ℂ) else 0) + coeff L (gen P Q)

lemma rational_real_coeff {P Q : ℕ} (hp : P≠0) (hq : Q≠0) (L : ℕ) :
    HasPoleCoefficient (ChebGeneral.extend (gap P Q)) (testPoint Q L) (residue P Q L) := by
  have hd := gap_pos hp hq
  obtain ⟨N,v⟩ := ChebGeneral.valid_exists hd (testPoint Q L)
  let T := max N (L+2)
  have hv := ChebGeneral.valid_mono hd (Nat.le_max_left N (L+2)) v
  have hT : L+2≤T := Nat.le_max_right ..
  have coeff := ChebGeneral.real_coefficient hd (testPoint Q L) hv
  apply (show (∑ j∈range T,ChebGeneral.C (gap P Q) j (testPoint Q L)*realResidue (testPoint Q L+j*gap P Q))=residue P Q L from ?_) ▸ coeff
  simp_rw [decompose,principal_term _ _ _ _ hq,←col_sum _ _ _ _ hq]
  rw [sum_add_distrib,sum_comm (s:=range T) (t:=range (L+1)),residue,gen_coeff _ _ _ hq]
  have sum1 : (∑ j∈range T,if j=1 ∧ P=L+Q then ((testPoint Q L:ℝ):ℂ) else 0) =
      if P=L+Q then ((testPoint Q L:ℝ):ℂ) else 0 := by
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega : 1<T)) (by intro i _ h;simp [h])]
    simp
  rw [sum1]
  congr 1
  exact sum_congr rfl (fun m _ => row_sum _ _ _ _ _ hp hq (by omega))

lemma gen_rational {P Q : ℕ} (hp : P≠0) (hq : Q≠0) :
    gen P Q*((1+X^P)*((1+X^P)^2-X^(2*Q))) =
      X^(2*Q)*((PowerSeries.C ((P:ℂ)/Q)-1)*X^P-1) := by
  let B := (1+X^P:FPS)
  let T := (X^(2*Q):FPS)
  let U := u P
  let D := PowerSeries.C ((P:ℂ)/Q)
  have ub : U*B=1 := (mul_comm U B).trans (den_u hp)
  have zd : B^2-T=(1-y P Q)*B^2 := by
    change B^2-T=(1-T*U^2)*B^2
    calc
      _ = B^2-T*(U*B)^2 := by rw [ub];ring
      _ = _ := by ring
  have inv := geo_inv (P:=P) hq
  have cancel : gen P Q*(1-y P Q)=w P Q*y P Q := by
    unfold gen
    rw [mul_assoc,mul_comm (1-y P Q)⁻¹,inv,mul_one]
  change gen P Q*(B*(B^2-T))=T*((D-1)*X^P-1)
  rw [zd]
  calc
    _ = (gen P Q*(1-y P Q))*B^3 := by ring
    _ = (w P Q*y P Q)*B^3 := by rw [cancel]
    _ = T*(D*X^P*(U*B)^3-B*(U*B)^2) := by
      change ((-1+D*X^P*U)*(T*U^2))*B^3=_
      ring
    _ = _ := by rw [ub];dsimp [B];ring

theorem rational_residues {k : ℝ} (hk : k≠1) {P Q : ℕ} (hp : P≠0) (hq : Q≠0)
    (he : ChebGeneral.delta k = gap P Q) :
    ∃ M : ℂ→ℂ, Meromorphic M ∧ (∀ s, ChebGeneral.a k<s.re → M s=ChebGeneral.original k s) ∧
      (∀ L : ℕ, HasPoleCoefficient M ((ChebGeneral.a k:ℂ)*(testPoint Q L:ℝ))
        ((ChebGeneral.a k:ℂ)*residue P Q L)) ∧
      gen P Q*((1+X^P)*((1+X^P)^2-X^(2*Q))) =
        X^(2*Q)*((PowerSeries.C ((P:ℂ)/Q)-1)*X^P-1) := by
  refine ⟨ChebGeneral.generalExtension k,ChebGeneral.general_meromorphic hk,fun _ => ChebGeneral.general_agrees hk,?_,gen_rational hp hq⟩
  intro L
  have ha : (ChebGeneral.a k:ℂ)≠0 := by exact_mod_cast (ChebGeneral.a_pos k).ne'
  unfold ChebGeneral.generalExtension
  rw [he]
  exact ChebGeneral.scale_pole ha (rational_real_coeff hp hq L)

end ChebRational
end

section
open Set Finset PowerSeries Filter Topology
open ShiftedChebyshev (HasPoleCoefficient)
namespace ChebRational

noncomputable def numerator : FPS := -X^2+3 • X^4-4 • X^6+3 • X^8-X^10
def pattern (n : ℕ) : ℂ := if n=2 then -1 else if n=4 then 3 else if n=6 then -4 else if n=8 then 3 else if n=10 then -1 else 0

lemma periodic_identity : gen 2 1*(1-X^12)=numerator := by
  have h := gen_rational (P:=2) (Q:=1) (by decide) (by decide)
  norm_num at h
  rw [show (PowerSeries.C (2:ℂ):FPS)=2 from map_natCast (PowerSeries.C (R:=ℂ)) 2] at h
  calc
    _ = gen 2 1*((1+X^2)*((1+X^2)^2-X^2))*((1-X^2)*(1-X^2+X^4)) := by ring
    _ = _ := by rw [h];unfold numerator;simp only [nsmul_eq_mul];ring

lemma num_coeff (n : ℕ) : coeff n numerator=pattern n := by
  simp only [numerator,map_sub,map_add,map_neg,map_nsmul,coeff_X_pow,pattern]
  split_ifs <;> first | omega | norm_num [nsmul_eq_mul]

lemma coeff_balance (n : ℕ) : coeff n (gen 2 1) -
    (if 12≤n then coeff (n-12) (gen 2 1) else 0) = pattern n := by
  have h := congrArg (coeff n (R:=ℂ)) periodic_identity
  simpa only [mul_sub,mul_one,map_sub,coeff_mul_X_pow',num_coeff] using h

lemma coeff_periodic (n : ℕ) : coeff n (gen 2 1)=pattern (n%12) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 12≤n
    · have h := coeff_balance n
      rw [if_pos hn] at h
      have p : pattern n=0 := by unfold pattern;split_ifs <;> first | omega | rfl
      rw [p,sub_eq_zero] at h
      rw [h,ih (n-12) (by omega)]
      congr 1;omega
    · simpa [hn,Nat.mod_eq_of_lt (by omega : n<12)] using coeff_balance n

noncomputable def inverseResidue (L : ℕ) : ℂ :=
  if L=1 then -1 else pattern (L%12)

lemma inverse_coeff (L : ℕ) : HasPoleCoefficient (ChebGeneral.extend 2) (-(L:ℂ)) (inverseResidue L) := by
  have h := rational_real_coeff (P:=2) (Q:=1) (by decide) (by decide) L
  have d : gap 2 1=2 := by norm_num [gap]
  have p : testPoint 1 L= -(L:ℝ) := by simp [testPoint]
  have iff : 2=L+1 ↔ L=1 := by omega
  rw [residue,d,p,coeff_periodic] at h
  by_cases e : L=1
  · subst L;norm_num [inverseResidue,pattern] at h ⊢;exact h
  · simpa [inverseResidue,e,iff] using h

lemma inverseResidue_even (m : ℕ) :
    inverseResidue (2*(m+1))≠0 ↔ ¬6∣(m+1) := by
  have n : 2*(m+1)≠1 := by omega
  simp only [inverseResidue,if_neg n,pattern]
  split_ifs <;> norm_num <;> omega

lemma nonzero_at_neg (L : ℕ) : ChebGeneral.nonzeroPole (ChebGeneral.extend 2) (-(L:ℂ)) ↔ inverseResidue L≠0 := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact (tendsto_nhds_unique h (inverse_coeff L)) ▸ hr
  · exact fun hn => ⟨_,hn,inverse_coeff L⟩

def inverseLocus (p : ℝ) : Prop := p=1 ∨ p= -1 ∨ ∃ m : ℕ, p= -2*((m:ℝ)+1) ∧ ¬6∣(m+1)

lemma inverse_iff (p : ℝ) : ChebGeneral.nonzeroPole (ChebGeneral.extend 2) (p:ℂ) ↔ inverseLocus p := by
  constructor
  · intro h
    have possible : ChebGeneral.realLocus 2 p := by
      by_contra ho
      obtain ⟨r,hn,hr⟩ := h
      exact hn (tendsto_nhds_unique hr (ChebGeneral.outside_locus (by norm_num) ho))
    rcases possible with rfl|rfl|⟨m,j,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by norm_num))
    · have eq : ChebGeneral.rootPoint 2 m j= -((2*((m+j)+1):ℕ):ℝ) := by
        unfold ChebGeneral.rootPoint;push_cast;ring
      rw [eq,Complex.ofReal_neg,Complex.ofReal_natCast] at h
      refine Or.inr (Or.inr ⟨m+j,?_,(inverseResidue_even _).mp ((nonzero_at_neg _).mp h)⟩)
      rw [eq];push_cast;ring
  · rintro (rfl|rfl|⟨m,rfl,hm⟩)
    · exact ⟨1,one_ne_zero,by simpa using ChebGeneral.principal_at_one (d:=2) (by norm_num)⟩
    · simpa using (nonzero_at_neg 1).mpr (by norm_num [inverseResidue])
    · have h := (nonzero_at_neg (2*(m+1))).mpr ((inverseResidue_even m).mpr hm)
      convert h using 1 <;> push_cast <;> ring

theorem inverse_exponent : ∃ M : ℂ→ℂ, Meromorphic M ∧
    (∀ s : ℂ, 1<s.re → M s=ChebGeneral.original (-1) s) ∧
    (∀ p : ℝ, ChebGeneral.nonzeroPole M (p:ℂ) ↔ inverseLocus p) ∧
    (∀ L : ℕ, HasPoleCoefficient M (-(L:ℂ)) (inverseResidue L)) := by
  have a : ChebGeneral.a (-1)=1 := by norm_num [ChebGeneral.a]
  have d : ChebGeneral.delta (-1)=2 := by norm_num [ChebGeneral.delta,ChebGeneral.a,ChebGeneral.b]
  have ex : ChebGeneral.generalExtension (-1)=ChebGeneral.extend 2 := by funext z;simp [ChebGeneral.generalExtension,a,d]
  refine ⟨ChebGeneral.extend 2,ChebGeneral.extend_meromorphic (by norm_num),?_,inverse_iff,inverse_coeff⟩
  intro s hs
  rw [←ex]
  exact ChebGeneral.general_agrees (by norm_num) (by simpa [a] using hs)

end ChebRational
end

#print axioms ChebRational.rational_residues
#print axioms ChebRational.inverse_exponent
