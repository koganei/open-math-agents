import Mathlib

/-!
# Poles of the shifted Chebyshev Mellin transform

MathOverflow 358006, https://mathoverflow.net/questions/358006 .
This proof concerns k = 0. It builds on @nickpon's generalized Dirichlet
series and binomial expansion reported in Left to Solve note 757710. The
proof here derives the needed integral identity from Mathlib and obtains
an explicit infinite family of real poles from the trivial zeta zeros.

Set D(s) = -ζ'(s)/ζ(s), and let F(s) = s ∫₁^∞ ψ(x+1) x^(-s-1) dx.
The binomial series gives a meromorphic continuation R of F-D. At -L
for positive integers L its first Laurent coefficient is

  (-1)^L (1 - 2^(L-1)) + (1+(-1)^L)/2.

For L ≥ 3 this is nonzero. At -3 the residue is 3, at -4 it is -6.
The analytic tail, interchange of the two absolute sums, validity of the
original integral on Re(s)>1, and impossibility of an entire remainder are
proved below. The precise collected statement is ShiftedChebyshev.shift_theorem.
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

#print axioms ShiftedChebyshev.shift_theorem
