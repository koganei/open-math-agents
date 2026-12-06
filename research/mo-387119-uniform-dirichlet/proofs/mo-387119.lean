import OMAStatements.S_mo_387119

/-!
# Recovering ordinary and general Dirichlet series from uniform asymptotics

Vertical Fourier averages isolate each coefficient. Cauchy's theorem on a
rectangle bounds the error of moving an average to a fixed line
independently of the contour height. The Phragmén–Lindelöf maximum
principle for the exponentially weighted remainder gives an estimate
uniform in its imaginary part. Credits and quantifiers are in the statement.
-/
namespace UniformDirichlet
open OMA.S_mo_387119
open Complex Set MeasureTheory Finset Filter
open scoped Interval Topology

lemma wave_norm (r : ℝ) (s : ℂ) : ‖wave r s‖=Real.exp (r*s.re) := by
  simp [wave, Complex.norm_exp]

lemma wave_add (r q : ℝ) (s : ℂ) : wave (r+q) s = wave r s * wave q s := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_diff (r : ℝ) : Differentiable ℂ (wave r) := by unfold wave; fun_prop

def line (x t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I
@[simp] lemma line_re (x t : ℝ) : (line x t).re=x := by simp [line]
@[simp] lemma line_im (x t : ℝ) : (line x t).im=t := by simp [line]

noncomputable def vert (f : ℂ → ℂ) (x T : ℝ) := ∫ t in (0:ℝ)..T, f (line x t)

lemma vert_bound (f : ℂ → ℂ) (x T M : ℝ) (ht : 0≤T)
    (bound : ∀ t : ℝ, ‖f (line x t)‖≤M) : ‖vert f x T‖≤M*T := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (fun t _ => bound t)
  simpa [vert,abs_of_nonneg ht] using h

/-- The two vertical integrals of a bounded holomorphic function differ
by at most the combined bound on the two horizontal sides. -/
theorem shift_bound (f : ℂ → ℂ) {b x M : ℝ} (hb : b≤x)
    (diff : DifferentiableOn ℂ f {s | b≤ s.re ∧ s.re ≤ x})
    (bound : ∀ s : ℂ, b≤ s.re → s.re ≤ x → ‖f s‖≤M) (T : ℝ) :
    ‖vert f x T - vert f b T‖ ≤ 2*M*(x-b) := by
  let H := fun t : ℝ => ∫ p in b..x, f (line p t)
  have hh (t : ℝ) : ‖H t‖ ≤ M*(x-b) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=x) (C:=M) (f:=fun p => f (line p t)) (by
      intro p hp
      rw [Set.uIoc_of_le hb] at hp
      exact bound _ (by simpa using hp.1.le) (by simpa using hp.2))
    simpa [H,abs_of_nonneg (sub_nonneg.mpr hb)] using h
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (line b 0) (line x T)
    (diff.mono (by
      intro z hz
      have h := (Complex.mem_reProdIm.mp hz).1
      simpa [Set.uIcc_of_le hb] using h))
  simp only [line_re,line_im,smul_eq_mul] at rect
  change H 0 - H T + I * vert f x T - I * vert f b T=0 at rect
  have eq : I*(vert f x T-vert f b T) = H T-H 0 := by linear_combination rect
  have ne := congrArg norm eq
  rw [norm_mul, Complex.norm_I,one_mul] at ne
  rw [ne]
  exact (norm_sub_le ..).trans (by linarith [hh T,hh 0])

lemma line_cont (x : ℝ) : Continuous (line x) := by unfold line;fun_prop

lemma vert_sub (f g : ℂ → ℂ) (x T : ℝ)
    (hf : Continuous (fun t => f (line x t))) (hg : Continuous (fun t => g (line x t))) :
    vert (fun s => f s-g s) x T = vert f x T-vert g x T :=
  intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

lemma vert_add (f g : ℂ → ℂ) (x T : ℝ)
    (hf : Continuous (fun t => f (line x t))) (hg : Continuous (fun t => g (line x t))) :
    vert (fun s => f s+g s) x T = vert f x T+vert g x T :=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

lemma vert_const_mul (c : ℂ) (f : ℂ → ℂ) (x T : ℝ) :
    vert (fun s => c*f s) x T=c*vert f x T := intervalIntegral.integral_const_mul .. 

/-- A nonzero real frequency has uniformly bounded vertical integral. -/
lemma vert_wave_bound {r : ℝ} (hr : r≠0) (x : ℝ) :
    ∃ K : ℝ, ∀ T : ℝ, ‖vert (wave r) x T‖ ≤ K := by
  let c : ℂ := (r:ℂ)*I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  have eq (T : ℝ) : vert (wave r) x T =
      wave r x * ((Complex.exp (c*(T:ℂ))-1)/c) := by
    unfold vert
    have h (t : ℝ) : wave r (line x t)=wave r x * Complex.exp (c*(t:ℂ)) := by
      unfold wave line
      rw [←Complex.exp_add]
      congr 1
      dsimp [c];ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hc]
    simp
  refine ⟨‖wave r x‖*(2/‖c‖),?_⟩
  intro T
  rw [eq,norm_mul,norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have h : ‖Complex.exp (c*(T:ℂ))‖=1 := by simp [c,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  exact (norm_sub_le ..).trans (by rw [h,norm_one];norm_num)

open Complex Set MeasureTheory Finset Filter
open scoped Interval Topology

noncomputable def shifted (a : ℕ → ℂ) (l : ℕ → ℝ) (r : ℝ) (n : ℕ) (s : ℂ) :=
  ∑ j ∈ range n, a j * wave (r-l j) s

lemma shifted_eq (a : ℕ → ℂ) (l : ℕ → ℝ) (r : ℝ) (n : ℕ) (s : ℂ) :
    shifted a l r n s=poly a l n s * wave r s := by
  unfold shifted poly
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [sub_eq_neg_add,wave_add,mul_assoc]

lemma shifted_succ (a : ℕ → ℂ) (l : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    shifted a l r (n+1) = fun s => shifted a l r n s + a n * wave (r-l n) s := by
  funext s; exact sum_range_succ _ _

lemma shifted_diff (a : ℕ → ℂ) (l : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    Differentiable ℂ (shifted a l r n) := by
  unfold shifted
  exact Differentiable.fun_sum (fun j _ => (wave_diff _).const_mul _)

lemma poly_diff (a : ℕ → ℂ) (l : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (poly a l n) := by
  unfold poly
  exact Differentiable.fun_sum (fun j _ => (wave_diff _).const_mul _)

/-- All the lower frequencies in a modulated Dirichlet polynomial
integrate to a bounded error, independent of the height T. -/
lemma off_frequency (a : ℕ → ℂ) (l : ℕ → ℝ) (hl : StrictMono l) (k : ℕ) (x : ℝ)
    (n : ℕ) (hn : n≤k) : ∃ K : ℝ, ∀ T : ℝ, ‖vert (shifted a l (l k) n) x T‖ ≤ K := by
  induction n with
  | zero => exact ⟨0,fun T => by simp [shifted,vert]⟩
  | succ n ih =>
    obtain ⟨M,hm⟩ := ih (by omega)
    obtain ⟨K,hK⟩ := vert_wave_bound (sub_ne_zero.mpr (hl (by omega : n<k)).ne') x
    refine ⟨M+‖a n‖*K,?_⟩
    intro T
    rw [shifted_succ,vert_add,vert_const_mul]
    · exact (norm_add_le ..).trans (add_le_add (hm T) (by rw [norm_mul];gcongr;exact hK T))
    · exact (shifted_diff _ _ _ _).continuous.comp (line_cont x)
    · exact continuous_const.mul ((wave_diff _).continuous.comp (line_cont x))

lemma matched_frequency (a : ℕ → ℂ) (l : ℕ → ℝ) (hl : StrictMono l) (k : ℕ) (x : ℝ) :
    ∃ K : ℝ, ∀ T : ℝ, ‖vert (shifted a l (l k) (k+1)) x T - (T:ℂ)*a k‖ ≤ K := by
  obtain ⟨K,hK⟩ := off_frequency a l hl k x k le_rfl
  refine ⟨K,?_⟩
  intro T
  rw [shifted_succ,vert_add]
  · simpa [vert,wave] using hK T
  · exact (shifted_diff _ _ _ _).continuous.comp (line_cont x)
  · simp [wave];fun_prop



open Complex Set MeasureTheory Finset Filter
open scoped Interval Topology

lemma slope_le {u v K : ℝ} (bound : ∀ T : ℝ, 0≤T → T*u ≤ T*v+K) : u≤v := by
  by_contra! hu
  let T := max 0 (K/(u-v))+1
  have ht : 0≤T := by dsimp [T]; linarith [le_max_left 0 (K/(u-v))]
  have hK : K < T*(u-v) := (div_lt_iff₀ (sub_pos.mpr hu)).mp (by
    dsimp [T];linarith [le_max_right 0 (K/(u-v))])
  nlinarith [bound T ht]

lemma line_cont_of_diff {F : ℂ → ℂ} {b x : ℝ} (hf : DifferentiableOn ℂ F {s | b < s.re})
    (hx : b<x) : Continuous (fun t => F (line x t)) :=
  hf.continuousOn.comp_continuous (line_cont x) (by intro t; simpa using hx)

lemma far_error {q : ℝ} (hq : q<0) (C R b e : ℝ) (he : 0<e) :
    ∃ x : ℝ, b≤x ∧ R≤x ∧ C*Real.exp (q*x) ≤ e := by
  have tend : Tendsto (fun x : ℝ => C*Real.exp (q*x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hq).mpr tendsto_id)).const_mul C
  have ev := tend.eventually (gt_mem_nhds he)
  obtain ⟨x,hx,hR,hh⟩ := (eventually_ge_atTop b |>.and ((eventually_ge_atTop R).and ev)).exists
  exact ⟨x,hx,hR,hh.le⟩

/-- Bohr coefficient estimate extracted directly from the uniform asymptotics.
The coefficient is controlled on every bounded vertical half-plane of holomorphy. -/
theorem coefficient_bound (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ) (hl : StrictMono l)
    (nonneg : ∀ j, 0≤l j) (expan : UniformExpansion F a l)
    {b₀ b M : ℝ} (hb : b₀<b) (hf : DifferentiableOn ℂ F {s | b₀<s.re})
    (hM : 0≤M) (bounded : ∀ s : ℂ, b≤ s.re → ‖F s‖≤M) (k : ℕ) :
    ‖a k‖ ≤ M*Real.exp (l k*b) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R,C,hC,tail⟩ := expan (k+1)
  obtain ⟨x,hx,hR,small⟩ := far_error (q:=l k-l (k+1)) (sub_neg.mpr (hl (Nat.lt_succ_self k))) C R b ε hε
  let f := fun s : ℂ => F s * wave (l k) s
  let p := shifted a l (l k) (k+1)
  have fd : DifferentiableOn ℂ f {s | b₀<s.re} := hf.mul (wave_diff _).differentiableOn
  have normf (s : ℂ) (hs : b≤ s.re) : ‖f s‖≤M*Real.exp (l k*s.re) := by
    dsimp [f];rw [norm_mul,wave_norm]
    exact mul_le_mul_of_nonneg_right (bounded s hs) (Real.exp_nonneg _)
  have shift (T : ℝ) : ‖vert f x T-vert f b T‖ ≤ 2*(M*Real.exp (l k*x))*(x-b) := by
    apply shift_bound f hx (fd.mono (fun s hs => lt_of_lt_of_le hb hs.1))
    intro s hs hS
    exact (normf s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hS (nonneg k))) hM)
  have error (T : ℝ) (ht : 0≤T) : ‖vert f x T-vert p x T‖ ≤ ε*T := by
    rw [←vert_sub f p x T (line_cont_of_diff fd (hb.trans_le hx)) ((shifted_diff _ _ _ _).continuous.comp (line_cont x))]
    apply vert_bound _ _ _ _ ht
    intro t
    have h := tail (line x t) (by simpa using hR)
    rw [line_re] at h
    dsimp [f,p]
    rw [shifted_eq,←sub_mul,norm_mul,wave_norm,line_re]
    calc _ ≤ (C*Real.exp (-(l (k+1))*x))*Real.exp (l k*x) :=
            mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
         _ = C*Real.exp ((l k-l (k+1))*x) := by rw [mul_assoc,←Real.exp_add];congr 2;ring
         _ ≤ ε := small
  obtain ⟨K,hK⟩ := matched_frequency a l hl k x
  apply slope_le (K:=K + 2*(M*Real.exp (l k*x))*(x-b))
  intro T ht
  have first := hK T
  change ‖vert p x T - (T:ℂ)*a k‖ ≤ K at first
  have second := error T ht
  have third := shift T
  have fourth := vert_bound f b T (M*Real.exp (l k*b)) ht (by
    intro t;simpa using normf (line b t) (by simp))
  have add (z w : ℂ) : ‖z‖ ≤ ‖z-w‖+‖w‖ := norm_le_norm_sub_add z w
  have s1 := add ((T:ℂ)*a k) (vert p x T)
  have s2 := add (vert p x T) (vert f x T)
  have s3 := add (vert f x T) (vert f b T)
  rw [norm_sub_rev] at first second
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at s1
  linarith only [s1,s2,s3,first,second,third,fourth]

open Complex Set MeasureTheory Finset Filter Asymptotics Bornology
open scoped Interval Topology

/-- A bounded holomorphic function on a closed right half-plane is
bounded by its boundary supremum. -/
lemma max_half_plane (g : ℂ → ℂ) {b M K : ℝ}
    (diff : DifferentiableOn ℂ g {s | b ≤ s.re})
    (bounded : ∀ s : ℂ, b ≤ s.re → ‖g s‖≤K)
    (edge : ∀ t : ℝ, ‖g (line b t)‖≤M) (s : ℂ) (hs : b ≤ s.re) : ‖g s‖≤M := by
  let f := fun z : ℂ => g ((b:ℂ)+z)
  have hd : DiffContOnCl ℂ f {z | 0<z.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    exact diff.comp (show Differentiable ℂ (fun z : ℂ => (b:ℂ)+z) by fun_prop).differentiableOn
      (by intro z hz;change b≤((b:ℂ)+z).re;simp only [Complex.add_re,Complex.ofReal_re];exact le_add_of_nonneg_right hz)
  have hb (z : ℂ) (hz : 0≤z.re) : ‖f z‖≤K := bounded _ (by simp [hz])
  have grow : ∃ c < (2 : ℝ), ∃ B : ℝ, f =O[cobounded ℂ ⊓ 𝓟 {z | 0<z.re}] fun z => Real.exp (B*‖z‖^c) := by
    refine ⟨1, by norm_num, 0, Asymptotics.isBigO_iff.mpr ⟨K,?_⟩⟩
    have ev : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z | 0<z.re}, 0<z.re :=
      Filter.Eventually.filter_mono inf_le_right (by simp)
    filter_upwards [ev] with z hz
    simpa using hb z hz.le
  have realBound : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖f x‖) := by
    refine ⟨K,?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖f x‖≤K
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact hb _ (by simpa using hx)
  have res := PhragmenLindelof.right_half_plane_of_bounded_on_real hd grow realBound edge
    (z:=s-(b:ℂ)) (by simp [hs])
  simpa [f] using res

/-- The exponential decay of an asymptotic remainder at infinity
propagates to every point to the right of a bounded vertical line. -/
lemma remainder_bound (g : ℂ → ℂ) {r b E A C R : ℝ} (hr : 0≤r) (hA : 0≤A)
    (diff : DifferentiableOn ℂ g {s | b ≤ s.re})
    (bounded : ∀ s : ℂ, b ≤ s.re → ‖g s‖ ≤ A)
    (far : ∀ s : ℂ, R ≤ s.re → ‖g s‖ ≤ C*Real.exp (-r*s.re))
    (edge : ∀ t : ℝ, ‖g (line b t)‖≤E)
    (s : ℂ) (hs : b≤ s.re) : ‖g s‖ ≤ E*Real.exp (-r*(s.re-b)) := by
  let G := fun z : ℂ => g z * wave r z
  have cap (z : ℂ) (hz : b ≤ z.re) : ‖G z‖ ≤ max C (A*Real.exp (r*R)) := by
    change ‖g z*wave r z‖≤_
    rw [norm_mul,wave_norm]
    by_cases late : R≤z.re
    · apply le_trans _ (le_max_left ..)
      calc _ ≤ (C*Real.exp (-r*z.re))*Real.exp (r*z.re) :=
              mul_le_mul_of_nonneg_right (far z late) (Real.exp_nonneg _)
           _ = C := by rw [mul_assoc,←Real.exp_add];ring_nf;simp
    · apply le_trans _ (le_max_right ..)
      exact mul_le_mul (bounded z hz) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge late) hr))
        (Real.exp_nonneg _) hA
  have h := max_half_plane G (diff.mul (wave_diff r).differentiableOn) cap
    (M:=E*Real.exp (r*b)) (fun t => by
      change ‖g (line b t)*wave r (line b t)‖≤_
      rw [norm_mul,wave_norm,line_re];exact mul_le_mul_of_nonneg_right (edge t) (Real.exp_nonneg _)) s hs
  change ‖g s*wave r s‖≤_ at h
  rw [norm_mul,wave_norm] at h
  calc ‖g s‖ = (‖g s‖*Real.exp (r*s.re))*Real.exp (-(r*s.re)) := by
          rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
       _ ≤ (E*Real.exp (r*b))*Real.exp (-(r*s.re)) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
       _ = E*Real.exp (-r*(s.re-b)) := by rw [mul_assoc,←Real.exp_add];congr 2;ring

open Complex Set MeasureTheory Finset Filter
open scoped Interval Topology

lemma effective_sum (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ) (hl : StrictMono l)
    (nonneg : ∀ j, 0≤l j) (unbounded : Tendsto l atTop atTop)
    (expan : UniformExpansion F a l) {b₀ b M δ : ℝ} (hb : b₀<b) (hδ : 0≤δ)
    (hf : DifferentiableOn ℂ F {s | b₀<s.re}) (hM : 0≤M)
    (bounded : ∀ s : ℂ, b≤ s.re → ‖F s‖≤M)
    (density : Summable (fun j => Real.exp (-δ*l j))) :
    ∃ E : ℝ, 0≤E ∧
      (∀ n (s : ℂ), b+δ ≤ s.re →
        ‖F s-poly a l n s‖ ≤ E * Real.exp (-(l n)*(s.re-(b+δ)))) ∧
      (∀ s : ℂ, b+δ < s.re →
        Summable (fun j => ‖a j * wave (-(l j)) s‖) ∧
        HasSum (fun j => a j * wave (-(l j)) s) (F s)) := by
  let A := fun j => M*Real.exp (-δ*l j)
  have summableA : Summable A := density.mul_left M
  have posA (j : ℕ) : 0≤A j := mul_nonneg hM (Real.exp_nonneg _)
  have each (s : ℂ) (hs : b+δ ≤ s.re) (j : ℕ) :
      ‖a j * wave (-(l j)) s‖ ≤ A j := by
    have co := coefficient_bound F a l hl nonneg expan hb hf hM bounded j
    rw [norm_mul,wave_norm]
    calc _ ≤ (M*Real.exp (l j*b))*Real.exp (-(l j)*s.re) :=
            mul_le_mul_of_nonneg_right co (Real.exp_nonneg _)
         _ = M*Real.exp (l j*b + -(l j)*s.re) := by rw [mul_assoc,Real.exp_add]
         _ ≤ A j := by
           apply mul_le_mul_of_nonneg_left _ hM
           apply Real.exp_le_exp.mpr
           nlinarith [mul_nonneg (nonneg j) (sub_nonneg.mpr hs)]
  let E := M + ∑' j, A j
  have hE : 0≤E := add_nonneg hM (tsum_nonneg posA)
  have bound (n : ℕ) (s : ℂ) (hs : b+δ ≤ s.re) : ‖F s - poly a l n s‖ ≤ E := by
    have first := norm_sub_le (F s) (poly a l n s)
    have part : ‖poly a l n s‖ ≤ ∑' j, A j := by
      calc _ ≤ ∑ j ∈ range n, ‖a j * wave (-(l j)) s‖ := norm_sum_le .. 
           _ ≤ ∑ j ∈ range n, A j := sum_le_sum (fun j _ => each s hs j)
           _ ≤ ∑' j, A j := summableA.sum_le_tsum _ (fun j _ => posA j)
    exact first.trans (add_le_add (bounded s (by linarith)) part)
  have rem (n : ℕ) (s : ℂ) (hs : b+δ ≤ s.re) :
      ‖F s-poly a l n s‖ ≤ E * Real.exp (-(l n)*(s.re-(b+δ))) := by
    obtain ⟨R,C,_,far⟩ := expan n
    exact remainder_bound (fun z => F z-poly a l n z) (nonneg n) hE
      ((hf.sub (poly_diff a l n).differentiableOn).mono (fun z hz => by
        change b+δ≤z.re at hz; change b₀<z.re;linarith))
      (bound n) far (fun t => bound n _ (by simp)) s hs
  refine ⟨E,hE,rem,?_⟩
  intro s hs
  have sm := Summable.of_nonneg_of_le (fun j => norm_nonneg _) (each s hs.le) summableA
  refine ⟨sm,?_⟩
  have expLim : Tendsto (fun n => Real.exp (-(l n)*(s.re-(b+δ)))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul,mul_neg] using (tendsto_mul_const_atBot_of_neg (neg_lt_zero.mpr (sub_pos.mpr hs))).mpr unbounded
  have small : Tendsto (fun n => ‖F s-poly a l n s‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => rem n s hs.le) (by simpa using expLim.const_mul E)
  have lim : Tendsto (fun n => poly a l n s) atTop (𝓝 (F s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using small
  have total := sm.of_norm.hasSum
  have eq := tendsto_nhds_unique total.tendsto_sum_nat lim
  exact eq ▸ total

/-- A uniform asymptotic expansion gives its own initial bounded half-plane. -/
lemma initial_bound (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ) (nonneg : 0≤l 0)
    (expan : UniformExpansion F a l) (b₀ : ℝ) :
    ∃ b M : ℝ, b₀<b ∧ 0≤M ∧ ∀ s : ℂ, b≤ s.re → ‖F s‖≤M := by
  obtain ⟨R,C,hC,tail⟩ := expan 0
  let b := max (max R 0) (b₀+1)
  refine ⟨b,C,by dsimp [b]; linarith [le_max_right (max R 0) (b₀+1)],hC,?_⟩
  intro s hs
  have hR : R≤ s.re := (le_max_left R (0:ℝ)).trans ((le_max_left _ _).trans hs)
  have pos : 0≤ s.re := (le_max_right R (0:ℝ)).trans ((le_max_left _ _).trans hs)
  have h := tail s hR
  simp only [poly,Finset.range_zero,Finset.sum_empty,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonneg) pos)) hC).trans_eq (mul_one _))

open Complex Set MeasureTheory Finset Filter
open scoped Interval Topology

lemma logs_mono : StrictMono logs := by
  intro m n h
  apply Real.log_lt_log (by positivity)
  exact_mod_cast (Nat.succ_lt_succ h)

lemma logs_nonneg (n : ℕ) : 0 ≤ logs n := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)

lemma logs_infty : Tendsto logs atTop atTop := by
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma logs_density {δ : ℝ} (hδ : 1<δ) : Summable (fun n => Real.exp (-δ*logs n)) := by
  have eq (n : ℕ) : Real.exp (-δ*logs n) = 1/|(n:ℝ)+1|^δ := by
    have pos : 0<(n:ℝ)+1 := by positivity
    rw [abs_of_pos pos, Real.rpow_def_of_pos pos, one_div, ←Real.exp_neg]
    unfold logs
    congr 1;ring
  simp_rw [eq]
  exact (Real.summable_one_div_nat_add_rpow 1 δ).mpr hδ

/-- The usual 1/n^s factor agrees with the exponential-frequency encoding. -/
lemma ordinary_term (n : ℕ) (s : ℂ) :
    wave (-(logs n)) s = 1/((n:ℂ)+1)^s := by
  have pos : 0 < (n:ℝ)+1 := by positivity
  have eq : ((n:ℂ)+1) = (((n:ℝ)+1:ℝ):ℂ) := by push_cast;rfl
  rw [eq,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'),one_div,←Complex.exp_neg]
  unfold wave logs
  rw [Complex.ofReal_neg,Complex.ofReal_log pos.le]
  congr 1;ring

theorem ordinary (F : ℂ → ℂ) (a : ℕ → ℂ) (b₀ : ℝ) (hf : DifferentiableOn ℂ F {s | b₀<s.re})
    (expan : UniformExpansion F a logs) :
    ∃ b : ℝ, ∀ s : ℂ, b<s.re →
      Summable (fun j : ℕ => ‖a j / ((j:ℂ)+1)^s‖) ∧
      HasSum (fun j : ℕ => a j / ((j:ℂ)+1)^s) (F s) := by
  obtain ⟨b,M,hb,hM,hm⟩ := initial_bound F a logs (logs_nonneg 0) expan b₀
  obtain ⟨_,_,_,sum⟩ := effective_sum F a logs logs_mono logs_nonneg logs_infty expan hb
    (δ:=2) (by norm_num) hf hM hm (logs_density (by norm_num))
  refine ⟨b+2,?_⟩
  intro s hs
  simpa only [ordinary_term,div_eq_mul_inv,one_mul] using sum s hs
end UniformDirichlet

/-!
## Failure for unrestricted frequencies

Adapted from the opposite-sign clustered blocks of Neder and Schoolmann,
On Bohr's theorem for general Dirichlet series, Theorem 5.2. Triangular
weights give the Fejér bound; the growing block widths force jumps at
every positive real argument. The uniform asymptotic expansion is proved
for each individual truncation, including truncations inside a block.
-/
namespace DenseFrequencies
open OMA.S_mo_387119
open Finset Filter Set
open scoped Topology

/-- The diagonal multiplicities of an m by m Toeplitz array. -/
lemma diagonal_sum (m : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ range m, ∑ j ∈ range m, f ((i:ℤ)-j) =
    m*f 0 + ∑ d ∈ range m, ((m:ℝ)-(d+1))*(f ((d:ℤ)+1) + f (-((d:ℤ)+1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,ih]
    simp only [Nat.cast_succ, sub_self,zero_mul,add_zero]
    have flip (g : ℤ → ℝ) :
        (∑ i ∈ range m, g ((m:ℤ)-i)) = ∑ j ∈ range m, g ((j:ℤ)+1) := by
      rw [←sum_range_reflect (fun j : ℕ => g ((j:ℤ)+1)) m]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      congr 1;omega
    have negflip : (∑ i ∈ range m, f ((i:ℤ)-m)) = ∑ j ∈ range m, f (-((j:ℤ)+1)) := by
      simpa only [neg_sub] using flip (fun z => f (-z))
    rw [negflip,flip f]
    have expand (d : ℕ) : ((m:ℝ)+1-(d+1))*(f ((d:ℤ)+1)+f (-((d:ℤ)+1))) =
        ((m:ℝ)-(d+1))*(f ((d:ℤ)+1)+f (-((d:ℤ)+1))) + (f ((d:ℤ)+1)+f (-((d:ℤ)+1))) := by ring
    simp_rw [expand]
    rw [sum_add_distrib,sum_add_distrib]
    ring

/-- The triangular cosine sum is the squared modulus of the geometric sum. -/
lemma kernel_nonneg (m : ℕ) (t : ℝ) :
    0 ≤ (m:ℝ)+2*∑ d ∈ range m, ((m:ℝ)-(d+1))*Real.cos (((d:ℝ)+1)*t) := by
  have tri := diagonal_sum m (fun z => Real.cos ((z:ℝ)*t))
  push_cast at tri
  simp only [zero_mul,Real.cos_zero,mul_one,neg_mul,Real.cos_neg,←two_mul] at tri
  have eq : (∑ i ∈ range m, ∑ j ∈ range m, Real.cos (((i:ℝ)-(j:ℝ))*t)) =
      (∑ i ∈ range m, Real.cos (i*t))^2 + (∑ i ∈ range m, Real.sin (i*t))^2 := by
    simp_rw [sub_mul,Real.cos_sub,sum_add_distrib,←mul_sum,←sum_mul]
    ring
  rw [eq] at tri
  have same : (∑ d ∈ range m, ((m:ℝ)-(d+1))*(2*Real.cos (((d:ℝ)+1)*t))) =
      2*∑ d ∈ range m, ((m:ℝ)-(d+1))*Real.cos (((d:ℝ)+1)*t) := by
    rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [same] at tri
  rw [←tri]
  positivity

/-- Twice the triangularly weighted sine sum with the constant term integrated. -/
noncomputable def prim (m : ℕ) (t : ℝ) :=
  (m:ℝ)*t+2*∑ d ∈ range m, (((m:ℝ)-(d+1))/((d:ℝ)+1))*Real.sin (((d:ℝ)+1)*t)

lemma prim_mono (m : ℕ) : Monotone (prim m) := by
  have hd (t : ℝ) : HasDerivAt (prim m)
      ((m:ℝ)+2*∑ d ∈ range m, ((m:ℝ)-(d+1))*Real.cos (((d:ℝ)+1)*t)) t := by
    have term (d : ℕ) : HasDerivAt
        (fun t : ℝ => (((m:ℝ)-(d+1))/((d:ℝ)+1))*Real.sin (((d:ℝ)+1)*t))
        (((m:ℝ)-(d+1))*Real.cos (((d:ℝ)+1)*t)) t := by
      convert (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul ((d:ℝ)+1))).const_mul
        (((m:ℝ)-(d+1))/((d:ℝ)+1))) using 1 <;> try rfl
      simp only [id_eq]; field_simp
    unfold prim
    simpa only [mul_one,id_eq] using (((hasDerivAt_id t).const_mul (m:ℝ)).fun_add
      ((HasDerivAt.fun_sum (fun d _ => term d)).const_mul 2))
  exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv ▸ kernel_nonneg m t)

lemma prim_period_point (m : ℕ) (k : ℤ) :
    prim m ((k:ℝ)*(2*Real.pi)) = m*((k:ℝ)*(2*Real.pi)) := by
  unfold prim
  have sine (d : ℕ) : Real.sin (((d:ℝ)+1)*((k:ℝ)*(2*Real.pi)))=0 := by
    convert Real.sin_int_mul_pi ((((d:ℤ)+1)*k)*2) using 1
    congr 1;push_cast;ring
  simp [sine]

lemma sine_bound (m : ℕ) (t : ℝ) :
    |2*∑ d ∈ range m, (((m:ℝ)-(d+1))/((d:ℝ)+1))*Real.sin (((d:ℝ)+1)*t)| ≤ (m:ℝ)*(2*Real.pi) := by
  let P := 2*Real.pi
  have hP : 0<P := by dsimp [P];positivity
  let k := ⌊t/P⌋
  have low : (k:ℝ)*P≤t := (le_div_iff₀ hP).mp (Int.floor_le _)
  have high : t≤((k:ℝ)+1)*P := ((div_lt_iff₀ hP).mp (Int.lt_floor_add_one _)).le
  have below := prim_mono m low
  have above := prim_mono m high
  rw [prim_period_point] at below
  rw [show ((k:ℝ)+1)*P=((k+1:ℤ):ℝ)*P by push_cast;rfl,prim_period_point] at above
  change (m:ℝ)*((k:ℝ)*P) ≤ prim m t at below
  change prim m t ≤ (m:ℝ)*(((k+1:ℤ):ℝ)*P) at above
  unfold prim at below above
  push_cast at above
  apply abs_le.mpr
  constructor <;> dsimp only [P] at * <;>
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr low),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr high)]

open Finset Set Complex UniformDirichlet

noncomputable def w (m d : ℕ) : ℝ := ((m:ℝ)-(d+1))/((d:ℝ)+1)

noncomputable def coefficient (m j : ℕ) : ℝ :=
  if j < m then w m (m-1-j)/m else if m<j then -(w m (j-(m+1))/m) else 0

noncomputable def fraction (m j : ℕ) : ℝ := (j:ℝ)/(2*(m:ℝ)+1)
noncomputable def block (m : ℕ) (s : ℂ) :=
  ∑ j ∈ range (2*m+1), (coefficient m j:ℂ)*wave (-(fraction m j)) s

lemma coeff_left {m d : ℕ} (hd : d < m) :
    coefficient m (m-1-d) = w m d/m := by
  unfold coefficient
  rw [if_pos (by omega),show m-1-(m-1-d)=d by omega]

lemma coeff_right {m d : ℕ} (_hd : d < m) :
    coefficient m (m+1+d) = -(w m d/m) := by simp [coefficient, show ¬m+1+d < m by omega,show m < m+1+d by omega]

lemma sum_around_middle {E : Type*} [AddCommMonoid E] (m : ℕ) (f : ℕ→E) :
    ∑ j ∈ range (2*m+1), f j = f m + ∑ d ∈ range m, (f (m-1-d)+f (m+1+d)) := by
  rw [show 2*m+1=m+1+m by omega,sum_range_add,sum_range_succ,sum_add_distrib, sum_range_reflect]
  abel

noncomputable def phase (t : ℝ) := Complex.exp ((t:ℂ)*I)
lemma phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by simp [phase,add_mul,Complex.exp_add]
lemma norm_phase (x : ℝ) : ‖phase x‖=1 := by simp [phase,Complex.norm_exp]
lemma phase_sub (t : ℝ) : phase t-phase (-t) = (2*I)*(Real.sin t:ℂ) := by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  ring

lemma block_edge {m : ℕ} (hm : 0 < m) (t : ℝ) : ‖block m (line 0 t)‖≤2*Real.pi := by
  let q := t/(2*m+1)
  let g := fun j : ℕ => (coefficient m j:ℂ)*phase (-((j:ℝ)*q))
  have eq : block m (line 0 t) = ∑ j ∈ range (2*m+1), g j := by
    apply sum_congr rfl
    intro j _
    dsimp [g,phase,wave,fraction,line,q]
    push_cast;congr 2;ring
  have pair (d : ℕ) (hd : d < m) :
      g (m-1-d)+g (m+1+d) =
      (phase (-((m:ℝ)*q))*(2*I)/(m:ℂ)) * ((w m d * Real.sin (((d:ℝ)+1)*q):ℝ):ℂ) := by
    dsimp [g];rw [coeff_left hd,coeff_right hd]
    have low : ((m-1-d:ℕ):ℝ) = (m:ℝ)-((d:ℝ)+1) := by
      have ho : (m-1-d)+(d+1)=m := by omega
      exact_mod_cast (show ((m-1-d:ℕ):ℤ)=(m:ℤ)-((d:ℤ)+1) by omega)
    push_cast
    rw [low,show -(((m:ℝ)-(d+1))*q) = -((m:ℝ)*q)+((d:ℝ)+1)*q by ring,
      show -(((m:ℝ)+1+d)*q) = -((m:ℝ)*q)+(-(((d:ℝ)+1)*q)) by ring,phase_add,phase_add]
    have ph := phase_sub (((d:ℝ)+1)*q)
    push_cast at ph
    linear_combination ((w m d:ℂ)/(m:ℂ))*phase (-((m:ℝ)*q))*ph
  rw [eq,sum_around_middle]
  have mid : g m=0 := by simp [g,coefficient]
  rw [mid,zero_add,sum_congr rfl (fun i hi => pair i (mem_range.mp hi)),←mul_sum]
  rw [←Complex.ofReal_sum,norm_mul,norm_div,norm_mul,norm_phase,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  have mpos : 0<(m:ℝ) := by exact_mod_cast hm
  have bound := sine_bound m q
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at bound
  change 2*|∑ d ∈ range m,w m d * Real.sin (((d:ℝ)+1)*q)| ≤ (m:ℝ)*(2*Real.pi) at bound
  norm_num [abs_of_pos mpos, div_mul_eq_mul_div] at ⊢
  apply (div_le_iff₀ mpos).mpr
  linarith

lemma block_diff (m : ℕ) : Differentiable ℂ (block m) := by
  unfold block
  exact Differentiable.fun_sum (fun j _ => (wave_diff _).const_mul _)

lemma block_bound {m : ℕ} (hm : 0 < m) (s : ℂ) (hs : 0≤ s.re) : ‖block m s‖≤2*Real.pi := by
  apply max_half_plane (block m) (block_diff m).differentiableOn (K:=∑ j ∈ range (2*m+1), |coefficient m j|) _ (block_edge hm) s hs
  intro z hz
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold fraction;positivity)) hz

open Finset Filter Set
open scoped Topology

def width (m : ℕ → ℕ) (k : ℕ) := 2*m k+1
def start (m : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, width m i
lemma start_zero (m : ℕ → ℕ) : start m 0=0 := rfl
lemma start_step (m : ℕ → ℕ) (k : ℕ) : start m (k+1)=start m k + width m k := sum_range_succ _ _
lemma start_mono (m : ℕ → ℕ) : StrictMono (start m) := by
  apply strictMono_nat_of_lt_succ
  intro k; rw [start_step];unfold width;omega
lemma start_ge (m : ℕ → ℕ) (k : ℕ) : k≤ start m k := (start_mono m).id_le k

def group (m : ℕ → ℕ) (n : ℕ) := Nat.find (show ∃ k, n<start m (k+1) from ⟨n,by have := start_ge m (n+1);omega⟩)
def slot (m : ℕ → ℕ) (n : ℕ) := n-start m (group m n)

lemma group_high (m : ℕ → ℕ) (n : ℕ) : n<start m (group m n+1) := by unfold group;exact Nat.find_spec (p:=fun k => n<start m (k+1)) _
lemma group_low (m : ℕ → ℕ) (n : ℕ) : start m (group m n)≤n := by
  cases eq : group m n with
  | zero => simp [start_zero]
  | succ k =>
    by_contra! h
    have lower : group m n ≤ k := Nat.find_min' _ h
    omega

lemma group_slot (m : ℕ → ℕ) (n : ℕ) :
    slot m n < width m (group m n) ∧ start m (group m n)+slot m n=n := by
  have lo := group_low m n
  have hi := group_high m n
  rw [start_step] at hi;unfold slot;omega

lemma group_at (m : ℕ → ℕ) (k j : ℕ) (hj : j<width m k) :
    group m (start m k+j)=k ∧ slot m (start m k+j)=j := by
  let n := start m k+j
  have hi : n<start m (k+1) := by dsimp [n];rw [start_step];omega
  have le : group m n ≤ k := Nat.find_min' _ hi
  have ge : k ≤ group m n := by
    by_contra! h
    have before := (start_mono m).monotone (show group m n+1≤k by omega)
    have h1 := group_high m n; dsimp [n] at *;omega
  have eq : group m (start m k+j)=k := le_antisymm le ge
  exact ⟨eq,by unfold slot;rw [eq];omega⟩

lemma group_mono (m : ℕ → ℕ) : Monotone (group m) := by
  intro i j hj
  by_contra! h
  have a := (start_mono m).monotone (show group m j+1≤group m i by omega)
  have b := group_low m i
  have c := group_high m j
  omega

lemma group_infty (m : ℕ → ℕ) : Tendsto (group m) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (start m k)] with n hn
  have hk := (group_at m k 0 (by unfold width;omega)).1
  simp only [add_zero] at hk
  exact hk ▸ group_mono m hn

def flatten {E : Type*} (m : ℕ → ℕ) (a : ℕ → ℕ → E) (n : ℕ) := a (group m n) (slot m n)
lemma flatten_at {E : Type*} (m : ℕ → ℕ) (a : ℕ → ℕ → E) (k j : ℕ) (hj : j<width m k) :
    flatten m a (start m k+j)=a k j := by
  obtain ⟨hk,hj⟩ := group_at m k j hj
  simp [flatten,hk,hj]

lemma sum_before {E : Type*} [AddCommMonoid E] (m : ℕ → ℕ) (a : ℕ → ℕ → E) (k : ℕ) :
    ∑ n ∈ range (start m k), flatten m a n =
      ∑ i ∈ range k, ∑ j ∈ range (width m i), a i j := by
  induction k with
  | zero => simp [start_zero]
  | succ k ih =>
    rw [start_step,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl (fun j hj => flatten_at _ _ _ _ (mem_range.mp hj))

lemma sum_at {E : Type*} [AddCommMonoid E] (m : ℕ → ℕ) (a : ℕ → ℕ → E) (k r : ℕ)
    (hr : r≤width m k) :
    ∑ n ∈ range (start m k+r), flatten m a n =
      (∑ i ∈ range k, ∑ j ∈ range (width m i), a i j) + ∑ j ∈ range r, a k j := by
  rw [sum_range_add,sum_before]
  congr 1
  exact sum_congr rfl (fun j hj => flatten_at _ _ _ _ ((mem_range.mp hj).trans_le hr))

open Finset Set Filter UniformDirichlet

lemma nonneg_weight {m d : ℕ} (hd : d < m) : 0≤w m d := by
  unfold w; apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr;exact_mod_cast (by omega : d+1≤ m)

lemma left_nonneg {m j : ℕ} (hj : j < m) : 0≤coefficient m j := by
  rw [coefficient,if_pos hj];apply div_nonneg (nonneg_weight (by omega)) (by positivity)

/-- The positive half of the normalized polynomial block has
unbounded total coefficient mass while its sup norm stays bounded. -/
lemma large_half (A : ℝ) : ∃ m : ℕ, 0 < m ∧ A≤∑ j ∈ range m, coefficient m j := by
  have ev := tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop (2*A)
  obtain ⟨p,hp,harm⟩ := ((eventually_ge_atTop 1).and ev).exists
  refine ⟨2*p,by omega,?_⟩
  have flip : (∑ j ∈ range (2*p), coefficient (2*p) j) =
      ∑ d ∈ range (2*p), w (2*p) d/(2*p) := by
    rw [←sum_range_reflect (coefficient (2*p)) (2*p)]
    apply sum_congr rfl
    intro d hd
    simpa using coeff_left (mem_range.mp hd)
  rw [flip]
  have piece (d : ℕ) (hd : d < p) : (1/((d:ℝ)+1))/2 ≤ w (2*p) d/(2*p) := by
    have dp : (d:ℝ)+1≤p := by exact_mod_cast (show d+1≤p from hd)
    have pos : 0<(p:ℝ) := by exact_mod_cast hp
    unfold w;push_cast
    field_simp; linarith
  have part : (∑ d ∈ range p,(1/((d:ℝ)+1))/2) ≤ ∑ d ∈ range (2*p), w (2*p) d/(2*p) := by
    apply (sum_le_sum (s:=range p) (fun d hd => piece d (mem_range.mp hd))).trans
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro d hd _
    exact div_nonneg (nonneg_weight (mem_range.mp hd)) (by positivity)
  rw [←sum_div] at part
  linarith

noncomputable def damping (k : ℕ) : ℝ := (1/2:ℝ)^k
lemma damping_pos (k : ℕ) : 0<damping k := by unfold damping; positivity
lemma damping_sum : Summable damping := summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Choose a finite block with amplified positive prefix at height k.
No evaluation of enormous block lengths is necessary. -/
noncomputable def breadth (k : ℕ) : ℕ :=
  Classical.choose (large_half (Real.exp (((k:ℝ)+1)^2) / damping k))
lemma breadth_pos (k : ℕ) : 0<breadth k := (Classical.choose_spec (large_half _)).1
lemma breadth_mass (k : ℕ) : Real.exp (((k:ℝ)+1)^2) ≤ damping k *
    ∑ j ∈ range (breadth k), coefficient (breadth k) j := by
  have h := (Classical.choose_spec (large_half (Real.exp (((k:ℝ)+1)^2)/damping k))).2
  change _ ≤ ∑ j ∈ range (breadth k), coefficient (breadth k) j at h
  exact (div_le_iff₀ (damping_pos k)).mp h |>.trans_eq (mul_comm ..)

open Finset Filter Set Complex UniformDirichlet
open scoped Topology

noncomputable def expt (m : ℕ → ℕ) (k j : ℕ) : ℝ := (k:ℝ)+fraction (m k) j
noncomputable def freq (m : ℕ → ℕ) := flatten m (expt m)
noncomputable def coef (m : ℕ → ℕ) := flatten m (fun k j => ((damping k * coefficient (m k) j:ℝ):ℂ))

lemma fraction_zero_le (m j : ℕ) : 0≤fraction m j := by unfold fraction;positivity
lemma fraction_lt_one {m j : ℕ} (h : j<2*m+1) : fraction m j<1 := by
  unfold fraction;apply (div_lt_one (by positivity)).mpr; exact_mod_cast h
lemma expt_limits (m : ℕ → ℕ) (k j : ℕ) (hj : j<width m k) :
    (k:ℝ) ≤ expt m k j ∧ expt m k j<(k:ℝ)+1 :=
  ⟨le_add_of_nonneg_right (fraction_zero_le ..),add_lt_add_right (fraction_lt_one hj) _⟩
lemma expt_mono (m : ℕ → ℕ) (k : ℕ) : StrictMono (expt m k) := by
  intro i j hij;unfold expt fraction
  apply add_lt_add_right
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

lemma freq_mono (m : ℕ → ℕ) : StrictMono (freq m) := by
  intro i j hij
  have ord := group_mono m hij.le
  have ii := group_slot m i;have jj := group_slot m j
  change expt m (group m i) (slot m i)<expt m (group m j) (slot m j)
  rcases ord.lt_or_eq with h|h
  · apply (expt_limits m _ _ ii.1).2.trans_le
    exact (show (group m i:ℝ)+1 ≤ (group m j:ℝ) by exact_mod_cast h).trans (expt_limits m _ _ jj.1).1
  · rw [h] at ii ⊢
    exact expt_mono _ _ (by omega)

lemma freq_nonneg (m : ℕ → ℕ) (n : ℕ) : 0 ≤ freq m n :=
  (Nat.cast_nonneg (group m n)).trans (expt_limits m _ _ (group_slot m n).1).1
lemma freq_infty (m : ℕ → ℕ) : Tendsto (freq m) atTop atTop :=
  tendsto_atTop_mono (fun n => (expt_limits m _ _ (group_slot m n).1).1)
    (tendsto_natCast_atTop_atTop.comp (group_infty m))

noncomputable def term (m : ℕ → ℕ) (k j : ℕ) (s : ℂ) :=
  ((damping k * coefficient (m k) j:ℝ):ℂ)*wave (-(expt m k j)) s

noncomputable def piece (m : ℕ → ℕ) (k : ℕ) (s : ℂ) :=
  (damping k:ℂ) * wave (-(k:ℝ)) s * block (m k) s
noncomputable def total (m : ℕ → ℕ) (s : ℂ) := ∑' k, piece m k s

lemma piece_sum (m : ℕ → ℕ) (k : ℕ) (s : ℂ) :
    ∑ j ∈ range (width m k), term m k j s = piece m k s := by
  unfold piece block
  rw [mul_sum]
  apply sum_congr rfl
  intro j _;unfold term expt; rw [neg_add,wave_add,Complex.ofReal_mul];ring

lemma piece_bound (m : ℕ → ℕ) (hm : ∀k, 0 < m k) (k : ℕ) (s : ℂ) (hs : 0≤ s.re) :
    ‖piece m k s‖ ≤ (damping k*(2*Real.pi))*Real.exp (-(k:ℝ)*s.re) := by
  unfold piece
  rw [norm_mul,norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damping_pos k)]
  calc _ ≤ (damping k * Real.exp (-(k:ℝ)*s.re))*(2*Real.pi) :=
          mul_le_mul_of_nonneg_left (block_bound (hm k) s hs) (by have := damping_pos k;positivity)
       _ = _ := by ring

lemma piece_le (m : ℕ → ℕ) (hm : ∀k, 0 < m k) (k : ℕ) (s : ℂ) (hs : 0≤ s.re) :
    ‖piece m k s‖ ≤ damping k*(2*Real.pi) :=
  (piece_bound m hm k s hs).trans (mul_le_of_le_one_right (by have := damping_pos k;positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hs)))

lemma series_abs (m : ℕ → ℕ) (hm : ∀k, 0 < m k) (s : ℂ) (hs : 0≤ s.re) :
    Summable (fun k => ‖piece m k s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => piece_le m hm k s hs)
    (damping_sum.mul_right _)

lemma total_diff (m : ℕ → ℕ) (hm : ∀k, 0 < m k) :
    DifferentiableOn ℂ (total m) {s | 0<s.re} := by
  apply differentiableOn_tsum_of_summable_norm (damping_sum.mul_right (2*Real.pi))
  · intro k
    exact (((wave_diff _).const_mul _).mul (block_diff _)).differentiableOn
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro k s hs
    exact piece_le m hm k s (le_of_lt hs)

lemma poly_at (m : ℕ → ℕ) (s : ℂ) (k r : ℕ) (hr : r≤width m k) :
    poly (coef m) (freq m) (start m k+r) s =
      (∑ i ∈ range k, piece m i s) + ∑ j ∈ range r, term m k j s := by
  have h := sum_at m (fun i j => term m i j s) k r hr
  change _ = (∑ i ∈ range k, ∑ j ∈ range (width m i), term m i j s) + _ at h
  simp_rw [piece_sum] at h
  exact h

open Finset Filter Set Complex UniformDirichlet
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- Despite divergence of the ungrouped partial sums, every fixed
finite truncation has the uniform exponential asymptotic remainder. -/
theorem genuine_expansion (m : ℕ → ℕ) (hm : ∀ k, 0 < m k) :
    UniformExpansion (total m) (coef m) (freq m) := by
  intro n
  let k := group m n
  let r := slot m n
  let L := width m k
  let p := expt m k r
  let A := fun i => damping i*(2*Real.pi)
  have hA : Summable A := damping_sum.mul_right _
  have hpos (j : ℕ) : 0≤ A j := by dsimp [A];have := damping_pos j; positivity
  have hr : r<L := (group_slot m n).1
  have pos := (group_slot m n).2
  change start m k + r=n at pos
  let H := ∑ j ∈ range (L-r), |damping k*coefficient (m k) (r+j)|
  let M := ∑' j, A (j+(k+1))
  have hsh : Summable (fun i => A (i+(k+1))) := (summable_nat_add_iff (k+1)).mpr hA
  have hM : 0≤ M := tsum_nonneg (fun i => hpos _)
  have hH : 0≤ H := sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨0,H+M,add_nonneg hH hM,?_⟩
  intro s hs
  let q := Real.exp (-p*s.re)
  have hq : 0≤q := Real.exp_nonneg _
  have fast (u : ℝ) (h : p≤u) : Real.exp (-u*s.re) ≤ q :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hs)
  have small (j : ℕ) : ‖term m k (r+j) s‖ ≤ |damping k * coefficient (m k) (r+j)| *q := by
    unfold term;rw [norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact fast _ ((expt_mono _ _).monotone (by omega))
  have upper (i : ℕ) : ‖piece m (i+(k+1)) s‖ ≤ A (i+(k+1))*q := by
    apply (piece_bound m hm _ s hs).trans
    apply mul_le_mul_of_nonneg_left _ (hpos _)
    apply fast
    have before := (expt_limits m k r hr).2
    dsimp [p];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i]
  let tail := ∑' i, piece m (i+(k+1)) s
  let part := ∑ j ∈ range (L-r), term m k (r+j) s
  have lower : ‖part‖ ≤ H*q := by
    rw [show H*q = ∑ j ∈ range (L-r), |damping k*coefficient (m k) (r+j)| *q by unfold H;rw [sum_mul]]
    exact (norm_sum_le ..).trans (sum_le_sum (fun j _ => small j))
  have ab := series_abs m hm s hs
  have aft : Summable (fun i => ‖piece m (i+(k+1)) s‖) := (summable_nat_add_iff (k+1)).mpr ab
  have ht : ‖tail‖≤M*q := by
    calc _ ≤ ∑' i, ‖piece m (i+(k+1)) s‖ := norm_tsum_le_tsum_norm aft
         _ ≤ ∑' i, A (i+(k+1))*q := aft.tsum_le_tsum upper (hsh.mul_right q)
         _ = M*q := tsum_mul_right
  have both : (∑ j ∈ range r, term m k j s)+part=piece m k s := by
    rw [←piece_sum]
    dsimp [part]
    rw [←sum_range_add,show r+(L-r)=width m k by change r+(L-r)=L;omega]
  have all := ab.of_norm.sum_add_tsum_nat_add (k+1)
  rw [sum_range_succ] at all
  change (∑ i ∈ range k, piece m i s)+piece m k s+tail=total m s at all
  have diff : total m s-poly (coef m) (freq m) n s=part+tail := by
    rw [←pos,poly_at _ _ _ _ hr.le,←all,←both]
    abel
  rw [diff]
  exact (norm_add_le ..).trans ((add_le_add lower ht).trans_eq (add_mul H M q).symm)

open Finset Filter Set Complex UniformDirichlet
open scoped Topology

lemma real_term (k j : ℕ) (x : ℝ) :
    term breadth k j (x:ℂ) =
      ((damping k * coefficient (breadth k) j * Real.exp (-(expt breadth k j)*x) : ℝ):ℂ) := by
  unfold term wave
  push_cast;rfl

lemma middle_jump (k : ℕ) (x : ℝ) (hx : 0≤x) (hk : x≤(k:ℝ)+1) :
    1 ≤ ‖poly (coef breadth) (freq breadth) (start breadth k+breadth k) (x:ℂ) -
          poly (coef breadth) (freq breadth) (start breadth k) (x:ℂ)‖ := by
  let m := breadth k
  have hm := breadth_pos k
  have hW : m≤width breadth k := by dsimp [m,width];omega
  have p1 := poly_at breadth (x:ℂ) k m hW
  have p0 := poly_at breadth (x:ℂ) k 0 (Nat.zero_le _)
  simp only [add_zero,range_zero,sum_empty] at p0
  rw [p1,p0,add_sub_cancel_left]
  simp_rw [real_term]
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have piece (j : ℕ) (hj : j∈range m) :
      damping k * coefficient m j * Real.exp (-((k:ℝ)+1)*x) ≤
      damping k * coefficient m j * Real.exp (-(expt breadth k j)*x) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (damping_pos _).le (left_nonneg (mem_range.mp hj)))
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (expt_limits breadth k j ((mem_range.mp hj).trans_le hW)).2.le) hx
  have cap := breadth_mass k
  have pos : 0≤(k:ℝ)+1 := by positivity
  have high : 1 ≤ Real.exp (((k:ℝ)+1)^2) * Real.exp (-((k:ℝ)+1)*x) := by
    rw [←Real.exp_add,Real.one_le_exp_iff]
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hk)]
  calc 1 ≤ Real.exp (((k:ℝ)+1)^2)*Real.exp (-((k:ℝ)+1)*x) := high
       _ ≤ (damping k * ∑ j ∈ range m, coefficient m j)*Real.exp (-((k:ℝ)+1)*x) :=
          mul_le_mul_of_nonneg_right cap (Real.exp_nonneg _)
       _ = ∑ j ∈ range m, damping k * coefficient m j * Real.exp (-((k:ℝ)+1)*x) := by rw [mul_sum,sum_mul]
       _ ≤ _ := sum_le_sum piece

/-- For every nonnegative real argument, two arbitrarily late ordered
partial sums differ by at least one. -/
theorem no_ordered_limit (x : ℝ) (hx : 0≤x) (y : ℂ) :
    ¬Tendsto (fun n => poly (coef breadth) (freq breadth) n (x:ℂ)) atTop (𝓝 y) := by
  intro lim
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp lim) (1/3) (by norm_num)
  obtain ⟨t,ht⟩ := exists_nat_gt x
  let k := max N t
  have ge : N≤ start breadth k := (le_max_left ..).trans (start_ge _ _)
  have large : x≤(k:ℝ)+1 := by
    have h : (t:ℝ)≤k := by exact_mod_cast le_max_right N t
    linarith
  have jump := middle_jump k x hx large
  have a := hN _ ge
  have b := hN (start breadth k+breadth k) (by omega)
  have tri := dist_triangle_right (poly (coef breadth) (freq breadth) (start breadth k+breadth k) (x:ℂ))
    (poly (coef breadth) (freq breadth) (start breadth k) (x:ℂ)) y
  rw [dist_eq_norm] at tri
  linarith

lemma bounded_total (s : ℂ) (hs : 0≤ s.re) : ‖total breadth s‖ ≤ 4*Real.pi := by
  have ab := series_abs breadth breadth_pos s hs
  calc _ ≤ ∑' k, ‖piece breadth k s‖ := norm_tsum_le_tsum_norm ab
       _ ≤ ∑' k, damping k*(2*Real.pi) :=
         ab.tsum_le_tsum (fun k => piece_le breadth breadth_pos k s hs) (damping_sum.mul_right _)
       _ = (∑' k, damping k)*(2*Real.pi) := tsum_mul_right
       _ = 4*Real.pi := by
         unfold damping
         rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
         ring

theorem dense_counterexample :
    ∃ (F : ℂ → ℂ) (a : ℕ → ℂ) (l : ℕ → ℝ), StrictMono l ∧ (∀ k, 0≤l k) ∧ Tendsto l atTop atTop ∧
      DifferentiableOn ℂ F {s | 0<s.re} ∧ (∀ s : ℂ, 0≤ s.re → ‖F s‖≤4*Real.pi) ∧ UniformExpansion F a l ∧
      ∀ (x : ℝ), 0≤x → ∀ y : ℂ, ¬Tendsto (fun n => poly a l n (x:ℂ)) atTop (𝓝 y) :=
  ⟨total breadth,coef breadth,freq breadth,freq_mono _,freq_nonneg _,freq_infty _,
    total_diff _ breadth_pos,bounded_total,genuine_expansion _ breadth_pos,no_ordered_limit⟩
end DenseFrequencies

open UniformDirichlet OMA.S_mo_387119 in
theorem OMA.solution : type_of% @OMA.S_mo_387119.main := by
  refine ⟨ordinary,?_,DenseFrequencies.dense_counterexample⟩
  intro F a l b₀ δ hl nonneg unbounded hδ density hf expan
  obtain ⟨b,M,hb,hM,bounded⟩ := initial_bound F a l (nonneg 0) expan b₀
  obtain ⟨E,hE,rem,sum⟩ := effective_sum F a l hl nonneg unbounded expan hb hδ hf hM bounded density
  exact ⟨b,M,E,hb,hM,hE,coefficient_bound F a l hl nonneg expan hb hf hM bounded,rem,sum⟩
