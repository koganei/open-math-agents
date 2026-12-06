import OMAStatements.S_mo_92664

/-!
# Isotropic matrix Fisher entropy extremal
A pointwise relative entropy inequality gives the entropy optimum and, by
translating the center, strict Fréchet optimality. A continuous density
supported in a small neighborhood supplies the concentration bound without
special functions. Four half-turn translates give the exact feasible cutoff.
-/

section
open Set MeasureTheory Matrix TopologicalSpace
open scoped Topology
namespace RotationEntropy

abbrev I := OMA.S_mo_92664.I
abbrev M := OMA.S_mo_92664.M
abbrev G := OMA.S_mo_92664.G
instance : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (I → I → ℝ))
instance : ContinuousInv G where
  continuous_inv := continuous_induced_rng.mpr (show Continuous (fun A : G => A.1.transpose) from continuous_subtype_val.matrix_transpose)
instance : IsTopologicalGroup G where

lemma ortho (x : G) : x.1 * x.1.transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff I ℝ).mp x.property.1
lemma ortho' (x : G) : x.1.transpose * x.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' I ℝ).mp x.property.1

lemma row_energy (x : G) (i : I) : ∑ j, (x.1 i j)^2 = 1 := by
  simpa [Matrix.mul_apply, pow_two] using congrArg (fun A : M => A i i) (ortho x)

lemma entry_bound (x : G) (i j : I) : |x.1 i j| ≤ 1 := by
  have h := Finset.single_le_sum (f:=fun k => (x.1 i k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [row_energy] at h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x.1 i j+1)],by nlinarith [sq_nonneg (x.1 i j-1)]⟩

instance : CompactSpace G := by
  apply isCompact_iff_compactSpace.mp
  let B : Set M := {A | ∀ i j, A i j ∈ Icc (-1:ℝ) 1}
  have hb : IsCompact B := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have eq : (G : Set M) = {A : M | A*A.transpose=1} ∩ {A : M | A.det=1} := by
    ext A
    simp [G, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hc : IsClosed (G : Set M) := by
    rw [eq]
    exact (isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  apply hb.of_isClosed_subset hc
  intro A hA i j
  exact abs_le.mp (entry_bound ⟨A,hA⟩ i j)

noncomputable def haar : Measure G :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)
instance : Measure.IsHaarMeasure haar := by unfold haar; infer_instance
instance : IsProbabilityMeasure haar where
  measure_univ := Measure.haarMeasure_self

noncomputable def cost (x g : G) : ℝ := ∑ i, ∑ j, (x.1 i j - g.1 i j)^2
noncomputable def risk (p : G → ℝ) (x : G) : ℝ := ∫ g, cost x g * p g ∂haar
noncomputable def weight (b : ℝ) (x g : G) : ℝ := Real.exp (-b*cost x g)
noncomputable def partition (b : ℝ) (x : G) : ℝ := ∫ g, weight b x g ∂haar
noncomputable def fisher (b : ℝ) (x g : G) : ℝ := weight b x g / partition b x

end RotationEntropy
end

section
open Set MeasureTheory Matrix
open scoped Topology
namespace RotationEntropy

lemma entry_cont (i j : I) : Continuous fun g : G => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
lemma cost_cont (x : G) : Continuous (cost x) := by
  unfold cost
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_const.sub (entry_cont i j)).pow 2
lemma cost_nonneg (x g : G) : 0 ≤ cost x g := by unfold cost; positivity
@[simp] lemma cost_self (x : G) : cost x x = 0 := by simp [cost]
lemma cost_symm (x g : G) : cost x g = cost g x := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
lemma cost_pos {x g : G} (hne : x ≠ g) : 0 < cost x g := by
  apply lt_of_le_of_ne (cost_nonneg _ _) 
  intro eq
  apply hne
  apply Subtype.ext
  ext i j
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (x.1 i j-g.1 i j))).mp eq.symm i (Finset.mem_univ _)
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x.1 i j-g.1 i j))).mp a j (Finset.mem_univ _)
  nlinarith [sq_eq_zero_iff.mp b]

lemma cost_le (x g : G) : cost x g ≤ 36 := by
  have hb (i j : I) : (x.1 i j-g.1 i j)^2 ≤ 4 := by
    obtain ⟨a,b⟩ := abs_le.mp (entry_bound x i j)
    obtain ⟨c,d⟩ := abs_le.mp (entry_bound g i j)
    nlinarith [mul_nonneg (show 0 ≤ 2-(x.1 i j-g.1 i j) by linarith) (show 0 ≤ 2+(x.1 i j-g.1 i j) by linarith)]
  calc
    _ ≤ ∑ i : I, ∑ _j : I, (4:ℝ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = _ := by norm_num [I]

def tr (g : G) : ℝ := g.1.trace
lemma tr_mul (a b : G) : tr (a*b) = tr (b*a) := Matrix.trace_mul_comm _ _
lemma tr_inv (a : G) : tr a⁻¹ = tr a := Matrix.trace_transpose _
lemma trace_formula (x g : G) : cost x g = 6-2*tr (x⁻¹*g) := by
  have xx : ∑ i, ∑ j, (x.1 i j)^2 = 3 := by simp [row_energy,I]
  have gg : ∑ i, ∑ j, (g.1 i j)^2 = 3 := by simp [row_energy,I]
  change _ = 6-2*(x.1.transpose*g.1).trace
  simp only [cost,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] at *
  linarith only [xx,gg]

lemma cont_int {f : G → ℝ} (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
lemma weight_cont (b : ℝ) (x : G) : Continuous (weight b x) :=
  Real.continuous_exp.comp (continuous_const.mul (cost_cont x))
lemma partition_pos (b : ℝ) (x : G) : 0 < partition b x :=
  integral_pos_of_integrable_nonneg_nonzero (weight_cont b x) (cont_int (weight_cont b x))
    (fun _ => (Real.exp_pos _).le) (x:=x) (Real.exp_pos _).ne'
lemma fisher_cont (b : ℝ) (x : G) : Continuous (fisher b x) :=
  (weight_cont b x).div_const _
lemma fisher_pos (b : ℝ) (x g : G) : 0 < fisher b x g :=
  div_pos (Real.exp_pos _) (partition_pos b x)
lemma fisher_mass (b : ℝ) (x : G) : ∫ g, fisher b x g ∂haar = 1 := by
  simp only [fisher,integral_div]
  exact div_self (partition_pos b x).ne'

end RotationEntropy
end

section
open Set MeasureTheory InformationTheory
open scoped Topology
namespace RotationEntropy

def Density (p : G → ℝ) : Prop :=
  (∀ᵐ g ∂haar, 0 ≤ p g) ∧ Integrable p haar ∧ (∫ g, p g ∂haar)=1
noncomputable def entropy (p : G → ℝ) : EReal := by
  classical
  exact if Integrable (fun g => p g * Real.log (p g)) haar
    then (-(∫ g, p g * Real.log (p g) ∂haar) : ℝ) else ⊥

lemma fisher_density (b : ℝ) (x : G) : Density (fisher b x) :=
  ⟨.of_forall fun g => (fisher_pos b x g).le,cont_int (fisher_cont b x),fisher_mass b x⟩
lemma cost_int {p : G → ℝ} (hp : Integrable p haar) (x : G) :
    Integrable (fun g => cost x g * p g) haar :=
  hp.bdd_mul (cost_cont x).aestronglyMeasurable (.of_forall fun g => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg x g)] using cost_le x g)
lemma log_fisher (b : ℝ) (x g : G) :
    Real.log (fisher b x g) = -b*cost x g - Real.log (partition b x) := by
  rw [fisher,weight,Real.log_div (Real.exp_pos _).ne' (partition_pos _ _).ne',Real.log_exp]

lemma cross_terms (b : ℝ) (x : G) {p : G → ℝ} (hp : Density p) :
    Integrable (fun g => p g * Real.log (fisher b x g)) haar ∧
    (∫ g, p g * Real.log (fisher b x g) ∂haar) = -b*risk p x-Real.log (partition b x) := by
  have eq (g : G) : p g * Real.log (fisher b x g) =
      (-b)*(cost x g*p g)-Real.log (partition b x)*p g := by rw [log_fisher]; ring
  simp_rw [eq]
  have a := (cost_int hp.2.1 x).const_mul (-b)
  have c := hp.2.1.const_mul (Real.log (partition b x))
  refine ⟨a.sub c,?_⟩
  rw [integral_sub a c,integral_const_mul,integral_const_mul,hp.2.2,mul_one,risk]

lemma kl_point (p q : ℝ) (_hp : 0 ≤ p) (hq : 0 < q) :
    q*klFun (p/q) = p*Real.log p - p*Real.log q - p + q := by
  by_cases hz : p=0
  · simp [hz,klFun_zero]
  rw [klFun_apply,Real.log_div hz hq.ne']
  field_simp
  ring

/-- The entropy gap includes the linear cost difference for unequal moments. -/
lemma gibbs_gap (b : ℝ) (x : G) {p : G → ℝ} (hp : Density p)
    (hi : Integrable (fun g => p g*Real.log (p g)) haar) :
    let q := fisher b x
    let gap := (∫ g, p g*Real.log (p g) ∂haar) + b*risk p x+Real.log (partition b x)
    0 ≤ gap ∧ (gap=0 ↔ p =ᵐ[haar] q) := by
  dsimp only
  let q := fisher b x
  let f := fun g => p g*Real.log (p g) - p g*Real.log (q g) - p g + q g
  have hq : Density q := fisher_density _ _
  obtain ⟨hc,he⟩ := cross_terms b x hp
  have hfi : Integrable f haar := ((hi.sub hc).sub hp.2.1).add hq.2.1
  have eq : (∫ g, f g ∂haar) = (∫ g, p g*Real.log (p g) ∂haar)+b*risk p x+Real.log (partition b x) := by
    dsimp only [f]
    dsimp only [q] at *
    have h1 : Integrable (fun g => p g*Real.log (p g)-p g*Real.log (fisher b x g)) haar := hi.sub hc
    have h2 : Integrable (fun g => p g*Real.log (p g)-p g*Real.log (fisher b x g)-p g) haar := h1.sub hp.2.1
    rw [integral_add h2 hq.2.1, integral_sub h1 hp.2.1,
      integral_sub hi hc,hp.2.2,hq.2.2,he]
    ring
  rw [← eq]
  have point : ∀ᵐ g ∂haar, 0 ≤ f g ∧ (f g=0 ↔ p g=q g) := by
    filter_upwards [hp.1] with g hg
    have hpos : 0 < q g := fisher_pos _ _ _
    rw [show f g = q g*klFun (p g/q g) from (kl_point _ _ hg hpos).symm]
    have hpq := div_nonneg hg hpos.le
    simp [mul_nonneg hpos.le (klFun_nonneg hpq), hpos.ne', klFun_eq_zero_iff hpq,div_eq_one_iff_eq hpos.ne']
  have hn : 0 ≤ᵐ[haar] f := point.mono fun _ h => h.1
  refine ⟨integral_nonneg_of_ae hn, (integral_eq_zero_iff_of_nonneg_ae hn hfi).trans ?_⟩
  constructor <;> intro h <;> filter_upwards [point,h] with g a e
  · exact a.2.mp e
  · exact a.2.mpr e

lemma fisher_entropy_real (b : ℝ) (x : G) :
    entropy (fisher b x) = ((b*risk (fisher b x) x+Real.log (partition b x):ℝ):EReal) := by
  obtain ⟨hi,eq⟩ := cross_terms b x (fisher_density b x)
  unfold entropy
  rw [if_pos hi,eq]
  norm_cast
  ring

lemma entropy_optimal (b : ℝ) (x : G) {p : G → ℝ} (hp : Density p)
    (hv : risk p x = risk (fisher b x) x) :
    entropy p ≤ entropy (fisher b x) ∧ (entropy p = entropy (fisher b x) ↔ p =ᵐ[haar] fisher b x) := by
  classical
  rw [fisher_entropy_real]
  by_cases hi : Integrable (fun g => p g*Real.log (p g)) haar
  · obtain ⟨hn,he⟩ := gibbs_gap b x hp hi
    simp only [entropy,if_pos hi,EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff]
    rw [hv] at hn he
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h
      apply he.mp
      linarith
    · intro h
      have := he.mpr h
      linarith
  · have ne : ¬ p =ᵐ[haar] fisher b x := by
      intro he
      apply hi
      apply ((cross_terms b x (fisher_density b x)).1).congr
      filter_upwards [he] with g hg using by rw [hg]
    unfold entropy
    rw [if_neg hi]
    exact ⟨bot_le, iff_of_false (EReal.bot_ne_coe _) ne⟩

end RotationEntropy
end

section
open Set MeasureTheory
open scoped Topology
namespace RotationEntropy

lemma cost_left (h x g : G) : cost (h*x) (h*g) = cost x g := by
  rw [trace_formula,trace_formula]
  congr 2
  group

lemma partition_left (b : ℝ) (x y : G) : partition b x=partition b y := by
  let h := y*x⁻¹
  have hxy : h*x=y := by simp [h]
  calc
    partition b x = ∫ g, weight b y (h*g) ∂haar := by
      unfold partition
      congr 1
      funext g
      rw [← hxy]
      simp only [weight,cost_left]
    _ = _ := integral_mul_left_eq_self _ _

lemma fisher_left (b : ℝ) (h x g : G) : fisher b (h*x) (h*g) = fisher b x g := by
  simp only [fisher,weight,cost_left,partition_left b (h*x) x]

lemma moment_center_independent (b : ℝ) (x y : G) : risk (fisher b x) x = risk (fisher b y) y := by
  let h := y*x⁻¹
  have hxy : h*x=y := by simp [h]
  calc
    risk (fisher b x) x = ∫ g, cost y (h*g)*fisher b y (h*g) ∂haar := by
      unfold risk
      congr 1
      funext g
      rw [← hxy,cost_left,fisher_left]
    _ = _ := integral_mul_left_eq_self (fun g => cost y g*fisher b y g) h

lemma unique_center {b : ℝ} (hb : 0 < b) (x : G) {y : G} (hxy : y ≠ x) :
    risk (fisher b x) x < risk (fisher b x) y := by
  let p := fisher b x
  obtain ⟨hi,hen⟩ := cross_terms b x (fisher_density b x)
  obtain ⟨hn,he⟩ := gibbs_gap b y (fisher_density b x) hi
  rw [hen,partition_left b y x] at hn he
  have ne : ¬ fisher b x =ᵐ[haar] fisher b y := by
    intro hae
    have h := congrFun (Measure.eq_of_ae_eq hae (fisher_cont b x) (fisher_cont b y)) x
    simp only [fisher,weight,cost_self,mul_zero,Real.exp_zero, partition_left b y x] at h
    have hsmall : Real.exp (-b*cost y x)<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (cost_pos hxy))
    have hz := (div_left_inj' (partition_pos b x).ne').mp h
    linarith
  have hgt := lt_of_le_of_ne hn (Ne.symm (mt he.mp ne))
  nlinarith

end RotationEntropy
end

section
open Set Matrix MeasureTheory
open scoped Matrix
namespace RotationEntropy
def signs (i j : I) : ℝ := if i=j then 1 else -1
noncomputable def turn (i : I) : G := ⟨Matrix.diagonal (signs i),by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext j k
    by_cases h : j=k
    · subst k
      simp [Matrix.diagonal_apply,Matrix.mul_apply,signs]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply,Matrix.mul_apply,h]
  · fin_cases i <;> norm_num [Matrix.det_diagonal,Fin.prod_univ_three,signs] <;> decide⟩

lemma turn_ne_one (i : I) : turn i ≠ 1 := by
  intro he
  have h0 := congrArg (fun a : G => a.1 0 0) he
  have h1 := congrArg (fun a : G => a.1 1 1) he
  fin_cases i <;> norm_num [turn,signs,Matrix.diagonal_apply] at h0
  all_goals norm_num [turn,signs,Matrix.diagonal_apply] at h1

lemma four_center (g : G) : cost 1 g + ∑ i, cost (turn i) g=24 := by
  simp only [trace_formula,inv_one,one_mul]
  change (6-2*g.1.trace) + ∑ i, (6-2*((Matrix.diagonal (signs i)).transpose*g.1).trace)=24
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.mul_apply,signs]
  ring

lemma translate_cost (x h g : G) : cost (x*h) g = cost h (x⁻¹*g) := by
  rw [← cost_left x h (x⁻¹*g)]
  simp
lemma four_center_at (x g : G) : cost x g+∑ i, cost (x*turn i) g=24 := by
  simpa only [← translate_cost, mul_one] using four_center (x⁻¹*g)

lemma four_risks (x : G) {p : G → ℝ} (hp : Density p) :
    risk p x + ∑ i, risk p (x*turn i) = 24 := by
  unfold risk
  rw [← integral_finsetSum _ (fun i _ => cost_int hp.2.1 (x*turn i))]
  have hi : Integrable (fun g => ∑ i, cost (x*turn i) g*p g) haar :=
    integrable_finsetSum _ fun i _ => cost_int hp.2.1 (x*turn i)
  rw [← integral_add (cost_int hp.2.1 x) hi]
  simp_rw [← Finset.sum_mul,← add_mul,four_center_at]
  rw [integral_const_mul,hp.2.2,mul_one]

lemma feasible_lt {x : G} {p : G → ℝ} (hp : Density p)
    (hc : ∀ y, y≠x → risk p x < risk p y) : risk p x < 6 := by
  have h (i : I) := hc (x*turn i) (by simpa using turn_ne_one i)
  have a := four_risks x hp
  rw [Fin.sum_univ_three] at a
  linarith [h 0,h 1,h 2]

@[simp] lemma partition_zero (x : G) : partition 0 x = 1 := by simp [partition,weight]
@[simp] lemma fisher_zero (x g : G) : fisher 0 x g = 1 := by simp [fisher,weight]
lemma fisher_zero_fun (x : G) : fisher 0 x = fun _ => 1 := funext (fisher_zero x)
lemma uniform_risk (x : G) : risk (fun _ => 1) x = 6 := by
  have h (y : G) : risk (fun _ => 1) x = risk (fun _ => 1) y := by
    simpa only [fisher_zero_fun] using moment_center_independent 0 x y
  have hp : Density (fun _ => 1) := by simpa only [fisher_zero_fun] using fisher_density 0 x
  have a := four_risks x hp
  rw [Fin.sum_univ_three,← h (x*turn 0),← h (x*turn 1),← h (x*turn 2)] at a
  linarith

end RotationEntropy
end

section
open Set MeasureTheory
open scoped Topology
namespace RotationEntropy

lemma weight_le_one {b : ℝ} (hb : 0≤b) (x g : G) : weight b x g ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (cost_nonneg x g))

lemma moment_cont_on (x : G) : ContinuousOn (fun b => risk (fisher b x) x) (Ici 0) := by
  let s : Set ℝ := Ici 0
  have contZ : ContinuousOn (fun b => partition b x) s := by
    apply continuousOn_of_dominated (bound:=fun _ => 1)
    · intro b _
      exact (weight_cont b x).aestronglyMeasurable
    · intro b hb
      exact .of_forall fun g => by
        rw [Real.norm_eq_abs,abs_of_pos (show 0<weight b x g from Real.exp_pos _)]
        exact weight_le_one hb _ _
    · exact integrable_const _
    · exact .of_forall fun g => (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
  have contN : ContinuousOn (fun b => ∫ g, cost x g*weight b x g ∂haar) s := by
    apply continuousOn_of_dominated (bound:=fun _ => 36)
    · intro b _
      exact ((cost_cont x).mul (weight_cont b x)).aestronglyMeasurable
    · intro b hb
      refine .of_forall fun g => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cost_nonneg _ _) (show 0<weight b x g from Real.exp_pos _).le)]
      exact (mul_le_of_le_one_right (cost_nonneg _ _) (weight_le_one hb _ _)).trans (cost_le x g)
    · exact integrable_const _
    · exact .of_forall fun g => (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousOn
  apply (contN.div contZ (fun b _ => (partition_pos b x).ne')).congr
  intro b _
  simp only [risk,fisher,← mul_div_assoc,integral_div,Pi.div_apply]

lemma localized_density (x : G) {t : ℝ} (ht : 0<t) :
    ∃ p : G → ℝ, Density p ∧ Integrable (fun g => p g*Real.log (p g)) haar ∧ risk p x ≤ t := by
  let w := fun g => max 0 (t-cost x g)
  have hw : Continuous w := continuous_const.max (continuous_const.sub (cost_cont x))
  let z := ∫ g, w g ∂haar
  have hz : 0<z := integral_pos_of_integrable_nonneg_nonzero hw (cont_int hw)
    (fun _ => le_max_left _ _) (x:=x) (by simpa [w,ht.le] using ht.ne')
  let p := fun g => w g/z
  have hc : Continuous p := hw.div_const z
  have hn (g) : 0≤p g := div_nonneg (le_max_left ..) hz.le
  have hm : (∫ g, p g ∂haar)=1 := by
    simp only [p,integral_div]
    exact div_self hz.ne'
  use p, ⟨.of_forall hn,cont_int hc,hm⟩, cont_int (Real.continuous_mul_log.comp hc)
  calc
    risk p x ≤ ∫ g, t*p g ∂haar := by
      apply integral_mono (cost_int (cont_int hc) x) ((cont_int hc).const_mul t)
      intro g
      by_cases h : cost x g ≤ t
      · exact mul_le_mul_of_nonneg_right h (hn g)
      · have hzero : p g=0 := by simp [p,w, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
        simp [hzero]
    _ = t := by rw [integral_const_mul,hm,mul_one]

lemma small_moment (x : G) {v : ℝ} (hv : 0<v) : ∃ b : ℝ, 0<b ∧ risk (fisher b x) x < v := by
  obtain ⟨p,hp,hi,hr⟩ := localized_density x (half_pos hv)
  let k := ∫ g, p g*Real.log (p g) ∂haar
  let b := (|k|+1)/(v/2)
  have hb : 0<b := div_pos (by positivity) (half_pos hv)
  have big : k < b*(v/2) := by
    dsimp [b];rw [div_mul_cancel₀ _ (half_pos hv).ne']; linarith [le_abs_self k]
  have bound := (gibbs_gap b x hp hi).1
  obtain ⟨hiF,eqF⟩ := cross_terms b x (fisher_density b x)
  have hpos := (gibbs_gap 0 x (fisher_density b x) hiF).1
  simp only [zero_mul,partition_zero,Real.log_one,add_zero] at hpos
  rw [eqF] at hpos
  change 0 ≤ k + b*risk p x + Real.log (partition b x) at bound
  exact ⟨b,hb,by nlinarith [mul_le_mul_of_nonneg_left hr hb.le]⟩

lemma prescribed (x : G) {v : ℝ} (hv : 0<v) (h6 : v<6) :
    ∃ b : ℝ, 0<b ∧ risk (fisher b x) x=v := by
  obtain ⟨B,hB,hsmall⟩ := small_moment x hv
  have hz : risk (fisher 0 x) x=6 := by simpa only [fisher_zero_fun] using uniform_risk x
  have hc := (moment_cont_on x).mono (show Icc 0 B ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨b,hb,eq⟩ := intermediate_value_Icc' hB.le hc ⟨hsmall.le,hz ▸ h6.le⟩
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,eq⟩
  intro h
  subst b
  linarith

end RotationEntropy
end

section
open MeasureTheory Set
namespace RotationEntropy

noncomputable def lawRisk (μ : Measure G) (x : G) : ℝ := ∫ g, cost x g ∂μ
lemma all_laws_lt (μ : Measure G) [IsProbabilityMeasure μ] (x : G)
    (h : ∀ y, y≠x → lawRisk μ x < lawRisk μ y) : lawRisk μ x < 6 := by
  have cint (y : G) : Integrable (cost y) μ :=
    (cost_cont y).integrable_of_hasCompactSupport (.of_compactSpace _)
  have four : lawRisk μ x + ∑ i, lawRisk μ (x*turn i) = 24 := by
    unfold lawRisk
    rw [← integral_finsetSum _ (fun i _ => cint (x*turn i))]
    have hi : Integrable (fun g => ∑ i, cost (x*turn i) g) μ :=
      integrable_finsetSum _ fun i _ => cint (x*turn i)
    rw [← integral_add (cint x) hi]
    simp [four_center_at]
  have hh (i : I) := h (x*turn i) (by simpa using turn_ne_one i)
  rw [Fin.sum_univ_three] at four
  linarith [hh 0,hh 1,hh 2]

lemma identifiable (x : G) {a b : ℝ} (he : fisher a x =ᵐ[haar] fisher b x) : a=b := by
  have eq := Measure.eq_of_ae_eq he (fisher_cont a x) (fisher_cont b x)
  have logs (g : G) := congrArg Real.log (congrFun eq g)
  have h0 := logs x
  have h1 := logs (x*turn 0)
  simp only [log_fisher,cost_self,mul_zero,zero_sub,neg_inj] at h0
  simp only [log_fisher,h0] at h1
  have hpos : 0 < cost x (x*turn 0) := cost_pos (Ne.symm (by simpa using turn_ne_one 0))
  nlinarith

lemma strict_moment (x : G) : StrictAnti (fun b => risk (fisher b x) x) := by
  intro a b hab
  obtain ⟨hia,ha⟩ := cross_terms a x (fisher_density a x)
  obtain ⟨hib,hb⟩ := cross_terms b x (fisher_density b x)
  obtain ⟨hn,he⟩ := gibbs_gap b x (fisher_density a x) hia
  have h2 := (gibbs_gap a x (fisher_density b x) hib).1
  have hne : ¬ fisher a x =ᵐ[haar] fisher b x := fun h => hab.ne (identifiable x h)
  have hs := lt_of_le_of_ne hn (Ne.symm (mt he.mp hne))
  rw [ha] at hs
  rw [hb] at h2
  dsimp only
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hh)]

/-- With Frobenius squared distance and normalized Haar entropy, the isotropic
matrix Fisher law is the unique entropy maximizer at exactly the feasible
positive variances. The concentration is unique. -/
theorem characterization (x : G) (v : ℝ) (hv : 0<v) :
    ((v<6) ↔ ∃! b : ℝ, 0<b ∧ risk (fisher b x) x=v ∧ Density (fisher b x) ∧
      (∀ y, y≠x → risk (fisher b x) x < risk (fisher b x) y) ∧
      ∀ p : G → ℝ, Density p → risk p x=v →
        entropy p ≤ entropy (fisher b x) ∧ (entropy p=entropy (fisher b x) ↔ p =ᵐ[haar] fisher b x)) ∧
    (∀ (μ : Measure G) [IsProbabilityMeasure μ], (∀ y, y≠x → lawRisk μ x < lawRisk μ y) → lawRisk μ x<6) := by
  refine ⟨⟨?_,?_⟩, fun μ _ => all_laws_lt μ x⟩
  · intro h6
    obtain ⟨b,hb,hm⟩ := prescribed x hv h6
    refine ⟨b,⟨hb,hm,fisher_density b x,fun y => unique_center hb x,fun p hp h => entropy_optimal b x hp (h.trans hm.symm)⟩,?_⟩
    intro a ha
    exact (strict_moment x).injective (ha.2.1.trans hm.symm)
  · rintro ⟨b,hb,_⟩
    rw [← hb.2.1]
    exact feasible_lt hb.2.2.1 hb.2.2.2.1

end RotationEntropy
end

open MeasureTheory RotationEntropy

theorem OMA.solution : type_of% @OMA.S_mo_92664.main := by
  refine ⟨⟨haar,inferInstance,inferInstance⟩,?_⟩
  intro μ hprob hHaar x v hv
  have eq := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ haar
  subst μ
  exact characterization x v hv
