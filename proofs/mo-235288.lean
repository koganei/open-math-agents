import OMAStatements.S_mo_235288
import Mathlib

/-!
# Asymptotics of configurations covered by a translated unit ball

Anchor one dart to remove the translation of the configuration. Among all
covering centers select the one minimizing a fixed nonzero linear functional.
Helly's theorem gives a supporting family of at most d darts. Using closed
balls for the remaining darts gives a cover, and using open balls gives
disjoint events of the same volume. This yields an exact binomial polynomial
and a positive leading coefficient. Rotational symmetry and fourth moments
of a small random displacement bound this coefficient in high dimensions.
-/

section
open MeasureTheory Metric Set OMA.S_mo_235288
namespace Darts

noncomputable def unitVol (d : ℕ) : ℝ :=
  (volume (closedBall (0 : Space d) 1)).toReal

def offsets (d m : ℕ) : Set (Fin m → Space d) :=
  {y | ∃ c : Space d, ‖c‖ ≤ 1 ∧ ∀ i, ‖y i - c‖ ≤ 1}

noncomputable def offsetVol (d m : ℕ) : ℝ :=
  (volume (offsets d m)).toReal

lemma offsets_compact (d m : ℕ) : IsCompact (offsets d m) := by
  let f : Space d × (Fin m → Space d) → (Fin m → Space d) := fun p i => p.2 i + p.1
  have h : offsets d m = f '' ((closedBall (0 : Space d) 1) ×ˢ
      (Set.univ.pi fun _ : Fin m => closedBall (0 : Space d) 1)) := by
    ext y
    constructor
    · rintro ⟨c,hc,hy⟩
      refine ⟨(c, fun i => y i - c), ⟨?_, ?_⟩, ?_⟩
      · simpa using hc
      · intro i _; simpa using hy i
      · ext i : 1; simp [f]
    · rintro ⟨⟨c,z⟩,⟨hc,hz⟩,rfl⟩
      refine ⟨c, by simpa using hc, fun i => ?_⟩
      simpa [f] using hz i (Set.mem_univ _)
  rw [h]
  apply IsCompact.image ((isCompact_closedBall _ _).prod ?_) (by dsimp [f]; fun_prop)
  exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

def split {d m : ℕ} (z : Fin (m+1) → Space d) : Space d × (Fin m → Space d) :=
  (z 0, fun j => z j.succ - z 0)

lemma split_preserves (d m : ℕ) : MeasurePreserving (@split d m) volume (volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => Space d) 0
  have ht : MeasurePreserving (fun p : Space d × (Fin m → Space d) =>
      (p.1, fun i => p.2 i - p.1)) (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id (volume : Measure (Space d))).skew_product
        (g := fun (a : Space d) (y : Fin m → Space d) i => y i - a) (by unfold Function.uncurry; fun_prop)
    filter_upwards with a
    rw [show (fun (y : Fin m → Space d) i => y i - a) = (fun y => y + fun _ => -a) by
      funext y i; simp [sub_eq_add_neg]]
    exact (measurePreserving_add_right (volume : Measure (Fin m → Space d))
      (fun _ => -a)).map_eq
  convert ht.comp he using 1 <;> first | rfl | (ext z; simp [split, MeasurableEquiv.piFinSuccAbove, Equiv.piFinSuccAbove])

lemma window_upper {d m : ℕ} (r : ℝ) :
    configurations d (m+1) r ⊆ split ⁻¹' (closedBall 0 r ×ˢ offsets d m) := by
  rintro z ⟨hz,c,hc⟩
  refine ⟨by simpa [split] using hz 0, c - z 0, ?_, fun i => ?_⟩
  · simpa only [norm_sub_rev] using hc 0
  · change ‖(z i.succ - z 0) - (c - z 0)‖ ≤ 1
    simpa only [sub_sub_sub_cancel_right] using hc i.succ

lemma window_lower {d m : ℕ} (r : ℝ) :
    split ⁻¹' (closedBall 0 (r-2) ×ˢ offsets d m) ⊆ configurations d (m+1) r := by
  rintro z ⟨hz,c,hc,hy⟩
  have hz0 : ‖z 0‖ ≤ r-2 := by simpa [split] using hz
  have hn (i : Fin (m+1)) : ‖z i - (c + z 0)‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [sub_add_eq_sub_sub_swap] using hc
    · simpa [split, sub_add_eq_sub_sub_swap] using hy j
  refine ⟨fun i => ?_,c+z 0,hn⟩
  calc
    ‖z i‖ = ‖(z i - (c + z 0)) + (c + z 0)‖ := by simp
    _ ≤ ‖z i - (c + z 0)‖ + ‖c + z 0‖ := norm_add_le _ _
    _ ≤ r := by linarith [hn i, norm_add_le c (z 0)]

lemma window_measure {d m : ℕ} (r : ℝ) :
    volume (closedBall (0 : Space d) (r-2)) * volume (offsets d m) ≤
      volume (configurations d (m+1) r) ∧
    volume (configurations d (m+1) r) ≤
      volume (closedBall (0 : Space d) r) * volume (offsets d m) := by
  have rect (s : ℝ) : volume (split ⁻¹' (closedBall (0 : Space d) s ×ˢ offsets d m)) =
      volume (closedBall (0 : Space d) s) * volume (offsets d m) := by
    rw [(split_preserves d m).measure_preimage (isClosed_closedBall.measurableSet.prod
      (offsets_compact d m).measurableSet).nullMeasurableSet, Measure.prod_prod]
  exact ⟨(rect _).symm.le.trans (measure_mono (window_lower r)),
    (measure_mono (window_upper r)).trans (rect _).le⟩

end Darts
end


section
open MeasureTheory Metric Real Filter Topology OMA.S_mo_235288
namespace Darts

noncomputable def kappa (d : ℕ) : ℝ := √π ^ d / Gamma ((d:ℝ)/2+1)
lemma kappa_pos (d : ℕ) : 0 < kappa d := by
  unfold kappa
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Gamma_pos_of_pos (by positivity))

lemma measure_ball_formula {d : ℕ} (hd : 0<d) (r : ℝ) (hr : 0≤r) :
    (volume (closedBall (0 : Space d) r)).toReal = r^d * kappa d := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, Fintype.card_fin]
  change r^d * (ENNReal.ofReal (kappa d)).toReal = _
  rw [ENNReal.toReal_ofReal (kappa_pos d).le]

end Darts
end


section
open MeasureTheory Metric Set Filter Topology Polynomial Finset OMA.S_mo_235288
namespace Darts

noncomputable def unlimited (d m : ℕ) : ℝ :=
  offsetVol d m / (kappa d^m * ((m+1:ℕ):ℝ)^d)

lemma ratio_between {d : ℕ} (hd : 0<d) (m : ℕ) {r : ℝ} (hr : 2≤r) :
    ((r-2)/r)^d * unlimited d m ≤ ratio d (m+1) r ∧
    ratio d (m+1) r ≤ unlimited d m := by
  have hwin := window_measure (d:=d) (m:=m) r
  have hupper : volume (closedBall (0:Space d) r) * volume (offsets d m) ≠ ⊤ :=
    ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_ne_top (offsets_compact _ _).measure_ne_top
  have hfinite := ne_top_of_le_ne_top hupper hwin.2
  have hl := ENNReal.toReal_mono hfinite hwin.1
  have hu := ENNReal.toReal_mono hupper hwin.2
  simp only [ENNReal.toReal_mul,measure_ball_formula hd r (by linarith),
    measure_ball_formula hd (r-2) (by linarith)] at hl hu
  have hk := kappa_pos d
  have hr' : 0<r := by linarith
  have hm : 0<((m+1:ℕ):ℝ) := by positivity
  have unit : (volume (closedBall (0:Space d) 1)).toReal = kappa d := by simp [measure_ball_formula hd]
  simp only [ratio, unlimited, unit, measure_ball_formula hd r hr'.le, Nat.add_sub_cancel]
  change (r^d*kappa d) * offsetVol d m ≥
    (volume (configurations d (m+1) r)).toReal at hu
  change ((r-2)^d*kappa d) * offsetVol d m ≤
    (volume (configurations d (m+1) r)).toReal at hl
  change _ ≤ (volume (configurations d (m+1) r)).toReal / _ ∧
    (volume (configurations d (m+1) r)).toReal / _ ≤ _
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hl
    rw [div_pow]
    field_simp <;> ring_nf <;> rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right hu (show 0≤kappa d^m*((m+1:ℕ):ℝ)^d by positivity) using 1 <;> ring

lemma ratio_limit {d : ℕ} (hd : 0<d) {c : ℝ}
    (hg : Tendsto (unlimited d) atTop (𝓝 c)) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ratio d n (r n)) atTop (𝓝 c) := by
  rw [←tendsto_add_atTop_iff_nat 1]
  have hr' := (tendsto_add_atTop_iff_nat 1).mpr hr
  have h2 := hr'.eventually (eventually_ge_atTop (2:ℝ))
  have hz := hr'.const_div_atTop (2:ℝ)
  have hf : Tendsto (fun n : ℕ => (r (n+1)-2)/r (n+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hz
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [h2] with n hn
    have hpos : 0 < r (n+1) := by linarith
    field_simp
  have hlow := (hf.pow d).mul hg
  simp only [one_pow,one_mul] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hg
  · exact h2.mono fun n hn => (ratio_between hd n hn).1
  · exact h2.mono fun n hn => (ratio_between hd n hn).2

end Darts
end


section
open Filter Topology Asymptotics Polynomial Finset

namespace Darts

lemma choose_scaled (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ)/(n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have hn : ∀ᶠ (n : ℕ) in atTop, ((n:ℝ)^k / k.factorial) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    positivity
  have h := (isEquivalent_iff_tendsto_one hn).mp (isEquivalent_choose k)
  have h' := h.div_const (k.factorial:ℝ)
  simpa [Pi.div_def, div_div_eq_mul_div, div_mul_eq_mul_div, Nat.factorial_ne_zero,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'

lemma choose_lower {k d : ℕ} (hk : k<d) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h := (choose_scaled k).mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow (j+1))
  simpa [pow_add, Nat.add_assoc, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

end Darts
end


section
open Set Metric OMA.S_mo_235288 Filter Topology
open scoped RealInnerProductSpace
namespace Darts.Support

variable {d : ℕ} {ι : Type*}

def cells (x : ι → Space d) (s : Finset ι) : Set (Space d) :=
  ⋂ i ∈ s, closedBall (x i) 1

theorem mem_cells {x : ι → Space d} {s : Finset ι} {c : Space d} :
    c ∈ cells x s ↔ ∀ i ∈ s, dist c (x i) ≤ 1 := by simp [cells]

theorem cells_mono {x : ι → Space d} {s t : Finset ι} (h : s ⊆ t) : cells x t ⊆ cells x s :=
  fun _ hc => mem_cells.mpr fun i hi => mem_cells.mp hc i (h hi)

theorem cells_closed (x : ι → Space d) (s : Finset ι) : IsClosed (cells x s) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closedBall

theorem cells_compact (x : ι → Space d) {s : Finset ι} (hs : s.Nonempty) : IsCompact (cells x s) := by
  obtain ⟨i,hi⟩ := hs
  exact (isCompact_closedBall (x i) 1).of_isClosed_subset (cells_closed x s)
    (fun c hc => mem_cells.mp hc i hi)

theorem cells_strict (x : ι → Space d) (s : Finset ι) : StrictConvex ℝ (cells x s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cells] using (strictConvex_univ : StrictConvex ℝ (univ : Set (Space d)))
  | insert i s hi ih =>
    simpa [cells] using (strictConvex_closedBall ℝ (x i) 1).inter ih

def Best (e : Space d) (x : ι → Space d) (s : Finset ι) (c : Space d) : Prop :=
  c ∈ cells x s ∧ ∀ z ∈ cells x s, ⟪e,c⟫ ≤ ⟪e,z⟫

theorem best_exists (e : Space d) (x : ι → Space d) {s : Finset ι} (hs : s.Nonempty)
    (hc : (cells x s).Nonempty) : ∃ c, Best e x s c := by
  obtain ⟨c,hm,he⟩ := (cells_compact x hs).exists_isMinOn hc
    (show Continuous (fun z : Space d => ⟪e,z⟫) by fun_prop).continuousOn
  exact ⟨c,hm,fun z hz => he hz⟩

theorem improve_interior {C : Set (Space d)} {c e : Space d} (he : e ≠ 0)
    (hc : c ∈ interior C) : ∃ z ∈ C, ⟪e,z⟫ < ⟪e,c⟫ := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let t := r/(2*‖e‖)
  have en := norm_pos_iff.mpr he
  have tp : 0 < t := div_pos hr (by positivity)
  refine ⟨c - t • e,hball ?_,?_⟩
  · rw [mem_ball, dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    have eq : t * ‖e‖ = r/2 := by dsimp [t]; field_simp
    linarith
  · rw [inner_sub_right,real_inner_smul_right]
    linarith [mul_pos tp (real_inner_self_pos.mpr he)]

theorem best_unique {e : Space d} (he : e ≠ 0) {x : ι → Space d} {s : Finset ι} {c z}
    (hc : Best e x s c) (hz : Best e x s z) : c = z := by
  have eq := le_antisymm (hc.2 _ hz.1) (hz.2 _ hc.1)
  apply (cells_strict x s).eq hc.1 hz.1 (a := (1:ℝ)/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  intro h
  obtain ⟨y,hy,lt⟩ := improve_interior he h
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← eq] at lt
  linarith [hc.2 _ hy]

noncomputable def center (e : Space d) (x : ι → Space d) (s : Finset ι) : Space d :=
  open Classical in if h : ∃ c, Best e x s c then Classical.choose h else 0

theorem center_best {e : Space d} {x : ι → Space d} {s : Finset ι} (hs : s.Nonempty)
    (hc : (cells x s).Nonempty) : Best e x s (center e x s) := by
  have h := best_exists e x hs hc
  simpa [center,h] using Classical.choose_spec h

theorem not_best_empty {e : Space d} (he : e ≠ 0) (x : ι → Space d) (c : Space d) :
    ¬ Best e x ∅ c := by
  intro h
  have hu : c∈interior (cells x ∅) := by simp [cells]
  obtain ⟨z,hz,lt⟩ := improve_interior he hu
  exact lt.not_ge (h.2 _ hz)

end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 Filter Topology
open scoped RealInnerProductSpace
namespace Darts.Support
variable {d : ℕ} {ι : Type*}

/-- Add the strict improvement half-space to the closed balls. A Helly
obstruction must use that half-space, leaving at most d ball constraints. -/
theorem best_small {e : Space d} {x : ι → Space d} {s : Finset ι} {c}
    (h : Best e x s c) : ∃ t ⊆ s, t.card ≤ d ∧ Best e x t c := by
  classical
  let F : Option ι → Set (Space d)
    | none => {z | ⟪e,z⟫ < ⟪e,c⟫}
    | some i => closedBall (x i) 1
  have convexF (o : Option ι) : Convex ℝ (F o) := by
    cases o with
    | none =>
      intro z hz w hw a b ha hb hab
      change ⟪e,a • z + b • w⟫ < ⟪e,c⟫
      change ⟪e,z⟫ < ⟪e,c⟫ at hz
      change ⟪e,w⟫ < ⟪e,c⟫ at hw
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      rcases ha.eq_or_lt with rfl | ap
      · simp_all
      · nlinarith only [mul_lt_mul_of_pos_left hz ap,mul_le_mul_of_nonneg_left hw.le hb,
          congrArg (fun t : ℝ => t*⟪e,c⟫) hab]
    | some i => exact convex_closedBall _ _
  have empty : ¬ (⋂ o ∈ insertNone s,F o).Nonempty := by
    rintro ⟨z,hz⟩
    simp only [mem_iInter] at hz
    have hz' := mem_cells.mpr fun i hi => hz (some i) (some_mem_insertNone.mpr hi)
    exact (h.2 z hz').not_gt (hz none none_mem_insertNone)
  have hh := mt (Convex.helly_theorem' (s := insertNone s) (fun o _ => convexF o)) empty
  push Not at hh
  obtain ⟨J,sub,card,neg⟩ := hh
  have no (z : Space d) : ¬ ∀ o ∈ J, z ∈ F o := by
    intro hz
    have mem : z ∈ ⋂ o ∈ J,F o := by simpa only [mem_iInter] using hz
    simp [neg] at mem
  have noneJ : none ∈ J := by
    by_contra hnone
    apply no c
    rintro (_|i) hi
    · contradiction
    · exact mem_cells.mp h.1 i (some_mem_insertNone.mp (sub hi))
  refine ⟨J.eraseNone, fun i hi => some_mem_insertNone.mp (sub (mem_eraseNone.mp hi)),?_,?_,?_⟩
  · rw [card_eraseNone_of_mem noneJ]
    simpa using (show J.card - 1 ≤ Module.finrank ℝ (Space d) by omega)
  · apply mem_cells.mpr; intro i hi
    exact mem_cells.mp h.1 i (some_mem_insertNone.mp (sub (mem_eraseNone.mp hi)))
  · intro z hz
    by_contra! lower
    apply no z; rintro (_|i) hi
    · exact lower
    · exact mem_cells.mp hz i (mem_eraseNone.mpr hi)

def BasisAt (e : Space d) (x : ι → Space d) (t : Finset ι) (c : Space d) : Prop :=
  Best e x t c ∧ ∀ u, u ⊂ t → ¬ Best e x u c

theorem basis_exists {e : Space d} (he : e ≠ 0) {x : ι → Space d} {s : Finset ι} {c}
    (h : Best e x s c) : ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ d ∧ BasisAt e x t c := by
  classical
  obtain ⟨t,ts,td,ht⟩ := best_small h
  let P := t.powerset.filter (fun u => Best e x u c)
  have hp : t∈P := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),ht⟩
  obtain ⟨b,hb,min⟩ := exists_min_image P Finset.card ⟨t,hp⟩
  obtain ⟨bt,bc⟩ := mem_filter.mp hb
  have bts := mem_powerset.mp bt
  refine ⟨b,bts.trans ts,?_,(Finset.card_le_card bts).trans td,bc,?_⟩
  · by_contra! emp
    exact not_best_empty he x c (emp ▸ bc)
  · intro u hu good
    exact (Finset.card_lt_card hu).not_ge (min u (mem_filter.mpr
      ⟨mem_powerset.mpr (hu.le.trans bts),good⟩))

end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288
open scoped RealInnerProductSpace
namespace Darts.Support
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem cells_meets_compact (s : Finset ι) {K : Set (Space d)} (hK : IsCompact K) :
    IsClosed {x : ι → Space d | (cells x s ∩ K).Nonempty} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set ((ι → Space d) × K) := ⋂ i ∈ s, {p | dist (p.2 : Space d) (p.1 i) ≤ 1}
  have cA : IsClosed A := isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le ((continuous_subtype_val.comp continuous_snd).dist
      ((continuous_apply i).comp continuous_fst)) continuous_const
  have eq : {x : ι → Space d | (cells x s ∩ K).Nonempty} = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨c,hc,hKc⟩
      refine ⟨(x,⟨c,hKc⟩),?_,rfl⟩
      simpa only [A,mem_iInter,mem_ofPred_eq] using mem_cells.mp hc
    · rintro ⟨⟨x,⟨c,hc⟩⟩,h,rfl⟩
      exact ⟨c,mem_cells.mpr (by simpa only [A,mem_iInter,mem_ofPred_eq] using h),hc⟩
  rw [eq]; exact isClosedMap_fst_of_compactSpace _ cA

theorem cells_meets_closed (s : Finset ι) {K : Set (Space d)} (hK : IsClosed K) :
    MeasurableSet {x : ι → Space d | (cells x s ∩ K).Nonempty} := by
  have eq : {x : ι → Space d | (cells x s ∩ K).Nonempty} =
      ⋃ n : ℕ, {x | (cells x s ∩ (closedBall (0 : Space d) n ∩ K)).Nonempty} := by
    ext x
    constructor
    · rintro ⟨c,hc,ck⟩
      obtain ⟨n,hn⟩ := exists_nat_ge ‖c‖
      exact mem_iUnion.mpr ⟨n,c,hc,by simpa using hn,ck⟩
    · intro h
      obtain ⟨n,c,hc,_,ck⟩ := mem_iUnion.mp h
      exact ⟨c,hc,ck⟩
  rw [eq]
  exact MeasurableSet.iUnion fun n => (cells_meets_compact s ((isCompact_closedBall _ _).inter_right hK)).measurableSet

theorem center_closed_test {e : Space d} (he : e ≠ 0) {x : ι → Space d} {s : Finset ι}
    (hs : s.Nonempty) (hc : (cells x s).Nonempty) {K : Set (Space d)} (hK : IsClosed K) :
    center e x s ∈ K ↔ ∀ q : ℚ, (cells x s ∩ {z | ⟪e,z⟫ ≤ (q:ℝ)}).Nonempty →
      (cells x s ∩ (K ∩ {z | ⟪e,z⟫ ≤ (q:ℝ)})).Nonempty := by
  let c := center e x s
  have bc : Best e x s c := center_best hs hc
  constructor
  · intro ck q ⟨w,hw,hq⟩
    exact ⟨c,bc.1,ck,le_trans (bc.2 _ hw) hq⟩
  · intro all
    obtain ⟨n,hn⟩ := exists_nat_ge ⟪e,c⟫
    obtain ⟨w,hw,wk,_⟩ := all n ⟨c,bc.1,by simpa using hn⟩
    have comp := (cells_compact x hs).inter_right hK
    obtain ⟨b,hb,min⟩ := comp.exists_isMinOn ⟨w,hw,wk⟩
      (show Continuous (fun z : Space d => ⟪e,z⟫) by fun_prop).continuousOn
    have le : ⟪e,b⟫ ≤ ⟪e,c⟫ := by
      by_contra! lt
      obtain ⟨q,h1,h2⟩ := exists_rat_btwn lt
      obtain ⟨a,ha,ak,hq⟩ := all q ⟨c,bc.1,h1.le⟩
      exact h2.not_ge (le_trans (min (show a ∈ cells x s ∩ K from ⟨ha,ak⟩)) hq)
    have bb : Best e x s b := ⟨hb.1,fun z hz => le.trans (bc.2 _ hz)⟩
    change c ∈ K
    rw [← best_unique he bb bc]; exact hb.2

theorem center_measurable (e : Space d) (he : e ≠ 0) {s : Finset ι} (hs : s.Nonempty) :
    Measurable (fun x : ι → Space d => center e x s) := by
  classical
  apply measurable_of_isClosed
  intro K hK
  let F := {x : ι → Space d | (cells x s).Nonempty}
  have mf : MeasurableSet F := by simpa [F] using cells_meets_closed (d:=d) s isClosed_univ
  let T (q : ℚ) := {z : Space d | ⟪e,z⟫ ≤ (q : ℝ)}
  have ct (q : ℚ) : IsClosed (T q) := isClosed_le (by fun_prop) continuous_const
  let W := ⋂ q : ℚ, {x : ι → Space d | (cells x s ∩ T q).Nonempty}ᶜ ∪
    {x | (cells x s ∩ (K ∩ T q)).Nonempty}
  have mw : MeasurableSet W := MeasurableSet.iInter fun q =>
    (cells_meets_closed s (ct q)).compl.union (cells_meets_closed s (hK.inter (ct q)))
  have eq : (fun x : ι → Space d => center e x s) ⁻¹' K =
      F ∩ W ∪ (if (0 : Space d) ∈ K then Fᶜ else ∅) := by
    ext x
    by_cases hf : x ∈ F
    · have eqv := center_closed_test he hs hf hK
      simp only [mem_preimage,mem_union,mem_inter_iff,hf,true_and]
      have no : x ∉ (if (0 : Space d) ∈ K then Fᶜ else ∅) := by split <;> simp [hf]
      simpa only [no,or_false,W,mem_iInter,mem_union,mem_compl_iff,mem_ofPred_eq,← imp_iff_not_or] using eqv
    · have no : ¬ ∃ c, Best e x s c := fun ⟨c,h⟩ => hf ⟨c,h.1⟩
      simp [center,no,hf]
  rw [eq]
  exact (mf.inter mw).union (by split <;> simp [mf.compl])
end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Darts.Support
variable {ι : Type*} {d : ℕ}

/-- A locally inactive ball can be dropped without changing the optimizer. -/
theorem drop_slack {e : Space d} {x : ι → Space d} {s : Finset ι} {c : Space d} [DecidableEq ι]
    {i : ι} (h : Best e x s c) (slack : dist c (x i) < 1) :
    Best e x (s.erase i) c := by
  refine ⟨cells_mono (erase_subset i s) h.1,?_⟩
  intro z hz
  by_contra! better
  let f := fun t : ℝ => (1-t) • c + t • z
  have con : Continuous f := by dsimp [f]; fun_prop
  have at0 : f 0 ∈ ball (x i) 1 := by simpa [f] using slack
  have eventually : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ ball (x i) 1 :=
    (con.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (isOpen_ball.mem_nhds at0)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,lt,ut⟩ := (eventually.and (hp.and hu)).exists
  have cz : f t ∈ cells x (s.erase i) :=
    (cells_strict x _).convex (cells_mono (erase_subset i s) h.1) hz
      (sub_nonneg.mpr ut.le) lt.le (by ring)
  have all : f t ∈ cells x s := by
    apply mem_cells.mpr; intro j hj; by_cases eq : j=i
    · simpa [eq] using (show dist (f t) (x i) ≤ 1 from ht.le)
    · exact mem_cells.mp cz j (mem_erase.mpr ⟨eq,hj⟩)
  have impossible := h.2 _ all
  dsimp [f] at impossible
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at impossible
  exact (not_lt_of_ge impossible) (by nlinarith [mul_lt_mul_of_pos_left better lt])

theorem basis_tight {e : Space d} {x : ι → Space d} {s : Finset ι} {c} (b : BasisAt e x s c) :
    ∀ i ∈ s, dist c (x i) = 1 := by
  classical
  intro i hi
  apply le_antisymm (mem_cells.mp b.1.1 i hi)
  by_contra! lt
  exact b.2 _ (erase_ssubset hi) (drop_slack b.1 lt)

theorem best_extend {e : Space d} {x : ι → Space d} {s t : Finset ι} {c}
    (b : Best e x s c) (st : s ⊆ t) (h : c ∈ cells x t) : Best e x t c :=
  ⟨h,fun _ hz => b.2 _ (cells_mono st hz)⟩

theorem best_agree {e : Space d} {x y : ι → Space d} {s : Finset ι} {c}
    (h : ∀ i ∈ s, x i = y i) : Best e x s c ↔ Best e y s c := by
  have eq : cells x s = cells y s := by
    ext a; simp only [mem_cells]; exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  simp only [Best,eq]

theorem center_agree {e : Space d} (he : e ≠ 0) {x y : ι → Space d} {s : Finset ι}
    (h : ∀ i ∈ s, x i = y i) : center e x s = center e y s := by
  classical
  have same (c) := best_agree (e:=e) (c:=c) h
  by_cases good : ∃ c, Best e x s c
  · obtain ⟨c,hc⟩ := good
    have a := Exists.intro c hc
    have b := Exists.intro c ((same c).mp hc)
    exact best_unique he ((same _).mp (by simpa [center,a] using Classical.choose_spec a))
      (by simpa [center,b] using Classical.choose_spec b)
  · have no : ¬ ∃ c, Best e y s c := fun ⟨c,hc⟩ => good ⟨c,(same c).mpr hc⟩
    simp [center,good,no]

variable [Fintype ι]

/-- Each support event includes the exact boundary convention. Distinct candidate bases
can overlap only when an independent extra dart lies on a prescribed unit sphere. -/
def event (e : Space d) (K : Set (Space d)) (s : Finset ι) : Set (ι → Space d) :=
  {x | let c := center e x s
       BasisAt e x s c ∧ c ∈ K ∧ c ∈ cells x univ}

def window (e : Space d) (K : Set (Space d)) : Set (ι → Space d) :=
  {x | ∃ c ∈ K, Best e x univ c}

theorem window_eq {e : Space d} (he : e ≠ 0) (K : Set (Space d)) :
    window (ι:=ι) e K = ⋃ s : Finset ι, ⋃ (_ : s.card ≤ d), event e K s := by
  classical
  ext x; constructor
  · rintro ⟨c,ck,hc⟩
    obtain ⟨t,_,tn,td,b⟩ := basis_exists he hc
    refine mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨td,?_⟩⟩
    have eq := best_unique he (center_best tn ⟨_,b.1.1⟩) b.1
    change BasisAt e x t (center e x t) ∧ _; rw [eq]; exact ⟨b,ck,hc.1⟩
  · intro h
    obtain ⟨s,h⟩ := mem_iUnion.mp h
    obtain ⟨_,b,ck,all⟩ := mem_iUnion.mp h
    exact ⟨_,ck,best_extend b.1 (subset_univ _) all⟩
end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory
open scoped RealInnerProductSpace
namespace Darts.Support
variable {ι κ : Type*} {d : ℕ}

theorem basis_iff [DecidableEq ι] {e : Space d} {x : ι → Space d} {s : Finset ι} {c} :
    BasisAt e x s c ↔ Best e x s c ∧ ∀ i ∈ s, ¬ Best e x (s.erase i) c := by
  constructor
  · rintro ⟨h,min⟩; exact ⟨h,fun _ hi => min _ (erase_ssubset hi)⟩
  · rintro ⟨h,ess⟩; refine ⟨h,?_⟩
    intro u hu good
    obtain ⟨i,hi,sub⟩ := ssubset_iff_exists_subset_erase.mp hu
    exact ess i hi (best_extend good sub (cells_mono (erase_subset _ _) h.1))

theorem cells_map (x : ι → Space d) (f : κ ↪ ι) (t : Finset κ) :
    cells x (t.map f) = cells (x ∘ f) t := by
  ext z; simp [mem_cells]

theorem best_map (e : Space d) (x : ι → Space d) (f : κ ↪ ι) (t : Finset κ) (c) :
    Best e x (t.map f) c ↔ Best e (x ∘ f) t c := by simp only [Best,cells_map]

theorem basis_map (e : Space d) (x : ι → Space d) (f : κ ↪ ι) (t : Finset κ) (c) :
    BasisAt e x (t.map f) c ↔ BasisAt e (x ∘ f) t c := by
  classical
  simp only [basis_iff,best_map,forall_mem_map,←Finset.map_erase,best_map]

theorem center_map (e : Space d) (he : e ≠ 0) (x : ι → Space d) (f : κ ↪ ι) (t : Finset κ) :
    center e x (t.map f) = center e (x ∘ f) t := by
  classical
  by_cases h : ∃ c, Best e x (t.map f) c
  · obtain ⟨c,hc⟩ := h
    have a := Exists.intro c hc
    have b := Exists.intro c ((best_map ..).mp hc)
    exact best_unique he ((best_map ..).mp (by simpa [center,a] using Classical.choose_spec a))
      (by simpa [center,b] using Classical.choose_spec b)
  · have no : ¬ ∃ c, Best e (x ∘ f) t c := fun ⟨c,hc⟩ => h ⟨c,(best_map ..).mpr hc⟩
    simp [center,h,no]

theorem center_meas (e : Space d) (he : e ≠ 0) [Fintype ι] (s : Finset ι) :
    Measurable (fun x : ι → Space d => center e x s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have zero (x : ι → Space d) : center e x ∅ = 0 := by
      have no : ¬ ∃ c, Best e x ∅ c := fun ⟨c,hc⟩ => not_best_empty he x c hc
      simp [center,no]
    simp_rw [zero]; exact measurable_const
  · exact center_measurable e he hs

theorem measurable_cells [Fintype ι] (s : Finset ι) {f : (ι → Space d) → Space d}
    (hf : Measurable f) : MeasurableSet {x | f x ∈ cells x s} := by
  simp only [mem_cells,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (hf.dist (measurable_pi_apply i)) measurable_const

theorem measurable_best [Fintype ι] (e : Space d) (he : e ≠ 0) (s : Finset ι)
    {f : (ι → Space d) → Space d} (hf : Measurable f) : MeasurableSet {x | Best e x s (f x)} := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [not_best_empty he] using (MeasurableSet.empty : MeasurableSet (∅ : Set (ι → Space d)))
  · have eq : {x | Best e x s (f x)} =
        {x | f x ∈ cells x s} ∩ {x | f x = center e x s} := by
      ext x; constructor
      · intro b; exact ⟨b.1,best_unique he b (center_best hs ⟨_,b.1⟩)⟩
      · rintro ⟨hc,eq⟩; change f x = center e x s at eq
        change Best e x s (f x); rw [eq]; exact center_best hs ⟨_,hc⟩
    rw [eq]; exact (measurable_cells s hf).inter (measurableSet_eq_fun hf (center_meas e he s))

theorem event_measurable [Fintype ι] (e : Space d) (he : e ≠ 0) {K : Set (Space d)}
    (mk : MeasurableSet K) (s : Finset ι) : MeasurableSet (event e K s) := by
  classical
  have mc := center_meas e he s
  have mb : MeasurableSet {x : ι → Space d | BasisAt e x s (center e x s)} := by
    simp only [basis_iff,ofPred_and,ofPred_forall]
    exact (measurable_best e he s mc).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => (measurable_best e he _ mc).compl)
  exact mb.inter ((mc mk).inter (measurable_cells _ mc))

theorem window_measurable [Fintype ι] (e : Space d) (he : e ≠ 0) {K : Set (Space d)}
    (mk : MeasurableSet K) : MeasurableSet (window (ι:=ι) e K) := by
  rw [window_eq he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => event_measurable e he mk s
end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory
namespace Darts.Support
variable {d : ℕ} {ι : Type*} [Fintype ι]

def core (e : Space d) (K : Set (Space d)) : Set (ι → Space d) := event e K univ

theorem mem_core {e : Space d} {K : Set (Space d)} {x : ι → Space d} :
    x ∈ core e K ↔ BasisAt e x univ (center e x univ) ∧ center e x univ ∈ K :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨b,k⟩ => ⟨b,k,b.1.1⟩⟩

def region (strict : Bool) (c : Space d) := if strict then ball c 1 else closedBall c 1

noncomputable def mass (d : ℕ) := volume (closedBall (0 : Space d) 1)

theorem region_volume (strict : Bool) (c : Space d) : volume (region strict c) = mass d := by
  cases strict
  · simp [region,mass,Measure.addHaar_closedBall_center]
  · simp [region,mass,Measure.addHaar_ball_center,Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]

def part (strict : Bool) (e : Space d) (K : Set (Space d)) (s : Finset ι) : Set (ι → Space d) :=
  {x | BasisAt e x s (center e x s) ∧ center e x s ∈ K ∧
    ∀ j ∉ s, x j ∈ region strict (center e x s)}

theorem part_closed (e : Space d) (K : Set (Space d)) (s : Finset ι) :
    part false e K s = event e K s := by
  classical
  ext x; constructor
  · rintro ⟨b,k,extra⟩; refine ⟨b,k,mem_cells.mpr fun i _ => ?_⟩
    by_cases hi : i ∈ s
    · exact mem_cells.mp b.1.1 i hi
    · simpa [region,dist_comm] using extra i hi
  · rintro ⟨b,k,all⟩; exact ⟨b,k,fun i _ => by simpa [region,dist_comm] using mem_cells.mp all i (mem_univ _)⟩

theorem part_subset (e : Space d) (K : Set (Space d)) (s : Finset ι) :
    part true e K s ⊆ event e K s := by
  rw [← part_closed]
  rintro x ⟨b,k,extra⟩
  exact ⟨b,k,fun i hi => ball_subset_closedBall (extra i hi)⟩

theorem parts_disjoint {e : Space d} (he : e ≠ 0) (K : Set (Space d)) {s t : Finset ι}
    (ne : s ≠ t) : Disjoint (part true e K s) (part true e K t) := by
  classical
  apply Set.disjoint_left.mpr; intro x hs ht
  have sw := part_subset e K s hs
  have tw := part_subset e K t ht
  have same := best_unique he (best_extend sw.1.1 (Finset.subset_univ s) sw.2.2)
    (best_extend tw.1.1 (Finset.subset_univ t) tw.2.2)
  apply ne; ext i
  constructor
  · intro is; by_contra it
    have eq := basis_tight sw.1 i is
    have lt : dist (x i) (center e x t) < 1 := ht.2.2 i it
    rw [←same,dist_comm,eq] at lt; exact lt_irrefl _ lt
  · intro it; by_contra is
    have eq := basis_tight tw.1 i it
    have lt : dist (x i) (center e x s) < 1 := hs.2.2 i is
    rw [same,dist_comm,eq] at lt; exact lt_irrefl _ lt

theorem part_measurable (strict : Bool) (e : Space d) (he : e ≠ 0) {K : Set (Space d)}
    (mk : MeasurableSet K) (s : Finset ι) : MeasurableSet (part strict e K s) := by
  classical
  cases strict with
  | false => rw [part_closed]; exact event_measurable _ he mk _
  | true =>
    have extra : MeasurableSet {x : ι → Space d | ∀ j ∉ s, dist (x j) (center e x s) < 1} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((measurable_pi_apply j).dist (center_meas e he s)) measurable_const
    have eq : part true e K s = event e K s ∩ {x | ∀ j ∉ s, dist (x j) (center e x s) < 1} :=
      Set.ext fun _ => ⟨fun h => ⟨part_subset _ _ _ h,h.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
    exact eq ▸ ((event_measurable _ he mk s).inter extra)

theorem restrict_core (e : Space d) (he : e ≠ 0) (K : Set (Space d)) (s : Finset ι) (x : ι → Space d) :
    (fun i : s => x i) ∈ core e K ↔ BasisAt e x s (center e x s) ∧ center e x s ∈ K := by
  classical
  let f := Function.Embedding.subtype (fun i => i ∈ s)
  have eq : (univ : Finset s).map f = s := by ext i; simp [f]
  have cm := center_map e he x f univ
  rw [eq] at cm
  have bm := basis_map e x f univ (center e (x ∘ f) univ)
  rw [eq] at bm
  rw [mem_core,cm]
  exact and_congr_left' bm.symm

end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory
open scoped ENNReal
namespace Darts.Support
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem region_product {α : Type*} [Fintype α] (strict : Bool) (c : Space d) :
    volume (Set.univ.pi (fun _ : α => region strict c)) = mass d ^ Fintype.card α := by
  simp [volume_pi_pi,region_volume]

theorem part_volume (strict : Bool) (e : Space d) (he : e ≠ 0) {K : Set (Space d)}
    (mk : MeasurableSet K) (s : Finset ι) :
    volume (part strict e K s) =
      volume (core (ι:=s) e K) * mass d ^ (Fintype.card ι - s.card) := by
  classical
  let f := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Space d) (· ∈ s)
  let C := core (ι:=s) e K
  let A : Set ((s → Space d) × ({j : ι // j ∉ s} → Space d)) :=
    {p | p.1∈C ∧ ∀ j, p.2 j ∈ region strict (center e p.1 univ)}
  let emb := Function.Embedding.subtype (fun i => i ∈ s)
  have ms : (univ : Finset s).map emb = s := by ext i; simp [emb]
  have centers (x : ι → Space d) : center e x s = center e (fun i : s => x i) univ := by
    simpa only [ms,Function.comp_def,emb,Function.Embedding.subtype_apply] using center_map e he x emb univ
  have eq : part strict e K s = f ⁻¹' A := by
    ext x
    change (_ ∧ _ ∧ ∀ j ∉ s, x j ∈ _) ↔ ((fun i : s => x i) ∈ core e K ∧ ∀ j : {j : ι // j∉s}, x j ∈ _)
    rw [restrict_core e he K s x]
    simp only [centers x,Subtype.forall,and_assoc]
    rfl
  have am : MeasurableSet A := by
    have pre : MeasurableSet (f ⁻¹' A) := eq ▸ part_measurable _ _ he mk s
    simpa only [Set.image_preimage_eq _ f.surjective] using f.measurableEmbedding.measurableSet_image' pre
  have pres := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => Space d) (· ∈ s)
  rw [eq,pres.measure_preimage am.nullMeasurableSet]
  rw [Measure.volume_eq_prod,Measure.prod_apply am]
  have mc : MeasurableSet C := event_measurable _ he mk _
  have slice (x : s → Space d) : volume (Prod.mk x ⁻¹' A) =
      C.indicator (fun _ => mass d ^ (Fintype.card ι-s.card)) x := by
    by_cases hx : x∈C
    · rw [Set.indicator_of_mem hx]
      have eq' : Prod.mk x ⁻¹' A = Set.univ.pi (fun _ : {j : ι // j∉s} => region strict (center e x univ)) := by
        ext y; simp [A,hx,Set.mem_pi]
      rw [eq',region_product]
      congr 1
      simp [Fintype.card_subtype_compl]
    · rw [Set.indicator_of_notMem hx]
      have eq' : Prod.mk x ⁻¹' A = ∅ := by ext y; simp [A,hx]
      simp [eq']
  simp_rw [slice]
  rw [lintegral_indicator_const mc,mul_comm]
  dsimp only [C]
  rw [show Subtype.fintype (fun i => i ∈ s) = Finset.Subtype.fintype s from Subsingleton.elim _ _]

noncomputable def coreMass (d q : ℕ) (e : Space d) (K : Set (Space d)) :=
  volume (core (ι:=Fin q) e K)

theorem core_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β)
    (e : Space d) (he : e ≠ 0) {K : Set (Space d)} (mk : MeasurableSet K) :
    volume (core (ι:=α) e K) = volume (core (ι:=β) e K) := by
  classical
  let g := MeasurableEquiv.piCongrLeft (fun _ : β => Space d) f
  have u : Finset.univ.map f.toEmbedding = Finset.univ := by ext i; simp
  have eq : core (ι:=α) e K = g ⁻¹' core (ι:=β) e K := by
    ext x
    change x ∈ core e K ↔ g x ∈ core e K
    have pull : g x ∘ f.toEmbedding = x := by ext i; simp [g,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
    have bm := basis_map e (g x) f.toEmbedding univ (center e (g x) univ)
    have cm := center_map e he (g x) f.toEmbedding univ
    rw [u,pull] at cm bm
    simp only [mem_core,←cm,←bm]
  rw [eq]
  exact (volume_measurePreserving_piCongrLeft (fun _ : β => Space d) f).measure_preimage
    (event_measurable e he mk _).nullMeasurableSet

theorem part_eq_mass (strict : Bool) (e : Space d) (he : e ≠ 0) {K : Set (Space d)}
    (mk : MeasurableSet K) (s : Finset ι) :
    volume (part strict e K s) = coreMass d s.card e K * mass d ^ (Fintype.card ι-s.card) := by
  rw [part_volume strict e he mk]
  congr 1
  exact core_equiv (Fintype.equivFinOfCardEq (by simp)) e he mk
end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory
open scoped ENNReal
namespace Darts.Support
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem window_mass (e : Space d) (he : e ≠ 0) {K : Set (Space d)} (mk : MeasurableSet K) :
    volume (window (ι:=ι) e K) = ∑ q ∈ range (d+1),
      ((Fintype.card ι).choose q : ℝ≥0∞) * coreMass d q e K * mass d ^ (Fintype.card ι-q) := by
  classical
  let F : Finset (Finset ι) := univ.filter (fun s => s.card≤d)
  let v := fun q => coreMass d q e K * mass d ^ (Fintype.card ι-q)
  have cover : window (ι:=ι) e K = ⋃ s ∈ F, part false e K s := by
    rw [window_eq he]
    simp [F,part_closed]
  have lo : (⋃ s ∈ F, part true e K s) ⊆ window (ι:=ι) e K := by
    rw [cover]; apply iUnion₂_mono
    intro s _; rw [part_closed]; exact part_subset _ _ _
  have dis : Set.PairwiseDisjoint (F : Set (Finset ι)) (part true e K) :=
    fun _ _ _ _ h => parts_disjoint he K h
  have comp : volume (window (ι:=ι) e K) = ∑ s ∈ F, v s.card := by
    apply le_antisymm
    · rw [cover]
      exact (measure_biUnion_finset_le F _).trans_eq (Finset.sum_congr rfl fun s _ => part_eq_mass false e he mk s)
    · calc
        _ = ∑ s ∈ F, volume (part true e K s) := Finset.sum_congr rfl fun s _ => (part_eq_mass true e he mk s).symm
        _ = _ := (measure_biUnion_finset dis fun s _ => part_measurable true e he mk s).symm
        _ ≤ _ := measure_mono lo
  rw [comp]
  have maps : ∀ s ∈ F, s.card ∈ range (d+1) := fun s hs => mem_range.mpr
    (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl; intro q hq
  have sets : F.filter (fun s => s.card=q) = (univ : Finset ι).powersetCard q := by
    ext s
    have hd := mem_range.mp hq
    simp [F,Finset.mem_powersetCard]
    omega
  calc
    _ = ∑ s ∈ F.filter (fun s => s.card=q), v q := Finset.sum_congr rfl (fun s hs => congrArg v (mem_filter.mp hs).2)
    _ = _ := by rw [sets]; simp [v,mul_assoc]

end Darts.Support
end


section
open Set Finset Metric OMA.S_mo_235288 MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Darts.Support
variable {d m : ℕ}

theorem cells_translate {ι : Type*} (x : ι → Space d) (s : Finset ι) (a c : Space d) :
    c+a ∈ cells (fun i => x i+a) s ↔ c ∈ cells x s := by simp [mem_cells]

theorem best_translate {ι : Type*} (e : Space d) (x : ι → Space d) (s : Finset ι) (a c : Space d) :
    Best e (fun i => x i+a) s (c+a) ↔ Best e x s c := by
  rw [Best,Best,cells_translate]
  apply and_congr_right; intro _
  constructor
  · intro h z hz
    have cmp := h (z+a) ((cells_translate x s a z).mpr hz)
    simpa only [inner_add_right,add_le_add_iff_right] using cmp
  · intro h z hz
    have hsub : z-a∈cells x s := (cells_translate x s a (z-a)).mp (by simpa)
    have cmp := h (z-a) hsub
    rw [inner_sub_right] at cmp; rw [inner_add_right]; linarith

def anchored (y : Fin m → Space d) : Fin (m+1) → Space d := Fin.cons 0 y

theorem anchor_eligible (y : Fin m → Space d) : y ∈ offsets d m ↔ (cells (anchored y) univ).Nonempty := by
  constructor
  · rintro ⟨c,hc,hy⟩; refine ⟨c,mem_cells.mpr fun i _ => ?_⟩
    refine Fin.cases (by simpa [anchored] using hc) (fun j => ?_) i
    simpa [anchored,dist_eq_norm,norm_sub_rev] using hy j
  · rintro ⟨c,hc⟩
    refine ⟨c,?_,fun j => ?_⟩
    · simpa [anchored] using mem_cells.mp hc 0 (mem_univ _)
    · simpa [anchored,dist_eq_norm,norm_sub_rev] using mem_cells.mp hc j.succ (mem_univ _)

theorem anchor_cont : Continuous (anchored (d:=d) (m:=m)) := by
  apply continuous_pi; intro i
  exact Fin.cases (by simpa [anchored] using (continuous_const : Continuous fun _ : Fin m → Space d => (0:Space d)))
    (fun j => by simpa [anchored] using (continuous_apply (A:=fun _ : Fin m => Space d) j)) i

theorem window_offsets (e : Space d) (he : e ≠ 0) {K : Set (Space d)} (mk : MeasurableSet K) (m : ℕ) :
    volume (window (ι:=Fin (m+1)) e K) = volume K * volume (offsets d m) := by
  classical
  let C := fun y : Fin m → Space d => center e (anchored y) univ
  let A : Set (Space d × (Fin m → Space d)) := {p | p.2 ∈ offsets d m ∧ C p.2+p.1 ∈ K}
  have mc : Measurable C := (center_meas e he _).comp anchor_cont.measurable
  have am : MeasurableSet A :=
    (measurable_snd (offsets_compact d m).measurableSet).inter (((mc.comp measurable_snd).add measurable_fst) mk)
  have eq : window (ι:=Fin (m+1)) e K = split ⁻¹' A := by
    ext x
    let a := x 0
    let y : Fin m → Space d := fun j => x j.succ-a
    have xeq : (fun i => anchored y i + a) = x := by
      funext i; refine Fin.cases (by simp [anchored,a]) (fun j => by simp [anchored,y]) i
    have same (c) : Best e x univ (c+a) ↔ Best e (anchored y) univ c := by rw [← xeq]; exact best_translate ..
    change (∃ c∈K, Best e x univ c) ↔ y ∈ offsets d m ∧ C y + a ∈ K
    constructor
    · rintro ⟨c,ck,b⟩
      have h : Best e (anchored y) univ (c-a) := (same _).mp (by simpa)
      have eqc : C y = c-a := best_unique he (center_best (Finset.univ_nonempty) ⟨_,h.1⟩) h
      exact ⟨(anchor_eligible _).mpr ⟨_,h.1⟩,by simpa [eqc] using ck⟩
    · rintro ⟨ok,ck⟩
      exact ⟨_,ck,(same _).mpr (center_best Finset.univ_nonempty ((anchor_eligible _).mp ok))⟩
  rw [eq,(split_preserves d m).measure_preimage am.nullMeasurableSet,Measure.prod_apply_symm am]
  have fib (y : Fin m → Space d) : volume ((fun a => (a,y)) ⁻¹' A) =
      (offsets d m).indicator (fun _ => volume K) y := by
    by_cases h : y ∈ offsets d m
    · rw [Set.indicator_of_mem h]
      have sets : (fun a => (a,y)) ⁻¹' A = (fun a => C y+a) ⁻¹' K := by ext a; simp [A,h]
      rw [sets]; exact (measurePreserving_add_left (volume : Measure (Space d)) (C y)).measure_preimage mk.nullMeasurableSet
    · rw [Set.indicator_of_notMem h]
      have sets : (fun a => (a,y)) ⁻¹' A = ∅ := by ext a; simp [A,h]
      rw [sets,measure_empty]
  simp_rw [fib]
  exact lintegral_indicator_const (offsets_compact _ _).measurableSet _
end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288
open scoped RealInnerProductSpace
namespace Darts.Support

noncomputable def axisSum (d : ℕ) : Space d := WithLp.toLp 2 (fun _ => 1)
noncomputable def vertex {d : ℕ} (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem axis_inner (d : ℕ) (z : Space d) : ⟪axisSum d,z⟫ = ∑ i, z i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,axisSum,dotProduct]

theorem axis_sq (d : ℕ) : ‖axisSum d‖ ^ 2 = d := by
  rw [← real_inner_self_eq_norm_sq,axis_inner]; simp [axisSum]

theorem axis_ne {d : ℕ} (hd : 0 < d) : axisSum d ≠ 0 := by
  intro eq
  have h := axis_sq d
  rw [eq,norm_zero,zero_pow (by decide)] at h
  exact (Nat.cast_pos.mpr hd : (0:ℝ)<d).ne h

theorem inner_vertex {d : ℕ} (z : Space d) (i : Fin d) : ⟪z,vertex i⟫ = z i := by
  simp [vertex,EuclideanSpace.inner_single_right]

theorem dist_vertex {d : ℕ} (z : Space d) (i : Fin d) :
    dist z (vertex i) ^ 2 = ‖z‖^2 - 2*z i + 1 := by
  rw [dist_eq_norm,norm_sub_sq_real,inner_vertex]; simp [vertex]

noncomputable def omitDir {d : ℕ} (i : Fin d) := axisSum d - ((d:ℝ)+1) • vertex i

theorem omitdir_sq {d : ℕ} (i : Fin d) : ‖omitDir i‖^2 ≤ ((d:ℝ)+1)^2 := by
  rw [omitDir,norm_sub_sq_real,axis_sq,real_inner_smul_right,inner_vertex,norm_smul]
  simp [vertex,axisSum,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(d:ℝ)+1)]
  linarith

theorem omitdir_eval {d : ℕ} (i : Fin d) : ⟪axisSum d,omitDir i⟫ = -1 := by
  rw [omitDir,inner_sub_right,real_inner_self_eq_norm_sq,axis_sq,real_inner_smul_right,inner_vertex]
  simp [axisSum]

theorem witness_inside {d : ℕ} {r : ℝ} (rp : 0 < r) {w : Space d}
    (wn : ‖w‖^2 ≤ ((d:ℝ)+1)^2) (rs : r*((d:ℝ)+1)^2 < 1)
    {j : Fin d} (wj : w j = 1) : dist (r • w) (vertex j) < 1 := by
  have eq := dist_vertex (r • w) j
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_pow] at eq
  change _ = _ - 2*(r*w j) + 1 at eq
  rw [wj,mul_one] at eq
  have h := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left wn rp.le).trans_lt rs) rp
  nlinarith [(dist_nonneg : 0 ≤ dist (r • w) (vertex j))]

theorem center_coordinates {d : ℕ} {x : Fin d → Space d} {c : Space d} {δ : ℝ}
    (hδ : 0 < δ) (ds : δ ≤ 1) (near : ∀ i, dist (x i) (vertex i) < δ)
    (hc : c ∈ cells x Finset.univ) : (d:ℝ)*(‖c‖^2-3*δ) ≤ 2*⟪axisSum d,c⟫ := by
  have each (i : Fin d) : ‖c‖^2-3*δ ≤ 2*c i := by
    have hi := mem_cells.mp hc i (Finset.mem_univ _)
    have dt := (dist_triangle c (x i) (vertex i)).trans_lt (add_lt_add_of_le_of_lt hi (near i))
    have sq := mul_self_lt_mul_self (dist_nonneg ..) dt
    rw [←pow_two,dist_vertex] at sq
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr ds)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  rw [axis_inner,Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum

theorem core_positive {d : ℕ} (hd : 0 < d) :
    0 < volume (core (ι:=Fin d) (axisSum d) (closedBall 0 1)) := by
  classical
  let e := axisSum d
  let r := 1/(8*((d:ℝ)+1)^2)
  let δ := r/(8*((d:ℝ)+1))
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : 0 < r := by dsimp [r]; positivity
  have hr8 : r ≤ 1/8 := by dsimp [r]; apply one_div_le_one_div_of_le (by norm_num); nlinarith [sq_nonneg (d:ℝ)]
  have rs : r*((d:ℝ)+1)^2 < 1 := by dsimp [r]; field_simp; nlinarith [sq_nonneg (d:ℝ)]
  have dpos : 0 < δ := by dsimp [δ]; positivity
  have dr : 8*((d:ℝ)+1)*δ = r := by dsimp [δ]; field_simp
  have ds : δ ≤ 1/8 := by nlinarith [mul_pos dpos dp]
  let U := {x : Fin d → Space d | (∀ i, dist (x i) (vertex i) < δ) ∧
    (∀ i, dist (r • e) (x i) < 1) ∧ ∀ i j, j ≠ i → dist (r • omitDir i) (x j) < 1}
  have op : IsOpen U := by
    simp only [U,ofPred_and,ofPred_forall]
    apply IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const)
    apply IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_const.dist (continuous_apply i)) continuous_const)
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_const.dist (continuous_apply j)) continuous_const
  have mem : (vertex : Fin d → Space d) ∈ U := by
    refine ⟨fun i => by simpa using dpos,fun i => witness_inside hr ?_ rs (by rfl : e i=1),fun i j ne => ?_⟩
    · dsimp [e]; rw [axis_sq]; nlinarith [sq_nonneg (d:ℝ)]
    · apply witness_inside hr (omitdir_sq _) rs
      simp [omitDir,axisSum,vertex,ne]
  apply (op.measure_pos volume ⟨_,mem⟩).trans_le (measure_mono ?_)
  rintro x ⟨near,inside,remove⟩
  have tn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  have z0 : r • e ∈ cells x Finset.univ := mem_cells.mpr fun i _ => (inside i).le
  let c := center e x Finset.univ
  have b : Best e x Finset.univ c := center_best tn ⟨_,z0⟩
  have coord := center_coordinates dpos (by linarith : δ≤1) near b.1
  change (d:ℝ)*(‖c‖^2-3*δ) ≤ 2*⟪e,c⟫ at coord
  have lz : ⟪e,r • e⟫ = r*d := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; exact congrArg (r*·) (axis_sq d)
  have lower : -r < ⟪e,c⟫ := by nlinarith [mul_nonneg dp.le (sq_nonneg ‖c‖)]
  apply mem_core.mpr; refine ⟨basis_iff.mpr ⟨b,?_⟩,?_⟩
  · intro i _ small
    have w : r • omitDir i ∈ cells x (Finset.univ.erase i) := mem_cells.mpr fun j hj =>
      (remove i j (Finset.mem_erase.mp hj).1).le
    have le := small.2 _ w
    rw [real_inner_smul_right,omitdir_eval] at le
    linarith
  · have hi := b.2 _ z0
    rw [lz] at hi
    have ns : ‖c‖^2 ≤ 2*r+3*δ := by
      apply (mul_le_mul_iff_right₀ dp).mp; nlinarith
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (show ‖c‖ ≤ 1 by nlinarith [norm_nonneg c])
end Darts.Support
end


section
open Set Finset Metric MeasureTheory OMA.S_mo_235288 Filter Topology
open scoped ENNReal
namespace Darts.Support

noncomputable def coeff (d q : ℕ) := (coreMass d q (axisSum d) (closedBall 0 1)).toReal / kappa d ^ q
noncomputable def asymp (d : ℕ) := coeff d d / (d.factorial : ℝ)

theorem core_bounded {d : ℕ} {ι : Type*} [Fintype ι] (e : Space d) :
    core (ι:=ι) e (closedBall 0 1) ⊆ Set.univ.pi (fun _ => closedBall (0 : Space d) 2) := by
  intro x hx i _
  obtain ⟨b,k⟩ := mem_core.mp hx
  have ci := mem_cells.mp b.1.1 i (mem_univ _)
  change dist (x i) 0 ≤ 2
  calc
    _ ≤ dist (x i) (center e x univ) + dist (center e x univ) 0 := dist_triangle .. 
    _ ≤ 2 := by rw [dist_comm (x i)]; change dist (center e x univ) 0 ≤ 1 at k; linarith

theorem core_finite (d q : ℕ) : coreMass d q (axisSum d) (closedBall 0 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (isCompact_univ_pi fun _ : Fin q => isCompact_closedBall (0 : Space d) 2).measure_ne_top
    (measure_mono (core_bounded _))

theorem asymp_pos {d : ℕ} (hd : 0 < d) : 0 < asymp d :=
  div_pos (div_pos (ENNReal.toReal_pos (ne_of_gt (core_positive hd)) (core_finite d d))
    (pow_pos (kappa_pos d) _)) (by positivity)

theorem real_polynomial {d : ℕ} (hd : 0<d) (m : ℕ) (large : d ≤ m + 1) :
    offsetVol d m / kappa d^m = ∑ q ∈ range (d+1), ((m+1).choose q:ℝ)*coeff d q := by
  let K := closedBall (0:Space d) 1
  have h := window_mass (ι:=Fin (m+1)) _ (axis_ne hd) (K:=K) isClosed_closedBall.measurableSet
  rw [window_offsets _ (axis_ne hd) isClosed_closedBall.measurableSet] at h
  have mk : (volume (closedBall (0:Space d) 1)).toReal = kappa d := by simp [K,measure_ball_formula hd]
  have hm : (mass d).toReal = kappa d := mk
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum] at h'
  · simp only [Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mk,hm] at h'
    have kp := kappa_pos d
    rw [div_eq_iff (pow_ne_zero _ kp.ne')]
    apply (mul_left_cancel₀ kp.ne')
    change kappa d * (volume (offsets d m)).toReal = _
    rw [h',Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q hq
    have qle : q ≤ m + 1 := by have := mem_range.mp hq; omega
    have pow := pow_sub_mul_pow (kappa d) qle
    dsimp [coeff,K]
    field_simp [kp.ne']
    rw [mul_assoc _ (kappa d^(m+1-q)) _,pow,pow_succ]; ring
  · intro i hi
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (core_finite d i))
      (ENNReal.pow_ne_top (isCompact_closedBall (0:Space d) 1).measure_ne_top)

theorem fixed_limit {d : ℕ} (hd : 0 < d) : Tendsto (unlimited d) atTop (𝓝 (asymp d)) := by
  let v := fun q : ℕ => if q=d then asymp d else 0
  have each (q : ℕ) (hq : q ∈ range (d+1)) :
      Tendsto (fun n : ℕ => ((n.choose q:ℝ)/(n:ℝ)^d)*coeff d q) atTop (𝓝 (v q)) := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.mp hq)) with rfl | lt
    · simpa [v,asymp,div_eq_mul_inv,mul_comm] using (choose_scaled q).mul_const (coeff q q)
    · simpa [v,lt.ne] using (choose_lower lt).mul_const (coeff d q)
  have h := tendsto_finsetSum _ each
  have eval : ∑ q ∈ range (d+1),v q = asymp d := by simp [v]
  rw [eval] at h
  apply ((tendsto_add_atTop_iff_nat 1).mpr h).congr'
  filter_upwards [eventually_ge_atTop d] with m hm
  unfold unlimited
  rw [← div_div,real_polynomial hd m (by omega),Finset.sum_div]
  apply Finset.sum_congr rfl; intro q _
  ring
end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288
open scoped RealInnerProductSpace
namespace Darts.Support
variable {d : ℕ}

noncomputable def moment (t : ℝ) (u : Space d) := ∫ h in closedBall (0 : Space d) t, ⟪u,h⟫^4

theorem moment_iso (t : ℝ) {u v : Space d} (hn : ‖u‖=‖v‖) : moment t u = moment t v := by
  let f : Space d ≃ₗᵢ[ℝ] Space d := (ℝ ∙ (u-v))ᗮ.reflection
  have eq : f u = v := Submodule.reflection_sub hn
  let B := closedBall (0 : Space d) t
  have pre : f ⁻¹' B = B := by ext x; simp [B]
  have pres := f.measurePreserving.restrict_preimage (s:=B) isClosed_closedBall.measurableSet
  rw [pre] at pres
  have h := pres.integral_comp f.toHomeomorph.measurableEmbedding (fun x : Space d => ⟪f u,x⟫^4)
  have lhs (x) : ⟪f u,f x⟫ = ⟪u,x⟫ := f.inner_map_map u x
  simp only [lhs] at h
  simpa only [eq,moment,B] using h

theorem moment_smul (t a : ℝ) (u : Space d) : moment t (a • u) = a^4 * moment t u := by
  simp only [moment,real_inner_smul_left,mul_pow,integral_const_mul]

theorem moment_nonneg (t : ℝ) (u : Space d) : 0 ≤ moment t u :=
  integral_nonneg fun _ => by positivity

theorem moment_pair (t : ℝ) (i j : Fin d) :
    moment t (vertex i) ≤ 3 * ∫ h in closedBall (0 : Space d) t, h i ^ 2 * h j ^ 2 := by
  let B := closedBall (0 : Space d) t
  let I := fun f : Space d → ℝ => ∫ h in B,f h
  have inte {f : Space d → ℝ} (h : Continuous f) : IntegrableOn f B :=
    h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have eval (a : Fin d) (h : Space d) : ⟪vertex a,h⟫ = h a := by rw [real_inner_comm,inner_vertex]
  by_cases eq : i=j
  · subst j
    have h : (fun x : Space d => x i^2*x i^2) = (fun x => ⟪vertex i,x⟫^4) := by funext x;rw [eval];ring
    rw [show (∫ h in B,h i^2*h i^2) = moment t (vertex i) from congrArg I h]
    linarith [moment_nonneg t (vertex i)]
  have ij : ⟪vertex i,vertex j⟫ = 0 := by rw [inner_vertex]; simp [vertex,Ne.symm eq]
  have ns : ‖Real.sqrt 2 • vertex i‖^2 = 2 := by simp [norm_smul,vertex]
  have np : ‖vertex i+vertex j‖ = ‖Real.sqrt 2 • vertex i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,ns,ij]; simp [vertex]; norm_num
  have nm : ‖vertex i-vertex j‖ = ‖Real.sqrt 2 • vertex i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,ns,ij]; simp [vertex]; norm_num
  have hp := (moment_iso t np).trans (moment_smul t _ _)
  have hm := (moment_iso t nm).trans (moment_smul t _ _)
  have same : moment t (vertex j) = moment t (vertex i) := moment_iso t (by simp [vertex])
  let f := fun h : Space d => ⟪vertex i+vertex j,h⟫^4
  let g := fun h : Space d => ⟪vertex i-vertex j,h⟫^4
  let a := fun h : Space d => ⟪vertex i,h⟫^4
  let b := fun h : Space d => ⟪vertex j,h⟫^4
  let c := fun h : Space d => h i^2*h j^2
  have point (h : Space d) : f h+g h = 2*a h+2*b h+12*c h := by
    dsimp [f,g,a,b,c]; rw [inner_add_left,inner_sub_left,eval,eval];ring
  have sum (h k : Space d → ℝ) (ch : Continuous h) (ck : Continuous k) :
      I (fun x => h x+k x) = I h + I k := integral_add (inte ch) (inte ck)
  have integral : I f + I g = 2*I a+2*I b+12*I c := calc
    _ = I (fun x => f x+g x) := (sum _ _ (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop)).symm
    _ = I (fun x => 2*a x+2*b x+12*c x) := congrArg I (funext point)
    _ = _ := by
      rw [sum,sum]
      · simp [I,integral_const_mul]
      all_goals dsimp [a,b,c]; fun_prop
  change moment t (vertex i+vertex j) + moment t (vertex i-vertex j) =
    2*moment t (vertex i)+2*moment t (vertex j)+12*I c at integral
  rw [hp,hm,same] at integral
  have sq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  change moment t (vertex i) ≤ 3*I c
  rw [show Real.sqrt 2 ^4=4 by nlinarith only [congrArg (fun x : ℝ => x^2) sq]] at integral
  linarith

theorem moment_bound (t : ℝ) (ht : 0≤t) (u : Space d) (hu : ‖u‖≤1) :
    (d:ℝ)^2 * moment t u ≤ 3*t^4*(volume.real (closedBall (0 : Space d) t)) := by
  let B := closedBall (0 : Space d) t
  have small (i : Fin d) : moment t u ≤ moment t (vertex i) := by
    have iso : ‖u‖ = ‖‖u‖ • vertex i‖ := by simp [norm_smul,vertex]
    rw [moment_iso t iso,moment_smul]
    exact mul_le_of_le_one_left (moment_nonneg ..) (pow_le_one₀ (norm_nonneg _) hu)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum
      (s:=Finset.univ) (fun j _ => (small i).trans (moment_pair t i j)))
  have eq (x : Space d) : (∑ i, ∑ j, x i^2*x j^2) = ‖x‖^4 := by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    rw [←EuclideanSpace.real_norm_sq_eq];ring
  have eqI : (∑ i : Fin d, ∑ j : Fin d, ∫ h in B,h i^2*h j^2) =
      ∫ h in B,‖h‖^4 := by
    simp_rw [←eq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl; intro i _;rw [integral_finsetSum]; intro j _
      apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _); fun_prop
    · intro i _; apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _); fun_prop
  have upper : (∫ h in B,‖h‖^4) ≤ t^4 * volume.real B := by
    calc
      _ ≤ ∫ _ in B,t^4 := by
        refine setIntegral_mono_on ?_ ?_ isClosed_closedBall.measurableSet ?_
        · apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _); fun_prop
        · exact (continuous_const : Continuous fun _ : Space d => t^4).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
        · intro h hh; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [B] using hh) _
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at hsum
  rw [eqI] at hsum
  nlinarith only [hsum,upper]
end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288
open scoped RealInnerProductSpace ENNReal
namespace Darts.Support
variable {d : ℕ}

noncomputable def energy (y : Fin d → Space d) (h : Space d) := ∑ i, ⟪y i,h⟫^4

def perturbations (y : Fin d → Space d) (t : ℝ) : Set (Space d) :=
  closedBall 0 t ∩ {h | energy y h < ((d:ℝ)⁻¹)^4}

theorem perturbations_meas (y : Fin d → Space d) (t : ℝ) : MeasurableSet (perturbations y t) :=
  isClosed_closedBall.measurableSet.inter (measurableSet_lt (by unfold energy; fun_prop) measurable_const)

theorem perturbations_mass {t : ℝ} (hd : 0<d) (ht : 0≤t) (small : 6*(d:ℝ)^3*t^4 ≤ 1)
    (y : Fin d → Space d) (hy : ∀ i, ‖y i‖≤1) :
    volume.real (closedBall (0:Space d) t) ≤ 2*volume.real (perturbations y t) := by
  let B := closedBall (0:Space d) t
  let A := {h | ((d:ℝ)⁻¹)^4 ≤ energy y h}
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have cont : Continuous (energy y) := by unfold energy;fun_prop
  have ma : MeasurableSet A := measurableSet_le measurable_const cont.measurable
  have markov := mul_meas_ge_le_integral_of_nonneg (μ:=volume.restrict B) (f:=energy y)
    (ae_of_all _ (fun h => Finset.sum_nonneg fun i _ => by positivity))
    (cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (((d:ℝ)⁻¹)^4)
  change _ * (volume.restrict B).real A ≤ _ at markov
  rw [measureReal_restrict_apply ma,Set.inter_comm] at markov
  have integral : (∫ h in B,energy y h) = ∑ i, moment t (y i) := by
    unfold energy;rw [integral_finsetSum]
    · rfl
    intro i _
    exact (by fun_prop : Continuous (fun h : Space d => ⟪y i,h⟫^4)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [integral] at markov
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => moment_bound t ht (y i) (hy i))
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change (d:ℝ)^2*(∑ i,moment t (y i)) ≤ 3*t^4*(d*volume.real B) at sum
  have step : (d:ℝ)*volume.real (B∩A) ≤ (3*(d:ℝ)^4*t^4)*volume.real B := by
    have bound := mul_le_mul_of_nonneg_left markov (show 0 ≤ (d:ℝ)^5 by positivity)
    have bound2 := mul_le_mul_of_nonneg_left sum (show 0 ≤ (d:ℝ)^3 by positivity)
    have eq : (d:ℝ)^5*((d:ℝ)⁻¹)^4 = d := by field_simp
    nlinarith only [bound,bound2,congrArg (fun a : ℝ => a*volume.real (B∩A)) eq]
  have small' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small dp.le) (measureReal_nonneg (μ:=volume) (s:=B))
  have half : 2*volume.real (B∩A) ≤ volume.real B := by
    apply (mul_le_mul_iff_right₀ dp).mp
    nlinarith only [step,small']
  have comp : perturbations y t = B \ A := by ext h; simp [perturbations,A,B,not_le]
  rw [comp]
  have tot := measureReal_inter_add_sdiff (μ:=volume) (s:=B) ma (isCompact_closedBall _ _).measure_ne_top
  linarith

theorem perturbations_fit {t : ℝ} (hd : 0<d) (small : t^2 ≤ (d:ℝ)⁻¹)
    (y : Fin d → Space d) (hy : ∀ i, ‖y i‖≤1) {h : Space d} (hh : h ∈ perturbations y t)
    (i : Fin d) : ‖y i-h‖ ≤ 1+2/(d:ℝ) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have nonneg := inv_pos.mpr dp
  have hn : ‖h‖ ≤ t := by simpa using hh.1
  have comp := Finset.single_le_sum (f:=fun j : Fin d => ⟪y j,h⟫^4)
    (fun j _ => by positivity) (Finset.mem_univ i)
  have lt : |⟪y i,h⟫| < (d:ℝ)⁻¹ := by
    apply lt_of_not_ge; intro rev
    have up := pow_le_pow_left₀ nonneg.le rev 4
    rw [show |⟪y i,h⟫|^4 = ⟪y i,h⟫^4 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul,sq_abs]] at up
    exact hh.2.not_ge (up.trans comp)
  have hsq := (mul_self_le_mul_self (norm_nonneg _) hn).trans (by simpa [sq] using small)
  have yy := mul_self_le_mul_self (norm_nonneg _) (hy i)
  have sq := norm_sub_sq_real (y i) h
  have lower := (abs_lt.mp lt).1
  rw [div_eq_mul_inv]
  nlinarith [norm_nonneg (y i-h),sq_nonneg ((d:ℝ)⁻¹)]
end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288
open scoped RealInnerProductSpace ENNReal
namespace Darts.Support
variable {d : ℕ}

def joint (d : ℕ) (r : ℝ) : Set ((Fin d → Space d) × Space d) :=
  {p | p.2 ∈ closedBall 0 2 ∧ ∀ i, dist (p.1 i) p.2 ≤ r}

theorem joint_meas (d : ℕ) (r : ℝ) : MeasurableSet (joint d r) := by
  simp only [joint,ofPred_and,ofPred_forall]
  exact (measurable_snd isClosed_closedBall.measurableSet).inter (MeasurableSet.iInter fun i =>
    measurableSet_le (((measurable_pi_apply i).comp measurable_fst).dist measurable_snd) measurable_const)

theorem joint_volume (d : ℕ) (r : ℝ) :
    (volume.prod volume) (joint d r) = volume (closedBall (0:Space d) r)^d * volume (closedBall (0:Space d) 2) := by
  classical
  let B := closedBall (0:Space d) 2
  have fiber (c : Space d) : volume ((fun x => (x,c)) ⁻¹' joint d r) =
      B.indicator (fun _ => volume (closedBall (0:Space d) r)^d) c := by
    by_cases hc : c∈B
    · rw [indicator_of_mem hc]
      have sets : (fun x => (x,c)) ⁻¹' joint d r = Set.univ.pi (fun _ : Fin d => closedBall c r) := by
        ext x;simpa [joint,Set.mem_pi,B] using (and_iff_right hc : (c∈B ∧ ∀ i, dist (x i) c ≤ r) ↔ _)
      simp [sets,volume_pi_pi,Measure.addHaar_closedBall_center]
    · rw [indicator_of_notMem hc]
      have sets : (fun x => (x,c)) ⁻¹' joint d r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr;intro x hx;exact hc hx.1
      simp [sets]
  rw [Measure.prod_apply_symm (joint_meas _ _)]
  simp_rw [fiber]
  exact lintegral_indicator_const isClosed_closedBall.measurableSet _

theorem core_volume_bound {d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (hs : t^2 ≤ (d:ℝ)⁻¹) (h4 : 6*(d:ℝ)^3*t^4 ≤ 1) :
    volume (closedBall (0:Space d) t) * coreMass d d (axisSum d) (closedBall 0 1) ≤
      2 * (volume (closedBall (0:Space d) (1+2/(d:ℝ))))^d * volume (closedBall (0:Space d) 2) := by
  classical
  let B := closedBall (0:Space d) t
  let C := core (ι:=Fin d) (axisSum d) (closedBall 0 1)
  let J := joint d (1+2/(d:ℝ))
  have jm : MeasurableSet J := joint_meas .. 
  have cm : MeasurableSet C := event_measurable _ (axis_ne hd) isClosed_closedBall.measurableSet _
  have bound (x : Fin d → Space d) (hx : x∈C) : volume B ≤ 2*volume (Prod.mk x ⁻¹' J) := by
    let c := center (axisSum d) x Finset.univ
    let y := fun i => x i-c
    obtain ⟨base,inside⟩ := mem_core.mp hx
    have cy : ‖c‖ ≤ 1 := by simpa [c] using inside
    have hy (i) : ‖y i‖ ≤ 1 := by simpa [y,c,dist_eq_norm,norm_sub_rev] using mem_cells.mp base.1.1 i (Finset.mem_univ _)
    have sub : perturbations y t ⊆ (fun h => h+c) ⁻¹' (Prod.mk x ⁻¹' J) := by
      intro h hh
      refine ⟨?_,?_⟩
      · change h+c ∈ closedBall (0:Space d) 2
        have hn : ‖h‖ ≤ t := by simpa using hh.1
        simpa using (show ‖h+c‖≤2 by linarith [norm_add_le h c])
      · intro i
        change ‖x i-(h+c)‖ ≤ _
        rw [show x i-(h+c) = y i-h by dsimp [y];abel]
        exact perturbations_fit hd hs y hy hh _
    have sm : MeasurableSet (Prod.mk x ⁻¹' J) := (measurable_const.prodMk measurable_id) jm
    have incl := measure_mono (μ:=volume) sub
    rw [(measurePreserving_add_right (volume : Measure (Space d)) c).measure_preimage sm.nullMeasurableSet] at incl
    have finite : volume (perturbations y t) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono (s:=perturbations y t) inter_subset_left)
    have realbound := perturbations_mass hd ht h4 y hy
    have en : volume B ≤ 2*volume (perturbations y t) := by
      apply (ENNReal.toReal_le_toReal (isCompact_closedBall _ _).measure_ne_top (ENNReal.mul_ne_top (by simp) finite)).mp
      simpa only [B,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using realbound
    exact en.trans (mul_le_mul_right incl 2)
  calc
    _ = ∫⁻ x, C.indicator (fun _ => volume B) x := (lintegral_indicator_const cm _).symm
    _ ≤ ∫⁻ x, 2 * volume (Prod.mk x ⁻¹' J) := by
      apply lintegral_mono;intro x; by_cases hx : x∈C
      · simpa [hx] using bound x hx
      · simp [hx]
    _ = 2*((volume.prod volume) J) := by rw [lintegral_const_mul' _ _ (by simp),Measure.prod_apply jm]
    _ = _ := by rw [show J = joint d (1+2/(d:ℝ)) from rfl,joint_volume];ring
end Darts.Support
end


section
open Set Metric MeasureTheory OMA.S_mo_235288 Filter Topology Real
open scoped ENNReal
namespace Darts.Support

theorem scale_bound {d : ℕ} (hd : 0<d) {t : ℝ} (tp : 0<t) (ht1 : t≤1)
    (hs : t^2 ≤ (d:ℝ)⁻¹) (h4 : 6*(d:ℝ)^3*t^4 ≤ 1) :
    asymp d * (d.factorial:ℝ) * t^d ≤ 2*(2*(1+2/(d:ℝ))^d)^d := by
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have rpos : 0≤1+2/(d:ℝ) := by positivity
  have h := core_volume_bound hd tp.le ht1 hs h4
  have finite : 2 * volume (closedBall (0:Space d) (1+2/(d:ℝ)))^d * volume (closedBall (0:Space d) 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (isCompact_closedBall _ _).measure_ne_top)) (isCompact_closedBall _ _).measure_ne_top
  have hr := ENNReal.toReal_mono finite h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    measure_ball_formula hd _ tp.le,measure_ball_formula hd _ rpos,
    measure_ball_formula hd _ (by norm_num : (0:ℝ)≤2),mul_pow] at hr
  have kp := kappa_pos d
  rw [asymp,div_mul_cancel₀ _ (by positivity),coeff]
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos kp d),mul_pow]
  apply (mul_le_mul_iff_left₀ kp).mp
  nlinarith only [hr]

theorem dilation_bound {d : ℕ} (hd : 0<d) : (1+2/(d:ℝ))^d ≤ 9 := by
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have h := Real.add_one_le_exp (2/(d:ℝ))
  have bound := pow_le_pow_left₀ (show 0≤2/(d:ℝ)+1 by positivity) h d
  rw [←Real.exp_nat_mul,show (d:ℝ)*(2/d)=2 by field_simp] at bound
  have e2 : exp 2 < 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_three]
  simpa only [add_comm (2/(d:ℝ))] using bound.trans e2.le

theorem factorial_bound {d : ℕ} (hd : 0<d) : ((d:ℝ)/3)^d ≤ (d.factorial:ℝ) := by
  have dp : 1≤(d:ℝ) := by exact_mod_cast hd
  have mul3 : (d:ℝ)/3 ≤ d/exp 1 := div_le_div_of_nonneg_left (by positivity) (exp_pos _) exp_one_lt_three.le
  have hpi := Real.pi_gt_three
  have large : 1 ≤ Real.sqrt (2*π*d) := Real.one_le_sqrt.mpr (by nlinarith [Real.pi_gt_three,mul_nonneg (by linarith : 0≤π-3) (by linarith : 0≤(d:ℝ)-1)])
  exact (pow_le_pow_left₀ (by positivity) mul3 _).trans ((le_mul_of_one_le_left (by positivity) large).trans (Stirling.le_factorial_stirling d))

theorem decay : Tendsto asymp atTop (𝓝 0) := by
  have zero := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2:ℝ)
  rw [mul_zero] at zero
  apply squeeze_zero' _ _ zero
  · filter_upwards [eventually_ge_atTop 1] with d hd using (asymp_pos hd).le
  filter_upwards [eventually_ge_atTop (6*128^4)] with d hd
  have dnat : 0<d := by omega
  have large : (6:ℝ)*128^4 ≤ d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by exact_mod_cast dnat
  let t := 128/(d:ℝ)
  have tp : 0<t := by dsimp [t];positivity
  have ht1 : t≤1 := (div_le_one dp).mpr (by linarith)
  have hs : t^2 ≤ (d:ℝ)⁻¹ := by dsimp [t]; field_simp; nlinarith
  have h4 : 6*(d:ℝ)^3*t^4 ≤ 1 := by dsimp [t];field_simp; nlinarith [mul_le_mul_of_nonneg_right large (pow_nonneg dp.le 3)]
  have h := scale_bound dnat tp ht1 hs h4
  have ap := (asymp_pos dnat).le
  have factor := factorial_bound dnat
  have cap := dilation_bound dnat
  have le : asymp d*(128/3)^d ≤ 2*(18:ℝ)^d := calc
    _ = asymp d*(((d:ℝ)/3)^d*t^d) := by rw [←mul_pow]; congr 2;dsimp [t];field_simp
    _ ≤ asymp d*(d.factorial:ℝ)*t^d := by
      rw [←mul_assoc];gcongr
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num))
  apply (mul_le_mul_iff_left₀ (show 0<(128/3:ℝ)^d by positivity)).mp
  apply le.trans
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

end Darts.Support
end

theorem OMA.solution : type_of% @OMA.S_mo_235288.main := by
  exact ⟨Darts.Support.asymp,fun d hd => ⟨Darts.Support.asymp_pos hd,fun r hr =>
    Darts.ratio_limit hd (Darts.Support.fixed_limit hd) r hr⟩,Darts.Support.decay⟩
