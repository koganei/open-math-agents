import OMAStatements.S_mo_195198
import Mathlib

-- Credit: @koganei, @seionwon
-- Source: https://mathoverflow.net/questions/195198

/-!
A local companion for the jump-law question. The first-exit event and
product law are exactly the upstream ones. The original existence question
remains open. The module OMA.IntervalWalk is the prior first-step proof
by @seionwon (blob 71f53562daf7e1b6f40c32dc234e998a3c43ae95).
The reflection-invariant error estimate and its unrestricted support-width
corollary are proved here. See the accompanying note for the four-barrier
certificate, which is checked separately using exact integer arithmetic.
-/

/-!
# First exits of an integer-valued random walk

Split the infinite product of independent increments into its first coordinate
and the whole tail. This gives a finite Dirichlet equation at every interior point.
-/
namespace OMA.IntervalWalk
open MeasureTheory Set
open scoped ENNReal BigOperators

abbrev Path := ℕ → ℤ
noncomputable def law (p : PMF ℤ) : Measure Path :=
  Measure.infinitePi fun _ : ℕ => p.toMeasure
instance (p : PMF ℤ) : IsProbabilityMeasure (law p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def prepend (z : ℤ × Path) : Path
  | 0 => z.1
  | i+1 => z.2 i

theorem measurable_prepend : Measurable prepend := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

def tailFin (s : Finset ℕ) := (s.erase 0).image Nat.pred
@[simp] theorem mem_tailFin (i : ℕ) (s : Finset ℕ) : i ∈ tailFin s ↔ i+1 ∈ s := by
  simp only [tailFin,Finset.mem_image,Finset.mem_erase,ne_eq]
  constructor
  · rintro ⟨j,⟨hj,hs⟩,he⟩
    cases j with
    | zero => exact False.elim (hj rfl)
    | succ j => change j=i at he; simpa [he] using hs
  · intro hi
    exact ⟨i+1,⟨by omega,hi⟩,rfl⟩

private def succEmb : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
theorem map_tailFin (s : Finset ℕ) : (tailFin s).map succEmb=s.erase 0 := by
  ext i
  cases i with
  | zero => simp [succEmb]
  | succ i => simp [succEmb]

theorem preimage_cylinder (s : Finset ℕ) (t : ℕ → Set ℤ) :
    prepend ⁻¹' (Set.pi (s : Set ℕ) t) =
    (if 0∈s then t 0 else Set.univ) ×ˢ
      Set.pi (tailFin s : Set ℕ) (fun i => t (i+1)) := by
  ext z
  simp only [mem_preimage,mem_pi,Finset.mem_coe,mem_prod,mem_tailFin]
  constructor
  · intro h
    refine ⟨?_,fun i hi => h (i+1) hi⟩
    split_ifs with hz
    · exact h 0 hz
    · trivial
  · rintro ⟨h,g⟩ i hi
    cases i with
    | zero => simpa [hi,prepend] using h
    | succ i => exact g i hi

theorem map_prepend (p : PMF ℤ) : (p.toMeasure.prod (law p)).map prepend=law p := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply measurable_prepend (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
      preimage_cylinder,Measure.prod_prod]
  change _ * Measure.infinitePi (fun _ : ℕ => p.toMeasure)
    (Set.pi (tailFin s : Set ℕ) (fun i => t (i+1))) = _
  rw [Measure.infinitePi_pi _ (fun i _ => ht (i+1))]
  have hprod : (∏ i ∈ tailFin s, p.toMeasure (t (i+1))) =
      ∏ i ∈ s.erase 0, p.toMeasure (t i) := by
    rw [←map_tailFin,Finset.prod_map]; rfl
  rw [hprod]
  split_ifs with h
  · exact Finset.mul_prod_erase s (fun i => p.toMeasure (t i)) h
  · simp [Finset.erase_eq_of_notMem h]

def pos (w : Path) (t : ℕ) := ∑ i ∈ Finset.range t, w i
@[simp] theorem pos_zero (w : Path) : pos w 0=0 := by simp [pos]
theorem pos_prepend (z : ℤ × Path) (t : ℕ) :
    pos (prepend z) (t+1)=z.1+pos z.2 t := by
  rw [pos,Finset.sum_range_succ']; change _+z.1=_
  exact add_comm _ _

/-- A first exit at the signed side, permitting either boundary to be overshot. -/
def event (n : ℕ) (side x : ℤ) : Set Path :=
  {w | ∃ t : ℕ, (n : ℤ) ≤ side*(x+pos w t) ∧
    ∀ k<t, (x+pos w k).natAbs<n}

theorem measurable_pos (t : ℕ) : Measurable (fun w : Path => pos w t) := by
  unfold pos; fun_prop

theorem measurable_event (n : ℕ) (s x : ℤ) : MeasurableSet (event n s x) := by
  change MeasurableSet {w : Path | ∃ t : ℕ, _}
  simp only [ofPred_exists,ofPred_and,ofPred_forall]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (measurable_const.mul (measurable_const.add (measurable_pos _)))
  · apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    apply measurableSet_lt _ measurable_const
    exact (measurable_of_countable Int.natAbs).comp (measurable_const.add (measurable_pos _))

theorem prep_mem {n : ℕ} {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x < n) (z : ℤ × Path) :
    prepend z ∈ event n s x ↔ z.2 ∈ event n s (x+z.1) := by
  constructor
  · rintro ⟨t,he,hb⟩
    cases t with
    | zero => simp at he; omega
    | succ t =>
      refine ⟨t,?_,?_⟩
      · simpa [pos_prepend,add_assoc] using he
      · intro k hk
        simpa [pos_prepend,add_assoc] using hb (k+1) (by omega)
  · rintro ⟨t,he,hb⟩
    refine ⟨t+1,?_,?_⟩
    · simpa [pos_prepend,add_assoc] using he
    · intro k hk
      cases k with
      | zero => simpa using hx
      | succ k => simpa [pos_prepend,add_assoc] using hb k (by omega)


noncomputable def prob (p : PMF ℤ) (n : ℕ) (s x : ℤ) : ℝ≥0∞ :=
  law p (event n s x)

theorem prob_step {n : ℕ} (p : PMF ℤ) {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x<n) :
    prob p n s x = ∑' j : ℤ, p j * prob p n s (x+j) := by
  have he := measurable_event n s x
  change law p (event n s x) = _
  rw [←map_prepend p,Measure.map_apply measurable_prepend he,
    Measure.prod_apply (he.preimage measurable_prepend)]
  simp_rw [show ∀ j : ℤ, (fun w : Path => (j,w)) ⁻¹' (prepend ⁻¹' event n s x) =
      event n s (x+j) from fun j => Set.ext fun w => prep_mem hx hx' (j,w)]
  rw [lintegral_countable']
  apply tsum_congr
  intro j
  rw [p.toMeasure_apply_singleton j (measurableSet_singleton _),mul_comm]
  rfl

noncomputable def band (a b : ℕ) : Finset ℤ := Finset.Icc (-(a : ℤ)) (b : ℤ)
theorem outside_support {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {j : ℤ} (hj : j ∉ band a b) : p j=0 := by
  by_contra hn
  exact hj (Finset.mem_Icc.mpr (hp hn))

theorem band_total {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b) :
    ∑ j ∈ band a b, (p j).toReal = 1 := by
  have h : ∑ j ∈ band a b, p j = 1 := by
    rw [←p.tsum_coe]
    exact (tsum_eq_sum fun j hj => outside_support hp hj).symm
  have hh := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_sum (fun j _ => p.apply_ne_top j)] using hh

theorem prob_ne_top (p : PMF ℤ) (n : ℕ) (s x : ℤ) : prob p n s x ≠ ∞ :=
  measure_ne_top _ _

theorem real_step {n a b : ℕ} {p : PMF ℤ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {s x : ℤ} (hx : x.natAbs<n) (hx' : s*x<n) :
    (prob p n s x).toReal = ∑ j ∈ band a b, (p j).toReal * (prob p n s (x+j)).toReal := by
  rw [prob_step p hx hx',tsum_eq_sum (s := band a b) (fun j hj => by
    simp only [outside_support hp hj,zero_mul])]
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (p.apply_ne_top j) (prob_ne_top _ _ _ _))]
  simp only [ENNReal.toReal_mul]

theorem event_all {n : ℕ} {s x : ℤ} (ho : (n : ℤ) ≤ s * x) :
    event n s x=univ := by
  apply eq_univ_of_forall
  intro w
  refine ⟨0,by simpa using ho,?_⟩; omega

theorem event_empty {n : ℕ} {s x : ℤ} (ho : s*x<n) (hx : n≤x.natAbs) :
    event n s x=∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro w ⟨t,he,hb⟩
  cases t with
  | zero => simp at he; omega
  | succ t =>
    have := hb 0 (by omega)
    simp at this; omega

noncomputable def signed (p : PMF ℤ) (n : ℕ) (x : ℤ) : ℝ :=
  (prob p n 1 x).toReal - (prob p n (-1) x).toReal

theorem signed_left {n : ℕ} (hn : 0<n) (p : PMF ℤ) {x : ℤ} (hx : x≤-(n : ℤ)) :
    signed p n x = -1 := by
  have hx' : n≤x.natAbs := by omega
  simp only [signed,prob,event_empty (s := 1) (by omega : (1 : ℤ)*x<n) hx',
    event_all (s := -1) (by omega : (n : ℤ)≤(-1)*x),measure_univ,measure_empty,
    ENNReal.toReal_one,ENNReal.toReal_zero,zero_sub]

theorem signed_right {n : ℕ} (hn : 0<n) (p : PMF ℤ) {x : ℤ} (hx : (n : ℤ)≤x) :
    signed p n x = 1 := by
  have hx' : n≤x.natAbs := by omega
  simp only [signed,prob,event_empty (s := -1) (by omega : (-1 : ℤ)*x<n) hx',
    event_all (s := 1) (by omega : (n : ℤ)≤1*x),measure_univ,measure_empty,
    ENNReal.toReal_one,ENNReal.toReal_zero,sub_zero]

theorem signed_step {a b n : ℕ} {p : PMF ℤ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {x : ℤ} (hl : -(n : ℤ)<x) (hr : x<(n : ℤ)) :
    signed p n x=∑ j ∈ band a b, (p j).toReal*signed p n (x+j) := by
  have hx : x.natAbs<n := by omega
  simp only [signed,mul_sub,Finset.sum_sub_distrib]
  rw [real_step hp hx (by omega : (1 : ℤ)*x<n),real_step hp hx (by omega : (-1 : ℤ)*x<n)]

end OMA.IntervalWalk

namespace ExitCert
open Matrix Finset

lemma pivot {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ).det := by
  let P : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    if i ≠ 0 ∧ j=0 then -A i 0/A 0 0 else if i=j then 1 else 0
  have small : P.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [P,Matrix.one_apply]
  have dp : P.det=1 := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [P, fun i : Fin n => (Fin.succ_ne_zero i).symm, show (Matrix.submatrix P Fin.succ Fin.succ).det=1 by rw [small,det_one]]
  have step (i : Fin n) (j : Fin (n+1)) :
      (P*A) i.succ j = A i.succ j - A i.succ 0/A 0 0 * A 0 j := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [P,ite_mul]
    ring
  have first : (P*A) 0 0=A 0 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [P, fun i : Fin n => (Fin.succ_ne_zero i).symm]
  have zeros (i : Fin n) : (P*A) i.succ 0=0 := by rw [step,div_mul_cancel₀ _ h,sub_self]
  have sub : (P*A).submatrix Fin.succ Fin.succ=Matrix.of (fun i j : Fin n =>
      A i.succ j.succ-A i.succ 0/A 0 0*A 0 j.succ) := by ext i j;exact step i j.succ
  rw [←one_mul A.det,←dp,←Matrix.det_mul,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [first,zeros,sub]

/-- A row diagonally dominant Z-matrix has determinant between zero and the
product of its diagonal entries. Weak dominance and singular kernels are allowed. -/
theorem zdet (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) (rows : ∀ i, 0 ≤ ∑ j, A i j) :
    0 ≤ A.det ∧ A.det ≤ ∏ i, A i i := by
  have diag (i : Fin n) : 0 ≤ A i i := by
    apply (rows i).trans
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have s : ∑ j ∈ Finset.univ.erase i, A i j ≤ 0 :=
      sum_nonpos fun j hj => off i j (ne_of_mem_erase hj).symm
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hp : A 0 0=0
    · have r (j : Fin (n+1)) : A 0 j=0 := by
        have neg (j : Fin (n+1)) : A 0 j ≤ 0 := by
          rcases eq_or_ne 0 j with h|h
          · simpa [←h] using hp.le
          · exact off _ _ h
        apply le_antisymm (neg j)
        have t := rows 0
        rw [←sum_erase_add _ _ (mem_univ j)] at t
        have s := sum_nonpos (s:=univ.erase j) (fun j _ => neg j)
        linarith
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 r]
      exact ⟨le_rfl,prod_nonneg fun i _ => diag i⟩
    have pos := lt_of_le_of_ne (diag 0) (Ne.symm hp)
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      A i.succ j.succ-A i.succ 0/A 0 0*A 0 j.succ
    have neg (i : Fin n) : A i.succ 0 / A 0 0 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (off _ _ (Fin.succ_ne_zero i)) pos.le
    have smaller (i j : Fin n) : B i j ≤ A i.succ j.succ :=
      sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (neg i) (off _ _ (Fin.succ_ne_zero _).symm))
    have rest := ih B (fun i j h => (smaller i j).trans (off _ _ ((Fin.succ_injective _).ne h)))
      (fun i => by
        have s := rows i.succ
        have t := rows 0
        rw [Fin.sum_univ_succ] at s t
        have h := mul_nonpos_of_nonpos_of_nonneg (neg i) t
        rw [mul_add,div_mul_cancel₀ _ hp] at h
        change 0 ≤ ∑ j : Fin n, (A i.succ j.succ-A i.succ 0/A 0 0*A 0 j.succ)
        rw [sum_sub_distrib,←mul_sum]
        linarith)
    have bdiag (i : Fin n) : 0 ≤ B i i := by
      have h : -A i.succ 0 ≤ A i.succ i.succ := by
        have t := rows i.succ
        rw [Fin.sum_univ_succ,←sum_erase_add _ _ (mem_univ i)] at t
        have s := sum_nonpos (s:=univ.erase i) (fun j hj =>
          off i.succ j.succ ((Fin.succ_injective _).ne (ne_of_mem_erase hj).symm))
        linarith
      have t := rows 0
      rw [Fin.sum_univ_succ,←sum_erase_add _ _ (mem_univ i)] at t
      have s := sum_nonpos (s:=univ.erase i) (fun j _ => off 0 j.succ (Fin.succ_ne_zero j).symm)
      change 0 ≤ A i.succ i.succ-A i.succ 0/A 0 0*A 0 i.succ
      have e := mul_nonpos_of_nonpos_of_nonneg (neg i)
        (show 0≤A 0 0+A 0 i.succ by linarith)
      rw [mul_add,div_mul_cancel₀ _ hp] at e
      linarith
    rw [pivot A hp,Fin.prod_univ_succ]
    exact ⟨mul_nonneg pos.le (rest bdiag).1,mul_le_mul_of_nonneg_left
      ((rest bdiag).2.trans (prod_le_prod (fun i _ => bdiag i) (fun i _ => smaller i i))) pos.le⟩
end ExitCert

namespace ExitCert
open Matrix Finset
variable {n : ℕ}

lemma replace_solution (A : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (i : Fin n) :
    (A.updateCol i (A *ᵥ h)).det = A.det * h i := by
  rw [←Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

/-- The row mass may vanish. A bounded harmonic extension still exists,
even when there are closed communicating classes. -/
lemma harmonic_extension (v b : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (nn : ∀ i j, 0 ≤ Q i j) (mass : ∀ i, |b i|+∑ j, Q i j ≤ v i) :
    ∃ h : Fin n → ℝ, (∀ i, |h i| ≤ 1) ∧ (diagonal v - Q) *ᵥ h = b := by
  classical
  let B := Set.Icc (-1:ℝ) 1
  let _ : Fact ((-1:ℝ) ≤ 1) := ⟨by norm_num⟩
  let V (h : Fin n → B) (i : Fin n) := b i + ∑ j, Q i j * (h j).val
  have H (h : Fin n → B) (i : Fin n) : |V h i| ≤ v i := by
    apply (abs_add_le _ _).trans
    apply (add_le_add_right _ |b i|).trans (mass i)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (nn i j)]
    exact mul_le_of_le_one_right (nn i j) (abs_le.mpr (h j).2)
  have vp (i : Fin n) : 0≤v i := (add_nonneg (abs_nonneg _) (sum_nonneg fun j _ => nn i j)).trans (mass i)
  let T : (Fin n → B) →o (Fin n → B) :=
    { toFun := fun h i => ⟨V h i / v i, by
        apply abs_le.mp
        rcases eq_or_lt_of_le (vp i) with e | pos
        · simp [←e]
        · rw [abs_div,abs_of_pos pos,div_le_one pos]
          exact H h i⟩
      monotone' := by
        intro h h' le i
        change V h i / v i ≤ V h' i / v i
        exact div_le_div_of_nonneg_right (add_le_add_right (sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (show (h j).val ≤ (h' j).val from le j) (nn i j)) (b i)) (vp i) }
  let u := T.lfp
  refine ⟨fun i => (u i).val,fun i => abs_le.mpr (u i).2,?_⟩
  funext i
  have fixed : V u i / v i = (u i).val := congrArg (fun w : Fin n → B => (w i).val) T.map_lfp
  have eq : v i * (u i).val = V u i := by
    rcases eq_or_lt_of_le (vp i) with e | pos
    · rw [←e,zero_mul]
      exact (abs_nonpos_iff.mp ((H u i).trans_eq e.symm)).symm
    · linarith [(div_eq_iff pos.ne').mp fixed]
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  change v i * (u i).val - ∑ j, Q i j * (u j).val = b i
  dsimp [V] at eq
  linarith

lemma det_bound (v : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (nn : ∀ i j, 0≤Q i j) (mass : ∀ i, ∑ j, Q i j ≤ v i) :
    0 ≤ (diagonal v - Q).det ∧ (diagonal v - Q).det ≤ ∏ i, v i := by
  have h := zdet n (diagonal v-Q) (fun i j hij => by simp [hij,nn])
    (fun i => by simpa [sum_sub_distrib,Matrix.diagonal_apply,sub_nonneg] using mass i)
  refine ⟨h.1,h.2.trans (prod_le_prod ?_ ?_)⟩
  · intro i _
    have s := (single_le_sum (s:=univ) (f:=Q i) (fun j _ => nn i j) (mem_univ i)).trans (mass i)
    simpa using s
  · intro i _
    simp [nn]

lemma signed_det_bound (v b : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (nn : ∀ i j, 0≤Q i j) (mass : ∀ i, |b i|+∑ j, Q i j ≤ v i) (i : Fin n) :
    |((diagonal v - Q).updateCol i b).det| ≤ ∏ j, v j := by
  obtain ⟨h,hh,eq⟩ := harmonic_extension v b Q nn mass
  have D := det_bound v Q nn (fun j => (le_add_of_nonneg_left (abs_nonneg (b j))).trans (mass j))
  rw [←eq,replace_solution,abs_mul,abs_of_nonneg D.1]
  exact (mul_le_of_le_one_right D.1 (hh i)).trans D.2
end ExitCert

namespace ExitCert
open Matrix Finset

structure Row (n : ℕ) where
  v : ℝ
  b : ℝ
  q : Fin n → ℝ
  nn : ∀ j, 0≤q j
  mass : |b|+∑ j, q j ≤ v

variable {n : ℕ}
lemma Row.pos (a : Row n) : 0≤a.v :=
  (add_nonneg (abs_nonneg _) (sum_nonneg fun j _ => a.nn j)).trans a.mass

def Row.add (a b : Row n) : Row n where
  v := a.v+b.v
  b := a.b+b.b
  q := a.q+b.q
  nn j := add_nonneg (a.nn j) (b.nn j)
  mass := by
    simp only [Pi.add_apply,sum_add_distrib]
    linarith [a.mass,b.mass,abs_add_le a.b b.b]

noncomputable def matrix (r : Fin n → Row n) (center : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (diagonal (fun i => (r i).v) - Matrix.of fun i j => (r i).q j).updateCol center
    (fun i => (r i).b)

lemma matrix_apply (r : Fin n → Row n) (c i j : Fin n) :
    matrix r c i j = if j=c then (r i).b else (if i=j then (r i).v else 0) - (r i).q j := by
  simp [matrix,Matrix.updateCol_apply,Matrix.diagonal_apply]

theorem matrix_bound (r : Fin n → Row n) (c : Fin n) :
    |(matrix r c).det| ≤ ∏ i, (r i).v :=
  signed_det_bound _ _ _ (fun i => (r i).nn) (fun i => (r i).mass) c

/-- Uniform rowwise perturbation by additional nonnegative transition mass.
At a signed exit row, the centre-column replacement represents the reward. -/
theorem perturb (a b : Fin n → Row n) (c : Fin n) {S E : ℝ} (hp : 0≤S) (_ep : 0≤E)
    (sa : ∀ i, (a i).v + (b i).v ≤ S) (eb : ∀ i, (b i).v ≤ E) :
    |(matrix (fun i => (a i).add (b i)) c).det-(matrix a c).det| ≤ (n:ℝ)*E*S^(n-1) := by
  classical
  let r (s : Finset (Fin n)) (i : Fin n) := if i∈s then (a i).add (b i) else a i
  let D (s : Finset (Fin n)) := (matrix (r s) c).det
  have change (s : Finset (Fin n)) (j : Fin n) (hj : j∉s) :
      |D (insert j s)-D s| ≤ E*S^(n-1) := by
    let rr (i : Fin n) := if i=j then b i else r s i
    have ident : matrix (r (insert j s)) c =
        (matrix (r s) c).updateRow j ((matrix (r s) c) j + (matrix rr c) j) := by
      ext i k
      by_cases ij : i=j
      · subst i
        rw [Matrix.updateRow_self,Pi.add_apply,matrix_apply,matrix_apply,matrix_apply]
        simp only [r,rr,mem_insert_self,if_true,if_neg hj,if_pos rfl]
        by_cases kc : k=c <;> by_cases jk : j=k <;> simp [kc,jk,Row.add] <;> ring
      · rw [Matrix.updateRow_ne ij,matrix_apply,matrix_apply]
        simp [r,ij]
    have ident' : (matrix (r s) c).updateRow j ((matrix rr c) j) = matrix rr c := by
      ext i k
      by_cases h : j=i
      · subst i; simp
      · rw [Matrix.updateRow_ne (Ne.symm h),matrix_apply,matrix_apply]
        simp [rr,Ne.symm h]
    unfold D
    rw [ident,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,ident',add_sub_cancel_left]
    apply (matrix_bound rr c).trans
    rw [←prod_erase_mul univ _ (mem_univ j)]
    have bound (i : Fin n) (h : i ∈ univ.erase j) : (rr i).v ≤ S := by
      have ne := ne_of_mem_erase h
      unfold rr r
      split_ifs with t t
      · contradiction
      · exact sa i
      · exact (le_add_of_nonneg_right (b i).pos).trans (sa i)
    have prod := prod_le_prod (fun i _ => (rr i).pos) bound
    simp only [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at prod
    have vj : (rr j).v ≤ E := by simpa [rr] using eb j
    rw [mul_comm E]
    exact mul_le_mul prod vj (rr j).pos (pow_nonneg hp _)
  have bound (s : Finset (Fin n)) : |D s-D ∅| ≤ (s.card:ℝ)*E*S^(n-1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [show D (insert j s)-D ∅ = (D (insert j s)-D s)+(D s-D ∅) by ring]
      apply (abs_add_le _ _).trans
      apply (add_le_add (change s j hj) ih).trans
      rw [card_insert_of_notMem hj,Nat.cast_add_one]
      exact le_of_eq (by ring)
  simpa [D,r] using bound univ
end ExitCert

namespace ExitCert
open Matrix Finset
variable {n : ℕ} {ι : Type*}

def hit (d : Fin n ⊕ Bool) (j : Fin n) : ℝ :=
  match d with
  | .inl k => if j=k then 1 else 0
  | .inr _ => 0

def pay (d : Fin n ⊕ Bool) : ℝ :=
  match d with
  | .inl _ => 0
  | .inr s => if s then 1 else -1

def value (h : Fin n → ℝ) (d : Fin n ⊕ Bool) : ℝ := Sum.elim h (fun s => if s then 1 else -1) d

lemma hit_nn (d : Fin n ⊕ Bool) (j : Fin n) : 0≤ hit d j := by
  cases d with
  | inl k => simp [hit]; split <;> norm_num
  | inr s => simp [hit]

lemma action_total (d : Fin n ⊕ Bool) : |pay d| + ∑ j, hit d j = 1 := by
  cases d with
  | inl k => simp [pay,hit]
  | inr s => cases s <;> simp [pay,hit]

lemma value_eq (h : Fin n → ℝ) (d : Fin n ⊕ Bool) :
    value h d = pay d + ∑ j, hit d j*h j := by
  cases d with
  | inl k => simp [value,pay,hit,ite_mul]
  | inr s => cases s <;> simp [value,pay,hit]

noncomputable def mix (s : Finset ι) (w : ι → ℝ) (pos : ∀ t∈s, 0≤w t)
    (d : ι → Fin n ⊕ Bool) : Row n where
  v := ∑ t∈s, w t
  b := ∑ t∈s, w t * pay (d t)
  q j := ∑ t∈s, w t * hit (d t) j
  nn j := sum_nonneg fun t ht => mul_nonneg (pos t ht) (hit_nn _ _)
  mass := by
    rw [sum_comm]
    apply (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _).trans
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro t ht
    rw [abs_mul,abs_of_nonneg (pos t ht),←mul_sum,←mul_add,action_total,mul_one]

lemma mix_action (s : Finset ι) (w : ι → ℝ) (pos : ∀ t∈s, 0≤w t)
    (d : ι → Fin n ⊕ Bool) (h : Fin n → ℝ) :
    ∑ t∈s, w t * value h (d t) = (mix s w pos d).b + ∑ j, (mix s w pos d).q j*h j := by
  simp only [value_eq,mul_add,sum_add_distrib,mix]
  congr 1
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma mix_harmonic (s : Finset ι) (w : ι → ℝ) (pos : ∀ t∈s, 0≤w t)
    (ds : Fin n → ι → Fin n ⊕ Bool) (h : Fin n → ℝ)
    (hh : ∀ i, (∑ t∈s, w t)*h i = ∑ t∈s, w t * value h (ds i t)) (c : Fin n) :
    (matrix (fun i => mix s w pos (ds i)) c).det =
      (diagonal (fun _ : Fin n => ∑ t∈s, w t) - Matrix.of fun i j =>
        (mix s w pos (ds i)).q j).det * h c := by
  let A := diagonal (fun _ : Fin n => ∑ t∈s, w t) - Matrix.of (fun i j => (mix s w pos (ds i)).q j)
  have e : A *ᵥ h = fun i => (mix s w pos (ds i)).b := by
    funext i
    simp only [A,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal]
    have eq := hh i
    rw [mix_action s w pos] at eq
    change (∑ t∈s, w t)*h i - ∑ j, (mix s w pos (ds i)).q j*h j = _
    linarith
  change (A.updateCol c _).det = A.det * h c
  rw [←e,replace_solution]

lemma mix_add (s : Finset ι) (w u : ι → ℝ) (wp : ∀ t∈s, 0≤w t) (up : ∀ t∈s, 0≤u t)
    (d : ι → Fin n ⊕ Bool) :
    mix s (w+u) (fun t ht => add_nonneg (wp t ht) (up t ht)) d =
      (mix s w wp d).add (mix s u up d) := by
  simp only [mix,Row.add,Pi.add_apply,add_mul,sum_add_distrib]
  rfl

end ExitCert

namespace ExitCert
open Matrix Finset OMA.IntervalWalk
abbrev Inside (r : ℕ) := Fin (2*r+1)

def loc {r : ℕ} (i : Inside r) : ℤ := (i.val:ℤ)-r

def middle (r : ℕ) : Inside r := ⟨r,by omega⟩

def destination (r : ℕ) (z : ℤ) : Inside r ⊕ Bool :=
  if hl : z < -(r:ℤ) then Sum.inr false
  else if hr : (r:ℤ) < z then Sum.inr true
  else Sum.inl ⟨(z+r).toNat,by omega⟩

lemma value_destination (r : ℕ) (p : PMF ℤ) (z : ℤ) :
    value (fun i => signed p (r+1) (loc i)) (destination r z) = signed p (r+1) z := by
  unfold destination
  split_ifs with hl hr
  · exact (signed_left (by omega) p (by omega)).symm
  · exact (signed_right (by omega) p (by omega)).symm
  · change signed p _ ((↑(z+r).toNat : ℤ)-r) = _
    congr 1
    omega

def move (r : ℕ) (i : Inside r) (j : ℤ) := destination r (loc i+j)

noncomputable def dirNum (r : ℕ) (s : Finset ℤ) (w : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t) :=
  (matrix (fun i => mix s w wp (move r i)) (middle r)).det

/-- The signed Cramer numerator for the actual product-law exit event.
No assumption that the increment distribution is irreducible is necessary. -/
theorem numerator_eq (r a b : ℕ) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(a:ℤ)) b) :
    ∃ d : ℝ, 0≤d ∧ d≤1 ∧
      dirNum r (band a b) (fun t => (p t).toReal) (fun _ _ => ENNReal.toReal_nonneg) =
        d*signed p (r+1) 0 := by
  let s := band a b
  let w := fun t => (p t).toReal
  have wp : ∀ t∈s, 0≤w t := fun _ _ => ENNReal.toReal_nonneg
  let h := fun i : Inside r => signed p (r+1) (loc i)
  have wt : ∑ t∈s, w t = 1 := band_total hp
  have eq (i : Inside r) : (∑ t∈s, w t)*h i = ∑ t∈s, w t*value h (move r i t) := by
    simp only [h,move,value_destination,wt,one_mul]
    apply signed_step hp <;> unfold loc <;> have := i.isLt <;> omega
  have hdet := mix_harmonic s w wp (move r) h eq (middle r)
  let Q := Matrix.of (fun i j => (mix s w wp (move r i)).q j)
  have B := det_bound (fun _ : Inside r => ∑ t∈s, w t) Q
    (fun i => (mix s w wp (move r i)).nn) (fun i =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (mix s w wp (move r i)).mass)
  refine ⟨_,B.1,?_,?_⟩
  · simpa [wt] using B.2
  · simpa only [dirNum,h,loc,middle,sub_self,Q] using hdet

theorem numerator_enlarge (r a b : ℕ) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(a:ℤ)) b)
    (u : ℤ → ℝ) (up : ∀ t∈band a b, 0≤u t) :
    let E := ∑ t∈band a b, u t
    |dirNum r (band a b) ((fun t => (p t).toReal)+u)
      (fun t ht => add_nonneg ENNReal.toReal_nonneg (up t ht))| ≤
      |signed p (r+1) 0| + ((2*r+1:ℕ):ℝ)*E*(1+E)^(2*r) := by
  let s := band a b
  let w := fun t => (p t).toReal
  have wp : ∀ t∈s, 0≤w t := fun _ _ => ENNReal.toReal_nonneg
  let E := ∑ t∈s, u t
  have ep : 0≤E := sum_nonneg up
  let aa := fun i => mix s w wp (move r i)
  let bb := fun i => mix s u up (move r i)
  have wt : ∑ t∈s, w t = 1 := band_total hp
  have bb' := perturb aa bb (middle r) (S:=1+E) (E:=E) (by linarith) ep
    (fun _ => by simp [aa,bb,mix,wt,E]) (fun _ => le_rfl)
  obtain ⟨d,dp,do_,de⟩ := numerator_eq r a b p hp
  have ab : |(matrix aa (middle r)).det| ≤ |signed p (r+1) 0| := by
    change |dirNum r s w wp| ≤ _
    rw [de,abs_mul,abs_of_nonneg dp]
    simpa using mul_le_mul_of_nonneg_right do_ (abs_nonneg (signed p (r+1) 0))
  dsimp only
  change |(matrix (fun i => mix s (w+u) _ (move r i)) _).det| ≤ _
  simp_rw [mix_add s w u wp up]
  let D := (matrix (fun i => (aa i).add (bb i)) (middle r)).det
  let D0 := (matrix aa (middle r)).det
  change |D| ≤ _
  rw [show D=(D-D0)+D0 by ring]
  have := abs_add_le (D-D0) D0
  simp only [Nat.add_sub_cancel] at bb'
  linarith

end ExitCert

namespace ExitCert
open Matrix Finset OMA.IntervalWalk

def flag (k j : ℤ) : ℝ := if j=k then 1 else 0
def side (k : ℕ) (j : ℤ) : ℝ :=
  (if (k:ℤ)≤j then 1 else 0) - (if j≤-(k:ℤ) then 1 else 0)

noncomputable def atom (r : ℕ) (j : ℤ) (i k : Inside r) : ℝ :=
  if k=middle r then pay (move r i j)
  else (if i=k then 1 else 0) - hit (move r i j) k

lemma entry_sum (r : ℕ) (s : Finset ℤ) (w : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t) (i k : Inside r) :
    matrix (fun i => mix s w wp (move r i)) (middle r) i k = ∑ j∈s, w j * atom r j i k := by
  rw [matrix_apply]
  by_cases h : k=middle r
  · simp [atom,h,mix]
  · by_cases e : i=k <;> simp [atom,h,e,mix,mul_sub,sum_sub_distrib]

lemma atom_one (j : ℤ) (i k : Inside 0) : atom 0 j i k = side 1 j := by
  fin_cases i; fin_cases k
  rcases lt_trichotomy j 0 with hj|rfl|hj <;>
    simp [atom,middle,move,loc,destination,pay,side, *] <;> (try split_ifs) <;> first | omega | norm_num

def small (s a b c d ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s, ρ-a-b, -b; -c, ρ-a+c, -a; -d, ρ+c+d, s]

lemma atom_two (j : ℤ) : (Matrix.of (atom 1 j)) =
    small (1-flag 0 j) (flag 1 j) (flag 2 j) (flag (-1) j) (flag (-2) j) (side 1 j) := by
  rcases (show j≤ -3 ∨ j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ 3≤j by omega)
    with hj|rfl|rfl|rfl|rfl|rfl|hj
  all_goals ext i k; fin_cases i <;> fin_cases k
  all_goals norm_num [atom,middle,move,loc,destination,pay,hit,small,flag,side,Matrix.of_apply]
  all_goals (try split_ifs) <;> first | omega | rfl | contradiction | norm_num

noncomputable def weight (s : Finset ℤ) (w f : ℤ → ℝ) := ∑ j∈s, w j*f j

lemma two_matrix (s : Finset ℤ) (w : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t) :
    matrix (fun i => mix s w wp (move 1 i)) (middle 1) =
      small ((∑ j∈s, w j) - weight s w (flag 0)) (weight s w (flag 1)) (weight s w (flag 2))
        (weight s w (flag (-1))) (weight s w (flag (-2))) (weight s w (side 1)) := by
  ext i k
  rw [entry_sum]
  have h (j : ℤ) : atom 1 j i k = _ := congrFun (congrFun (atom_two j) i) k
  simp_rw [h]
  fin_cases i <;> fin_cases k <;> simp [small,weight,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

def cubic (a b c d ρ : ℝ) :=
  -(a-c)*(1-d*(1-a-c)) + c*(1-c)*(d-b) + ρ*(1+a+c+a*d+b*c-b*d)

lemma det_two (a b c d ρ : ℝ) : (small 1 a b c d ρ).det = cubic a b c d ρ := by
  rw [Matrix.det_fin_three]
  simp [small,cubic]
  ring

lemma cubic_reflect (a b c d ρ : ℝ) : cubic c d a b (-ρ) = -cubic a b c d ρ := by
  unfold cubic
  ring
end ExitCert

namespace ExitCert
open Finset OMA.IntervalWalk

lemma weighted_nonneg (s : Finset ℤ) (w f : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t) (fp : ∀ t, 0≤f t) :
    0≤weight s w f := sum_nonneg fun t ht => mul_nonneg (wp t ht) (fp t)

lemma endcaps (s : Finset ℤ) (w : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t) (wt : ∑ j∈s, w j=1) :
    2*(weight s w (flag 1)+weight s w (flag 2))≤1+weight s w (side 1) ∧
    2*(weight s w (flag (-1))+weight s w (flag (-2)))≤1-weight s w (side 1) := by
  have sides (j : ℤ) :
      2*(flag 1 j+flag 2 j)≤1+side 1 j ∧
      2*(flag (-1) j+flag (-2) j)≤1-side 1 j := by
    rcases (show j≤ -3 ∨ j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ 3≤j by omega)
      with hj|rfl|rfl|rfl|rfl|rfl|hj
    all_goals norm_num [flag,side]
    all_goals constructor <;> split_ifs <;> first | (exfalso; omega) | norm_num
  have h1 := sum_le_sum (s:=s) fun t (ht : t∈s) =>
    mul_le_mul_of_nonneg_left (sides t).1 (wp t ht)
  have h2 := sum_le_sum (s:=s) fun t (ht : t∈s) =>
    mul_le_mul_of_nonneg_left (sides t).2 (wp t ht)
  have e (j : ℤ) (x y : ℝ) : w j*(2*(x+y)) = 2*(w j*x+w j*y) := by ring
  simp only [e] at h1 h2
  simp only [←mul_sum,sum_add_distrib,mul_add,mul_sub,mul_one,sum_sub_distrib,wt] at h1 h2
  simpa only [weight,mul_add] using And.intro h1 h2

lemma tail_step (s : Finset ℤ) (w : ℤ → ℝ) (k : ℕ) (kp : 0<k) :
    weight s w (side (k+1)) = weight s w (side k) -
      (weight s w (flag k)-weight s w (flag (-(k:ℤ)))) := by
  unfold weight
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [←mul_sub,←mul_sub]
  congr 1
  unfold side flag
  split_ifs <;> first | omega | norm_num

def truncPos (M : ℕ) (f : ℕ → ℝ) := ∑ k∈Finset.Icc 3 M, max (f k) 0

lemma third_le (M : ℕ) (hM : 3≤M) (f : ℕ → ℝ) : f 3≤truncPos M f := by
  apply (le_max_left _ 0).trans
  exact single_le_sum (fun k _ => le_max_right (f k) 0) (mem_Icc.mpr ⟨le_rfl,hM⟩)

lemma weighted_flag (s : Finset ℤ) (w : ℤ → ℝ) (k : ℤ) :
    weight s w (flag k) = if k∈s then w k else 0 := by
  simp [weight,flag,mul_ite]

lemma measured (M : ℕ) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M) (hz : p 0=0) :
    let s := band M M
    let w := fun j => (p j).toReal
    let ρ := weight s w (side 1)
    |ρ|≤|signed p 1 0| ∧
    |cubic (weight s w (flag 1)) (weight s w (flag 2)) (weight s w (flag (-1)))
      (weight s w (flag (-2))) ρ| ≤ |signed p 2 0| := by
  let s := band M M
  let w := fun j => (p j).toReal
  have wp : ∀ t∈s, 0≤w t := fun _ _ => ENNReal.toReal_nonneg
  have ab (r : ℕ) : |dirNum r s w wp|≤|signed p (r+1) 0| := by
    obtain ⟨d,dp,do_,eq⟩ := numerator_eq r M M p hp
    change |dirNum r (band M M) (fun j => (p j).toReal) _|≤_
    rw [eq,abs_mul,abs_of_nonneg dp]
    simpa using mul_le_mul_of_nonneg_right do_ (abs_nonneg (signed p (r+1) 0))
  have h1 := ab 0
  have h2 := ab 1
  unfold dirNum at h1 h2
  let _ : Unique (Fin (2*0+1)) := inferInstanceAs (Unique (Fin 1))
  rw [Matrix.det_unique,entry_sum] at h1
  simp_rw [atom_one] at h1
  rw [two_matrix] at h2
  have h0 : weight s w (flag 0)=0 := by simp [weighted_flag,w,hz]
  have wt : ∑ j∈s, w j=1 := band_total hp
  rw [wt,h0,sub_zero,det_two] at h2
  exact ⟨h1,h2⟩

end ExitCert

namespace ExitCert
open Finset OMA.IntervalWalk

lemma indicator_count (M : ℕ) (j : ℤ) (hj : j≤(M:ℤ)) :
    ∑ k∈Icc 1 M, (if (k:ℤ)≤j then (1:ℝ) else 0) = (j.toNat:ℝ) := by
  rw [sum_boole]
  have e : (Icc 1 M).filter (fun k : ℕ => (k:ℤ)≤j) = Icc 1 j.toNat := by
    ext k
    simp only [mem_filter,mem_Icc]
    omega
  rw [e,Nat.card_Icc]
  simp

lemma tail_sum_mean (M : ℕ) (w : ℤ → ℝ) :
    (∑ k∈Icc 1 M, weight (band M M) w (side k)) = ∑ j∈band M M, w j*(j:ℝ) := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [←mul_sum]
  congr 1
  have hi := mem_Icc.mp hj
  unfold side
  rw [sum_sub_distrib,indicator_count M j hi.2]
  have h (k : ℕ) : (j≤-(k:ℤ)) ↔ (k:ℤ)≤ -j := by omega
  simp_rw [h,indicator_count M (-j) (by omega)]
  exact_mod_cast (show (j.toNat:ℤ)-((-j).toNat:ℤ)=j by omega)

lemma split_tail (M : ℕ) (hM : 3≤M) (g : ℕ → ℝ) :
    ∑ k∈Icc 1 M, g k = g 1+g 2+∑ k∈Icc 3 M, g k := by
  have e : Icc 1 M = insert 1 (insert 2 (Icc 3 M)) := by
    ext k; simp [mem_Icc];omega
  rw [e,sum_insert (by simp [mem_Icc]),sum_insert (by simp [mem_Icc])]
  ring

end ExitCert

namespace ExitCert

/-- Reflection lets us take the second step discrepancy to be nonnegative.
Two measured exit biases force the first discrepancy close to [0,y/4]. -/
theorem slope {a b c d ρ ε : ℝ} (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) (dp : 0≤d)
    (ps : 2*(a+b)≤1+ρ) (qs : 2*(c+d)≤1-ρ) (yb : b≤d)
    (e1 : |ρ|≤ε) (e2 : |cubic a b c d ρ|≤ε) :
    -(13*ε)≤a-c ∧ a-c ≤ (d-b)/4+13*ε := by
  let x := a-c
  let y := d-b
  let B := 1-d*(1-a-c)
  let f := c*(1-c)
  let C := 1+a+c+a*d+b*c-b*d
  let D := cubic a b c d ρ
  have Dval : D = -x*B+f*y+ρ*C := rfl
  have hr := abs_le.mp e1
  have hD := abs_le.mp e2
  change -ε≤D ∧ D≤ε at hD
  have ep := (abs_nonneg ρ).trans e1
  have total : a+b+c+d≤1 := by linarith
  have yp : 0≤y := sub_nonneg.mpr yb
  have yl : y≤1 := by dsimp [y];linarith
  change -(13*ε)≤x ∧ x ≤ y/4+13*ε
  by_cases large : 1/2≤ε
  · dsimp [x,y];constructor <;> linarith
  have dlim : d ≤ 3/4 := by linarith
  have Blim : 1/4 ≤ B := by
    have h := mul_le_mul_of_nonneg_left (show 1-a-c≤1 by linarith) dp
    dsimp [B];linarith
  have Cl : 0≤C := by
    dsimp [C]
    nlinarith [mul_nonneg ap dp,mul_nonneg bp cp,mul_nonneg bp (show 0≤1-d by linarith)]
  have Ch : C≤2 := by
    dsimp [C]
    nlinarith [mul_nonneg dp (show 0≤1-a by linarith),mul_nonneg bp (show 0≤1-c by linarith),
      mul_nonneg bp dp]
  have rC : |ρ*C|≤2*ε := by
    rw [abs_mul,abs_of_nonneg Cl]
    have h := mul_le_mul e1 Ch Cl ep
    linarith
  have rlim := abs_le.mp rC
  have fp : 0≤f := mul_nonneg cp (by linarith)
  constructor
  · by_contra! hx
    have xp : 0≤ -x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right Blim xp,mul_nonneg fp yp]
  · by_contra! hx
    have xp : 0≤x := by linarith
    have ac : c≤a := sub_nonneg.mp xp
    have t0 : 0≤1-2*c := by linarith
    have t1 : 1-2*c≤1 := by linarith
    have bound : 4*f-B ≤ ε/2 := by
      have h1 := mul_le_mul_of_nonneg_left (show 1-a-c≤1-2*c by linarith) dp
      have h2 := mul_le_mul_of_nonneg_right (show d ≤ (1-2*c+ε)/2 by linarith) t0
      have h3 := mul_le_mul_of_nonneg_left t1 ep
      dsimp [f,B]
      nlinarith [sq_nonneg (1-2*c)]
    have u := mul_le_mul_of_nonneg_right bound yp
    have v := mul_le_mul_of_nonneg_left yl ep
    have h := mul_le_mul_of_nonneg_right Blim (show 0≤x-y/4 by linarith)
    nlinarith

/-- A two-barrier bound with arbitrary jump range. P,N are the sums
of the positive and negative parts of the cumulative tail differences
starting at magnitude three. The statement is invariant under reflection. -/
theorem two_control {a b c d ρ ε P N : ℝ} (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) (dp : 0≤d)
    (ps : 2*(a+b)≤1+ρ) (qs : 2*(c+d)≤1-ρ)
    (e1 : |ρ|≤ε) (e2 : |cubic a b c d ρ|≤ε) (pp : 0≤P) (nn : 0≤N)
    (tp : ρ-(a-c)+(d-b)≤P) (tn : -(ρ-(a-c)+(d-b))≤N) :
    |ρ|+|ρ-(a-c)|+P+N ≤ 59*ε + 2*|2*ρ-(a-c)+P-N| + 3*(min P N) := by
  have oriented (a b c d ρ P N : ℝ) (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) (dp : 0≤d)
      (ps : 2*(a+b)≤1+ρ) (qs : 2*(c+d)≤1-ρ)
      (e1 : |ρ|≤ε) (e2 : |cubic a b c d ρ|≤ε) (pp : 0≤P) (nn : 0≤N)
      (tp : ρ-(a-c)+(d-b)≤P) (yb : b≤d) :
      |ρ|+|ρ-(a-c)|+P+N ≤ 59*ε + 2*|2*ρ-(a-c)+P-N| + 3*(min P N) := by
    obtain ⟨low,hi⟩ := slope ap bp cp dp ps qs yb e1 e2
    have ep := (abs_nonneg ρ).trans e1
    have hr := abs_le.mp e1
    have mp := le_abs_self (2*ρ-(a-c)+P-N)
    have mn := neg_le_abs (2*ρ-(a-c)+P-N)
    have rs : |ρ-(a-c)|≤|ρ|+|a-c| := abs_sub _ _
    have : 0 ≤ |2*ρ-(a-c)+P-N| := abs_nonneg _
    rcases le_total P N with h|h
    · rw [min_eq_left h]
      rcases le_total c a with u|u
      · rw [abs_of_nonneg (sub_nonneg.mpr u)] at rs; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr u)] at rs; linarith
    · rw [min_eq_right h]
      rcases le_total c a with u|u
      · rw [abs_of_nonneg (sub_nonneg.mpr u)] at rs; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr u)] at rs; linarith
  rcases le_total b d with h|h
  · exact oriented a b c d ρ P N ap bp cp dp ps qs e1 e2 pp nn tp h
  · have rev := oriented c d a b (-ρ) N P cp dp ap bp (by linarith) (by linarith)
      (by simpa using e1) (by simpa [cubic_reflect] using e2) nn pp (by linarith) h
    rw [abs_neg,show -ρ-(c-a)=-(ρ-(a-c)) by ring,abs_neg,
      show 2*(-ρ)-(c-a)+N-P=-(2*ρ-(a-c)+P-N) by ring,abs_neg,min_comm] at rev
    linarith
end ExitCert

namespace ExitCert
open Finset OMA.IntervalWalk

/-- Give the generic finite weight function its actual tail sums.
The first two exit biases are supplied by the measured cubic identities. -/
theorem law_bound (M : ℕ) (hM : 3≤M) (w : ℤ → ℝ) (wp : ∀ t∈band M M, 0≤w t)
    (wt : ∑ j∈band M M, w j=1) (ε : ℝ)
    (e1 : |weight (band M M) w (side 1)|≤ε)
    (e2 : |cubic (weight (band M M) w (flag 1)) (weight (band M M) w (flag 2))
      (weight (band M M) w (flag (-1))) (weight (band M M) w (flag (-2)))
      (weight (band M M) w (side 1))|≤ε) :
    let f := fun k => weight (band M M) w (side k)
    ∑ k∈Icc 1 M, |f k| ≤ 59*ε + 2*|∑ j∈band M M, w j*(j:ℝ)| +
      3*min (truncPos M f) (truncPos M (fun k => -f k)) := by
  let s := band M M
  let f := fun k => weight s w (side k)
  let a := weight s w (flag 1)
  let b := weight s w (flag 2)
  let c := weight s w (flag (-1))
  let d := weight s w (flag (-2))
  let P := truncPos M f
  let N := truncPos M (fun k => -f k)
  have nz (j : ℤ) : 0≤weight s w (flag j) := weighted_nonneg s w _ wp (fun t => by
    unfold flag; split <;> norm_num)
  obtain ⟨ps,qs⟩ := endcaps s w wp wt
  have t2 : f 2 = f 1-(a-c) := tail_step s w 1 (by decide)
  have t3 : f 3 = f 1-(a-c)+(d-b) := by
    have t : f 3 = f 2-(b-d) := tail_step s w 2 (by decide)
    linarith
  have tp := third_le M hM f
  change f 3≤P at tp
  have tn := third_le M hM (fun k => -f k)
  change -(f 3)≤N at tn
  rw [t3] at tp tn
  have h := two_control (nz 1) (nz 2) (nz (-1)) (nz (-2)) ps qs e1 e2
    (sum_nonneg fun k _ => le_max_right (f k) 0) (sum_nonneg fun k _ => le_max_right (-f k) 0) tp tn
  change |f 1|+|f 1-(a-c)|+P+N ≤ 59*ε+2*|2*f 1-(a-c)+P-N|+3*min P N at h
  have ah : ∑ k∈Icc 3 M, |f k|=P+N := by
    unfold P N truncPos
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases le_total 0 (f k) with v|v
    · rw [abs_of_nonneg v,max_eq_left v,max_eq_right (by linarith)];ring
    · rw [abs_of_nonpos v,max_eq_right v,max_eq_left (by linarith)];ring
  have sh : ∑ k∈Icc 3 M, f k=P-N := by
    unfold P N truncPos
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rcases le_total 0 (f k) with v|v
    · rw [max_eq_left v,max_eq_right (by linarith)];ring
    · rw [max_eq_right v,max_eq_left (by linarith)];ring
  change ∑ k∈Icc 1 M, |f k| ≤ 59*ε+2*|∑ j∈s, w j*(j:ℝ)|+3*min P N
  have m := tail_sum_mean M w
  change ∑ k∈Icc 1 M, f k = ∑ j∈s, w j*(j:ℝ) at m
  rw [←m,split_tail M hM (fun k => |f k|),split_tail M hM f,ah,sh,t2]
  convert h using 1 <;> ring_nf

theorem actual_bound (M : ℕ) (hM : 3≤M) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M)
    (hz : p 0=0) :
    let f := fun k => weight (band M M) (fun j => (p j).toReal) (side k)
    ∑ k∈Icc 1 M, |f k| ≤ 59*(max |signed p 1 0| |signed p 2 0|) +
      2*|∑ j∈band M M, (p j).toReal*(j:ℝ)| +
      3*min (truncPos M f) (truncPos M (fun k => -f k)) := by
  obtain ⟨e1,e2⟩ := measured M p hp hz
  exact law_bound M hM _ (fun _ _ => ENNReal.toReal_nonneg) (band_total hp) _
    (e1.trans (le_max_left _ _)) (e2.trans (le_max_right _ _))
end ExitCert

namespace ExitCert
open Finset Matrix OMA.IntervalWalk

lemma mix_num_le (r : ℕ) (s : Finset ℤ) (w : ℤ → ℝ) (wp : ∀ t∈s, 0≤w t)
    (wt : ∑ t∈s,w t=1) (h : Inside r → ℝ)
    (eq : ∀ i, h i = ∑ t∈s, w t * value h (move r i t)) :
    |dirNum r s w wp| ≤ |h (middle r)| := by
  have ident := mix_harmonic s w wp (move r) h (fun i => by simpa [wt] using eq i) (middle r)
  let Q := Matrix.of (fun i j => (mix s w wp (move r i)).q j)
  have B := det_bound (fun _ : Inside r => ∑ t∈s, w t) Q
    (fun i => (mix s w wp (move r i)).nn) (fun i =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (mix s w wp (move r i)).mass)
  unfold dirNum
  rw [ident,abs_mul,abs_of_nonneg B.1]
  simpa [wt] using mul_le_mul_of_nonneg_right B.2 (abs_nonneg (h (middle r)))

noncomputable def trim (w : ℤ → ℝ) (j : ℤ) := if j=0 then 0 else w j

lemma trim_eq (s : Finset ℤ) (z : 0∈s) (w f : ℤ → ℝ) :
    weight s (trim w) f = weight s w f - w 0*f 0 := by
  have e (j : ℤ) : trim w j*f j = w j*f j - (if j=0 then w 0*f 0 else 0) := by
    by_cases h : j=0 <;> simp [trim,h]
  simp only [weight,e,sum_sub_distrib]
  simp [z]

lemma normalized_num_le (M r : ℕ) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M)
    (hT : 0<1-(p 0).toReal) :
    let T := 1-(p 0).toReal
    let q := fun j => trim (fun j => (p j).toReal) j / T
    ∃ qp : ∀ t∈band M M, 0≤q t, (∑ t∈band M M, q t)=1 ∧
      |dirNum r (band M M) q qp| ≤ |signed p (r+1) 0| := by
  let w := fun j => (p j).toReal
  let s := band M M
  let T := 1-w 0
  let q := fun j => trim w j / T
  have z : 0∈s := by simp [s,band]
  have wp (j : ℤ) : 0≤trim w j := by unfold trim;split <;> simp [w]
  have qp : ∀ t∈s, 0≤q t := fun t _ => div_nonneg (wp t) hT.le
  have wt : ∑ t∈s, w t=1 := band_total hp
  have qt : ∑ t∈s, q t=1 := by
    have e := trim_eq s z w (fun _ => 1)
    simp only [weight,mul_one,wt] at e
    rw [show (∑ t∈s, q t)=(∑ t∈s, trim w t)/T from (Finset.sum_div _ _ _).symm,e]
    exact div_self hT.ne'
  let h := fun i : Inside r => signed p (r+1) (loc i)
  have eq (i : Inside r) : h i=∑ t∈s, q t * value h (move r i t) := by
    let g := fun j => signed p (r+1) (loc i+j)
    have f : h i=weight s w g := by
      apply signed_step hp <;> unfold loc <;> have := i.isLt <;> omega
    have e := trim_eq s z w g
    have g0 : g 0=h i := by simp [g,h]
    rw [←f,g0] at e
    simp only [h,move,value_destination]
    change h i=∑ t∈s, (trim w t/T)*g t
    simp_rw [div_mul_eq_mul_div,←sum_div]
    apply (eq_div_iff hT.ne').mpr
    change h i*T=weight s (trim w) g
    rw [e];unfold T;ring
  refine ⟨qp,qt,?_⟩
  simpa [h,middle,loc] using mix_num_le r s q qp qt h eq

end ExitCert

namespace ExitCert
open Finset Matrix OMA.IntervalWalk

lemma trunc_scale (M : ℕ) (f : ℕ → ℝ) {T : ℝ} (tp : 0≤T) :
    truncPos M (fun k => T*f k)=T*truncPos M f := by
  simp only [truncPos,mul_sum,mul_max_of_nonneg _ _ tp,mul_zero]

@[simp] lemma side_at_zero (k : ℕ) : side k 0=0 := by
  unfold side
  have h : ((k:ℤ)≤0) ↔ (0:ℤ)≤-(k:ℤ) := by omega
  simp only [h,sub_self]

theorem any_law (M : ℕ) (hM : 3≤M) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M) :
    let f := fun k => weight (band M M) (fun j => (p j).toReal) (side k)
    ∑ k∈Icc 1 M, |f k| ≤ 59*(1-(p 0).toReal)*(max |signed p 1 0| |signed p 2 0|) +
      2*|∑ j∈band M M, (p j).toReal*(j:ℝ)| +
      3*min (truncPos M f) (truncPos M (fun k => -f k)) := by
  let w := fun j => (p j).toReal
  let T := 1-w 0
  let s := band M M
  let f := fun k => weight s w (side k)
  let ε := max |signed p 1 0| |signed p 2 0|
  have z : 0∈s := by simp [s,band]
  have wp (j : ℤ) : 0≤trim w j := by unfold trim;split <;> simp [w]
  have wt : ∑ t∈s, w t=1 := band_total hp
  have tt := trim_eq s z w (fun _ => 1)
  simp only [weight,mul_one,wt] at tt
  change ∑ j∈s, trim w j=T at tt
  have tp : 0≤T := tt ▸ sum_nonneg (fun t _ => wp t)
  change ∑ k∈Icc 1 M, |f k| ≤ 59*T*ε+2*|weight s w (fun j => (j:ℝ))|+
    3*min (truncPos M f) (truncPos M (fun k => -f k))
  rcases eq_or_lt_of_le tp with ht|ht
  · have t0 (j : ℤ) (hj : j∈s) : trim w j=0 := by
      apply le_antisymm _ (wp j)
      simpa only [tt,←ht] using single_le_sum (fun t _ => wp t) hj
    have f0 (k : ℕ) : f k=0 := by
      have e := trim_eq s z w (side k)
      simp only [side_at_zero,mul_zero,sub_zero] at e
      change weight s w _=0
      rw [←e]
      exact sum_eq_zero (fun t ht => by rw [t0 t ht,zero_mul])
    simp only [←ht,zero_mul,mul_zero,zero_add,f0,abs_zero,sum_const_zero,truncPos,
      neg_zero,max_self,min_self,add_zero]
    positivity
  let q := fun j => trim w j/T
  let g := fun k => weight s q (side k)
  obtain ⟨qp,qt,one⟩ := normalized_num_le M 0 p hp ht
  obtain ⟨_,_,two⟩ := normalized_num_le M 1 p hp ht
  change |dirNum 0 s q qp|≤|signed p 1 0| at one
  change |dirNum 1 s q qp|≤|signed p 2 0| at two
  let _ : Unique (Fin (2*0+1)) := inferInstanceAs (Unique (Fin 1))
  unfold dirNum at one two
  rw [Matrix.det_unique,entry_sum] at one
  simp_rw [atom_one] at one
  rw [two_matrix] at two
  have h0 : weight s q (flag 0)=0 := by simp [weighted_flag,q,trim,z]
  change (∑ j∈s, q j)=1 at qt
  rw [qt,h0,sub_zero,det_two] at two
  have lb := law_bound M hM q qp qt ε (one.trans (le_max_left _ _)) (two.trans (le_max_right _ _))
  have sc (l : ℤ → ℝ) (lz : l 0=0) : weight s w l=T*weight s q l := by
    have e := trim_eq s z w l
    rw [lz,mul_zero,sub_zero] at e
    rw [←e]
    unfold weight
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    dsimp [q]
    field_simp
  have rel (k : ℕ) : f k=T*g k := sc _ (side_at_zero k)
  rw [sc (fun j => (j:ℝ)) (by simp)]
  simp_rw [rel,abs_mul,abs_of_nonneg tp,←mul_neg]
  rw [show f=(fun k => T*g k) from funext rel,←mul_sum,trunc_scale M g tp,trunc_scale M (fun k => -g k) tp,←mul_min_of_nonneg _ _ tp]
  have h := mul_le_mul_of_nonneg_left lb tp
  change T*(∑ k∈Icc 1 M, |g k|) ≤ T*(59*ε+2*|weight s q (fun j => (j:ℝ))|+
    3*min (truncPos M g) (truncPos M (fun k => -g k))) at h
  linarith only [h]
end ExitCert

namespace ExitCert
open Finset OMA.IntervalWalk

lemma symmetric_of_width_zero (M : ℕ) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M)
    (zero : ∑ k∈Icc 1 M, |weight (band M M) (fun j => (p j).toReal) (side k)|=0) :
    ∀ j : ℤ, p j = p (-j) := by
  let s := band M M
  let w := fun j => (p j).toReal
  let f := fun k => weight s w (side k)
  have vanish (k : ℕ) (hk : 0<k) : f k=0 := by
    by_cases e : k≤M
    · apply abs_nonpos_iff.mp
      change ∑ k∈Icc 1 M, |f k|=0 at zero
      rw [←zero]
      exact single_le_sum (fun j _ => abs_nonneg (f j)) (mem_Icc.mpr ⟨hk,e⟩)
    · apply sum_eq_zero
      intro j hj
      have hi := mem_Icc.mp hj
      simp [side,show ¬(k:ℤ)≤j by omega,show ¬j≤-(k:ℤ) by omega]
  have both (j : ℤ) : weight s w (flag j)=w j := by
    rw [weighted_flag]
    split
    · rfl
    · rename_i h
      simp [w,outside_support hp h]
  have pos (j : ℤ) (hj : 0<j) : p j=p (-j) := by
    have h := tail_step s w j.toNat (by omega)
    change f (j.toNat+1)=f j.toNat-(weight s w (flag j.toNat)-weight s w (flag (-↑j.toNat))) at h
    rw [vanish _ (by omega),vanish _ (by omega),both,both,Int.toNat_of_nonneg hj.le] at h
    apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (p.apply_ne_top _)).mp
    change w j=w (-j)
    linarith
  intro j
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · simpa using (pos (-j) (by omega)).symm
  · simp
  · exact pos j hj

theorem one_sided_rigid (M : ℕ) (hM : 3≤M) (p : PMF ℤ) (hp : p.support ⊆ Set.Icc (-(M:ℤ)) M)
    (hmean : ∑ j∈band M M, (p j).toReal*(j:ℝ)=0)
    (first : signed p 1 0=0) (second : signed p 2 0=0)
    (tails : (∀ k∈Icc 3 M, 0≤weight (band M M) (fun j => (p j).toReal) (side k)) ∨
             (∀ k∈Icc 3 M, weight (band M M) (fun j => (p j).toReal) (side k)≤0)) :
    ∀ j : ℤ, p j=p (-j) := by
  have b := any_law M hM p hp
  let f := fun k => weight (band M M) (fun j => (p j).toReal) (side k)
  have q : min (truncPos M f) (truncPos M (fun k => -f k))=0 := by
    have plus : 0≤truncPos M f := sum_nonneg (fun k _ => le_max_right (f k) 0)
    have neg : 0≤truncPos M (fun k => -f k) := sum_nonneg (fun k _ => le_max_right (-f k) 0)
    rcases tails with v|v
    · have e : truncPos M (fun k => -f k)=0 := sum_eq_zero fun k hk => max_eq_right (neg_nonpos.mpr (v k hk))
      rw [e,min_eq_right plus]
    · have e : truncPos M f=0 := sum_eq_zero fun k hk => max_eq_right (v k hk)
      rw [e,min_eq_left neg]
  apply symmetric_of_width_zero M p hp
  have W := sum_nonneg (s:=Icc 1 M) (fun k _ => abs_nonneg (f k))
  change ∑ k∈Icc 1 M, |f k| ≤ _ at b
  simp only [first,second,hmean,abs_zero,max_self,mul_zero,zero_add] at b
  change ∑ k∈Icc 1 M, |f k| ≤ 3*min (truncPos M f) (truncPos M (fun k => -f k)) at b
  rw [q,mul_zero] at b
  exact le_antisymm b W
end ExitCert

namespace ExitCert
open OMA.S_mo_195198 OMA.IntervalWalk

lemma actual_bias (p : PMF ℤ) (n : ℕ) : signed p n 0 = bias p n := by
  have e (s : ℤ) : event n s 0=exits n s := by
    ext w
    simp only [event,exits,Set.mem_ofPred_eq,zero_add,pos,position]
  simp only [signed,prob,e,bias,law,walkLaw]

end ExitCert

theorem OMA.solution : type_of% @OMA.S_mo_195198.main := by
  intro p M hM hp
  constructor
  · simpa only [←ExitCert.actual_bias,ExitCert.weight,ExitCert.side,ExitCert.truncPos,OMA.IntervalWalk.band,OMA.S_mo_195198.tailDiff,OMA.S_mo_195198.drift] using ExitCert.any_law M hM p hp
  · intro hm h1 h2 ht
    apply ExitCert.one_sided_rigid M hM p hp hm _ _ ht
    · simp only [ExitCert.actual_bias,OMA.S_mo_195198.bias,h1,sub_self]
    · simp only [ExitCert.actual_bias,OMA.S_mo_195198.bias,h2,sub_self]
