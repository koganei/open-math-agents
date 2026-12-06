import OMAStatements.S_mo_227463

/- The sufficiency proof and the fixed-mask example are the upstream work of
@marcusbuffett (#61188/#61203), in the current version by @asieke (#71289). -/
open OMA.S_mo_227463

namespace OMA.MaskProof

lemma isolated {N M T : ℕ} {B : Fin T → Fin M → Bool} {X : Fin N → Fin T → ℝ}
    (hg : generalPosition X) (hs : separates B N) : fullRank (stack B X) := by
  classical
  intro c hc t
  by_contra ht
  let S := Finset.univ.filter (fun s => c s ≠ 0)
  have hS (s : Fin T) : s ∈ S ↔ c s ≠ 0 := by simp [S]
  obtain ⟨v, U, hU, ⟨s, hsS, hv⟩, hz⟩ := hs S ⟨t, (hS t).2 ht⟩
  let d := fun k => c k * maskValue B v k
  have ds (k) (hk : k ∉ U) : d k = 0 := by
    by_cases hm : k ∈ S
    · simp [d, hz k hm hk]
    · have : c k = 0 := by simpa [hS] using hm
      simp [d, this]
  have hd : kernelVector X d := by
    intro i
    calc
      ∑ k, X i k * d k =
          ∑ k, ∑ j, v j * (stack B X (j, i) k * c k) := by
            apply Finset.sum_congr rfl
            intro k _
            simp only [d, maskValue, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            cases hb : B k j <;> simp [stack, hb]
            ring
      _ = ∑ j, v j * ∑ k, stack B X (j, i) k * c k := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hc (j, i), mul_zero]
  exact (mul_ne_zero ((hS s).1 hsS) hv) (hg U hU d ds hd s)

def sample (z : ℝ) : Fin 6 → ℝ := ![0, 1, 2, 3, 4, z]

def rows (w : Fin 6 → ℝ) (i : Fin 2) (k : Fin 6) : ℝ :=
  if i = 0 then 1 else w k

lemma position {w : Fin 6 → ℝ} (hw : Function.Injective w) : generalPosition (rows w) := by
  classical
  intro U hU c hz hc
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  have eqn (i : Fin 2) : rows w i a * c a + rows w i b * c b = 0 := by
    have h := hc i
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 6)))
      (fun k _ hk => by simp [hz k hk])] at h
    simpa [hab] using h
  have h₀ := eqn 0
  have h₁ := eqn 1
  norm_num [rows] at h₀ h₁
  have hprod : (w a - w b) * c a = 0 := by
    linear_combination h₁ - w b * h₀
  have ha := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (fun h => hab (hw h)))
  have hb : c b = 0 := by linarith
  intro k
  by_cases ka : k = a
  · simpa [ka] using ha
  by_cases kb : k = b
  · simpa [kb] using hb
  exact hz k (by simp [ka, kb])

def mask : Fin 6 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![true, true, false, false],
    ![true, false, true, false], ![false, true, true, false]]

lemma good : fullRank (stack mask (rows (sample 5))) := by
  intro c hc t
  have h₀ := hc (0, 0)
  have h₁ := hc (0, 1)
  have h₂ := hc (1, 0)
  have h₃ := hc (1, 1)
  have h₄ := hc (2, 0)
  have h₅ := hc (2, 1)
  norm_num [stack, mask, rows, sample, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅
  simp (disch := decide) at h₄ h₅
  fin_cases t <;> linarith! only [h₀, h₁, h₂, h₃, h₄, h₅]

lemma bad : ¬ fullRank (stack mask (rows (sample (11/7)))) := by
  intro hf
  let c : Fin 6 → ℝ := ![1, -10, -17, -4, 3, 14]
  have hc : kernelVector (stack mask (rows (sample (11/7)))) c := by
    rintro ⟨j,i⟩
    fin_cases j <;> fin_cases i <;>
      norm_num [stack, mask, rows, sample, c, Fin.sum_univ_succ]
  have h := hf c hc 0
  norm_num [c] at h

lemma distinctSamples (z : ℝ) (hz : z = 5 ∨ z = 11/7) : Function.Injective (sample z) := by
  intro a b h
  rcases hz with rfl | rfl <;> fin_cases a <;> fin_cases b <;> norm_num [sample] at *

end OMA.MaskProof



open OMA.S_mo_227463
open Finset

namespace UniformMask

def feature {M T : ℕ} (B : Fin T → Fin M → Bool) (t : Fin T) : Fin M → ℝ :=
  ∑ j, if B t j then Pi.single j 1 else 0

lemma feature_apply {M T : ℕ} (B : Fin T → Fin M → Bool) (t : Fin T) (j : Fin M) :
    feature B t j = if B t j then 1 else 0 := by
  classical
  simp only [feature, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · cases B t j <;> simp
  · intro k _ hk
    cases B t k <;> simp [Ne.symm hk]
  · simp

lemma dual_feature {M T : ℕ} (B : Fin T → Fin M → Bool)
    (f : (Fin M → ℝ) →ₗ[ℝ] ℝ) (t : Fin T) :
    f (feature B t) = maskValue B (fun j => f (Pi.single j 1)) t := by
  classical
  simp only [feature, map_sum, maskValue]
  apply sum_congr rfl
  intro j _
  cases B t j <;> simp

noncomputable def moments {M T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T)) :
    (Fin T → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
  Fintype.linearCombination ℝ (fun t => if t ∈ S then feature B t else 0)

lemma moments_single {M T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T)) (t : Fin T) :
    moments B S (Pi.single t 1) = if t ∈ S then feature B t else 0 := by
  simp [moments]

def zeroOn {T : ℕ} (U : Finset (Fin T)) : Submodule ℝ (Fin T → ℝ) where
  carrier := {w | ∀ t ∈ U, w t = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb t ht; simp [ha t ht,hb t ht]
  smul_mem' := by intro r a ha t ht; simp [ha t ht]

/-- If the mask cannot isolate a nonzero value on S within U, its moment
kernel can interpolate every prescribed row on U. -/
lemma interpolate {M T : ℕ} (B : Fin T → Fin M → Bool) (S U : Finset (Fin T))
    (h : ∀ v : Fin M → ℝ, (∀ t ∈ S, t ∉ U → maskValue B v t = 0) →
      ∀ t ∈ S, maskValue B v t = 0) (a : Fin T → ℝ) :
    ∃ w ∈ LinearMap.ker (moments B S), ∀ t ∈ U, w t = a t := by
  classical
  let F := moments B S
  let P := (zeroOn U).map F
  have hmem : F a ∈ P := by
    by_contra hn
    obtain ⟨f, hfa, hfP⟩ := Submodule.exists_le_ker_of_notMem hn
    let v := fun j => f (Pi.single j 1)
    have hoff (t : Fin T) (ht : t ∈ S) (hu : t ∉ U) : maskValue B v t = 0 := by
      rw [← dual_feature]
      have hsingle : Pi.single t (1 : ℝ) ∈ zeroOn U := by
        intro j hj
        simp [ne_of_mem_of_not_mem hj hu]
      have hzero := hfP (show F (Pi.single t 1) ∈ P from ⟨_, hsingle, rfl⟩)
      simpa [LinearMap.mem_ker, F, moments_single, ht] using hzero
    have hall := h v hoff
    apply hfa
    change f (∑ t, a t • (if t ∈ S then feature B t else 0)) = 0
    rw [map_sum]
    apply sum_eq_zero
    intro t _
    by_cases ht : t ∈ S
    · simp [ht, dual_feature, hall t ht, v] at *
    · simp [ht]
  obtain ⟨q,hq,heq⟩ := hmem
  refine ⟨a-q, ?_, ?_⟩
  · change F (a-q) = 0
    rw [map_sub, heq, sub_self]
  · intro t ht
    change a t - q t = a t
    rw [show q t = 0 from hq t ht, sub_zero]

end UniformMask


open Finset Matrix Polynomial
open OMA.S_mo_227463

namespace UniformMask

def minor {N T : ℕ} (A : Fin N → Fin T → ℝ) (e : Fin N ↪ Fin T) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => A i (e j)

noncomputable def segment {N T : ℕ} (A D : Fin N → Fin T → ℝ) (t : ℝ) :
    Fin N → Fin T → ℝ := fun i => (1-t) • A i + t • D i

noncomputable def minorPolynomial {N T : ℕ} (A D : Fin N → Fin T → ℝ) (e : Fin N ↪ Fin T) :
    Polynomial ℝ :=
  Matrix.det (Matrix.of (fun i j : Fin N => (1-X) * C (A i (e j)) + X * C (D i (e j))))

lemma eval_minorPolynomial {N T : ℕ} (A D : Fin N → Fin T → ℝ) (e : Fin N ↪ Fin T) (t : ℝ) :
    (minorPolynomial A D e).eval t = (minor (segment A D t) e).det := by
  unfold minorPolynomial
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, segment, minor]
  ring

/-- Every maximal minor attainable separately in a prescribed row subspace
can be made nonzero simultaneously. The affine line between two row matrices
makes each minor a one-variable polynomial. -/
lemma simultaneous {N T : ℕ} (K : Submodule ℝ (Fin T → ℝ))
    (h : ∀ e : Fin N ↪ Fin T, ∃ D : Fin N → Fin T → ℝ,
      (∀ i, D i ∈ K) ∧ (minor D e).det ≠ 0) :
    ∃ A : Fin N → Fin T → ℝ, (∀ i, A i ∈ K) ∧ ∀ e : Fin N ↪ Fin T, (minor A e).det ≠ 0 := by
  classical
  have aux (s : Finset (Fin N ↪ Fin T)) :
      ∃ A : Fin N → Fin T → ℝ, (∀ i, A i ∈ K) ∧ ∀ e ∈ s, (minor A e).det ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => K.zero_mem, by simp⟩
    | @insert e s _ ih =>
      obtain ⟨A,hA,hAs⟩ := ih
      obtain ⟨D,hD,hDe⟩ := h e
      let p := minorPolynomial A D
      have hp (z) (hz : z ∈ insert e s) : p z ≠ 0 := by
        intro hz0
        rcases mem_insert.mp hz with rfl | hzs
        · have hv := eval_minorPolynomial A D z 1
          rw [show minorPolynomial A D z = 0 from hz0] at hv
          apply hDe
          simpa [show segment A D 1 = D by funext i; simp [segment]] using hv.symm
        · have hv := eval_minorPolynomial A D z 0
          rw [show minorPolynomial A D z = 0 from hz0] at hv
          apply hAs z hzs
          simpa [show segment A D 0 = A by funext i; simp [segment]] using hv.symm
      let q := ∏ z ∈ insert e s, p z
      have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
      have heval : ∃ t : ℝ, q.eval t ≠ 0 := by
        by_contra! hn
        apply hq
        exact Polynomial.funext fun t => by simp [hn]
      obtain ⟨t,ht⟩ := heval
      have hprod : ∏ z ∈ insert e s, (p z).eval t ≠ 0 := by
        simpa [q, Polynomial.eval_prod] using ht
      refine ⟨segment A D t, fun i => K.add_mem (K.smul_mem _ (hA i)) (K.smul_mem _ (hD i)), ?_⟩
      intro z hz
      rw [← eval_minorPolynomial]
      exact (Finset.prod_ne_zero_iff.mp hprod) z hz
  obtain ⟨A,hA,ha⟩ := aux univ
  exact ⟨A,hA,fun e => ha e (mem_univ _)⟩

end UniformMask

open Finset
open OMA.S_mo_227463

namespace UniformMask

lemma generalPosition_of_minors {N T : ℕ} (A : Fin N → Fin T → ℝ)
    (h : ∀ e : Fin N ↪ Fin T, (minor A e).det ≠ 0) : generalPosition A := by
  classical
  intro U hU c hsup hc t
  let g : Fin N ≃ U := (Finset.equivFinOfCardEq hU).symm
  let e : Fin N ↪ Fin T := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let d := fun i => c (e i)
  have heq : (minor A e).mulVec d = 0 := by
    funext i
    change (∑ j, A i (e j) * c (e j)) = 0
    calc
      _ = ∑ j : U, A i j * c j := g.sum_comp (fun j : U => A i j * c j)
      _ = ∑ j ∈ U, A i j * c j := U.sum_coe_sort (fun j => A i j * c j)
      _ = ∑ j, A i j * c j := Finset.sum_subset (subset_univ _) (fun j _ hj => by simp [hsup j hj])
      _ = 0 := hc i
  have hd := Matrix.eq_zero_of_mulVec_eq_zero (h e) heq
  by_cases ht : t ∈ U
  · obtain ⟨i,hi⟩ := g.surjective ⟨t,ht⟩
    have hi' : e i = t := congrArg Subtype.val hi
    simpa [d,hi'] using congrFun hd i
  · exact hsup t ht

/-- A support on which no combination isolates between one and N mask
values produces a full-spark matrix AND an explicit dependence: its stacked
columns on that support sum to zero with unit coefficients. -/
lemma failure_witness {M N T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T))
    (h : ∀ (U : Finset (Fin T)), U.card = N → ∀ (v : Fin M → ℝ),
      (∀ t ∈ S, t ∉ U → maskValue B v t = 0) → ∀ t ∈ S, maskValue B v t = 0) :
    ∃ A : Fin N → Fin T → ℝ, generalPosition A ∧
      kernelVector (stack B A) (fun t => if t ∈ S then 1 else 0) := by
  classical
  let K := LinearMap.ker (moments B S)
  have hone (e : Fin N ↪ Fin T) : ∃ D : Fin N → Fin T → ℝ,
      (∀ i, D i ∈ K) ∧ (minor D e).det ≠ 0 := by
    let U := univ.map e
    have hU : U.card = N := by simp [U]
    have hw (i : Fin N) := interpolate B S U (h U hU) (Pi.single (e i) 1)
    choose D hD hval using hw
    refine ⟨D,hD,?_⟩
    have hid : minor D e = 1 := by
      ext i j
      change D i (e j) = _
      rw [hval i (e j) (by simp [U])]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hid, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨A,hA,hdet⟩ := simultaneous K hone
  refine ⟨A,generalPosition_of_minors A hdet,?_⟩
  rintro ⟨j,i⟩
  have hh := congrFun (show moments B S (A i) = 0 from hA i) j
  change (∑ t, (A i t) • (if t ∈ S then feature B t else 0)) j = 0 at hh
  rw [Finset.sum_apply] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ S <;> cases hb : B t j <;> simp [stack,ht,hb, feature_apply]

lemma necessary {M N T : ℕ} (B : Fin T → Fin M → Bool)
    (hall : ∀ A : Fin N → Fin T → ℝ, generalPosition A → fullRank (stack B A)) :
    separates B N := by
  classical
  intro S hS
  by_contra hn
  have h (U : Finset (Fin T)) (hU : U.card = N) (v : Fin M → ℝ)
      (hz : ∀ t ∈ S, t ∉ U → maskValue B v t = 0) (t : Fin T) (ht : t ∈ S) :
      maskValue B v t = 0 := by
    by_contra hv
    exact hn ⟨v,U,hU,⟨t,ht,hv⟩,hz⟩
  obtain ⟨A,hpos,hc⟩ := failure_witness B S h
  obtain ⟨t,ht⟩ := hS
  have he := hall A hpos _ hc t
  simp [ht] at he

end UniformMask

open Finset Submodule
open OMA.S_mo_227463



namespace UniformMask

lemma rowSpace_eq {M T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T)) :
    rowSpace B S = span ℝ (feature B '' (S : Set (Fin T))) := by
  have h : feature B = fun t j => if B t j then (1:ℝ) else 0 :=
    funext fun t => funext (feature_apply B t)
  rw [h]
  rfl

lemma feature_mem {M T : ℕ} (B : Fin T → Fin M → Bool) {S : Finset (Fin T)}
    {t : Fin T} (ht : t ∈ S) : feature B t ∈ rowSpace B S := by
  rw [rowSpace_eq]
  exact subset_span ⟨_,ht,rfl⟩

lemma rowSpace_le {M T : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T))
    (P : Submodule ℝ (Fin M → ℝ)) :
    rowSpace B S ≤ P ↔ ∀ t ∈ S, feature B t ∈ P := by
  rw [rowSpace_eq, span_le]
  exact ⟨fun h t ht => h ⟨_,ht,rfl⟩, fun h _ ⟨t,ht,he⟩ => he ▸ h t ht⟩

lemma outside_iff_rank_drop {M T : ℕ} (B : Fin T → Fin M → Bool) (S U : Finset (Fin T)) :
    (∃ t ∈ S, feature B t ∉ rowSpace B (S \ U)) ↔
    Module.finrank ℝ (rowSpace B (S \ U)) < Module.finrank ℝ (rowSpace B S) := by
  have hle : rowSpace B (S \ U) ≤ rowSpace B S :=
    (rowSpace_le _ _ _).2 fun _ ht => feature_mem B (mem_sdiff.mp ht).1
  constructor
  · rintro ⟨t,ht,hn⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hle (fun he => hn (he ▸ feature_mem B ht)))
  · intro h
    by_contra! hn
    have he := le_antisymm hle ((rowSpace_le _ _ _).2 hn)
    rw [he] at h
    exact lt_irrefl _ h

lemma functional_iff_rank_drop {M T : ℕ} (B : Fin T → Fin M → Bool) (S U : Finset (Fin T)) :
    (∃ v, (∃ t ∈ S, maskValue B v t ≠ 0) ∧
      ∀ t ∈ S, t ∉ U → maskValue B v t = 0) ↔
    Module.finrank ℝ (rowSpace B (S \ U)) < Module.finrank ℝ (rowSpace B S) := by
  rw [← outside_iff_rank_drop]
  constructor
  · rintro ⟨v,⟨t,ht,hn⟩,hz⟩
    let f := Fintype.linearCombination ℝ v
    have hv (k : Fin T) : f (feature B k) = maskValue B v k := by
      rw [dual_feature]
      simp [f]
    have hle : rowSpace B (S \ U) ≤ LinearMap.ker f :=
      (rowSpace_le _ _ _).2 (fun k hk => by
        rw [LinearMap.mem_ker, hv]
        exact hz k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2)
    exact ⟨t,ht,fun hm => hn ((hv t).symm.trans (hle hm))⟩
  · rintro ⟨t,ht,hn⟩
    obtain ⟨f,hne,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    refine ⟨_,⟨t,ht,by rwa [←dual_feature]⟩,?_⟩
    intro k hk hu
    rw [←dual_feature]
    exact hker (feature_mem B (mem_sdiff.mpr ⟨hk,hu⟩))

lemma rankTest_iff_separates {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) :
    rankTest B N ↔ separates B N := by
  constructor
  · intro h S hs
    obtain ⟨U,hU,hr⟩ := h S hs
    obtain ⟨v,hv,hz⟩ := (functional_iff_rank_drop B S U).2 hr
    exact ⟨v,U,hU,hv,hz⟩
  · intro h S hs
    obtain ⟨v,U,hU,hv,hz⟩ := h S hs
    exact ⟨U,hU,(functional_iff_rank_drop B S U).1 ⟨v,hv,hz⟩⟩

end UniformMask

open Finset
open OMA.S_mo_227463

namespace UniformMask

noncomputable def remaining {M T : ℕ} (B : Fin T → Fin M → Bool)
    (S U : Finset (Fin T)) : Finset (Fin T) := by
  classical
  exact S.filter fun t => feature B t ∈ rowSpace B (S \ U)

def goodOn {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) (S : Finset (Fin T)) : Prop :=
  ∀ E ⊆ S, E.Nonempty → ∃ U : Finset (Fin T), U.card = N ∧
    Module.finrank ℝ (rowSpace B (E \ U)) < Module.finrank ℝ (rowSpace B E)

/-- A successful test on S deletes every row outside the retained span.
Any remaining obstruction survives every such choice. -/
lemma goodOn_iff_remaining {M T N : ℕ} (B : Fin T → Fin M → Bool)
    (S U : Finset (Fin T)) (hU : U.card=N) :
    goodOn B N S ↔ goodOn B N (remaining B S U) := by
  classical
  have hsub : remaining B S U ⊆ S := filter_subset _ _
  refine ⟨fun h E hE => h E (hE.trans hsub), ?_⟩
  intro h E hE he
  by_cases hh : E ⊆ remaining B S U
  · exact h E hh he
  · obtain ⟨t, ht, hn⟩ := Finset.not_subset.mp hh
    have hout : feature B t ∉ rowSpace B (S \ U) := by
      intro hm
      exact hn (mem_filter.mpr ⟨hE ht,hm⟩)
    have hle : rowSpace B (E \ U) ≤ rowSpace B (S \ U) :=
      (rowSpace_le _ _ _).2 fun _ hj =>
        feature_mem B (mem_sdiff.mpr ⟨hE (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)
    exact ⟨U,hU,(outside_iff_rank_drop B E U).1 ⟨t,ht,fun hm => hout (hle hm)⟩⟩

lemma decreases_iff {M T : ℕ} (B : Fin T → Fin M → Bool)
    (S U : Finset (Fin T)) :
    (remaining B S U).card < S.card ↔
    Module.finrank ℝ (rowSpace B (S \ U)) < Module.finrank ℝ (rowSpace B S) := by
  classical
  rw [← outside_iff_rank_drop]
  constructor
  · intro h
    by_contra! hn
    have he : remaining B S U = S := filter_true_of_mem hn
    rw [he] at h
    exact lt_irrefl _ h
  · rintro ⟨t,ht,hn⟩
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro he
    have hm : t ∈ remaining B S U := by rwa [he]
    exact hn (mem_filter.mp hm).2

inductive Peels {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Finset (Fin T) → Prop
  | empty : Peels B N ∅
  | step (S U : Finset (Fin T)) (hU : U.card = N)
      (hdec : (remaining B S U).card < S.card)
      (tail : Peels B N (remaining B S U)) : Peels B N S

theorem goodOn_iff_peels {M T N : ℕ} (B : Fin T → Fin M → Bool) (S : Finset (Fin T)) :
    goodOn B N S ↔ Peels B N S := by
  classical
  constructor
  · intro h
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hh : S.Nonempty
      · obtain ⟨U,hU,hd⟩ := h S (Subset.rfl) hh
        have hc := (decreases_iff B S U).2 hd
        exact .step S U hU hc (ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => by simp [heq] at hc⟩) ((goodOn_iff_remaining B S U hU).1 h))
      · simpa [not_nonempty_iff_eq_empty.mp hh] using (Peels.empty (B:=B) (N:=N))
  · intro h
    induction h with
    | empty =>
      intro E hE he
      exact False.elim (he.ne_empty (subset_empty.mp hE))
    | step S U hU _ _ ih => exact (goodOn_iff_remaining B S U hU).2 ih

end UniformMask


open Finset Submodule Module

namespace UniformMask

section Transversal
variable {I V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In a finite collection of subspaces, if none contains L, some vector
of L avoids all of them. -/
lemma avoid {J : Type*} (a : Finset J) (W : J → Submodule ℝ V) (L : Submodule ℝ V)
    (h : ∀ j ∈ a, ¬ L ≤ W j) : ∃ v ∈ L, ∀ j ∈ a, v ∉ W j := by
  classical
  let p (j : a) := (W j).comap L.subtype
  have hn : (⋃ j : a, (p j : Set L)) ≠ Set.univ := by
    intro he
    obtain ⟨j,hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ he
    apply h j j.property
    intro z hz
    have hm : (⟨z,hz⟩ : L) ∈ p j := by rw [hj]; trivial
    exact hm
  have hex : ∃ v : L, v ∉ ⋃ j : a, (p j : Set L) := by
    by_contra! hbad
    exact hn (Set.eq_univ_of_forall hbad)
  obtain ⟨v,hv⟩ := hex
  refine ⟨v,v.property,fun j hj hm => hv ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hm⟩

variable [FiniteDimensional ℝ V]

noncomputable abbrev dim (P : Submodule ℝ V) := Module.finrank ℝ P

/-- The linear Hall–Rado theorem, with an initial space P already selected.
Tight subsets determine the finitely many spaces the next vector must avoid. -/
lemma independent_selection (W : I → Submodule ℝ V) (s : Finset I) (P : Submodule ℝ V)
    (h : ∀ E ⊆ s, dim P + E.card ≤ dim (P ⊔ E.sup W)) :
    ∃ f : I → V, (∀ i ∈ s, f i ∈ W i) ∧
      dim P + s.card ≤ dim (P ⊔ s.sup (fun i => ℝ ∙ f i)) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    let Q := fun E : Finset I => P ⊔ E.sup W
    let tight := s.powerset.filter fun E => dim (Q E) = dim P + E.card
    have ht (E : Finset I) (hE : E ∈ tight) : ¬W i ≤ Q E := by
      obtain ⟨hsub,heq⟩ := mem_filter.mp hE
      have hs : E ⊆ s := mem_powerset.mp hsub
      have hn : i ∉ E := fun hh => hi (hs hh)
      have hx := h (insert i E) (insert_subset_insert _ hs)
      rw [card_insert_of_notMem hn, Finset.sup_insert] at hx
      intro hle
      have he : P ⊔ (W i ⊔ E.sup W) = Q E := by
        apply le_antisymm
        · exact sup_le le_sup_left (sup_le hle le_sup_right)
        · exact sup_le le_sup_left (le_trans le_sup_right le_sup_right)
      rw [he,heq] at hx
      omega
    obtain ⟨v,hv,havoid⟩ := avoid tight Q (W i) ht
    have he0 : (∅ : Finset I) ∈ tight := by simp [tight,Q,Finset.sup_empty]
    have hnot : v ∉ P := by simpa [Q,Finset.sup_empty] using havoid ∅ he0
    let P' := P ⊔ ℝ ∙ v
    have hdim : dim P' = dim P + 1 := finrank_sup_span_singleton hnot
    have hrest (E : Finset I) (hs : E ⊆ s) :
        dim P' + E.card ≤ dim (P' ⊔ E.sup W) := by
      have he : P' ⊔ E.sup W = Q E ⊔ ℝ ∙ v := by dsimp [P',Q]; ac_rfl
      rw [hdim,he]
      have ho := h E (hs.trans (subset_insert _ _))
      change dim P + E.card ≤ dim (Q E) at ho
      by_cases eq : dim (Q E) = dim P + E.card
      · have hn := havoid E (mem_filter.mpr ⟨mem_powerset.mpr hs,eq⟩)
        rw [show dim (Q E ⊔ ℝ ∙ v) = dim (Q E) + 1 from finrank_sup_span_singleton hn,eq]
        omega
      · have hm : dim (Q E) ≤ dim (Q E ⊔ ℝ ∙ v) := Submodule.finrank_mono
            (show Q E ≤ Q E ⊔ ℝ ∙ v from le_sup_left)
        omega
    obtain ⟨f,hf,hspan⟩ := ih P' hrest
    let g := Function.update f i v
    have hg (j : I) (hj : j ∈ s) : g j = f j := by
      simp [g,Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hm
      · simpa [g] using hv
      · rw [hg j hm]
        exact hf j hm
    · have hfold : s.sup (fun j => ℝ ∙ g j) = s.sup (fun j => ℝ ∙ f j) := by
        apply Finset.sup_congr rfl
        intro j hj
        rw [hg j hj]
      rw [Finset.sup_insert, hfold, show g i = v from Function.update_self .., ←sup_assoc,
        card_insert_of_notMem hi]
      change _ ≤ dim (P' ⊔ s.sup (fun j => ℝ ∙ f j))
      rw [hdim] at hspan
      omega

end Transversal
end UniformMask


open Finset Submodule Module
open OMA.S_mo_227463

namespace UniformMask

section Blocks
variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

def blocks (N : ℕ) (P : Submodule ℝ V) : Submodule ℝ (Fin N → V) :=
  Submodule.pi Set.univ (fun _ => P)

lemma blocks_sup (N : ℕ) (P Q : Submodule ℝ V) :
    blocks N (P ⊔ Q) = blocks N P ⊔ blocks N Q := by
  classical
  apply le_antisymm
  · intro y hy
    have h (i : Fin N) := Submodule.mem_sup.mp (hy i (Set.mem_univ _))
    choose a ha b hb he using h
    exact Submodule.mem_sup.mpr ⟨a,fun i _ => ha i,b,fun i _ => hb i,funext he⟩
  · apply sup_le
    · exact fun _ hx i hi => (show P ≤ P ⊔ Q from le_sup_left) (hx i hi)
    · exact fun _ hx i hi => (show Q ≤ P ⊔ Q from le_sup_right) (hx i hi)

def blockEquiv (N : ℕ) (P : Submodule ℝ V) : blocks N P ≃ₗ[ℝ] (Fin N → P) where
  toFun x i := ⟨x.val i,x.property i (Set.mem_univ _)⟩
  invFun f := ⟨fun i => (f i).val,fun i _ => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dim_blocks [FiniteDimensional ℝ V] (N : ℕ) (P : Submodule ℝ V) :
    dim (blocks N P) = N * dim P := by
  rw [show dim (blocks N P) = finrank ℝ (Fin N → P) from (blockEquiv N P).finrank_eq]
  simp [finrank_pi_fintype,dim]

lemma sup_lines (s : Finset I) (f : I → V) :
    s.sup (fun i => ℝ ∙ f i) = span ℝ (f '' (s : Set I)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, ih, Set.image_insert_eq, Submodule.span_insert]

lemma sup_blocks (s : Finset I) (N : ℕ) (f : I → V) :
    s.sup (fun i => blocks N (ℝ ∙ f i)) = blocks N (span ℝ (f '' (s : Set I))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blocks]
  | insert i s _ ih => simp [Finset.sup_insert, ih, Set.image_insert_eq, Submodule.span_insert, blocks_sup]

end Blocks

def stackedColumn {M N T : ℕ} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    (t : Fin T) (i : Fin N) : Fin M → ℝ := X i t • feature B t

lemma independent_iff_fullRank {M N T : ℕ} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ) :
    LinearIndependent ℝ (stackedColumn B X) ↔ fullRank (stack B X) := by
  classical
  rw [Fintype.linearIndependent_iff]
  have h (c : Fin T → ℝ) :
      (∑ t, c t • stackedColumn B X t) = 0 ↔ kernelVector (stack B X) c := by
    have he (j : Fin M) (i : Fin N) :
        (∑ t, c t • stackedColumn B X t) i j = ∑ t, stack B X (j,i) t * c t := by
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro t _
      cases hb : B t j <;> simp [stack,stackedColumn,feature_apply,hb,mul_comm]
    constructor
    · rintro hz ⟨j,i⟩
      rw [← he,hz]
      rfl
    · intro hz
      funext i j
      exact (he j i).trans (hz (j,i))
  simp only [h,fullRank]

def densityTest {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.card ≤ N * dim (rowSpace B S)

lemma density_of_fullRank {M N T : ℕ} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    (hx : fullRank (stack B X)) : densityTest B N := by
  classical
  intro S
  let f := stackedColumn B X
  have hind : LinearIndependent ℝ (fun t : S => f t) :=
    ((independent_iff_fullRank B X).2 hx).comp _ Subtype.val_injective
  have hle : span ℝ (Set.range (fun t : S => f t)) ≤ blocks N (rowSpace B S) := by
    apply span_le.mpr
    rintro _ ⟨t,rfl⟩ i _
    exact (rowSpace B S).smul_mem _ (feature_mem B t.property)
  rw [←dim_blocks]
  have hr := finrank_span_eq_card hind
  simpa [Set.finrank,dim,hr] using Submodule.finrank_mono hle

lemma fullRank_of_density {M N T : ℕ} (B : Fin T → Fin M → Bool) (h : densityTest B N) :
    ∃ X : Fin N → Fin T → ℝ, fullRank (stack B X) := by
  classical
  let W := fun t => blocks N (ℝ ∙ feature B t)
  have hhall (E : Finset (Fin T)) (_ : E ⊆ univ) :
      dim (⊥ : Submodule ℝ (Fin N → Fin M → ℝ)) + E.card ≤ dim (⊥ ⊔ E.sup W) := by
    rw [bot_sup_eq, show E.sup W = blocks N (span ℝ (feature B '' (E : Set _))) from sup_blocks E N (feature B),dim_blocks,←rowSpace_eq]
    simpa [dim] using h E
  obtain ⟨f,hf,hcard⟩ := independent_selection W univ ⊥ hhall
  have al (i : Fin N) (t : Fin T) : ∃ c : ℝ, c • feature B t = f t i :=
    Submodule.mem_span_singleton.mp ((hf t (mem_univ t)) i (Set.mem_univ _))
  choose X hX using al
  refine ⟨X,(independent_iff_fullRank B X).1 ?_⟩
  have he : stackedColumn B X = f := funext fun t => funext fun i => hX i t
  rw [he,linearIndependent_iff_card_le_finrank_span]
  rw [bot_sup_eq,sup_lines,Finset.coe_univ,Set.image_univ] at hcard
  simpa [dim,Set.finrank] using hcard

end UniformMask

open Finset Matrix Polynomial
open OMA.S_mo_227463

namespace UniformMask

def asMatrix {M N T : ℕ} (B : Fin T → Fin M → Bool) (A : Fin N → Fin T → ℝ) :
    Matrix (Fin M × Fin N) (Fin T) ℝ := Matrix.of (stack B A)

lemma fullRank_iff_gram {M N T : ℕ} (B : Fin T → Fin M → Bool) (A : Fin N → Fin T → ℝ) :
    fullRank (stack B A) ↔ ((asMatrix B A).transpose * asMatrix B A).det ≠ 0 := by
  let H := asMatrix B A
  have h1 : fullRank (stack B A) ↔ LinearMap.ker H.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    constructor
    · intro h c hc
      exact funext (h c (fun i => congrFun hc i))
    · intro h c hc t
      exact congrFun (h c (funext hc)) t
  rw [h1,← Matrix.ker_mulVecLin_transpose_mul_self H,LinearMap.ker_eq_bot]
  change Function.Injective (H.transpose*H).mulVec ↔ _
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

noncomputable def stackPolynomial {M N T : ℕ} (B : Fin T → Fin M → Bool)
    (A D : Fin N → Fin T → ℝ) : Matrix (Fin M × Fin N) (Fin T) (Polynomial ℝ) :=
  Matrix.of (fun p t => if B t p.1 then (1-X)*C (A p.2 t) + X*C (D p.2 t) else 0)

lemma eval_stackPolynomial {M N T : ℕ} (B : Fin T → Fin M → Bool)
    (A D : Fin N → Fin T → ℝ) (t : ℝ) :
    (stackPolynomial B A D).map (Polynomial.evalRingHom t) = asMatrix B (segment A D t) := by
  ext p j
  cases hb : B j p.1 <;>
    (simp [stackPolynomial,asMatrix,stack,segment,hb]; try ring)

noncomputable def gramPolynomial {M N T : ℕ} (B : Fin T → Fin M → Bool)
    (A D : Fin N → Fin T → ℝ) : Polynomial ℝ :=
  ((stackPolynomial B A D).transpose * stackPolynomial B A D).det

lemma eval_gramPolynomial {M N T : ℕ} (B : Fin T → Fin M → Bool)
    (A D : Fin N → Fin T → ℝ) (t : ℝ) :
    (gramPolynomial B A D).eval t ≠ 0 ↔ fullRank (stack B (segment A D t)) := by
  rw [fullRank_iff_gram]
  unfold gramPolynomial
  rw [←Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_mul, Matrix.transpose_map, eval_stackPolynomial]

lemma segment_zero {N T : ℕ} (A D : Fin N → Fin T → ℝ) : segment A D 0 = A := by
  funext i
  simp [segment]

lemma segment_one {N T : ℕ} (A D : Fin N → Fin T → ℝ) : segment A D 1 = D := by
  funext i
  simp [segment]

noncomputable def minorsPolynomial {N T : ℕ} (A D : Fin N → Fin T → ℝ) : Polynomial ℝ :=
  ∏ e : Fin N ↪ Fin T, minorPolynomial A D e

lemma eval_minorsPolynomial {N T : ℕ} (A D : Fin N → Fin T → ℝ) (t : ℝ) :
    (minorsPolynomial A D).eval t ≠ 0 ↔ ∀ e : Fin N ↪ Fin T, (minor (segment A D t) e).det ≠ 0 := by
  classical
  simp [minorsPolynomial,Polynomial.eval_prod,Finset.prod_ne_zero_iff,eval_minorPolynomial]

lemma exists_all_minors {N T : ℕ} : ∃ D : Fin N → Fin T → ℝ, ∀ e : Fin N ↪ Fin T, (minor D e).det ≠ 0 := by
  classical
  apply Exists.imp (fun _ h => h.2) (simultaneous (⊤ : Submodule ℝ (Fin T → ℝ)) ?_)
  intro e
  let D : Fin N → Fin T → ℝ := fun i => Pi.single (e i) 1
  have he : minor D e = 1 := by
    ext i j
    simp [D,minor,Pi.single_apply,Matrix.one_apply,eq_comm]
  exact ⟨D,by simp,by rw [he,Matrix.det_one]; exact one_ne_zero⟩

lemma density_iff_exists {M N T : ℕ} (B : Fin T → Fin M → Bool) :
    densityTest B N ↔ ∃ A : Fin N → Fin T → ℝ,
      (∀ e : Fin N ↪ Fin T, (minor A e).det ≠ 0) ∧ fullRank (stack B A) := by
  classical
  constructor
  · intro h
    obtain ⟨A,hA⟩ := fullRank_of_density B h
    obtain ⟨D,hD⟩ := exists_all_minors (N:=N) (T:=T)
    let p := gramPolynomial B A D
    let q := minorsPolynomial A D
    have hp : p ≠ 0 := by
      intro hz
      have ht := (eval_gramPolynomial B A D 0).2 (by simpa [segment_zero] using hA)
      simp [show gramPolynomial B A D = 0 from hz] at ht
    have hq : q ≠ 0 := by
      intro hz
      have ht := (eval_minorsPolynomial A D 1).2 (by simpa [segment_one] using hD)
      simp [show minorsPolynomial A D = 0 from hz] at ht
    have hx : ∃ t : ℝ, (p*q).eval t ≠ 0 := by
      by_contra! hn
      exact (mul_ne_zero hp hq) (Polynomial.funext (fun t => by simp [hn]))
    obtain ⟨t,ht⟩ := hx
    rw [Polynomial.eval_mul, mul_ne_zero_iff] at ht
    exact ⟨segment A D t,(eval_minorsPolynomial A D t).1 ht.2,(eval_gramPolynomial B A D t).1 ht.1⟩
  · rintro ⟨A,_,hr⟩
    exact density_of_fullRank B A hr

/-- Once attainable, full rank and general position fail at only finitely many
parameters on the line from any input Y to one fixed good matrix. -/
lemma generically_full {M N T : ℕ} (B : Fin T → Fin M → Bool) (h : densityTest B N) :
    ∃ D : Fin N → Fin T → ℝ, ∀ Y : Fin N → Fin T → ℝ, ∃ bad : Finset ℝ,
      ∀ t ∉ bad, generalPosition (segment Y D t) ∧ fullRank (stack B (segment Y D t)) := by
  classical
  obtain ⟨D,hd,hr⟩ := (density_iff_exists B).1 h
  refine ⟨D,fun Y => ?_⟩
  let p := gramPolynomial B Y D * minorsPolynomial Y D
  have h1 : p.eval 1 ≠ 0 := by
    rw [show p.eval 1 = _ from Polynomial.eval_mul]
    exact mul_ne_zero ((eval_gramPolynomial B Y D 1).2 (by simpa [segment_one] using hr))
      ((eval_minorsPolynomial Y D 1).2 (by simpa [segment_one] using hd))
  have hp : p ≠ 0 := fun hz => h1 (by simp [hz])
  refine ⟨p.roots.toFinset,?_⟩
  intro t ht
  have hne : p.eval t ≠ 0 := fun hz => ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 hz))
  change ((gramPolynomial B Y D) * (minorsPolynomial Y D)).eval t ≠ 0 at hne
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hne
  exact ⟨generalPosition_of_minors _ ((eval_minorsPolynomial Y D t).1 hne.2),
    (eval_gramPolynomial B Y D t).1 hne.1⟩

end UniformMask

theorem OMA.solution : type_of% @OMA.S_mo_227463.main := by
  constructor
  · intro N M T B _ _
    constructor
    · rw [UniformMask.rankTest_iff_separates]
      exact ⟨UniformMask.necessary B, fun hs _ hg => OMA.MaskProof.isolated hg hs⟩
    · constructor
      · rintro ⟨X,_,hx⟩
        exact UniformMask.density_of_fullRank B X hx
      · intro h
        obtain ⟨X,hm,hx⟩ := (UniformMask.density_iff_exists B).1 h
        exact ⟨X,UniformMask.generalPosition_of_minors X hm,hx⟩
  · exact ⟨2, 4, 6, OMA.MaskProof.mask, _, _, by decide, by decide,
      OMA.MaskProof.position (OMA.MaskProof.distinctSamples 5 (Or.inl rfl)),
      OMA.MaskProof.position (OMA.MaskProof.distinctSamples (11/7) (Or.inr rfl)),
      OMA.MaskProof.good, OMA.MaskProof.bad⟩
