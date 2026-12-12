import OMAReductions.R_mo_441947_R2

/-!
# Reducing the asymmetric triangle problem to five distinct roots

Source: https://mathoverflow.net/questions/441947
Credit: @koganei
Uses: parent board note #944091, which proposed a seven-root bound
by holding the endpoints fixed. The derivative splitting lemma has its
own source credit below.

A degree-constrained area minimizer exists even if we allow both
endpoints to move. There are at most three contacts with the given
triangle, including base contacts. With six or more distinct roots,
perturb the factor containing each distinct root once. A small constant
minus a squared cubic is positive on all contacts and has strictly
negative integral against the remaining factor. Simple roots persist
under the perturbation. When an endpoint moves outwards, the old
polynomial is nonpositive on the newly included part of the lobe.
Thus the area decreases. This gives the five-root theorem for every
placement of the apex, without assuming symmetry.

The two remaining cases use only normalized affine products with
positive integer exponents. They allow arbitrary multiplicities.
-/

namespace OMA.R_mo_441947_R2_H2_R1

open Set Filter Polynomial
open OMA.S_mo_441947 (shoulder)
open scoped Interval Topology Polynomial

/-- At most one distinct root outside the closed lobe. -/
def H1 : Prop :=
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  ∀ (E : Finset ℝ) (m : ℝ → ℕ) (L U a h : ℝ),
    let f := fun x => h * ∏ r ∈ E, ((x-r)/(-r))^(m r)
    (E.card ≤ 3) → L ∈ E → U ∈ E →
    (∀ r ∈ E, r ≤ L ∨ U ≤ r) → (∀ r ∈ E, 0 < m r) →
    L ≤ -1 → 1 ≤ U → a ∈ Icc (-1) 1 → 0 < h → 1 ≤ f a →
    (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ f x) →
    (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ f x) →
    1 / (∫ x in L..U, f x) ≤ sSup G

/-- Two or three distinct roots outside the closed lobe. -/
def H2 : Prop :=
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  ∀ (E : Finset ℝ) (m : ℝ → ℕ) (L U a h : ℝ),
    let f := fun x => h * ∏ r ∈ E, ((x-r)/(-r))^(m r)
    (4 ≤ E.card ∧ E.card ≤ 5) → L ∈ E → U ∈ E →
    (∀ r ∈ E, r ≤ L ∨ U ≤ r) → (∀ r ∈ E, 0 < m r) →
    L ≤ -1 → 1 ≤ U → a ∈ Icc (-1) 1 → 0 < h → 1 ≤ f a →
    (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ f x) →
    (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ f x) →
    1 / (∫ x in L..U, f x) ≤ sSup G

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a335340.lean#L297-L305 (via LTS Wiki)
theorem partB_splits_derivative (p : ℝ[X]) (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := natDegree_derivative_le p
  have h3 := card_roots' (derivative p)
  by_cases h0 : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h0]
    simp
  · omega

/-- The logarithmic derivative decreases between successive roots, even
on a negative lobe. -/
lemma log_slope_mono (p : ℝ[X]) (hp : p.Splits) {x y : ℝ} (hxy : x < y)
    (hn : ∀ z ∈ Icc x y, p.eval z ≠ 0) :
    p.derivative.eval y / p.eval y ≤ p.derivative.eval x / p.eval x := by
  rw [hp.eval_derivative_div_eval_of_ne_zero (hn _ (right_mem_Icc.mpr hxy.le)),
      hp.eval_derivative_div_eval_of_ne_zero (hn _ (left_mem_Icc.mpr hxy.le))]
  refine Multiset.sum_map_le_sum_map _ _ ?_
  intro z hz
  have hout : ¬ z ∈ Icc x y := fun h => hn z h ((mem_roots
    (ne_zero_of_mem_roots hz)).mp hz)
  rcases lt_or_ge z x with h|h
  · exact one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub_right hxy.le z)
  · have hy : y < z := lt_of_not_ge (fun hy => hout ⟨h,hy⟩)
    rw [← neg_sub z y, ← neg_sub z x, div_neg, div_neg, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (sub_pos.mpr hy) (sub_le_sub_left hxy.le z)

lemma slope_between (p : ℝ[X]) {x y c : ℝ} (hxy : x < y)
    (h : p.eval y > p.eval x + c * (y-x)) :
    ∃ t ∈ Ioo x y, c < p.derivative.eval t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun u => p.eval u)
    (fun u => p.derivative.eval u) hxy p.continuousOn (fun u _ => p.hasDerivAt u)
  exact ⟨t,ht,he ▸ (lt_div_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)⟩

lemma slope_between' (p : ℝ[X]) {x y c : ℝ} (hxy : x < y)
    (h : p.eval y < p.eval x + c * (y-x)) :
    ∃ t ∈ Ioo x y, p.derivative.eval t < c := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun u => p.eval u)
    (fun u => p.derivative.eval u) hxy p.continuousOn (fun u _ => p.hasDerivAt u)
  exact ⟨t,ht,he ▸ (div_lt_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)⟩

/-- Two contacts on the same side give a local dip in the absolute
derivative between them, contrary to the preceding inequality applied to p'. -/
lemma contacts (p : ℝ[X]) (hp : p.Splits) (hd : 2 ≤ p.natDegree)
    {x y c b : ℝ} (hxy : x < y)
    (h : ∀ z ∈ Ioo x y, c*z + b ≤ p.eval z ∧ 0 < p.eval z)
    (hx : p.eval x = c*x+b) (hy : p.eval y = c*y+b)
    (hs : (c < 0 ∧ p.derivative.eval x = c ∧ 0 < p.eval x) ∨
      (0 < c ∧ p.derivative.eval y = c ∧ 0 < p.eval y)) : False := by
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ Ioo x y, c*z+b < p.eval z := by
    by_contra! h'
    have he : p = C c * X + C b := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Ioo_infinite hxy).mono ?_
      intro z hz
      change p.eval z = _
      simpa using (h' z hz).antisymm (h z hz).1
    have hd' := natDegree_add_le (C c * X) (C b)
    rw [he] at hd
    have h1 := natDegree_C_mul_le c (X : ℝ[X])
    rw [natDegree_X] at h1
    rw [natDegree_C] at hd'
    omega
  obtain ⟨u, hu, hu'⟩ := slope_between (c := c) p hz.1 (by linarith)
  obtain ⟨v, hv, hv'⟩ := slope_between' (c := c) p hz.2 (by linarith)
  have huv := hu.2.trans hv.1
  have hn : ∀ t ∈ Ioo x y, 0 < p.eval t := fun t ht => (h t ht).2
  have hm := partB_splits_derivative p hp
  obtain ⟨w, hw, hw'⟩ := slope_between' (c := 0) p.derivative huv (by linarith)
  rcases hs with ⟨hc,hex,hpx⟩|⟨hc,hey,hpy⟩
  · have hn' : ∀ t ∈ Ioo x y, p.derivative.eval t < 0 := by
      intro t ht
      have ht' := log_slope_mono p hp ht.1 (by
        intro r hr
        rcases hr.1.eq_or_lt with e|e
        · exact e ▸ hpx.ne'
        · exact (hn r ⟨e,hr.2.trans_lt ht.2⟩).ne')
      rw [hex] at ht'
      have hh := ht'.trans_lt (div_neg_of_neg_of_pos hc hpx)
      rw [div_lt_iff₀ (hn t ht), zero_mul] at hh
      exact hh
    obtain ⟨r,hr,hr'⟩ := slope_between (c := 0) p.derivative hu.1 (by linarith)
    have hsub : Icc r w ⊆ Ioo x y :=
      fun _ ht => ⟨hr.1.trans_le ht.1, ht.2.trans_lt (hw.2.trans hv.2)⟩
    have hrw := hr.2.trans hw.1
    have hm' := log_slope_mono p.derivative hm hrw
      (fun t ht => (hn' t (hsub ht)).ne)
    exact (not_lt.mpr hm') ((div_neg_of_pos_of_neg hr' (hn' r
      (hsub (left_mem_Icc.mpr hrw.le)))).trans
      (div_pos_of_neg_of_neg hw' (hn' w (hsub (right_mem_Icc.mpr hrw.le)))))
  · have hn' : ∀ t ∈ Ioo x y, 0 < p.derivative.eval t := by
      intro t ht
      have ht' := log_slope_mono p hp ht.2 (by
        intro r hr
        rcases hr.2.eq_or_lt with e|e
        · exact e.symm ▸ hpy.ne'
        · exact (hn r ⟨ht.1.trans_le hr.1,e⟩).ne')
      rw [hey] at ht'
      exact (div_pos_iff_of_pos_right (hn t ht)).mp ((div_pos hc hpy).trans_le ht')
    obtain ⟨r,hr,hr'⟩ := slope_between (c := 0) p.derivative hv.2 (by linarith)
    have hsub : Icc w r ⊆ Ioo x y :=
      fun _ ht => ⟨(hu.1.trans hw.1).trans_le ht.1, ht.2.trans_lt hr.2⟩
    have hwr := hw.2.trans hr.1
    have hm' := log_slope_mono p.derivative hm hwr
      (fun t ht => (hn' t (hsub ht)).ne')
    exact (not_lt.mpr hm') ((div_neg_of_neg_of_pos hw' (hn' w
      (hsub (left_mem_Icc.mpr hwr.le)))).trans
      (div_pos hr' (hn' r (hsub (right_mem_Icc.mpr hwr.le)))))

lemma tangent (p : ℝ[X]) {x c b L R : ℝ} (hx : x ∈ Ioo L R)
    (h : ∀ z ∈ Icc L R, c*z+b ≤ p.eval z) (he : p.eval x = c*x+b) :
    p.derivative.eval x = c := by
  have hmin : IsLocalMin (fun z => p.eval z - (c*z+b)) x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact sub_nonpos.mpr he.le |>.trans (sub_nonneg.mpr (h z (Ioo_subset_Icc_self hz)))
  have hd := hmin.hasDerivAt_eq_zero ((p.hasDerivAt x).sub
    (((hasDerivAt_id' x).const_mul c).add_const b))
  simpa using sub_eq_zero.mp hd

lemma pin {P : ℝ → Prop} (h : ∀ x y, x < y → P x → P y → False) :
    ∃ r : ℝ, ∀ x, P x → x = r := by
  by_cases hex : ∃ r, P r
  · obtain ⟨r,hr⟩ := hex
    refine ⟨r,fun x hx => le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
    · exact fun h' => h r x h' hr hx
    · exact fun h' => h x r h' hx hr
  · exact ⟨0,fun x hx => (hex ⟨x,hx⟩).elim⟩

/-- Includes a possible base contact. No simplicity of the endpoint
roots or symmetry of either the lobe or the inscribed triangle is needed. -/
lemma contact_locations {p : ℝ[X]} {a : ℝ} (hp : p.Splits) (hd : 2 ≤ p.natDegree)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ l r : ℝ,
      (∀ x ∈ Icc (-1) a, p.eval x = (x+1)/(a+1) → x = a ∨ x = l) ∧
      (∀ x ∈ Icc a 1, p.eval x = (1-x)/(1-a) → x = a ∨ x = r) := by
  have hl' : ∀ z ∈ Icc (-1) a, 1/(a+1)*z+1/(a+1) ≤ p.eval z := by
    intro z hz
    convert hl z hz using 1
    ring
  have hr' : ∀ z ∈ Icc a 1, -(1/(1-a))*z+1/(1-a) ≤ p.eval z := by
    intro z hz
    convert hr z hz using 1
    ring
  obtain ⟨l,hlp⟩ := pin (P := fun x => x ∈ Ico (-1) a ∧ p.eval x = (x+1)/(a+1)) (by
    rintro x y hxy ⟨⟨hx,_⟩,ex⟩ ⟨⟨_,hy⟩,ey⟩
    have ha : 0 < a+1 := by linarith
    have ey' : p.eval y = 1/(a+1)*y+1/(a+1) := by rw [ey]; ring
    apply contacts p hp hd hxy _ (c := 1/(a+1)) (b := 1/(a+1)) (by rw [ex]; ring) ey'
    · exact Or.inr ⟨by positivity, tangent p ⟨hx.trans_lt hxy,hy⟩ hl' ey',
        ey.symm ▸ div_pos (by linarith) ha⟩
    · intro z hz
      exact ⟨hl' z ⟨hx.trans hz.1.le, hz.2.le.trans hy.le⟩,
        (div_pos (by linarith [hz.1]) ha).trans_le
          (hl z ⟨hx.trans hz.1.le, hz.2.le.trans hy.le⟩)⟩)
  obtain ⟨r,hrp⟩ := pin (P := fun x => x ∈ Ioc a 1 ∧ p.eval x = (1-x)/(1-a)) (by
    rintro x y hxy ⟨⟨hx,_⟩,ex⟩ ⟨⟨_,hy⟩,ey⟩
    have ha : 0 < 1-a := by linarith
    have ex' : p.eval x = -(1/(1-a))*x+1/(1-a) := by rw [ex]; ring
    apply contacts p hp hd hxy _ (c := -(1/(1-a))) (b := 1/(1-a)) ex' (by rw [ey]; ring)
    · exact Or.inl ⟨neg_neg_of_pos (by positivity), tangent p ⟨hx,hxy.trans_le hy⟩ hr' ex',
        ex.symm ▸ div_pos (by linarith) ha⟩
    · intro z hz
      exact ⟨hr' z ⟨hx.le.trans hz.1.le, hz.2.le.trans hy⟩,
        (div_pos (by linarith [hz.2]) ha).trans_le
          (hr z ⟨hx.le.trans hz.1.le, hz.2.le.trans hy⟩)⟩)
  exact ⟨l,r,fun x hx he => or_iff_not_imp_left.mpr (fun hn =>
      hlp x ⟨⟨hx.1,hx.2.lt_of_ne hn⟩,he⟩),
    fun x hx he => or_iff_not_imp_left.mpr (fun hn =>
      hrp x ⟨⟨hx.1.lt_of_ne (Ne.symm hn),hx.2⟩,he⟩)⟩

lemma vanishing_test {p : ℝ[X]} {a : ℝ} (hp : p.Splits) (hd : 2 ≤ p.natDegree)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ Q : ℝ[X], Q.natDegree = 6 ∧ (∀ x, 0 ≤ Q.eval x) ∧ Q.eval a = 0 ∧
      (∀ x ∈ Icc (-1) a, p.eval x = (x+1)/(a+1) → Q.eval x = 0) ∧
      (∀ x ∈ Icc a 1, p.eval x = (1-x)/(1-a) → Q.eval x = 0) := by
  obtain ⟨l,r,H,K⟩ := contact_locations hp hd hl hr
  refine ⟨((X-C a)*(X-C l)*(X-C r))^2,?_,?_,by simp,?_,?_⟩
  · have h : ∀ z : ℝ, (X-C z : ℝ[X]) ≠ 0 := X_sub_C_ne_zero
    rw [natDegree_pow, natDegree_mul (mul_ne_zero (h a) (h l)) (h r),
      natDegree_mul (h a) (h l), natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  · intro x
    rw [eval_pow]
    exact sq_nonneg _
  · intro x hx he
    rcases H x hx he with rfl|rfl <;> simp
  · intro x hx he
    rcases K x hx he with rfl|rfl <;> simp

lemma index_slopes {n : ℕ} (s : Multiset ℝ) (hn : s.card = n) :
    ∃ b : Fin n → ℝ, (∀ i, b i ∈ s) ∧ ∀ x : ℝ,
      (s.map (fun t => 1-t*x)).prod = ∏ i, (1-b i*x) := by
  have h : s.toList.length = n := s.length_toList.trans hn
  clear hn
  subst n
  refine ⟨s.toList.get,fun i => Multiset.mem_toList.mp (List.get_mem _ _),?_⟩
  intro x
  have he := List.map_ofFn (f := s.toList.get) (g := fun t => 1-t*x)
  rw [List.ofFn_get] at he
  simpa only [Multiset.prod_map_toList, List.prod_ofFn, Function.comp_def] using
    congrArg List.prod he

lemma slope_ends {L U r : ℝ} (hL : L < 0) (hU : 0 < U)
    (hr : ¬r ∈ Ioo L U) : 0 ≤ 1-r⁻¹*L ∧ 0 ≤ 1-r⁻¹*U := by
  by_cases h : L < r
  · have h' : U ≤ r := le_of_not_gt (fun h' => hr ⟨h,h'⟩)
    have hp := hU.trans_le h'
    rw [← div_eq_inv_mul, ← div_eq_inv_mul]
    constructor <;> apply sub_nonneg.mpr <;> rw [div_le_iff₀ hp] <;> linarith
  · have h' : r < 0 := (le_of_not_gt h).trans_lt hL
    rw [← div_eq_inv_mul, ← div_eq_inv_mul]
    constructor <;> apply sub_nonneg.mpr <;> rw [div_le_iff_of_neg h'] <;> linarith

/-- Normalize each affine factor to have value one at zero. Pad a degree
shortfall by constant factors, so all competitors use the same compact box. -/
lemma normalize {p : ℝ[X]} {n : ℕ} {L U : ℝ} (hL : L < 0) (hU : 0 < U)
    (hp : p.Splits) (hd : p.natDegree ≤ n)
    (hpos : ∀ x ∈ Ioo L U, 0 < p.eval x) :
    ∃ b : Fin n → ℝ, (∀ i, 0 ≤ 1-b i*L ∧ 0 ≤ 1-b i*U) ∧
      ∀ x, p.eval x = p.eval 0 * ∏ i, (1-b i*x) := by
  let s := (p.roots.map (fun r => r⁻¹)) + Multiset.replicate (n-p.natDegree) (0 : ℝ)
  obtain ⟨b,hb,he⟩ := index_slopes (n := n) s (by
    simp [s,splits_iff_card_roots.mp hp,Nat.add_sub_of_le hd])
  have hroot : ∀ r ∈ p.roots, ¬ r ∈ Ioo L U :=
    fun r hr h => (hpos r h).ne' ((mem_roots (ne_zero_of_mem_roots hr)).mp hr)
  refine ⟨b,?_,?_⟩
  · intro i
    rcases Multiset.mem_add.mp (hb i) with h|h
    · obtain ⟨r,hr,he'⟩ := Multiset.mem_map.mp h
      rw [← he']
      exact slope_ends hL hU (hroot r hr)
    · have he' : b i = 0 := (Multiset.mem_replicate.mp h).2
      simp [he']
  · intro x
    rw [← he, hp.eval_eq_prod_roots x, hp.eval_eq_prod_roots 0]
    simp only [s, Multiset.map_add, Multiset.map_replicate, zero_mul, sub_zero,
      Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one, Multiset.map_map,
      Function.comp_def, mul_assoc]
    congr 1
    rw [← Multiset.prod_map_mul]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro r hr
    have hr0 : r ≠ 0 := by
      intro he'
      apply hroot r hr
      exact he'.symm ▸ (show (0:ℝ) ∈ Ioo L U from ⟨hL,hU⟩)
    field_simp
    ring

lemma affine_nonneg {L U b x : ℝ} (hL : 0 ≤ 1-b*L) (hU : 0 ≤ 1-b*U)
    (hx : x ∈ Icc L U) : 0 ≤ 1-b*x := by
  rcases le_total 0 b with hb|hb
  · exact hU.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 hb) 1)
  · exact hL.trans (sub_le_sub_left (mul_le_mul_of_nonpos_left hx.1 hb) 1)

lemma affine_pos {L U b x : ℝ} (hL : 0 ≤ 1-b*L) (hU : 0 ≤ 1-b*U)
    (hx : x ∈ Ioo L U) : 0 < 1-b*x := by
  rcases lt_trichotomy 0 b with hb|hb|hb
  · exact hU.trans_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hx.2 hb) 1)
  · simp [← hb]
  · exact hL.trans_lt (sub_lt_sub_left (mul_lt_mul_of_neg_left hx.1 hb) 1)

lemma denormalize {n : ℕ} (c : ℝ) (b : Fin n → ℝ) :
    ∃ p : ℝ[X], p.Splits ∧ p.natDegree ≤ n ∧ ∀ x,
      p.eval x = c * ∏ i, (1-b i*x) := by
  let f := fun i => (1 : ℝ[X])-C (b i)*X
  have h1 : ∀ i, (f i).natDegree ≤ 1 := by
    intro i
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le (b i) X).trans (by simp)))
  refine ⟨C c * ∏ i, f i, (Splits.C c).mul (Splits.prod (fun i _ =>
    Splits.of_natDegree_le_one (h1 i))), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    exact (Finset.sum_le_sum (fun i _ => h1 i)).trans (by simp)
  · intro x
    simp [f,eval_prod]

lemma center_lower {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc (-1) 1)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ f x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ f x) :
    1/2 ≤ f 0 := by
  rcases le_total 0 a with h|h
  · apply le_trans _ (hl 0 ⟨by norm_num,h⟩)
    rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < a+1)]
    linarith [ha.2]
  · apply le_trans _ (hr 0 ⟨h,by norm_num⟩)
    rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < 1-a)]
    linarith [ha.1]

/-- A fixed degree and an area bound control both distances to the
endpoints. This permits variation of the endpoints in the extremal problem. -/
lemma box_bounds {n : ℕ} {L U c R : ℝ} {b : Fin n → ℝ}
    (hL : L ≤ -1) (hU : 1 ≤ U) (hc : 1/2 ≤ c)
    (hb : ∀ i, 0 ≤ 1-b i*L ∧ 0 ≤ 1-b i*U)
    (hi : (∫ x in L..U, c * ∏ i, (1-b i*x)) ≤ R) :
    -(4*2^n*R) ≤ L ∧ U ≤ 4*2^n*R ∧ c ≤ 4*2^n*R ∧
    ∀ i, b i ∈ Icc (-1) 1 := by
  let f := fun x => c * ∏ i, (1-b i*x)
  have hf : Continuous f := by unfold f; fun_prop
  have hc' : 0 ≤ c := by linarith
  have ha : ∀ x ∈ Icc L U, 0 ≤ f x := by
    intro x hx
    exact mul_nonneg hc' (Finset.prod_nonneg (fun i _ =>
      affine_nonneg (hb i).1 (hb i).2 hx))
  have hd : ∀ x ∈ Icc (L/2) (U/2), c * (1/2)^n ≤ f x := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ hc'
    have hprod : (1/2:ℝ)^n = ∏ _i : Fin n, (1/2 : ℝ) := by simp
    rw [hprod]
    refine Finset.prod_le_prod (by intros; norm_num) (fun i _ => ?_)
    have h := affine_nonneg (hb i).1 (hb i).2
      (show (2*x) ∈ Icc L U from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    linarith
  have hbound : (U/2-L/2) * (c * (1/2)^n) ≤ R := calc
    _ = ∫ _x in L/2..U/2, c * (1/2)^n := by rw [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ ∫ x in L/2..U/2, f x :=
      intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const)
        (hf.intervalIntegrable _ _) hd
    _ ≤ ∫ x in L..U, f x :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
          (fun x hx => ha x (Ioc_subset_Icc_self hx))) (hf.intervalIntegrable _ _)
    _ ≤ R := hi
  have hfin : (U-L)*c*2 ≤ 4*2^n*R := by
    have hpow : 0 < (2:ℝ)^n := by positivity
    rw [div_pow, one_pow] at hbound
    field_simp at hbound
    linarith
  have hfin' : U-L ≤ 4*2^n*R := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith,?_⟩
  intro i
  have h1 := affine_nonneg (hb i).1 (hb i).2
    (show (-1:ℝ) ∈ Icc L U from ⟨hL,by linarith⟩)
  have h2 := affine_nonneg (hb i).1 (hb i).2
    (show (1:ℝ) ∈ Icc L U from ⟨by linarith,hU⟩)
  exact ⟨by linarith,by linarith⟩

lemma closed_all {D : Type} [TopologicalSpace D] {ι : Type} {P : D → ι → Prop}
    (h : ∀ i, IsClosed {v | P v i}) : IsClosed {v | ∀ i, P v i} := by
  simpa only [← ofPred_forall] using isClosed_iInter h

lemma closed_and {D : Type} [TopologicalSpace D] {P Q : D → Prop}
    (h : IsClosed {v | P v}) (k : IsClosed {v | Q v}) : IsClosed {v | P v ∧ Q v} :=
  h.inter k

/- Minimize the area with the triangle and degree bound fixed. Neither
lobe endpoint is prescribed. -/
set_option maxHeartbeats 1200000 in
lemma minimum_shape {n : ℕ} {a : ℝ} (ha : a ∈ Icc (-1) 1)
    (p : ℝ[X]) (L U : ℝ) (hs : p.Splits) (hd : p.natDegree ≤ n)
    (hL : L ≤ -1) (hU : 1 ≤ U) (he : p.eval L = 0) (hf : p.eval U = 0)
    (hp : ∀ x ∈ Ioo L U, 0 < p.eval x) (ht : 1 ≤ p.eval a)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ (q : ℝ[X]) (V W : ℝ), q.Splits ∧ q.natDegree ≤ n ∧
      V ≤ -1 ∧ 1 ≤ W ∧ q.eval V = 0 ∧ q.eval W = 0 ∧
      (∀ x ∈ Ioo V W, 0 < q.eval x) ∧ 1 ≤ q.eval a ∧
      (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ q.eval x) ∧
      (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ q.eval x) ∧
      ∀ (g : ℝ[X]) (A B : ℝ), g.Splits → g.natDegree ≤ n →
        A ≤ -1 → 1 ≤ B → g.eval A = 0 → g.eval B = 0 →
        (∀ x ∈ Ioo A B, 0 < g.eval x) → 1 ≤ g.eval a →
        (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ g.eval x) →
        (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ g.eval x) →
        (∫ x in V..W, q.eval x) ≤ ∫ x in A..B, g.eval x := by
  let F : (ℝ × ℝ × ℝ × (Fin n → ℝ)) → ℝ → ℝ := fun v x => v.2.2.1 * ∏ i, (1-v.2.2.2 i*x)
  let J : (ℝ × ℝ × ℝ × (Fin n → ℝ)) → ℝ := fun v => ∫ x in v.1..v.2.1, F v x
  let R := ∫ x in L..U, p.eval x
  let S : Set (ℝ × ℝ × ℝ × (Fin n → ℝ)) := {v | v.1 ≤ -1 ∧ 1 ≤ v.2.1 ∧ 1/2 ≤ v.2.2.1 ∧
    (∀ i, 0 ≤ 1-v.2.2.2 i*v.1 ∧ 0 ≤ 1-v.2.2.2 i*v.2.1) ∧
    F v v.1 = 0 ∧ F v v.2.1 = 0 ∧ 1 ≤ F v a ∧
    (∀ x : Icc (-1) a, (x.val+1)/(a+1) ≤ F v x.val) ∧
    (∀ x : Icc a 1, (1-x.val)/(1-a) ≤ F v x.val) ∧ J v ≤ R}
  have hm : ∀ (g : ℝ[X]) (A B : ℝ), g.Splits → g.natDegree ≤ n →
      A ≤ -1 → 1 ≤ B → g.eval A = 0 → g.eval B = 0 →
      (∀ x ∈ Ioo A B, 0 < g.eval x) → 1 ≤ g.eval a →
      (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ g.eval x) →
      (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ g.eval x) →
      (∫ x in A..B, g.eval x) ≤ R → ∃ v ∈ S, J v = ∫ x in A..B, g.eval x := by
    intro g A B sg dg ga gb ea eb pg tg lg rg gi
    obtain ⟨b,hb,eg⟩ := normalize (by linarith : A < 0) (by linarith : 0 < B) sg dg pg
    let v : (ℝ × ℝ × ℝ × (Fin n → ℝ)) := (A,B,g.eval 0,b)
    have heq : F v = (fun x => g.eval x) := funext (fun x => (eg x).symm)
    have hj : J v = ∫ x in A..B, g.eval x := by unfold J; rw [heq]
    refine ⟨v,?_,hj⟩
    refine ⟨ga,gb,center_lower ha lg rg,hb,?_⟩
    rw [heq,hj]
    exact ⟨ea,eb,tg,fun x => lg _ x.property, fun x => rg _ x.property,gi⟩
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hJ : Continuous J := by
    have h1 : Continuous (fun v : (ℝ × ℝ × ℝ × (Fin n → ℝ)) => ∫ x in (0:ℝ)..v.2.1, F v x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF (by fun_prop)
    have h2 : Continuous (fun v : (ℝ × ℝ × ℝ × (Fin n → ℝ)) => ∫ x in (0:ℝ)..v.1, F v x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF (by fun_prop)
    refine (h1.sub h2).congr ?_
    intro v
    have hc : Continuous (F v) := by unfold F; fun_prop
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hS : IsClosed S := by
    unfold S
    refine closed_and (isClosed_le (by fun_prop) continuous_const) ?_
    refine closed_and (isClosed_le continuous_const (by fun_prop)) ?_
    refine closed_and (isClosed_le continuous_const (by fun_prop)) ?_
    refine closed_and (closed_all (fun i => closed_and
      (isClosed_le continuous_const (by fun_prop))
      (isClosed_le continuous_const (by fun_prop)))) ?_
    unfold F
    refine closed_and (isClosed_eq (by fun_prop) continuous_const) ?_
    refine closed_and (isClosed_eq (by fun_prop) continuous_const) ?_
    refine closed_and (isClosed_le continuous_const (by fun_prop)) ?_
    refine closed_and (closed_all (fun x => isClosed_le continuous_const (by fun_prop))) ?_
    exact closed_and (closed_all (fun x => isClosed_le continuous_const (by fun_prop)))
      (isClosed_le hJ continuous_const)
  let K := 4*2^n*R
  have hcompact : IsCompact S := by
    apply (isCompact_Icc (a := ((-K,1,1/2,fun _ => -1) : (ℝ × ℝ × ℝ × (Fin n → ℝ))))
      (b := ((-1,K,K,fun _ => 1) : (ℝ × ℝ × ℝ × (Fin n → ℝ))))).of_isClosed_subset hS
    rintro v ⟨vL,vU,vc,vb,_,_,_,_,_,vi⟩
    obtain ⟨v1,v2,v3,v4⟩ := box_bounds (R := R) vL vU vc vb vi
    exact ⟨⟨v1,vU,vc,fun i => (v4 i).1⟩,⟨vL,v2,v3,fun i => (v4 i).2⟩⟩
  obtain ⟨v0,hv0,_⟩ := hm p L U hs hd hL hU he hf hp ht hl hr le_rfl
  obtain ⟨v,hv,hmin⟩ := hcompact.exists_isMinOn ⟨v0,hv0⟩ hJ.continuousOn
  obtain ⟨vL,vU,vc,vb,v1,v2,v3,v4,v5,vi⟩ := hv
  obtain ⟨q,sq,dq,eq⟩ := denormalize v.2.2.1 v.2.2.2
  have hq : (fun x => q.eval x) = F v := funext eq
  refine ⟨q,v.1,v.2.1,sq,dq,vL,vU,(eq _).trans v1,(eq _).trans v2,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [eq]
    exact mul_pos (by linarith) (Finset.prod_pos (fun i _ =>
      affine_pos (vb i).1 (vb i).2 hx))
  · rw [eq]; exact v3
  · intro x hx; rw [eq]; exact v4 ⟨x,hx⟩
  · intro x hx; rw [eq]; exact v5 ⟨x,hx⟩
  · intro g A B sg dg ga gb ea eb pg tg lg rg
    rw [hq]
    rcases le_total R (∫ x in A..B, g.eval x) with hhi|hhi
    · exact vi.trans hhi
    obtain ⟨z,hz,hj⟩ := hm g A B sg dg ga gb ea eb pg tg lg rg hhi
    exact le_trans (hmin hz) hj.le

lemma persist {S : ℝ[X]} {r : ℝ}
    (hs : ∃ g : ℝ[X], g.eval r ≠ 0 ∧ ∀ x, S.eval x = (x-r)*g.eval x)
    (Q : ℝ[X]) {U : Set ℝ} (hu : U ∈ 𝓝 r) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∃ x ∈ U, (S+C δ*Q).eval x = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have hn : {x | g.eval x ≠ 0} ∈ 𝓝 r :=
    g.continuous.continuousAt.eventually_ne hg
  obtain ⟨u,v,⟨h₁,h₂⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hn)
  obtain ⟨a,hu',ha⟩ := exists_between h₁
  obtain ⟨b,hb,hv'⟩ := exists_between h₂
  have hsub : Icc a b ⊆ U ∩ {x | g.eval x ≠ 0} :=
    fun _ hx => hs ⟨hu'.trans_le hx.1,hx.2.trans_lt hv'⟩
  have hab := ha.trans hb
  have ha' := (hsub (left_mem_Icc.mpr hab.le)).2
  have hb' := (hsub (right_mem_Icc.mpr hab.le)).2
  let F := fun δ x => (S.eval x + δ * Q.eval x) * g.eval x
  have hl : F 0 a < 0 := by
    unfold F
    rw [he, zero_mul, add_zero, mul_assoc, ←sq]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero ha')
  have hr : 0 < F 0 b := by
    unfold F
    rw [he, zero_mul, add_zero, mul_assoc, ←sq]
    exact mul_pos (by linarith) (sq_pos_of_ne_zero hb')
  have hc : ∀ x, Continuous (fun δ => F δ x) := by intro x; unfold F; fun_prop
  filter_upwards [(hc a).continuousAt.eventually (gt_mem_nhds hl),
    (hc b).continuousAt.eventually (lt_mem_nhds hr)] with δ hδ hδ'
  have hd : Continuous (F δ) := by unfold F; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hab.le hd.continuousOn
    (show (0:ℝ) ∈ Icc (F δ a) (F δ b) from ⟨le_of_lt hδ,le_of_lt hδ'⟩)
  refine ⟨x,(hsub hx).1,?_⟩
  rw [eval_add,eval_mul,eval_C]
  exact (mul_eq_zero.mp h).resolve_right (hsub hx).2

/-- Simple real roots survive small perturbations of at most the
original degree. Disjoint neighborhoods avoid counting any root twice. -/
lemma stable_splits {S : ℝ[X]} {E : Finset ℝ} (hd : S.natDegree ≤ E.card)
    (hs : ∀ r ∈ E, ∃ g : ℝ[X], g.eval r ≠ 0 ∧ ∀ x, S.eval x = (x-r)*g.eval x)
    {Q : ℝ[X]} (hq : Q.natDegree ≤ E.card) :
    ∀ᶠ δ : ℝ in 𝓝 0, (S+C δ*Q).Splits := by
  obtain ⟨U,hU,hdis⟩ := E.finite_toSet.t2_separation
  have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ r ∈ E, ∃ x ∈ U r, (S+C δ*Q).eval x = 0 :=
    (eventually_all_finset E).mpr (fun r hr =>
      persist (hs r hr) Q ((hU r).2.mem_nhds (hU r).1))
  filter_upwards [h] with δ hδ
  by_cases hz : S+C δ*Q = 0
  · rw [hz]
    exact Splits.zero
  choose! f hf hf' using hδ
  have hm : MapsTo f (↑E : Set ℝ) (↑(S+C δ*Q).roots.toFinset : Set ℝ) := by
    intro r hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hz).mpr (hf' r hr))
  have hinj : InjOn f (↑E : Set ℝ) := by
    intro r hr t ht he
    by_contra hne
    exact Set.disjoint_left.mp (hdis hr ht hne) (hf r hr) (he.symm ▸ (hf t ht))
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' _)
  exact (natDegree_add_le _ _).trans ((max_le hd ((natDegree_C_mul_le _ _).trans hq)).trans
    ((Finset.card_le_card_of_injOn f hm hinj).trans (Multiset.toFinset_card_le _)))

lemma sign_between {L U a : ℝ} (ha : a ∈ Ioo L U) {f : ℝ → ℝ} (hc : Continuous f)
    (h0 : 0 < f a) (hn : ∀ x ∈ Ioo L U, f x ≠ 0) :
    ∀ x ∈ Ioo L U, 0 < f x := by
  intro x hx
  by_contra! he
  rcases le_total x a with h|h
  · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc h hc.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f a) from ⟨he,h0.le⟩)
    exact hn z ⟨hx.1.trans_le hz.1,hz.2.trans_lt ha.2⟩ hz'
  · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' h hc.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f a) from ⟨he,h0.le⟩)
    exact hn z ⟨ha.1.trans_le hz.1,hz.2.trans_lt hx.2⟩ hz'

lemma extend_nonneg {L U : ℝ} (h : L < U) {f : ℝ → ℝ} (hc : Continuous f)
    (hp : ∀ x ∈ Ioo L U, 0 < f x) :
    ∀ x ∈ Icc L U, 0 ≤ f x := by
  change Icc L U ⊆ {x | 0 ≤ f x}
  rw [← closure_Ioo h.ne, (isClosed_le continuous_const hc).closure_subset_iff]
  exact fun x hx => (hp x hx).le

/-- Peel off one copy of each distinct root, choosing its scale so
both factors stay positive on the original lobe. -/
lemma peel {p : ℝ[X]} {L U : ℝ} (hL : L < 0) (hU : 0 < U)
    (hp : ∀ x ∈ Ioo L U, 0 < p.eval x) :
    ∃ M S : ℝ[X], p = M*S ∧ S.natDegree = p.roots.toFinset.card ∧
      (∀ x ∈ Ioo L U, 0 < M.eval x) ∧ (∀ x ∈ Ioo L U, 0 < S.eval x) ∧
      ∀ r ∈ p.roots.toFinset,
        ∃ g : ℝ[X], g.eval r ≠ 0 ∧ ∀ x, S.eval x = (x-r)*g.eval x := by
  let E := p.roots.toFinset
  let B := ∏ r ∈ E, (X - C r)
  have h0 := hp 0 ⟨hL,hU⟩
  have hn : p ≠ 0 := by intro h; simp [h] at h0
  have hd : B ∣ p := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hn E.val).mpr
    exact Multiset.toFinset_val p.roots ▸ Multiset.dedup_le p.roots
  obtain ⟨F,hF⟩ := hd
  have hB : B.eval 0 ≠ 0 := by
    rw [hF,eval_mul] at h0
    exact left_ne_zero_of_mul h0.ne'
  let M := C (B.eval 0) * F
  let S := C (B.eval 0)⁻¹ * B
  have he : p = M*S := by
    unfold M S
    rw [mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hB, C_1, one_mul, mul_comm]
    exact hF
  have hh : ∀ x ∈ Ioo L U, 0 < M.eval x * S.eval x := by
    intro x hx
    rw [← eval_mul,← he]
    exact hp x hx
  have hs0 : 0 < S.eval 0 := by
    unfold S
    rw [eval_mul,eval_C,inv_mul_cancel₀ hB]
    exact zero_lt_one
  have hs := sign_between (show (0:ℝ) ∈ Ioo L U from ⟨hL,hU⟩) S.continuous hs0
    (fun x hx => right_ne_zero_of_mul (hh x hx).ne')
  refine ⟨M,S,he,?_,fun x hx => pos_of_mul_pos_left (hh x hx) (hs x hx).le,hs,?_⟩
  · rw [show S = C (B.eval 0)⁻¹ * B from rfl,natDegree_C_mul (inv_ne_zero hB)]
    apply le_antisymm
    · exact (natDegree_prod_le E (fun r => X-C r)).trans (by simp [E])
    · have h := card_roots' B
      rw [show B = ∏ r ∈ E, (X-C r) from rfl,roots_prod_X_sub_C] at h
      exact h
  · intro r hr
    let T := ∏ z ∈ E.erase r, (X-C z)
    refine ⟨C (B.eval 0)⁻¹ * T,?_,?_⟩
    · rw [eval_mul,eval_C]
      apply mul_ne_zero (inv_ne_zero hB)
      unfold T
      rw [eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro z hz
      rw [eval_sub,eval_C,eval_X]
      exact sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
    · intro x
      have he' : B = (X-C r)*T :=
        (Finset.mul_prod_erase E (fun z => X-C z) hr).symm
      rw [show S = C (B.eval 0)⁻¹ * B from rfl,he']
      simp only [eval_mul,eval_C,eval_sub,eval_X]
      ring

lemma outside_sign {S : ℝ[X]} {L U : ℝ} (h : L < U)
    (hs : ∀ x ∈ Ioo L U, 0 < S.eval x)
    (hL : ∃ g : ℝ[X], g.eval L ≠ 0 ∧ ∀ x, S.eval x = (x-L)*g.eval x)
    (hU : ∃ g : ℝ[X], g.eval U ≠ 0 ∧ ∀ x, S.eval x = (x-U)*g.eval x) :
    (∀ᶠ x in 𝓝 L, x ≤ L → S.eval x ≤ 0) ∧
    (∀ᶠ x in 𝓝 U, U ≤ x → S.eval x ≤ 0) := by
  obtain ⟨f,hf,ef⟩ := hL
  obtain ⟨g,hg,eg⟩ := hU
  constructor
  · have hpos : ∀ x ∈ Ioo L U, 0 < f.eval x := by
      intro x hx
      have he := hs x hx
      rw [ef] at he
      exact pos_of_mul_pos_right he (sub_nonneg.mpr hx.1.le)
    have h₀ := (extend_nonneg h f.continuous hpos L (left_mem_Icc.mpr h.le)).lt_of_ne hf.symm
    filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds h₀)] with x hx hxl
    rw [ef]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl) hx.le
  · have hpos : ∀ x ∈ Ioo L U, 0 < -g.eval x := by
      intro x hx
      have he := hs x hx
      rw [eg,← neg_sub U x,neg_mul,← mul_neg] at he
      exact pos_of_mul_pos_right he (sub_nonneg.mpr hx.2.le)
    have h₀ := extend_nonneg h g.continuous.neg hpos U (right_mem_Icc.mpr h.le)
    have h₁ : g.eval U < 0 := lt_of_le_of_ne (neg_nonneg.mp h₀) hg
    filter_upwards [g.continuous.continuousAt.eventually (gt_mem_nhds h₁)] with x hx hxu
    rw [eg]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxu) hx.le

lemma strict_on_compact {K : Set ℝ} (hk : IsCompact K) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : ∀ x ∈ K, 0 < f x) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, 0 < f x + δ * g x := by
  refine hk.eventually_forall_of_forall_eventually ?_
  intro x hx
  have hc : Continuous (fun z : ℝ × ℝ => f z.2 + z.1 * g z.2) := by fun_prop
  exact (hc.continuousAt (x := (0,x))).eventually
    (lt_mem_nhds (show 0 < f x + (0:ℝ) * g x by simpa using hh x hx))

/-- The perturbation need only have the correct sign at the contacts.
An open neighborhood of each contact then takes care of arbitrarily
high orders of tangency. -/
lemma preserve_wall {K : Set ℝ} (hk : IsCompact K) {f m q w : ℝ → ℝ}
    (hf : Continuous f) (hm : Continuous m) (hq : Continuous q) (hw : Continuous w)
    (hn : ∀ x ∈ K, 0 ≤ m x) (hl : ∀ x ∈ K, w x ≤ f x)
    (hh : ∀ x ∈ K, f x = w x → 0 < q x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ K, w x ≤ f x + δ * (m x * q x) := by
  have h := strict_on_compact (hk.inter_right (isClosed_le hq (continuous_const (y := 0))))
    (hf.sub hw) (hm.mul hq) (by
      rintro x ⟨hx,hx'⟩
      exact sub_pos.mpr ((hl x hx).lt_of_ne (fun he => (hh x hx he.symm).not_ge hx')))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hδ hδ' x hx
  rcases le_total (q x) 0 with h'|h'
  · have h0 : 0 < f x - w x + δ * (m x * q x) := hδ x ⟨hx,h'⟩
    linarith
  · exact (hl x hx).trans (le_add_of_nonneg_right
      (mul_nonneg (le_of_lt hδ') (mul_nonneg (hn x hx) h')))

lemma test_negative {M Q : ℝ[X]} {L U : ℝ}
    (h : L < U) (hm : ∀ x ∈ Ioo L U, 0 < M.eval x)
    (hd : Q.natDegree = 6) (hq : ∀ x, 0 ≤ Q.eval x) :
    ∃ ε : ℝ, 0 < ε ∧ (∫ x in L..U, M.eval x * (ε-Q.eval x)) < 0 := by
  have he : ∃ x ∈ Ioo L U, 0 < Q.eval x := by
    by_contra! h₀
    have hq0 : Q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Ioo_infinite h).mono ?_
      intro x hx
      exact ((h₀ x hx).antisymm (hq x)).trans (eval_zero.symm)
    simp [hq0] at hd
  obtain ⟨x,hx,hx'⟩ := he
  have hpos : 0 < ∫ t in L..U, M.eval t * Q.eval t :=
    intervalIntegral.integral_pos h (M.continuous.mul Q.continuous).continuousOn
      (fun t ht => mul_nonneg
        (extend_nonneg h M.continuous hm t (Ioc_subset_Icc_self ht)) (hq t))
      ⟨x,Ioo_subset_Icc_self hx,mul_pos (hm x hx) hx'⟩
  have hc : Continuous (fun ε : ℝ => ∫ x in L..U, M.eval x * (ε-Q.eval x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) L U
  have h0 : (∫ x in L..U, M.eval x * ((0:ℝ)-Q.eval x)) < 0 := by
    simpa only [zero_sub,mul_neg,intervalIntegral.integral_neg,neg_lt_zero] using
      (show -(∫ t in L..U, M.eval t * Q.eval t) < 0 from neg_neg_of_pos hpos)
  exact (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)
    ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds h0)
      |>.filter_mono nhdsWithin_le_nhds)).exists

lemma variation {p M : ℝ[X]} {a L U : ℝ}
    (h : L < U) (hL : L ≤ -1) (hU : 1 ≤ U) (ha : a ∈ Icc (-1) 1)
    (hs : p.Splits) (hd : 2 ≤ p.natDegree) (hm : ∀ x ∈ Ioo L U, 0 < M.eval x)
    (ht : 1 ≤ p.eval a)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 6 ∧ (∫ x in L..U, M.eval x * Q.eval x) < 0 ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        1 ≤ p.eval a + δ*(M.eval a*Q.eval a) ∧
        (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x + δ*(M.eval x*Q.eval x)) ∧
        (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x + δ*(M.eval x*Q.eval x)) := by
  obtain ⟨T,hT,hT',hta,htl,htr⟩ := vanishing_test hs hd hl hr
  obtain ⟨ε,hε,hi⟩ := test_negative h hm hT hT'
  let Q := C ε - T
  have he : ∀ x, Q.eval x = ε-T.eval x := by simp [Q]
  have hm' := extend_nonneg h M.continuous hm
  refine ⟨Q,(natDegree_sub_le _ _).trans (by simp [hT]),?_,?_⟩
  · simpa only [he] using hi
  have hl' := preserve_wall (isCompact_Icc (a := (-1 : ℝ)) (b := a))
    p.continuous M.continuous Q.continuous
    (show Continuous (fun x : ℝ => (x+1)/(a+1)) by fun_prop)
    (fun x hx => hm' x ⟨hL.trans hx.1,hx.2.trans (ha.2.trans hU)⟩) hl (by
      intro x hx h'
      simpa only [he,htl x hx h',sub_zero] using hε)
  have hr' := preserve_wall (isCompact_Icc (a := a) (b := (1 : ℝ)))
    p.continuous M.continuous Q.continuous
    (show Continuous (fun x : ℝ => (1-x)/(1-a)) by fun_prop)
    (fun x hx => hm' x ⟨(hL.trans ha.1).trans hx.1,hx.2.trans hU⟩) hr (by
      intro x hx h'
      simpa only [he,htr x hx h',sub_zero] using hε)
  filter_upwards [hl',hr',self_mem_nhdsWithin] with δ h₁ h₂ hδ
  refine ⟨ht.trans (le_add_of_nonneg_right (mul_nonneg (le_of_lt hδ)
    (mul_nonneg (hm' a ⟨hL.trans ha.1,ha.2.trans hU⟩) ?_))),h₁,h₂⟩
  simpa only [he,hta,sub_zero] using hε.le

lemma trim_roots {f : ℝ → ℝ} (hf : Continuous f) {A B a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hx : ∀ x ∈ Icc a b, 0 < f x)
    (hA : A < a) (hB : b < B) (eA : f A = 0) (eB : f B = 0) :
    ∃ V W : ℝ, V ∈ Ico A a ∧ W ∈ Ioc b B ∧
      f V = 0 ∧ f W = 0 ∧ ∀ x ∈ Ioo V W, 0 < f x := by
  have hab := ha.trans hb
  obtain ⟨V,hV⟩ := (isCompact_Icc.inter_right (isClosed_eq hf continuous_const)).exists_isGreatest
    (show (Icc A a ∩ {x | f x = 0}).Nonempty from ⟨A,⟨le_rfl,hA.le⟩,eA⟩)
  obtain ⟨W,hW⟩ := (isCompact_Icc.inter_right (isClosed_eq hf continuous_const)).exists_isLeast
    (show (Icc b B ∩ {x | f x = 0}).Nonempty from ⟨B,⟨hB.le,le_rfl⟩,eB⟩)
  have hv := hV.1.1
  have hw := hW.1.1
  have hv' : V < a := hv.2.lt_of_ne (by
    intro e; exact (hx V ⟨e.ge,hv.2.trans hab.le⟩).ne' hV.1.2)
  have hw' : b < W := hw.1.lt_of_ne (by
    intro e; exact (hx W ⟨hab.le.trans hw.1,e.ge⟩).ne' hW.1.2)
  have hx0 := hx 0 ⟨ha.le,hb.le⟩
  refine ⟨V,W,⟨hv.1,hv'⟩,⟨hw',hw.2⟩,hV.1.2,hW.1.2,
    sign_between ⟨hv'.trans ha,hb.trans hw'⟩ hf hx0 ?_⟩
  intro x hx' he
  rcases le_total x a with hx₁|hx₁
  · exact hx'.1.not_ge (hV.2 ⟨⟨hv.1.trans hx'.1.le,hx₁⟩,he⟩)
  rcases le_total b x with hx₂|hx₂
  · exact hx'.2.not_ge (hW.2 ⟨⟨hx₂,hx'.2.le.trans hw.2⟩,he⟩)
  exact (hx x ⟨hx₁,hx₂⟩).ne' he

/-- As the perturbation becomes small, the perturbed central lobe
inherits any open condition on the two old endpoints. -/
lemma motion {M S : ℝ[X]} {L U : ℝ} (hL : L < 0) (hU : 0 < U)
    (hm : ∀ x ∈ Ioo L U, 0 < M.eval x) (hs : ∀ x ∈ Ioo L U, 0 < S.eval x)
    (h₁ : ∃ g : ℝ[X], g.eval L ≠ 0 ∧ ∀ x, S.eval x = (x-L)*g.eval x)
    (h₂ : ∃ g : ℝ[X], g.eval U ≠ 0 ∧ ∀ x, S.eval x = (x-U)*g.eval x)
    {P : ℝ → ℝ → Prop} (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (L,U), P z.1 z.2)
    (Q : ℝ[X]) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∃ V W : ℝ, V < 0 ∧ 0 < W ∧
      (M*(S+C δ*Q)).eval V = 0 ∧ (M*(S+C δ*Q)).eval W = 0 ∧
      (∀ x ∈ Ioo V W, 0 < (M*(S+C δ*Q)).eval x) ∧ P V W := by
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs',t,ht',hst⟩ := eventually_prod_iff.mp h
  obtain ⟨u,a,⟨hu,ha⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | s x} ∈ 𝓝 L from hs')
  obtain ⟨b,v,⟨hb,hv⟩,hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | t x} ∈ 𝓝 U from ht')
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min ha hL)
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hb hU)
  obtain ⟨hla,hl0⟩ := lt_min_iff.mp hl'
  obtain ⟨hbr,h0r⟩ := max_lt_iff.mp hr
  have hk := strict_on_compact (isCompact_Icc (a := l) (b := r))
    S.continuous Q.continuous (fun x hx => hs x ⟨hl.trans_le hx.1,hx.2.trans_lt hr'⟩)
  filter_upwards [hk,persist h₁ Q (Ioo_mem_nhds hu hl),persist h₂ Q (Ioo_mem_nhds hr' hv)]
    with δ hk' h₃ h₄
  obtain ⟨A,hA,eA⟩ := h₃
  obtain ⟨B,hB,eB⟩ := h₄
  let G := M*(S+C δ*Q)
  have hG : ∀ x ∈ Icc l r, 0 < G.eval x := by
    intro x hx
    unfold G
    rw [eval_mul,eval_add,eval_mul,eval_C]
    exact mul_pos (hm x ⟨hl.trans_le hx.1,hx.2.trans_lt hr'⟩) (hk' x hx)
  obtain ⟨V,W,hV,hW,eV,eW,hVW⟩ := trim_roots G.continuous hl0 h0r
    hG hA.2 hB.1 (by simp [G,eA]) (by simp [G,eB])
  exact ⟨V,W,hV.2.trans hl0,h0r.trans hW.1,eV,eW,hVW,hst
    (hsub ⟨hA.1.trans_le hV.1,hV.2.trans hla⟩)
    (hsub' ⟨hbr.trans hW.1,hW.2.trans_lt hB.2⟩)⟩

lemma neighboring_area {M S Q : ℝ[X]} {L U : ℝ}
    (h₁ : ∀ᶠ x in 𝓝 L, x ≤ L → S.eval x ≤ 0)
    (h₂ : ∀ᶠ x in 𝓝 U, U ≤ x → S.eval x ≤ 0)
    (hi : (∫ x in L..U, M.eval x * Q.eval x) < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (L,U),
      (∀ x ∈ Icc z.1 L, S.eval x ≤ 0) ∧ (∀ x ∈ Icc U z.2, S.eval x ≤ 0) ∧
      (∫ x in z.1..z.2, M.eval x * Q.eval x) < 0 := by
  obtain ⟨u,a,hla,h₃⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₁
  obtain ⟨b,v,hbu,h₄⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₂
  have hf := M.continuous.mul Q.continuous
  have hc : Continuous (fun t => ∫ x in (0:ℝ)..t, M.eval x * Q.eval x) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hJ : Continuous (fun z : ℝ × ℝ => ∫ x in z.1..z.2, M.eval x * Q.eval x) := by
    refine ((hc.comp continuous_snd).sub (hc.comp continuous_fst)).congr ?_
    intro z
    exact intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  filter_upwards [(hJ.continuousAt (x := (L,U))).eventually (gt_mem_nhds hi),
    (continuous_fst.continuousAt (x := (L,U))).eventually (lt_mem_nhds hla.1),
    (continuous_snd.continuousAt (x := (L,U))).eventually (gt_mem_nhds hbu.2)]
    with z hz hu hv
  exact ⟨fun x hx => h₃ ⟨lt_of_lt_of_le hu hx.1,hx.2.trans_lt hla.2⟩ hx.2,
    fun x hx => h₄ ⟨hbu.1.trans_le hx.1,lt_of_le_of_lt hx.2 hv⟩ hx.1,hz⟩

lemma integral_nonpositive {f : ℝ → ℝ} {V L : ℝ}
    (hc : Continuous f)
    (h₁ : ∀ x ∈ Icc V L, f x ≤ 0)
    (h₂ : ∀ x ∈ Icc L V, 0 ≤ f x) :
    (∫ x in V..L, f x) ≤ 0 := by
  rcases le_total V L with h|h
  · have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      h (hc.intervalIntegrable _ _) intervalIntegrable_const h₁
    simpa using hi
  · rw [intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg h h₂)

/-- The old area on the new lobe is no greater. If an endpoint moves
outward, the common factor M is still nonnegative up to the new
endpoint, and the old simple factor S has changed sign. -/
lemma old_area {M S : ℝ[X]} {L U V W : ℝ}
    (hL : L < 0) (hU : 0 < U) (hV : V < 0) (hW : 0 < W)
    (hn : ∀ x ∈ Ioo L U, 0 < (M*S).eval x)
    (hm : ∀ x ∈ Ioo V W, 0 < M.eval x)
    (hs : ∀ x ∈ Icc V L, S.eval x ≤ 0)
    (hs' : ∀ x ∈ Icc U W, S.eval x ≤ 0) :
    (∫ x in V..W, (M*S).eval x) ≤ ∫ x in L..U, (M*S).eval x := by
  have hc := (M*S).continuous
  have h₁ := extend_nonneg (hL.trans hU) hc hn
  have h₂ := extend_nonneg (hV.trans hW) M.continuous hm
  have il : (∫ x in V..L, (M*S).eval x) ≤ 0 := by
    refine integral_nonpositive hc ?_ ?_
    · intro x hx
      rw [eval_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (h₂ x ⟨hx.1,hx.2.trans (hL.trans hW).le⟩) (hs x hx)
    · exact fun x hx => h₁ x ⟨hx.1,hx.2.trans (hV.trans hU).le⟩
  have ir : (∫ x in U..W, (M*S).eval x) ≤ 0 := by
    refine integral_nonpositive hc ?_ ?_
    · intro x hx
      rw [eval_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (h₂ x ⟨(hV.trans hU).le.trans hx.1,hx.2⟩) (hs' x hx)
    · exact fun x hx => h₁ x ⟨(hL.trans hW).le.trans hx.1,hx.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable V L)
    (hc.intervalIntegrable L W),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable L U)
    (hc.intervalIntegrable U W)]
  exact (add_le_of_nonpos_left il).trans (add_le_of_nonpos_right ir)

lemma improves {M S Q : ℝ[X]} {L U V W δ : ℝ}
    (hL : L < 0) (hU : 0 < U) (hV : V < 0) (hW : 0 < W)
    (hn : ∀ x ∈ Ioo L U, 0 < (M*S).eval x)
    (hm : 0 < M.eval 0)
    (hg : ∀ x ∈ Ioo V W, 0 < (M*(S+C δ*Q)).eval x)
    (hs : ∀ x ∈ Icc V L, S.eval x ≤ 0)
    (hs' : ∀ x ∈ Icc U W, S.eval x ≤ 0)
    (hδ : 0 < δ) (hi : (∫ x in V..W, M.eval x * Q.eval x) < 0) :
    (∫ x in V..W, (M*(S+C δ*Q)).eval x) < ∫ x in L..U, (M*S).eval x := by
  have hM : ∀ x ∈ Ioo V W, 0 < M.eval x := by
    apply sign_between ⟨hV,hW⟩ M.continuous hm
    intro x hx
    have h := hg x hx
    rw [eval_mul] at h
    exact left_ne_zero_of_mul h.ne'
  have he : (fun x => (M*(S+C δ*Q)).eval x) =
      (fun x => (M*S).eval x + δ*(M.eval x * Q.eval x)) := by
    funext x
    simp only [eval_mul,eval_add,eval_C]
    ring
  rw [he,intervalIntegral.integral_add (g := fun x => δ*(M.eval x*Q.eval x)) ((M*S).continuous.intervalIntegrable _ _)
      ((show Continuous (fun x => δ*(M.eval x*Q.eval x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hδ hi)).trans_le
    (old_area hL hU hV hW hn hM hs hs')

lemma inside_triangle {f : ℝ → ℝ} {a : ℝ}
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ f x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ f x) :
    ∀ x ∈ Ioo (-1) 1, 0 < f x := by
  intro x hx
  rcases le_total x a with h|h
  · apply lt_of_lt_of_le _ (hl x ⟨hx.1.le,h⟩)
    exact div_pos (by linarith [hx.1]) (by linarith [hx.1])
  · apply lt_of_lt_of_le _ (hr x ⟨h,hx.2.le⟩)
    exact div_pos (by linarith [hx.2]) (by linarith [hx.2])

/- Any polynomial with at least six distinct roots admits an area
decrease, even when a base endpoint or both endpoints touch the curve. -/
set_option maxHeartbeats 1000000 in
lemma six_root_descent {p : ℝ[X]} {L U a : ℝ} (ha : a ∈ Icc (-1) 1)
    (hs : p.Splits) (hd : 6 ≤ p.roots.toFinset.card)
    (hL : L ≤ -1) (hU : 1 ≤ U) (he : p.eval L = 0) (hf : p.eval U = 0)
    (hp : ∀ x ∈ Ioo L U, 0 < p.eval x) (ht : 1 ≤ p.eval a)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ (q : ℝ[X]) (V W : ℝ), q.Splits ∧ q.natDegree ≤ p.natDegree ∧
      V ≤ -1 ∧ 1 ≤ W ∧ q.eval V = 0 ∧ q.eval W = 0 ∧
      (∀ x ∈ Ioo V W, 0 < q.eval x) ∧ 1 ≤ q.eval a ∧
      (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ q.eval x) ∧
      (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ q.eval x) ∧
      (∫ x in V..W, q.eval x) < ∫ x in L..U, p.eval x := by
  have hL0 : L < 0 := by linarith
  have hU0 : 0 < U := by linarith
  have hn : p ≠ 0 := by intro h; norm_num [h] at ht
  have hd' : 2 ≤ p.natDegree := by
    exact le_trans (by decide : 2 ≤ 6) (hd.trans
      ((Multiset.toFinset_card_le _).trans (card_roots' p)))
  obtain ⟨M,S,heq,hdeg,hM,hS,hroot⟩ := peel hL0 hU0 hp
  have hsm : M.Splits := hs.of_dvd hn ⟨S,heq⟩
  have hmn : M ≠ 0 := by intro h; exact hn (by rw [heq,h,zero_mul])
  have hsn : S ≠ 0 := by intro h; exact hn (by rw [heq,h,mul_zero])
  have h₁ := hroot L (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he))
  have h₂ := hroot U (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hf))
  obtain ⟨Q,hq,hi,hkeep⟩ := variation (hL0.trans hU0) hL hU ha hs hd' hM ht hl hr
  have hsplit := stable_splits hdeg.le hroot (hq.trans hd)
  obtain ⟨h₃,h₄⟩ := outside_sign (hL0.trans hU0) hS h₁ h₂
  have hmove := motion hL0 hU0 hM hS h₁ h₂ (P := fun V W =>
      (∀ x ∈ Icc V L, S.eval x ≤ 0) ∧ (∀ x ∈ Icc U W, S.eval x ≤ 0) ∧
      (∫ x in V..W, M.eval x * Q.eval x) < 0) (neighboring_area h₃ h₄ hi) Q
  obtain ⟨δ,hδ,hk,hsp,V,W,hV,hW,eV,eW,hVW,hsl,hsr,hneg⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ)
      (hkeep.and ((hsplit.and hmove).filter_mono nhdsWithin_le_nhds))).exists
  let q := M*(S+C δ*Q)
  have eq : ∀ x, q.eval x = p.eval x + δ*(M.eval x*Q.eval x) := by
    intro x
    unfold q
    rw [heq]
    simp only [eval_mul,eval_add,eval_C]
    ring
  have hlt : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ q.eval x :=
    fun x hx => (hk.2.1 x hx).trans_eq (eq x).symm
  have hrt : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ q.eval x :=
    fun x hx => (hk.2.2 x hx).trans_eq (eq x).symm
  have hinside := inside_triangle hlt hrt
  refine ⟨q,V,W,hsm.mul hsp,?_,?_,?_,eV,eW,hVW,hk.1.trans_eq (eq a).symm,hlt,hrt,?_⟩
  · have hh := natDegree_add_le S (C δ*Q)
    have hdeg' : (S+C δ*Q).natDegree ≤ S.natDegree :=
      hh.trans (max_le le_rfl ((natDegree_C_mul_le δ Q).trans
        ((hq.trans hd).trans hdeg.ge)))
    rw [heq,natDegree_mul hmn hsn]
    exact natDegree_mul_le.trans (Nat.add_le_add_left hdeg' _)
  · exact le_of_not_gt (fun h => (hinside V ⟨h,by linarith⟩).ne' eV)
  · exact le_of_not_gt (fun h => (hinside W ⟨by linarith,h⟩).ne' eW)
  · rw [heq] at hp ⊢
    exact improves hL0 hU0 hV hW hp (hM _ ⟨hL0,hU0⟩) hVW hsl hsr hδ hneg

/-- A single bounded-dimensional class of polynomial lobes suffices for
all degrees, with no symmetry assumption on either the roots or the apex. -/
lemma five_root_normal_form {p : ℝ[X]} {a L U : ℝ} (ha : a ∈ Icc (-1) 1)
    (hs : p.Splits) (hL : L ≤ -1) (hU : 1 ≤ U)
    (he : p.eval L = 0) (hf : p.eval U = 0)
    (hp : ∀ x ∈ Ioo L U, 0 < p.eval x) (ht : 1 ≤ p.eval a)
    (hl : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x)
    (hr : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x) :
    ∃ (q : ℝ[X]) (V W : ℝ), q.Splits ∧ q.natDegree ≤ p.natDegree ∧
      q.roots.toFinset.card ≤ 5 ∧ V ≤ -1 ∧ 1 ≤ W ∧ q.eval V = 0 ∧ q.eval W = 0 ∧
      (∀ x ∈ Ioo V W, 0 < q.eval x) ∧ 1 ≤ q.eval a ∧
      (∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ q.eval x) ∧
      (∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ q.eval x) ∧
      (∫ x in V..W, q.eval x) ≤ ∫ x in L..U, p.eval x := by
  obtain ⟨q,V,W,sq,dq,hV,hW,eV,eW,pq,tq,lq,rq,hmin⟩ :=
    minimum_shape ha p L U hs le_rfl hL hU he hf hp ht hl hr
  refine ⟨q,V,W,sq,dq,?_,hV,hW,eV,eW,pq,tq,lq,rq,
    hmin p L U hs le_rfl hL hU he hf hp ht hl hr⟩
  by_contra! h
  obtain ⟨g,A,B,sg,dg,hA,hB,eA,eB,pg,tg,lg,rg,hlt⟩ :=
    six_root_descent ha sq h hV hW eV eW pq tq lq rq
  exact hlt.not_ge (hmin g A B sg (dg.trans dq) hA hB eA eB pg tg lg rg)

lemma grouped {p : ℝ[X]} (hs : p.Splits) (h0 : 0 < p.eval 0) :
    (fun x => p.eval 0 * ∏ r ∈ p.roots.toFinset,
      ((x-r)/(-r))^(p.roots.count r)) = (fun x => p.eval x) := by
  funext x
  rw [← Finset.prod_multiset_map_count p.roots (fun r => (x-r)/(-r)),
    Multiset.prod_map_div, hs.eval_eq_prod_roots x, hs.eval_eq_prod_roots 0]
  rw [hs.eval_eq_prod_roots 0] at h0
  simp only [zero_sub] at h0 ⊢
  have h := right_ne_zero_of_mul h0.ne'
  field_simp

theorem main : H1 → H2 → OMA.R_mo_441947_R2.H2 := by
  intro low high p a L U _ hs ha hL hU he hf hp ht hl hr
  have h₁ : ∀ x ∈ Icc (-1) a, (x+1)/(a+1) ≤ p.eval x := by
    intro x hx
    rcases ha.1.eq_or_lt with h|h
    · have e := hx.1.antisymm (hx.2.trans h.ge)
      rw [← e,h]
      simpa [← h] using (zero_le_one.trans ht)
    have ht' := hl (a-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [shoulder, if_pos (by linarith : 0 < a+1), sub_sub_cancel] at ht'
    apply le_trans _ ((le_max_right _ _).trans ht')
    have hh : 0 < a+1 := by linarith
    field_simp
    linarith
  have h₂ : ∀ x ∈ Icc a 1, (1-x)/(1-a) ≤ p.eval x := by
    intro x hx
    rcases ha.2.eq_or_lt with h|h
    · have e := hx.1.antisymm (hx.2.trans h.ge)
      rw [← e,show 1-a = 0 by linarith,zero_div]
      exact zero_le_one.trans ht
    have ht' := hr (x-a) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [shoulder, if_pos (by linarith : 0 < 1-a), add_sub_cancel] at ht'
    apply le_trans _ ((le_max_right _ _).trans ht')
    have hh : 0 < 1-a := by linarith
    field_simp
    linarith
  obtain ⟨q,V,W,sq,_,count,hV,hW,eV,eW,pq,tq,lq,rq,hi⟩ :=
    five_root_normal_form ha hs hL hU he hf hp ht h₁ h₂
  have h0 : (0:ℝ) ∈ Ioo V W := ⟨by linarith,by linarith⟩
  have hVW := h0.1.trans h0.2
  have hpos : 0 < ∫ x in V..W, q.eval x :=
    intervalIntegral.integral_pos hVW q.continuousOn
      (fun x hx => extend_nonneg hVW q.continuous pq x (Ioc_subset_Icc_self hx))
      ⟨0,Ioo_subset_Icc_self h0,pq 0 h0⟩
  have hn : q ≠ 0 := by intro h; norm_num [h] at tq
  have hv : V ∈ q.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr eV)
  have hw : W ∈ q.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr eW)
  have hout : ∀ r ∈ q.roots.toFinset, r ≤ V ∨ W ≤ r := by
    intro r h
    by_contra! h'
    exact (pq r h').ne' ((mem_roots hn).mp (Multiset.mem_toFinset.mp h))
  have hm : ∀ r ∈ q.roots.toFinset, 0 < q.roots.count r :=
    fun _ hr => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
  refine (one_div_le_one_div_of_le hpos hi).trans ?_
  have hg := grouped sq (pq 0 h0)
  rcases le_or_gt q.roots.toFinset.card 3 with lo|hi'
  · have h := low q.roots.toFinset (fun r => q.roots.count r) V W a (q.eval 0) lo hv hw
      hout hm hV hW ha (pq 0 h0)
    rw [hg] at h
    exact h tq lq rq
  · have h := high q.roots.toFinset (fun r => q.roots.count r) V W a (q.eval 0)
      ⟨hi',count⟩ hv hw hout hm hV hW ha (pq 0 h0)
    rw [hg] at h
    exact h tq lq rq

end OMA.R_mo_441947_R2_H2_R1
