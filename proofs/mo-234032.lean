import OMAStatements.S_mo_234032
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Selecting distinct columns with a majority in every row

For row density greater than one half plus 1/t, give each row weight q to
the power (failures minus successes), where q = 1 + 1/t. As long as enough
unselected columns remain, averaging gives a new column that contracts the
sum of weights. A sum below one certifies strict majority for every row.
When there are few columns, take all of them. This yields a linear bound
for fixed density and a polynomial bound when g is the identity.

For g(x) = 2^x, take copies of a cyclic matrix with exactly two more than
half its rows and columns occupied in each column and row respectively.
Double counting the selected entries gives an exponential lower bound.

Source: https://mathoverflow.net/questions/234032
Credit: @koganei
-/

namespace OMA.P_mo_234032

noncomputable def ratio (t : ℕ) : ℝ := ((t:ℝ)+1)/t

noncomputable def decay (t : ℕ) : ℝ := 1 - 1 / (2*(t:ℝ)^2)

lemma ratio_gt {t : ℕ} (ht : 2 ≤ t) : 1 < ratio t := by
  have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [ratio,lt_div_iff₀ hp]; linarith

lemma decay_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ decay t := by
  have hp : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hs : (1:ℝ) ≤ 2*(t:ℝ)^2 := by nlinarith [sq_nonneg ((t:ℝ)-2)]
  rw [decay,sub_nonneg,div_le_iff₀ (by linarith)]
  linarith

/-- The worst row-average update under a residual good fraction of (t+1)/(2t). -/
lemma mean_bound {t : ℕ} (ht : 2 ≤ t) {U G : ℝ} (hg : ((t:ℝ)+1)*U ≤ 2*t*G) :
    G*(ratio t)⁻¹ + (U-G)*ratio t ≤ U*decay t := by
  have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hp1 : (t:ℝ)+1 ≠ 0 := by linarith
  have hq := ratio_gt ht
  have hi : (ratio t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hdiff : 0 ≤ ratio t - (ratio t)⁻¹ := by linarith
  have hmin : ((t:ℝ)+1)*U/(2*t) ≤ G := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ = U*ratio t-G*(ratio t-(ratio t)⁻¹) := by ring
    _ ≤ U*ratio t-(((t:ℝ)+1)*U/(2*t))*(ratio t-(ratio t)⁻¹) := by gcongr
    _ = U*decay t := by unfold ratio decay; field_simp [hp.ne',hp1]; ring

/-- Bernoulli's inequality gives a factor of 1/2 per 2t² columns. -/
lemma block_decay {t : ℕ} (ht : 2 ≤ t) : decay t ^ (2*t^2) ≤ (1/2:ℝ) := by
  let m : ℕ := 2*t^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hid : decay t = 1 - 1/(m:ℝ) := by simp [decay,m]
  let a : ℝ := 1/(m:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hber := one_add_mul_le_pow (show -2 ≤ a by linarith) m
  have hprod : (m:ℝ)*a = 1 := by dsimp [a]; field_simp
  rw [hprod] at hber
  have hpow : (2:ℝ) ≤ (1+a)^m := by linarith
  have hbase : decay t ≤ (1+a)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ (by linarith : 0 < 1+a),hid]
    change (1-a)*(1+a) ≤ 1
    nlinarith [sq_nonneg a]
  have hb := pow_le_pow_left₀ (decay_nonneg ht) hbase m
  rw [inv_pow] at hb
  change decay t ^ m ≤ _
  exact hb.trans (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hpow)

end OMA.P_mo_234032

namespace OMA.P_mo_234032
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def good (a : κ → Bool) (s : Finset κ) := (s.filter (fun j => a j = true)).card

noncomputable def factor (t : ℕ) (a : Bool) : ℝ := if a = true then (ratio t)⁻¹ else ratio t

noncomputable def rowCost (t : ℕ) (a : κ → Bool) (s : Finset κ) : ℝ := ∏ j ∈ s, factor t (a j)

noncomputable def totalCost (t : ℕ) (A : ι → κ → Bool) (s : Finset κ) : ℝ := ∑ i, rowCost t (A i) s

lemma rowCost_nonneg {t : ℕ} (ht : 2 ≤ t) (a : κ → Bool) (s : Finset κ) : 0 ≤ rowCost t a s := by
  have hq : 0 ≤ ratio t := (zero_le_one.trans (ratio_gt ht).le)
  apply Finset.prod_nonneg
  intro j _; unfold factor; split <;> positivity

lemma rowCost_insert (t : ℕ) (a : κ → Bool) (s : Finset κ) {j : κ} (hj : j ∉ s) :
    rowCost t a (insert j s) = rowCost t a s * factor t (a j) := by
  simp [rowCost,Finset.prod_insert hj,mul_comm]

lemma badCost {t : ℕ} (ht : 2 ≤ t) (a : κ → Bool) (s : Finset κ)
    (h : 2*good a s ≤ s.card) : 1 ≤ rowCost t a s := by
  have hq := ratio_gt ht
  have hq0 : 0 < ratio t := lt_trans zero_lt_one hq
  let g := s.filter (fun j => a j = true)
  let b := s.filter (fun j => ¬a j = true)
  have hcard : g.card + b.card = s.card := Finset.card_filter_add_card_filter_not _
  have hg : g.card ≤ b.card := by change 2*g.card ≤ s.card at h; omega
  change 1 ≤ ∏ j ∈ s, (if a j = true then (ratio t)⁻¹ else ratio t)
  rw [Finset.prod_ite]
  change 1 ≤ (∏ _j ∈ g, (ratio t)⁻¹) * ∏ _j ∈ b, ratio t
  simp only [Finset.prod_const,inv_pow]
  rw [← div_eq_inv_mul,le_div_iff₀ (pow_pos hq0 _),one_mul]
  exact pow_le_pow_right₀ hq.le hg

lemma good_deletion (a : κ → Bool) (s : Finset κ) :
    good a Finset.univ ≤ good a (Finset.univ \ s) + s.card := by
  let u := Finset.univ \ s
  have hsub : Finset.univ.filter (fun j => a j = true) ⊆ (u.filter (fun j => a j = true)) ∪ s := by
    intro j hj
    by_cases h : j ∈ s
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp [u,h],(Finset.mem_filter.mp hj).2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le ..)

lemma good_remaining {t : ℕ} (ht : 2 ≤ t) (a : κ → Bool) (s : Finset κ)
    (hsize : t*s.card ≤ Fintype.card κ)
    (hrow : (1/2+1/(t:ℝ))*(Fintype.card κ:ℝ) < good a Finset.univ) :
    ((t:ℝ)+1)*((Finset.univ \ s).card:ℝ) ≤ 2*t*(good a (Finset.univ \ s):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hremaining : (Finset.univ \ s).card + s.card = Fintype.card κ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ s)
  have hremain : ((Finset.univ \ s).card:ℝ)+(s.card:ℝ)=(Fintype.card κ:ℝ) := by exact_mod_cast hremaining
  have hsize' : (t:ℝ)*s.card ≤ (Fintype.card κ:ℝ) := by exact_mod_cast hsize
  have hdel : (good a Finset.univ:ℝ) ≤ (good a (Finset.univ \ s):ℝ) + s.card := by exact_mod_cast good_deletion a s
  have hden : 0 < 2*(t:ℝ) := by positivity
  have hx := mul_lt_mul_of_pos_left hrow hden
  have heq : 2*(t:ℝ)*(1/2+1/(t:ℝ)) = (t:ℝ)+2 := by field_simp
  rw [← mul_assoc,heq] at hx
  nlinarith [mul_le_mul_of_nonneg_left hdel hp.le,congrArg (fun r : ℝ => (t:ℝ)*r) hremain]

lemma row_sum_bound {t : ℕ} (ht : 2 ≤ t) (a : κ → Bool) (s : Finset κ)
    (hsize : t*s.card ≤ Fintype.card κ)
    (hrow : (1/2+1/(t:ℝ))*(Fintype.card κ:ℝ) < good a Finset.univ) :
    ∑ j ∈ Finset.univ \ s, factor t (a j) ≤ ((Finset.univ \ s).card:ℝ) * decay t := by
  let u := Finset.univ \ s
  let g := u.filter (fun j => a j = true)
  let b := u.filter (fun j => ¬a j = true)
  have hcard : (g.card:ℝ)+(b.card:ℝ)=(u.card:ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := u) (fun j => a j = true)
  have hb : (b.card:ℝ) = (u.card:ℝ)-g.card := by linarith
  change (∑ j ∈ u, if a j = true then (ratio t)⁻¹ else ratio t) ≤ _
  rw [Finset.sum_ite]
  change (∑ _j ∈ g, (ratio t)⁻¹) + (∑ _j ∈ b, ratio t) ≤ _
  simp only [Finset.sum_const,nsmul_eq_mul,hb]
  exact mean_bound ht (good_remaining ht a s hsize hrow)

end OMA.P_mo_234032

namespace OMA.P_mo_234032
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma next_column {t : ℕ} (ht : 2 ≤ t) (A : ι → κ → Bool) (s : Finset κ)
    (hsize : t*s.card ≤ Fintype.card κ) (hroom : s.card < Fintype.card κ)
    (hrows : ∀ i, (1/2+1/(t:ℝ))*(Fintype.card κ:ℝ) < good (A i) Finset.univ) :
    ∃ j ∉ s, totalCost t A (insert j s) ≤ totalCost t A s * decay t := by
  let u := Finset.univ \ s
  have hune : u.Nonempty := by
    apply Finset.card_pos.mp
    rw [show u.card = Fintype.card κ - s.card by simp [u,Finset.card_sdiff_of_subset]]
    omega
  have hsum : ∑ j ∈ u, totalCost t A (insert j s) ≤ ∑ _j ∈ u, totalCost t A s * decay t := calc
    _ = ∑ j ∈ u, ∑ i, rowCost t (A i) s * factor t (A i j) := by
      apply Finset.sum_congr rfl; intro j hj
      unfold totalCost
      exact Finset.sum_congr rfl (fun i _ => rowCost_insert t (A i) s (Finset.mem_sdiff.mp hj).2)
    _ = ∑ i, rowCost t (A i) s * ∑ j ∈ u, factor t (A i j) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, rowCost t (A i) s * ((u.card:ℝ) * decay t) := by
      apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_left (row_sum_bound ht (A i) s hsize (hrows i)) (rowCost_nonneg ht (A i) s)
    _ = _ := by simp [totalCost,← Finset.sum_mul,nsmul_eq_mul]; ring
  obtain ⟨j,hj,hbound⟩ := Finset.exists_le_of_sum_le hune hsum
  exact ⟨j,(Finset.mem_sdiff.mp hj).2,hbound⟩

lemma iter_columns {t : ℕ} (ht : 2 ≤ t) (A : ι → κ → Bool) {k : ℕ}
    (hk : t*k < Fintype.card κ)
    (hrows : ∀ i, (1/2+1/(t:ℝ))*(Fintype.card κ:ℝ) < good (A i) Finset.univ) :
    ∀ j ≤ k, ∃ s : Finset κ, s.card = j ∧ totalCost t A s ≤ (Fintype.card ι:ℝ) * (decay t)^j := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨∅,by simp,by simp [totalCost,rowCost]⟩
  | succ j ih =>
    intro hj
    obtain ⟨s,hs,hc⟩ := ih (by omega)
    have hsz : t*s.card ≤ Fintype.card κ := by rw [hs]; exact le_trans (Nat.mul_le_mul_left t (by omega)) hk.le
    have hroom : s.card < Fintype.card κ := by
      rw [hs]; have : k ≤ t*k := Nat.le_mul_of_pos_left k (by omega); omega
    obtain ⟨c,hn,hc'⟩ := next_column ht A s hsz hroom hrows
    refine ⟨insert c s, by simp [Finset.card_insert_of_notMem hn,hs], ?_⟩
    calc
      _ ≤ totalCost t A s * decay t := hc'
      _ ≤ _ := by rw [pow_succ,← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (decay_nonneg ht)

/-- A deterministic polynomial bound for distinct columns, uniform in the column count. -/
lemma majority_upper {κ : Type*} [Fintype κ] [DecidableEq κ] (n t : ℕ) (ht : 2 ≤ t)
    (A : Fin (2^n) → κ → Bool)
    (hrows : ∀ i, (1/2+1/(t:ℝ))*(Fintype.card κ:ℝ) < good (A i) Finset.univ) :
    ∃ s : Finset κ, s.card ≤ t*(2*t^2*(n+1)) ∧ ∀ i, s.card < 2*good (A i) s := by
  let k := 2*t^2*(n+1)
  by_cases hsmall : Fintype.card κ ≤ t*k
  · refine ⟨Finset.univ,by simpa [k] using hsmall,?_⟩
    intro i
    have hh := hrows i
    have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0<t)
    have hx : (0:ℝ) ≤ 1/(t:ℝ)*(Fintype.card κ:ℝ) := by positivity
    rw [add_mul] at hh
    have hreal : (Fintype.card κ:ℝ) < 2*(good (A i) Finset.univ:ℝ) := by linarith
    rw [Finset.card_univ]; exact_mod_cast hreal
  · have hk := lt_of_not_ge hsmall
    obtain ⟨s,hs,hcost⟩ := iter_columns ht A hk hrows k (le_refl _)
    refine ⟨s,hs ▸ Nat.le_mul_of_pos_left _ (by omega),?_⟩
    have hdec : (decay t)^k ≤ (1/2:ℝ)^(n+1) := by
      rw [show k = (2*t^2)*(n+1) from rfl,pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (decay_nonneg ht) _) (block_decay ht) _
    have hone : (2:ℝ)^n*(1/2:ℝ)^(n+1) = 1/2 := by rw [pow_succ,← mul_assoc,← mul_pow]; norm_num
    have hfin : totalCost t A s < 1 := by
      have hcard : (Fintype.card (Fin (2^n)):ℝ) = (2:ℝ)^n := by simp
      rw [hcard] at hcost
      have hb := hcost.trans (mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ (2:ℝ)^n))
      rw [hone] at hb; linarith
    intro i
    by_contra! hbad
    have hge := badCost ht (A i) s hbad
    have hle : rowCost t (A i) s ≤ totalCost t A s :=
      Finset.single_le_sum (fun j _ => rowCost_nonneg ht (A j) s) (Finset.mem_univ i)
    linarith

end OMA.P_mo_234032

namespace OMA.P_mo_234032
open scoped BigOperators

/-- Count by rows and columns in a strictly majority submatrix. -/
lemma balanced_bound {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : ι → κ → ℕ) (r d : ℕ)
    (hr : Fintype.card ι = 2*r) (hc : ∀ j ∈ s, ∑ i, A i j = r+d)
    (hm : ∀ i, s.card < 2 * ∑ j ∈ s, A i j) : r ≤ s.card * d := by
  have h : Fintype.card ι * (s.card + 1) ≤ 2 * (s.card * (r+d)) := calc
    Fintype.card ι * (s.card+1) = ∑ _i : ι, (s.card+1) := by simp
    _ ≤ ∑ i, (2 * ∑ j ∈ s, A i j) := Finset.sum_le_sum (fun i _ => hm i)
    _ = 2 * (∑ j ∈ s, ∑ i, A i j) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 2 * (s.card * (r+d)) := by simp [Finset.sum_congr rfl hc]
  rw [hr] at h
  nlinarith only [h]

lemma regular_rectangle (R C D r b : ℕ) [NeZero R] (hR : R = 2*r)
    (hC : C = R*D) (hb : r+b ≤ R) :
    ∃ A : Fin R → Fin C → Bool,
      (∀ i, good (A i) Finset.univ = D*(r+b)) ∧
      ∀ s : Finset (Fin C), (∀ i, s.card < 2*good (A i) s) → r ≤ s.card*b := by
  classical
  let e : Fin C ≃ Fin R × Fin D := (finCongr hC).trans finProdFinEquiv.symm
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin R)))
    (by simpa using hb)
  let w : Fin R → ℕ := fun x => if x ∈ T then 1 else 0
  have hw : ∑ j, w j = r+b := by simpa [w] using hT
  let A : Fin R → Fin C → Bool := fun i j => decide ((e j).1 - i ∈ T)
  refine ⟨A, ?_, ?_⟩
  · intro i
    have hsum : ∑ j, w ((e j).1-i) = D*(r+b) := calc
      _ = ∑ p : Fin R × Fin D, w (p.1-i) := e.sum_comp _
      _ = D*(∑ x : Fin R, w (x-i)) := by rw [Fintype.sum_prod_type,Finset.mul_sum]; simp
      _ = _ := congrArg (fun z => D*z) (((Equiv.subRight i).sum_comp w).trans hw)
    simpa [w,good,A] using hsum
  · intro s hs
    apply balanced_bound s (fun i j => w ((e j).1-i)) r b (by simpa using hR)
    · intro j _; exact ((Equiv.subLeft (e j).1).sum_comp w).trans hw
    · intro i; simpa [w,good,A] using hs i

end OMA.P_mo_234032

namespace OMA.P_mo_234032
open OMA.S_mo_234032

noncomputable def width (n : ℕ) (a : ℝ) : ℕ := 2 ^ ⌊(n:ℝ)^a⌋₊

def works (n : ℕ) (a β : ℝ) (k : ℕ) : Prop := ∀ A : Fin (2^n) → Fin (width n a) → Bool,
  (∀ i, β * (width n a : ℝ) < good (A i) Finset.univ) →
  ∃ s : Finset (Fin (width n a)), s.card ≤ k ∧ ∀ i, s.card < 2*good (A i) s

lemma worst_eq (n : ℕ) (a β : ℝ) : worst n a β = sInf {k | works n a β k} := rfl

lemma full_works (n : ℕ) (a β : ℝ) (hβ : 1/2 ≤ β) : works n a β (width n a) := by
  intro A hrows
  refine ⟨Finset.univ,by simp,?_⟩
  intro i
  have hh := (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (width n a))).trans_lt (hrows i)
  have hr : (width n a:ℝ) < 2*(good (A i) Finset.univ:ℝ) := by linarith
  simpa using (show width n a < 2*good (A i) Finset.univ by exact_mod_cast hr)

lemma worst_works (n : ℕ) (a β : ℝ) (hβ : 1/2 ≤ β) : works n a β (worst n a β) := by
  rw [worst_eq]
  exact Nat.sInf_mem (s := {k | works n a β k}) ⟨_,full_works n a β hβ⟩

lemma worst_upper (n t : ℕ) (a : ℝ) (ht : 2 ≤ t) :
    worst n a (1/2+1/(t:ℝ)) ≤ t*(2*t^2*(n+1)) := by
  rw [worst_eq]
  apply Nat.sInf_le (s := {k | works n a (1/2 + 1/(t:ℝ)) k})
  intro A hrows
  apply majority_upper n t ht A
  simpa using hrows

lemma nat_le_rpow (n : ℕ) {a : ℝ} (ha : 1 ≤ a) : (n:ℝ) ≤ (n:ℝ)^a := by
  cases n with
  | zero => simp [Real.zero_rpow (by linarith : a ≠ 0)]
  | succ n =>
    calc
      _ = ((n+1:ℕ):ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) ha

lemma width_mul (n : ℕ) (a : ℝ) (ha : 1 ≤ a) : ∃ D : ℕ, 0 < D ∧ width n a = 2^n * D := by
  let m := ⌊(n:ℝ)^a⌋₊
  have hnm : n ≤ m := Nat.le_floor (nat_le_rpow n ha)
  refine ⟨2^(m-n),by positivity,?_⟩
  change 2^m = 2^n * 2^(m-n)
  rw [← pow_add]; congr 1; omega

lemma exponential_lower (n : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    2^n ≤ variableWorst a (fun x : ℝ => (2:ℝ)^x) (n+2) := by
  let R : ℕ := 2^(n+2)
  let r : ℕ := 2^(n+1)
  have hR : R = 2*r := by dsimp [R,r]; rw [pow_succ (2:ℕ) (n+1),Nat.mul_comm]
  have hr : 2 ≤ r := by
    dsimp [r]
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^n := by positivity
    omega
  have hpR : (0:ℝ) < R := by dsimp [R]; positivity
  have hrR : (R:ℝ) = 2*(r:ℝ) := by exact_mod_cast hR
  let C := width (n+2) a
  obtain ⟨D,hD,hC⟩ := width_mul (n+2) a ha
  change C = R*D at hC
  have hrc : (C:ℝ)=(R:ℝ)*D := by exact_mod_cast hC
  have hpD : (0:ℝ) < D := by exact_mod_cast hD
  have : NeZero R := ⟨by dsimp [R]; positivity⟩
  obtain ⟨A,hfull,hbound⟩ := regular_rectangle R C D r 2 hR hC (by omega)
  have hdensity : (1/2+1/(R:ℝ))*(C:ℝ) < ((D*(r+2):ℕ):ℝ) := calc
    _ = (D:ℝ)*((r:ℝ)+1) := by
      rw [hrc,add_mul,show 1/(R:ℝ)*((R:ℝ)*D)=(D:ℝ) by field_simp,hrR]; ring
    _ < _ := by push_cast; nlinarith
  have hhalf : (1/2:ℝ) ≤ 1/2+1/(R:ℝ) := le_add_of_nonneg_right (by positivity)
  obtain ⟨s,hcard,hs⟩ := worst_works (n+2) a (1/2+1/(R:ℝ)) hhalf A (fun i => by
    rw [hfull i]; exact hdensity)
  have hlow := hbound s hs
  have hmul : r = 2^n*2 := pow_succ 2 n
  have hfin : 2^n ≤ worst (n+2) a (1/2+1/(R:ℝ)) := by omega
  simpa only [variableWorst,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat,R] using hfin

end OMA.P_mo_234032

namespace OMA.P_mo_234032
open OMA.S_mo_234032 Filter

lemma fast_admissible {ζ : ℝ} (hζ : 1 ≤ ζ) :
    admissible (fun x : ℝ => (2:ℝ)^x) ζ := by
  refine ⟨fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h,
    fun n => Real.rpow_le_rpow_of_exponent_le (by norm_num) (nat_le_rpow n hζ),1,?_⟩
  intro n hn
  calc
    (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hn)

lemma slow_admissible {ζ : ℝ} (hζ : 1 ≤ ζ) : admissible id ζ := by
  refine ⟨monotone_id,?_,2,fun n h => by simpa only [id_eq, Nat.ofNat_le_cast] using h⟩
  intro n
  calc
    (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
    _ = (2:ℝ)^(n:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := (fast_admissible hζ).2.1 n

lemma fixed_bound (a : ℝ) (ha : 0 < a) :
    ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (fun n => worst n a (3/4)) (a*γ) := by
  refine ⟨1/a,by positivity,256,by norm_num,1,?_⟩
  intro n hn
  have hv := worst_upper n 4 a (by decide)
  norm_num at hv
  have hw : worst n a (3/4) ≤ 256*n := by omega
  rw [show a*(1/a) = 1 by field_simp,Real.rpow_one]
  exact_mod_cast hw

lemma slow_bound (a : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (variableWorst a id n : ℝ) ≤ 4*(n:ℝ)^4 := by
  have hv := worst_upper n n a hn
  have hle : n+1 ≤ 2*n := by omega
  have hw : n*(2*n^2*(n+1)) ≤ 4*n^4 := calc
    _ ≤ n*(2*n^2*(2*n)) := by gcongr
    _ = _ := by ring
  exact_mod_cast hv.trans hw

lemma fast_unbounded (a : ℝ) (ha : 1 ≤ a) (p : ℝ) :
    ¬ boundedByPower (variableWorst a (fun x : ℝ => (2:ℝ)^x)) p := by
  rintro ⟨K,hK,N,hN⟩
  let k := ⌈p⌉₊
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  have hev := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/(4*K) by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hev
  let m := max 2 (max M N)
  have hm : 2 ≤ m := le_max_left _ _
  have hmM : M ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmN : N ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hpow : (m:ℝ)^p ≤ (m:ℝ)^k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega)) (Nat.le_ceil p)
  have hsmall : (m:ℝ)^k / (2:ℝ)^m < 1 / (4*K) := hM m hmM
  have hscale := (div_lt_div_iff₀ (show 0 < (2:ℝ)^m by positivity) (show 0 < 4*K by positivity)).1 hsmall
  have hn := exponential_lower (m-2) a ha
  have hsub : m-2+2 = m := by omega
  rw [hsub] at hn
  have hl : (2:ℝ)^(m-2) ≤ (variableWorst a (fun x : ℝ => (2:ℝ)^x) m : ℝ) := by exact_mod_cast hn
  have hu := (hN m hmN).trans (mul_le_mul_of_nonneg_left hpow hK.le)
  have hp : (2:ℝ)^m = (2:ℝ)^(m-2)*4 := calc
    _ = (2:ℝ)^(m-2+2) := congrArg (fun j : ℕ => (2:ℝ)^j) hsub.symm
    _ = _ := by rw [pow_add]; norm_num
  nlinarith [hl.trans hu]

end OMA.P_mo_234032

open OMA.S_mo_234032 OMA.P_mo_234032

theorem OMA.solution : type_of% @OMA.S_mo_234032.main := by
  refine ⟨fixed_bound,?_⟩
  intro α ζ hζ hζα
  have hα := hζ.trans hζα
  have hfail : ¬ ∀ g, admissible g ζ →
      ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (variableWorst α g) (α*γ) := by
    intro h
    obtain ⟨γ,_,hp⟩ := h _ (fast_admissible hζ)
    exact fast_unbounded α hα (α*γ) hp
  refine ⟨?_,hfail,?_⟩
  · rintro ⟨γ,hγ,h⟩
    exact hfail fun g hg => ⟨γ,hγ,h g hg⟩
  · intro h
    have hp := h id (slow_admissible hζ) Filter.tendsto_id (4/α) (by positivity)
    obtain ⟨N,hN⟩ := hp 4 (by norm_num)
    let n := max N 2
    have hl := hN n (le_max_left _ _)
    have hu := slow_bound α n (le_max_right _ _)
    rw [show α*(4/α) = 4 by field_simp [show α ≠ 0 by linarith],
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hl
    exact (not_lt_of_ge hu) hl
