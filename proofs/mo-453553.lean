import OMAStatements.S_mo_453553
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# First singular times of the additive integer matrix walk

The mean first singular time is infinite in every positive dimension. The
probability of escape is one in dimension one, zero in dimension two, and
strictly between zero and one in every larger dimension.

The finite first-hit recursion yields the escape series by conservation of
path counts. In dimension two a recurrent planar walk detects equality of the
columns. A different family of paths stays in a quadrant and gives the lower
bound 1/(4(k+1)) for survival. Together these imply almost-sure absorption
with infinite mean.

For n ≥ 3 we count unrestricted visits from a distant positive diagonal.
Singular integer matrices in a box of radius H with a common row center
satisfy an elementary O_n((H+1)^(n²−n) log(H+2)) bound. Subtracting a reference
row reduces to centered boxes. A diagonal 0/1 shift with the mask recorded
reduces to nonzero cofactors. Projecting a primitive normal's kernel and
constructing short coset representatives bounds its row slices. Dyadic
summation over the normal completes the lattice count.

Frequencies of a uniform word have exact multinomial atoms. Exponential
Markov bounds control atypical words, while the Poisson factorization and
Stirling bounds control individual atoms. A fixed endpoint determines its
time from the sum of its entries, so its probability is charged only once in
each translated window. Polynomially enlarged windows with geometric time
scales give a summable bound uniform in the initial buffer. A finite safe
diagonal path transfers positive escape to the identity.

Source and earlier observations: https://mathoverflow.net/questions/453553
Credit: @koganei
-/

namespace WalkProof
open OMA.S_mo_453553

def fromState {n k : ℕ} (A : Square n) (w : Fin k → Cell n) (t : ℕ) : Square n :=
  A + Matrix.of fun i j =>
    ((Finset.univ.filter fun s : Fin k => s.val < t ∧ w s = (i,j)).card : ℤ)

def tail {n k : ℕ} (w : Fin (k+1) → Cell n) (s : Fin k) := w s.succ

lemma from_zero {n k : ℕ} (A : Square n) (w : Fin k → Cell n) : fromState A w 0 = A := by
  ext i j; simp [fromState]

lemma hits_eq_sum {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ i : Fin k, if P i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

lemma from_succ {n k : ℕ} (A : Square n) (w : Fin (k+1) → Cell n) (t : ℕ) :
    fromState A w (t+1) = fromState (step A (w 0)) (tail w) t := by
  ext i j
  have hc : (Finset.univ.filter (fun s : Fin (k+1) => s.val<t+1 ∧ w s=(i,j))).card =
      (if w 0 = (i,j) then 1 else 0) +
      (Finset.univ.filter (fun s : Fin k => s.val<t ∧ tail w s=(i,j))).card := by
    rw [hits_eq_sum,Fin.sum_univ_succ,hits_eq_sum]
    simp [tail]
    exact hits_eq_sum _
  simp only [fromState,step,Matrix.add_apply,Matrix.of_apply,hc,Nat.cast_add]
  by_cases h : w 0=(i,j) <;> simp only [h,if_true,if_false,Nat.cast_one,Nat.cast_zero] <;> ring

def Safe {n k : ℕ} (A : Square n) (w : Fin k → Cell n) :=
  ∀ t : Fin (k+1), (fromState A w t.val).det ≠ 0

instance {n k : ℕ} (A : Square n) (w : Fin k → Cell n) : Decidable (Safe A w) :=
  inferInstanceAs (Decidable (∀ t : Fin (k+1), (fromState A w t.val).det ≠ 0))

lemma safe_succ {n k : ℕ} {A : Square n} {w : Fin (k+1) → Cell n} :
    Safe A w ↔ A.det ≠ 0 ∧ Safe (step A (w 0)) (tail w) := by
  unfold Safe
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero,from_zero,Fin.val_succ,from_succ]

lemma safe_zero {n : ℕ} {A : Square n} {w : Fin 0 → Cell n} :
    Safe A w ↔ A.det ≠ 0 := by
  simp [Safe,from_zero]

def safeCount {n : ℕ} (k : ℕ) (A : Square n) :=
  (Finset.univ.filter fun w : Fin k → Cell n => Safe A w).card

lemma safeCount_sum {n : ℕ} (k : ℕ) (A : Square n) :
    safeCount k A = ∑ w : Fin k → Cell n, if Safe A w then 1 else 0 := by
  rw [← Finset.sum_filter]; simp [safeCount]

lemma safeCount_zero {n : ℕ} (A : Square n) :
    safeCount 0 A = if A.det=0 then 0 else 1 := by
  rw [safeCount_sum]
  by_cases h : A.det=0 <;> simp [safe_zero,h]

lemma safeCount_succ {n : ℕ} (k : ℕ) (A : Square n) : safeCount (k+1) A =
    if A.det=0 then 0 else ∑ c : Cell n, safeCount k (step A c) := by
  rw [safeCount_sum]
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Cell n)
  rw [← e.sum_comp (fun w => if Safe A w then 1 else 0), Fintype.sum_prod_type]
  by_cases h : A.det=0
  · simp [h,safe_succ]
  · simp only [h,ite_false,safeCount_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro w _
    have htail : tail (e (c,w)) = w := by funext i; simp [e,tail]
    have hhead : e (c,w) 0 = c := by simp [e]
    simp [safe_succ,htail,hhead,h]

lemma survival_eq {n : ℕ} (k : ℕ) : survival n k =
    (safeCount k (1 : Square n) : ℝ) / (n*n : ℝ)^k := rfl

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

lemma count_conservation {n : ℕ} (k : ℕ) (A : Square n) :
    safeCount (k+1) A + firstHits (k+1) A = (n*n)*safeCount k A := by
  induction k generalizing A with
  | zero =>
    rw [safeCount_succ,firstHits,safeCount_zero]
    by_cases h : A.det=0
    · simp [h]
    simp only [h,if_false,Nat.mul_one]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Cell n, 1 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [safeCount_zero,firstHits]
        split <;> decide
      _ = n*n := by simp [Cell]
  | succ k ih =>
    rw [safeCount_succ (k+1),firstHits,safeCount_succ k]
    by_cases h : A.det=0
    · simp [h]
    simp only [h,if_false]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => ih _

noncomputable def hitProb (n k : ℕ) : ℝ := (firstHits k (1 : Square n) : ℝ)/(n*n : ℝ)^k

lemma survival_nonneg (n k : ℕ) : 0 ≤ survival n k := by rw [survival_eq]; positivity
lemma hit_nonneg (n k : ℕ) : 0 ≤ hitProb n k := by unfold hitProb; positivity

lemma mass_conservation {n : ℕ} (hn : 0 < n) (k : ℕ) :
    survival n (k+1) + hitProb n (k+1) = survival n k := by
  have h := count_conservation k (1 : Square n)
  have hc : (safeCount (k+1) (1 : Square n) : ℝ) + (firstHits (k+1) (1 : Square n) : ℝ)
      = (n*n : ℝ) * (safeCount k (1 : Square n) : ℝ) := by exact_mod_cast h
  rw [survival_eq,survival_eq,hitProb,← add_div,hc,pow_succ]
  have d : (n*n : ℝ) ≠ 0 := by positivity
  field_simp

lemma survival_plus_hits {n : ℕ} (hn : 0 < n) (k : ℕ) :
    survival n k + ∑ j ∈ Finset.range (k+1), hitProb n j = 1 := by
  induction k with
  | zero => simp [survival_eq,safeCount_zero,hitProb,firstHits]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [mass_conservation hn k]

lemma hits_summable {n : ℕ} (hn : 0 < n) : Summable (hitProb n) := by
  apply summable_of_sum_range_le (hit_nonneg n) (c:=1)
  rintro (_|k)
  · simp
  · linarith [survival_plus_hits hn k,survival_nonneg n k]

lemma survival_limit {n : ℕ} (hn : 0 < n) :
    Tendsto (survival n) atTop (𝓝 (escapeSeries n)) := by
  have hs := (hits_summable hn).hasSum.tendsto_sum_nat
  have ht := hs.comp (tendsto_add_atTop_nat 1)
  have he : survival n = fun k => 1- ∑ j ∈ Finset.range (k+1), hitProb n j := by
    funext k; linarith [survival_plus_hits hn k]
  rw [he]
  exact (tendsto_const_nhds (x := (1:ℝ))).sub ht

end WalkProof

namespace WalkProof

/-- The reflection-principle interval for a walk starting at height u above zero. -/
def strip (u z : ℤ) : ℕ := if -u < z ∧ z ≤ u then 1 else 0

def displacement (k : ℕ) (s : Finset ℕ) : ℤ := 2*(s.card : ℤ)-k

def halfWays (k : ℕ) (u : ℤ) :=
  ∑ s ∈ (Finset.range k).powerset, strip u (displacement k s)

lemma strip_move {u : ℤ} (hu : 0<u) (z : ℤ) :
    strip u (z-1) + strip u (z+1) = strip (u+1) z + strip (u-1) z := by
  unfold strip
  split_ifs <;> omega

lemma half_nonpos (k : ℕ) {u : ℤ} (hu : u≤0) : halfWays k u=0 := by
  apply Finset.sum_eq_zero; intro s _
  unfold strip
  split <;> omega

lemma half_zero (u : ℤ) : halfWays 0 u = if 0<u then 1 else 0 := by
  rw [halfWays,Finset.range_zero,Finset.powerset_empty,Finset.sum_singleton]
  simp only [strip,displacement,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero]
  split_ifs <;> omega

lemma half_succ (k : ℕ) {u : ℤ} (hu : 0<u) :
    halfWays (k+1) u = halfWays k (u+1)+halfWays k (u-1) := by
  unfold halfWays
  rw [Finset.range_add_one,Finset.sum_powerset_insert Finset.notMem_range_self,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hn : k ∉ s := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hs h)
  have h1 : displacement (k+1) s = displacement k s-1 := by simp [displacement]; ring
  have h2 : displacement (k+1) (insert k s) = displacement k s+1 := by
    simp [displacement,Finset.card_insert_of_notMem hn]; ring
  rw [h1,h2,strip_move hu]

lemma half_step_bound (k : ℕ) (u : ℤ) : halfWays (k+1) u ≤ 2*halfWays k u := by
  induction k generalizing u with
  | zero =>
    by_cases hu : 0<u
    · rw [half_succ 0 hu,half_zero,half_zero,half_zero]
      split_ifs <;> omega
    · rw [half_nonpos _ (show u≤0 by omega)]; omega
  | succ k ih =>
    by_cases hu : 0<u
    · rw [half_succ (k+1) hu,half_succ k hu]
      have hp := ih (u+1); have hm := ih (u-1); omega
    · rw [half_nonpos _ (show u≤0 by omega)]; omega

lemma half_even (m : ℕ) : halfWays (2*m) 1 = Nat.centralBinom m := by
  unfold halfWays
  have hi (s : Finset ℕ) : strip 1 (displacement (2*m) s) = if s.card=m then 1 else 0 := by
    unfold strip displacement
    push_cast
    split_ifs <;> omega
  simp only [hi,← Finset.sum_filter,Finset.sum_const]
  have he : ((Finset.range (2*m)).powerset.filter (fun s => s.card=m)) =
      (Finset.range (2*m)).powersetCard m := by ext s; simp [Finset.mem_powersetCard]
  rw [he,Finset.card_powersetCard,Finset.card_range]
  simpa [Nat.centralBinom] using (show (2*m).choose m * 1 = (2*m).choose m by simp)

lemma central_square (m : ℕ) (hm : 0 < m) : 16^m ≤ 4*m*(Nat.centralBinom m)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · subst m; decide
    have hbase := ih (by omega)
    have hrec := Nat.succ_mul_centralBinom_succ m
    refine Nat.le_of_mul_le_mul_left (c:=m+1) ?_ (by omega)
    calc
      (m+1)*16^(m+1) = 16*(m+1)*16^m := by ring
      _ ≤ 16*(m+1)*(4*m*(Nat.centralBinom m)^2) := Nat.mul_le_mul_left _ hbase
      _ = (16*(m+1)*(4*m))*(Nat.centralBinom m)^2 := by ring
      _ ≤ 16*(2*m+1)^2*(Nat.centralBinom m)^2 :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4*((m+1)*Nat.centralBinom (m+1))^2 := by rw [hrec]; ring
      _ = _ := by ring

end WalkProof

namespace WalkProof
open OMA.S_mo_453553
def upperGap (A : Square 2) := A 0 0 - A 0 1
def lowerGap (A : Square 2) := A 1 1 - A 1 0
def Nonneg {n : ℕ} (A : Square n) := ∀ i j, 0 ≤ A i j

lemma nonneg_step {n : ℕ} {A : Square n} (ha : Nonneg A) (c : Cell n) : Nonneg (step A c) := by
  intro i j
  change 0 ≤ A i j + (if c=(i,j) then 1 else 0)
  have h := ha i j
  split <;> omega

lemma det_pos_of_gaps {A : Square 2} (ha : Nonneg A) (hu : 0<upperGap A) (hv : 0<lowerGap A) :
    0 < A.det := by
  change 0 < A 0 0 - A 0 1 at hu
  change 0 < A 1 1 - A 1 0 at hv
  have hd : 0<A 1 1 := by linarith [ha 1 0]
  rw [Matrix.det_fin_two]
  nlinarith only [mul_pos hu hd,mul_nonneg (ha 0 1) hv.le]

lemma upper_step (A : Square 2) (c : Cell 2) :
    upperGap (step A c) = upperGap A + (if c=(0,0) then 1 else 0) - (if c=(0,1) then 1 else 0) := by
  unfold upperGap step
  simp only [Matrix.add_apply,Matrix.of_apply]; ring

lemma lower_step (A : Square 2) (c : Cell 2) :
    lowerGap (step A c) = lowerGap A + (if c=(1,1) then 1 else 0) - (if c=(1,0) then 1 else 0) := by
  unfold lowerGap step
  simp only [Matrix.add_apply,Matrix.of_apply]; ring

lemma quadrant_bound (k : ℕ) (A : Square 2) (ha : Nonneg A) :
    halfWays k (upperGap A)*halfWays k (lowerGap A) ≤ safeCount k A := by
  induction k generalizing A with
  | zero =>
    rw [half_zero,half_zero,safeCount_zero]
    split_ifs with hu hv hd <;> first | omega | exact False.elim ((det_pos_of_gaps ha hu hv).ne' hd)
  | succ k ih =>
    by_cases hu : 0 < upperGap A
    · by_cases hv : 0 < lowerGap A
      · rw [safeCount_succ,if_neg (det_pos_of_gaps ha hu hv).ne',Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have w₀ := ih (step A (0,0)) (nonneg_step ha _)
        have w₁ := ih (step A (0,1)) (nonneg_step ha _)
        have w₂ := ih (step A (1,0)) (nonneg_step ha _)
        have w₃ := ih (step A (1,1)) (nonneg_step ha _)
        norm_num [upper_step,lower_step] at w₀ w₁ w₂ w₃
        calc
          _ ≤ halfWays (k+1) (upperGap A)*halfWays k (lowerGap A) +
              halfWays k (upperGap A)*halfWays (k+1) (lowerGap A) := by
            nlinarith only [
              Nat.mul_le_mul_right (halfWays (k+1) (lowerGap A)) (half_step_bound k (upperGap A)),
              Nat.mul_le_mul_left (halfWays (k+1) (upperGap A)) (half_step_bound k (lowerGap A))]
          _ ≤ _ := by
            rw [half_succ k hu,half_succ k hv]
            nlinarith only [w₀,w₁,w₂,w₃]
      · rw [half_nonpos _ (le_of_not_gt hv),mul_zero]; omega
    · rw [half_nonpos _ (le_of_not_gt hu),zero_mul]; omega

lemma even_survivors (m : ℕ) :
    (Nat.centralBinom m)^2 ≤ safeCount (2*m) (1 : Square 2) := by
  have ha : Nonneg (1 : Square 2) := by intro i j; simp [Matrix.one_apply]; split <;> omega
  have hu : upperGap (1 : Square 2) = 1 := by decide
  have hv : lowerGap (1 : Square 2) = 1 := by decide
  simpa [hu,hv,half_even,pow_two] using quadrant_bound (2*m) (1 : Square 2) ha

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

lemma survival_antitone {n : ℕ} (hn : 0<n) : Antitone (survival n) := by
  apply antitone_nat_of_succ_le
  intro k
  linarith [mass_conservation hn k,hit_nonneg n (k+1)]

lemma central_probability {m : ℕ} (hm : 0<m) :
    1/(4*(m:ℝ)) ≤ (Nat.centralBinom m : ℝ)^2 / 4^(2*m) := by
  have hb : (16:ℝ)^m ≤ 4*(m:ℝ)*(Nat.centralBinom m : ℝ)^2 := by exact_mod_cast central_square m hm
  have hp : (4:ℝ)^(2*m) = 16^m := by rw [pow_mul]; norm_num
  rw [hp,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hb]

lemma survival_lower_two (k : ℕ) : 1/(4*((k:ℝ)+1)) ≤ survival 2 k := by
  let m := k+1
  have hm : 0<m := by dsimp [m]; omega
  have hg : (Nat.centralBinom m : ℝ)^2 ≤ (safeCount (2*m) (1 : Square 2) : ℝ) := by exact_mod_cast even_survivors m
  calc
    1/(4*((k:ℝ)+1)) = 1/(4*(m:ℝ)) := by simp [m]
    _ ≤ _ := central_probability hm
    _ ≤ survival 2 (2*m) := by
      rw [survival_eq]
      norm_num only [Nat.cast_ofNat,Nat.reduceMul,show (2:ℝ)*2=4 by norm_num]
      exact div_le_div_of_nonneg_right hg (by positivity)
    _ ≤ survival 2 k := survival_antitone (by decide) (by dsimp [m]; omega)

lemma mean_two : Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival 2 k) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  apply tendsto_atTop_mono (f:=fun L : ℕ => (1/4:ℝ)*(∑ k ∈ Finset.range L, 1/((k:ℝ)+1))) _ (h.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  intro L
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact (show (1/4:ℝ)*(1/((k:ℝ)+1))=1/(4*((k:ℝ)+1)) by rw [one_div,one_div,one_div,mul_inv_rev, mul_comm]).le.trans (survival_lower_two k)

end WalkProof

namespace WalkProof

/-- Number of sign sequences taking a walk from x back to 0 in k steps. -/
def oneReturn (k : ℕ) (x : ℤ) : ℕ :=
  ∑ s ∈ (Finset.range k).powerset, if x+displacement k s=0 then 1 else 0

lemma oneReturn_zero (x : ℤ) : oneReturn 0 x = if x=0 then 1 else 0 := by
  simp only [oneReturn,Finset.range_zero,Finset.powerset_empty,Finset.sum_singleton,displacement,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero]

lemma oneReturn_succ (k : ℕ) (x : ℤ) :
    oneReturn (k+1) x = oneReturn k (x-1) + oneReturn k (x+1) := by
  unfold oneReturn
  rw [Finset.range_add_one,Finset.sum_powerset_insert Finset.notMem_range_self,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hn : k ∉ s := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hs h)
  have h1 : x+displacement (k+1) s = (x-1)+displacement k s := by simp [displacement]; ring
  have h2 : x+displacement (k+1) (insert k s) = (x+1)+displacement k s := by
    simp [displacement,Finset.card_insert_of_notMem hn]; ring
  rw [h1,h2]

lemma oneReturn_even (m : ℕ) : oneReturn (2*m) 0 = Nat.centralBinom m := by
  rw [← half_even]
  unfold oneReturn halfWays
  apply Finset.sum_congr rfl
  intro s _
  unfold strip displacement
  push_cast
  split_ifs <;> omega

abbrev Field := ℤ → ℤ → ℝ
noncomputable def evolve (f : Field) (x y : ℤ) : ℝ :=
  (f (x+1) (y+1) + f (x-1) (y-1) + f (x-1) (y+1) + f (x+1) (y-1))/4

noncomputable def returnP (k : ℕ) (x y : ℤ) : ℝ :=
  (oneReturn k x : ℝ)*(oneReturn k y : ℝ)/4^k

lemma returnP_zero (x y : ℤ) : returnP 0 x y = if x=0 ∧ y=0 then 1 else 0 := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [returnP,oneReturn_zero,hx,hy]

lemma returnP_succ (k : ℕ) (x y : ℤ) : returnP (k+1) x y = evolve (returnP k) x y := by
  unfold returnP evolve
  rw [oneReturn_succ,oneReturn_succ,pow_succ]
  push_cast
  ring

lemma returnP_nonneg (k : ℕ) (x y : ℤ) : 0 ≤ returnP k x y := by unfold returnP; positivity

lemma returnP_even (m : ℕ) :
    returnP (2*m) 0 0 = (Nat.centralBinom m : ℝ)^2/4^(2*m) := by
  simp [returnP,oneReturn_even,pow_two]

end WalkProof

namespace WalkProof
open Filter Topology

lemma evolve_mono {f g : Field} (h : ∀ x y, f x y ≤ g x y) (x y : ℤ) :
    evolve f x y ≤ evolve g x y := by
  unfold evolve; gcongr <;> apply h

lemma evolve_nonneg {f : Field} (h : ∀ x y, 0 ≤ f x y) (x y : ℤ) : 0 ≤ evolve f x y := by
  simpa [evolve] using evolve_mono (f:=fun _ _ => 0) h x y

lemma evolve_le_one {f : Field} (h : ∀ x y, f x y ≤ 1) (x y : ℤ) : evolve f x y ≤ 1 := by
  calc
    _ ≤ evolve (fun _ _ => 1) x y := evolve_mono h _ _
    _ = _ := by norm_num [evolve]

noncomputable def avoid : ℕ → Field
  | 0, x, y => if x=0 ∧ y=0 then 0 else 1
  | k+1, x, y => if x=0 ∧ y=0 then 0 else evolve (avoid k) x y

lemma avoid_bounds (k : ℕ) (x y : ℤ) : 0 ≤ avoid k x y ∧ avoid k x y ≤ 1 := by
  induction k generalizing x y with
  | zero => unfold avoid; split <;> norm_num
  | succ k ih =>
    rw [avoid]; split
    · norm_num
    · exact ⟨evolve_nonneg (fun i j => (ih i j).1) _ _,evolve_le_one (fun i j => (ih i j).2) _ _⟩

lemma avoid_decreases (k : ℕ) (x y : ℤ) : avoid (k+1) x y ≤ avoid k x y := by
  induction k generalizing x y with
  | zero =>
    by_cases h : x=0 ∧ y=0
    · simp [avoid,h]
    · simpa only [avoid,h,if_false] using (avoid_bounds 1 x y).2
  | succ k ih =>
    by_cases h : x=0 ∧ y=0
    · simp [avoid,h]
    · simp only [avoid,h,if_false]
      exact evolve_mono ih _ _

noncomputable def limitAvoid (x y : ℤ) : ℝ := ⨅ k, avoid k x y

lemma avoid_tendsto (x y : ℤ) : Tendsto (fun k => avoid k x y) atTop (𝓝 (limitAvoid x y)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => avoid_decreases k x y)
    ⟨0,fun _ ⟨k,hk⟩ => hk ▸ (avoid_bounds k x y).1⟩

lemma limit_bounds (x y : ℤ) : 0 ≤ limitAvoid x y ∧ limitAvoid x y ≤ 1 :=
  ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (avoid_tendsto x y) (fun k => (avoid_bounds k x y).1),
   le_of_tendsto_of_tendsto' (avoid_tendsto x y) tendsto_const_nhds (fun k => (avoid_bounds k x y).2)⟩

lemma limit_origin : limitAvoid 0 0 = 0 := by
  have h (k : ℕ) : avoid k 0 0 = 0 := by cases k <;> simp [avoid]
  exact tendsto_nhds_unique (avoid_tendsto 0 0) (by simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))

lemma limit_harmonic {x y : ℤ} (h : ¬ (x=0 ∧ y=0)) : evolve limitAvoid x y = limitAvoid x y := by
  have h1 : Tendsto (fun k => evolve (avoid k) x y) atTop (𝓝 (evolve limitAvoid x y)) :=
    ((((avoid_tendsto (x+1) (y+1)).add (avoid_tendsto (x-1) (y-1))).add
      (avoid_tendsto (x-1) (y+1))).add (avoid_tendsto (x+1) (y-1))).div_const 4
  have h2 := (avoid_tendsto x y).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => avoid (k+1) x y) atTop (𝓝 (limitAvoid x y)) at h2
  exact tendsto_nhds_unique h1 (by simpa only [avoid,h,if_false] using h2)

noncomputable def defect := evolve limitAvoid 0 0

lemma defect_eq (x y : ℤ) :
    evolve limitAvoid x y = limitAvoid x y + defect*returnP 0 x y := by
  by_cases h : x=0 ∧ y=0
  · obtain ⟨rfl,rfl⟩ := h; simp [returnP_zero,limit_origin,defect]
  · simp [returnP_zero,h,limit_harmonic h]

noncomputable def potential (k : ℕ) (x y : ℤ) :=
  limitAvoid x y + defect*(∑ j ∈ Finset.range k, returnP j x y)

lemma potential_succ (k : ℕ) (x y : ℤ) :
    potential (k+1) x y = evolve (potential k) x y := by
  unfold potential
  rw [Finset.sum_range_succ']
  simp only [returnP_succ]
  change _ = (_+_+_+_)/4
  simp only [evolve,← Finset.sum_div,Finset.sum_add_distrib]
  have hd := defect_eq x y
  unfold evolve at hd
  linarith only [hd]

lemma potential_le (k : ℕ) (x y : ℤ) : potential k x y ≤ 1 := by
  induction k generalizing x y with
  | zero => simpa [potential] using (limit_bounds x y).2
  | succ k ih => rw [potential_succ]; exact evolve_le_one ih x y

end WalkProof

namespace WalkProof
open Filter Topology

/-- Summing the return kernel forces the origin defect of a bounded harmonic escape probability to vanish. -/
lemma defect_zero : defect = 0 := by
  have hnon : 0 ≤ defect := evolve_nonneg (fun x y => (limit_bounds x y).1) 0 0
  by_contra hne
  have hd : 0 < defect := lt_of_le_of_ne hnon (Ne.symm hne)
  have hs : Summable (fun k => returnP k 0 0) := by
    apply summable_of_sum_range_le (fun k => returnP_nonneg k 0 0) (c:=1/defect)
    intro L
    apply (le_div_iff₀ hd).2
    simpa [potential,limit_origin,mul_comm] using potential_le L 0 0
  have hi : Function.Injective (fun k : ℕ => 2*(k+1)) := by intro a b h; dsimp at h; omega
  have hev : Summable (fun k : ℕ => returnP (2*(k+1)) 0 0) := hs.comp_injective hi
  have hsmall : Summable (fun k : ℕ => 1/((k:ℝ)+1)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hev.mul_left 4)
    intro k
    change 1/((k:ℝ)+1) ≤ 4*returnP (2*(k+1)) 0 0
    rw [returnP_even]
    have hb := central_probability (m:=k+1) (by omega)
    push_cast at hb
    calc
      _ = 4*(1/(4*((k:ℝ)+1))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k : ℕ => (show (0:ℝ) ≤ 1/((k:ℝ)+1) by positivity))).2
      Real.tendsto_sum_range_one_div_nat_succ_atTop) hsmall

lemma limit_two_zero : limitAvoid 2 0 = 0 := by
  have ho := defect_zero
  norm_num [defect,evolve] at ho
  have h11 : limitAvoid 1 1 = 0 := by
    linarith [ho,(limit_bounds 1 1).1,(limit_bounds (-1) (-1)).1,
      (limit_bounds (-1) 1).1,(limit_bounds 1 (-1)).1]
  have hp := limit_harmonic (x:=1) (y:=1) (by decide)
  norm_num [evolve,h11,limit_origin] at hp
  linarith [hp,(limit_bounds 2 2).1,(limit_bounds 0 2).1,(limit_bounds 2 0).1]

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

def coordX (A : Square 2) := upperGap A + lowerGap A
def coordY (A : Square 2) := upperGap A - lowerGap A

lemma coords_zero_singular {A : Square 2} (hx : coordX A = 0) (hy : coordY A = 0) : A.det = 0 := by
  unfold coordX coordY upperGap lowerGap at *
  have ha : A 0 0 = A 0 1 := by omega
  have hd : A 1 1 = A 1 0 := by omega
  rw [Matrix.det_fin_two,ha,hd,sub_self]

lemma coordX_step (A : Square 2) (c : Cell 2) :
    coordX (step A c) = coordX A + (if c.1=c.2 then 1 else -1) := by
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num [coordX,upper_step,lower_step] <;> ring

lemma coordY_step (A : Square 2) (c : Cell 2) :
    coordY (step A c) = coordY A + (if c.2=0 then 1 else -1) := by
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num [coordY,upper_step,lower_step] <;> ring

lemma bounded_by_avoid (k : ℕ) (A : Square 2) :
    (safeCount k A : ℝ)/4^k ≤ avoid k (coordX A) (coordY A) := by
  induction k generalizing A with
  | zero =>
    rw [safeCount_zero,avoid]
    by_cases hd : A.det=0
    · simp only [hd,if_true,Nat.cast_zero,zero_div]
      split <;> norm_num
    · have hz : ¬(coordX A=0 ∧ coordY A=0) := fun h => hd (coords_zero_singular h.1 h.2)
      simp [hd,hz]
  | succ k ih =>
    by_cases hd : A.det=0
    · rw [safeCount_succ,if_pos hd,Nat.cast_zero,zero_div]
      exact (avoid_bounds _ _ _).1
    have hz : ¬(coordX A=0 ∧ coordY A=0) := fun h => hd (coords_zero_singular h.1 h.2)
    rw [safeCount_succ,if_neg hd,avoid,if_neg hz,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,Nat.cast_add,pow_succ]
    have a := ih (step A (0,0))
    have b := ih (step A (0,1))
    have c := ih (step A (1,0))
    have d := ih (step A (1,1))
    norm_num [coordX_step,coordY_step,← sub_eq_add_neg] at a b c d
    unfold evolve
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [add_div]
    linarith only [a,b,c,d]

lemma escape_two : escapeSeries 2 = 0 := by
  have hx : coordX (1 : Square 2) = 2 := by decide
  have hy : coordY (1 : Square 2) = 0 := by decide
  have hb (k : ℕ) : survival 2 k ≤ avoid k 2 0 := by
    rw [survival_eq]
    norm_num only [Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num]
    simpa only [hx,hy] using bounded_by_avoid k (1 : Square 2)
  have hq : Tendsto (survival 2) atTop (𝓝 0) := by
    apply squeeze_zero (survival_nonneg 2) hb
    rw [← limit_two_zero]
    exact avoid_tendsto 2 0
  exact tendsto_nhds_unique (survival_limit (by decide)) hq

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

lemma survival_one (k : ℕ) : survival 1 k = 1 := by
  have hs (w : Fin k → Cell 1) : Safe (1 : Square 1) w := by
    intro t
    rw [Matrix.det_fin_one]
    simp only [fromState,Matrix.add_apply,Matrix.one_apply_eq,Matrix.of_apply]
    omega
  simp [survival_eq,safeCount,hs,Cell]

lemma dimension_one :
    Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival 1 k) atTop atTop ∧ escapeSeries 1 = 1 := by
  constructor
  · simpa [survival_one] using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  · exact tendsto_nhds_unique (survival_limit (n:=1) (by decide))
      (by rw [show survival 1 = (fun _ => (1:ℝ)) from funext survival_one]; exact tendsto_const_nhds)

lemma one_off_diagonal {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (step (1 : Square n) (i,j)).det = 1 := by
  have he : step (1 : Square n) (i,j) = (1 : Square n).updateRow i ((1 : Square n) i + (1 : Square n) j) := by
    ext a b
    by_cases ha : a=i
    · subst a
      simp [step,Matrix.one_apply]
    · simp [step,Matrix.updateRow_ne ha,Ne.symm ha]
  rw [he,Matrix.det_updateRow_add_self _ h,Matrix.det_one]

lemma second_singular {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (step (step (1 : Square n) (i,j)) (j,i)).det = 0 := by
  apply Matrix.det_zero_of_row_eq h
  funext b
  by_cases hb : b=i <;> by_cases hbj : b=j <;>
    simp_all [step,Matrix.one_apply] <;> split_ifs <;> simp_all <;> omega

lemma hit_two_pos (n : ℕ) (hn : 2 ≤ n) : 0 < firstHits 2 (1 : Square n) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  rw [firstHits,if_neg (by simp)]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨(i,j),Finset.mem_univ _,?_⟩
  rw [firstHits,one_off_diagonal i j hij,if_neg (by decide)]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨(j,i),Finset.mem_univ _,by simp [firstHits,second_singular i j hij]⟩

lemma escape_lt_one (n : ℕ) (hn : 2 ≤ n) : escapeSeries n < 1 := by
  have hn' : 0<n := by omega
  have h2 : 0<hitProb n 2 := by
    unfold hitProb
    exact div_pos (Nat.cast_pos.mpr (hit_two_pos n hn)) (by positivity)
  have hs : 0 < ∑' k, hitProb n k :=
    (hits_summable hn').tsum_pos (hit_nonneg n) 2 h2
  change 1-(∑' k, hitProb n k)<1
  linarith

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

/-- All visits at exactly k steps, including paths that previously visited singular matrices. -/
def visits {n : ℕ} : ℕ → Square n → ℕ
  | 0, A => if A.det=0 then 1 else 0
  | k+1, A => ∑ c : Cell n, visits k (step A c)

noncomputable def visitProb {n : ℕ} (A : Square n) (k : ℕ) : ℝ :=
  (visits k A : ℝ)/(n*n : ℝ)^k

noncomputable def safeProb {n : ℕ} (A : Square n) (k : ℕ) : ℝ :=
  (safeCount k A : ℝ)/(n*n : ℝ)^k

noncomputable def firstProb {n : ℕ} (A : Square n) (k : ℕ) : ℝ :=
  (firstHits k A : ℝ)/(n*n : ℝ)^k

def PositiveEscape {n : ℕ} (A : Square n) := ∃ ε : ℝ, 0<ε ∧ ∀ k, ε ≤ safeProb A k

lemma first_le_visits {n : ℕ} (k : ℕ) (A : Square n) : firstHits k A ≤ visits k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [firstHits,visits]
    split
    · exact Nat.zero_le _
    · exact Finset.sum_le_sum fun c _ => ih _

lemma first_le_visitProb {n : ℕ} (A : Square n) (k : ℕ) : firstProb A k ≤ visitProb A k := by
  unfold firstProb visitProb
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (first_le_visits k A)) (by positivity)

lemma general_conservation {n : ℕ} (hn : 0<n) (A : Square n) (k : ℕ) :
    safeProb A k + ∑ j ∈ Finset.range (k+1), firstProb A j = 1 := by
  induction k with
  | zero => by_cases h : A.det=0 <;> simp [firstProb,safeProb,safeCount_zero,firstHits,h]
  | succ k ih =>
    have hc : (safeCount (k+1) A:ℝ)+(firstHits (k+1) A:ℝ)=(n*n:ℝ)*(safeCount k A:ℝ) := by
      exact_mod_cast count_conservation k A
    have hd : (n*n:ℝ) ≠ 0 := by positivity
    have hnext : safeProb A (k+1) + firstProb A (k+1) = safeProb A k := by
      rw [safeProb,safeProb,firstProb,←add_div,hc,pow_succ]; field_simp
    rw [Finset.sum_range_succ]; linarith

lemma escape_of_visits_lt_one {n : ℕ} (hn : 0<n) (A : Square n)
    (hs : Summable (visitProb A)) (hsmall : ∑' k, visitProb A k < 1) : PositiveEscape A := by
  refine ⟨1-∑' k,visitProb A k,by linarith,?_⟩
  intro k
  have hbound : ∑ j ∈ Finset.range (k+1), firstProb A j ≤ ∑' j,visitProb A j := calc
    _ ≤ ∑ j ∈ Finset.range (k+1), visitProb A j :=
        Finset.sum_le_sum fun j _ => first_le_visitProb A j
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => by unfold visitProb; positivity)
  linarith [general_conservation hn A k]

lemma positive_of_step {n : ℕ} (hn : 0<n) (A : Square n) (hd : A.det ≠ 0) (c : Cell n)
    (hh : PositiveEscape (step A c)) : PositiveEscape A := by
  obtain ⟨ε,hε,h⟩ := hh
  have hdpos : 0 < (n*n : ℝ) := by positivity
  refine ⟨min 1 (ε/(n*n:ℝ)),lt_min (by norm_num) (div_pos hε hdpos),?_⟩
  rintro (_|k)
  · simp [safeProb,safeCount_zero,hd]
  · apply (min_le_right _ _).trans
    apply (div_le_div_of_nonneg_right (h k) hdpos.le).trans
    unfold safeProb
    rw [safeCount_succ,if_neg hd,pow_succ,div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.single_le_sum (f:=fun b : Cell n => safeCount k (step A b))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

lemma positive_limit {n : ℕ} (hn : 0<n) (h : PositiveEscape (1 : Square n)) :
    0 < escapeSeries n := by
  obtain ⟨ε,he,hh⟩ := h
  exact he.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds (survival_limit hn) hh)

end WalkProof

namespace WalkProof
open OMA.S_mo_453553 Filter Topology

def buffer {n : ℕ} (d : Fin n → ℕ) : Square n := Matrix.diagonal fun i => 1+(d i : ℤ)

lemma buffer_det_ne {n : ℕ} (d : Fin n → ℕ) : (buffer d).det ≠ 0 := by
  rw [buffer,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity

lemma step_buffer {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    step (buffer d) (i,i) = buffer (Function.update d i (d i+1)) := by
  ext a b
  by_cases ha : i=a <;> by_cases hb : a=b <;> subst_vars <;>
    simp_all [buffer,step,Matrix.diagonal_apply,Function.update_apply] <;> omega

lemma buffer_to_identity {n : ℕ} (hn : 0<n) (d : Fin n → ℕ) (hp : PositiveEscape (buffer d)) :
    PositiveEscape (1 : Square n) := by
  generalize hsize : (∑ i, d i) = S
  induction S using Nat.strong_induction_on generalizing d with
  | h S ih =>
    by_cases hz : ∀ i, d i = 0
    · have he : buffer d = (1 : Square n) := by
        ext a b
        simp [buffer,hz,Matrix.diagonal_apply,Matrix.one_apply]
      rwa [he] at hp
    · obtain ⟨i,hi⟩ := not_forall.mp hz
      let e := Function.update d i (d i-1)
      have he : ∀ j, e j ≤ d j := by
        intro j
        by_cases h : j=i <;> simp [e,Function.update_apply,h]
      have hei : e i < d i := by simp [e]; omega
      have hless : ∑ j, e j < S := hsize ▸ Finset.sum_lt_sum (fun j _ => he j) ⟨i,Finset.mem_univ i,hei⟩
      apply ih _ hless e
      · apply positive_of_step hn (buffer e) (buffer_det_ne _) (i,i)
        rw [step_buffer]
        have heq : Function.update e i (e i+1) = d := by
          funext j
          by_cases h : j=i <;> simp [e,Function.update_apply,h] <;> omega
        rwa [heq]
      · rfl

lemma occupation_iterate {n : ℕ} (k : ℕ) (A : Square n) :
    ((fun f : Square n → ℕ => fun B => ∑ c : Cell n, f (step B c))^[k]
      (fun B => if B.det = 0 then 1 else 0)) A = visits k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',visits]
    exact Finset.sum_congr rfl fun c _ => ih _

lemma mean_of_uniform_lower {n : ℕ} {ε : ℝ} (he : 0<ε) (hh : ∀ k, ε ≤ survival n k) :
    Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival n k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun L : ℕ => ε*(L:ℝ)) _
    ((tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop).const_mul_atTop he)
  intro L
  simpa [mul_comm] using (Finset.sum_le_sum (s:=Finset.range L) (fun k _ => hh k))

end WalkProof

namespace WalkBoxes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℤ

/-- Integer singular matrices whose rows all lie in the same translated cube. -/
noncomputable def singularBox (a : ι → ℤ) (h : ℤ) : Finset (Mat ι) :=
  (Fintype.piFinset (fun _ : ι => Fintype.piFinset
    (fun j => Finset.Icc (a j-h) (a j+h)))).filter fun A : Mat ι => A.det = 0

lemma mem_box {a : ι → ℤ} {h : ℤ} {A : Mat ι} : A ∈ singularBox a h ↔
    (∀ i j, a j-h ≤ A i j ∧ A i j ≤ a j+h) ∧ A.det = 0 := by
  change (fun i j => A i j) ∈ (Fintype.piFinset (fun _ : ι =>
    Fintype.piFinset (fun j => Finset.Icc (a j-h) (a j+h)))).filter
      (fun f : ι → ι → ℤ => (Matrix.of f).det = 0) ↔ _
  simp only [Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_Icc]
  rfl

def subtractRows (b : ι) (s : Finset ι) (A : Mat ι) : Mat ι :=
  Matrix.of fun i j => if i ∈ s then A i j - A b j else A i j

lemma det_sub_row (A : Mat ι) (i : ι) (u v : ι → ℤ) :
    (A.updateRow i (u-v)).det = (A.updateRow i u).det - (A.updateRow i v).det := by
  have h := A.det_updateRow_add i (u-v) v
  rw [sub_add_cancel] at h
  omega

lemma det_subtractRows (b : ι) (s : Finset ι) (A : Mat ι) (hb : b ∉ s) :
    (subtractRows b s A).det = A.det := by
  induction s using Finset.induction_on with
  | empty =>
    have he : subtractRows b ∅ A = A := by ext i j; simp [subtractRows]
    rw [he]
  | insert i s hi ih =>
    have hib : i ≠ b := by intro e; subst i; simp at hb
    have hbs : b ∉ s := fun h => hb (Finset.mem_insert_of_mem h)
    let B := subtractRows b s A
    have he : subtractRows b (insert i s) A = B.updateRow i (B i - B b) := by
      ext k j
      by_cases hk : k=i
      · subst k; simp [B,subtractRows,hi,hbs]
      · simp [B,subtractRows,hk]
    rw [he,det_sub_row,Matrix.updateRow_eq_self,Matrix.det_updateRow_eq_zero hib.symm,sub_zero]
    exact ih hbs

def diffs (b : ι) (A : Mat ι) : Mat ι := Matrix.of fun i j => A i j-A b j

lemma restore (b : ι) (A : Mat ι) :
    ((diffs b A).updateRow b (A b)).det = A.det := by
  have he : (diffs b A).updateRow b (A b) = subtractRows b (Finset.univ.erase b) A := by
    ext i j
    by_cases hi : i=b
    · subst i; simp [subtractRows]
    · simp [diffs,subtractRows,hi]
  rw [he,det_subtractRows _ _ _ (Finset.notMem_erase _ _)]

noncomputable def reference (s : Finset (Mat ι)) (b : ι) (D : Mat ι) : Mat ι :=
  if h : ∃ A ∈ s, diffs b A = D then h.choose else 0

omit [DecidableEq ι] in
lemma reference_spec (s : Finset (Mat ι)) (b : ι) {A : Mat ι} (ha : A ∈ s) :
    reference s b (diffs b A) ∈ s ∧ diffs b (reference s b (diffs b A)) = diffs b A := by
  have hex : ∃ M ∈ s, diffs b M = diffs b A := ⟨A,ha,rfl⟩
  simpa [reference,dif_pos hex] using hex.choose_spec

noncomputable def encode (s : Finset (Mat ι)) (b : ι) (A : Mat ι) : Mat ι :=
  let D := diffs b A
  D.updateRow b (A b - reference s b D b)

lemma encode_injective (s : Finset (Mat ι)) (b : ι) : Function.Injective (encode s b) := by
  intro A C h
  have hd : diffs b A = diffs b C := by
    ext i j
    by_cases hi : i=b
    · subst i; simp [diffs]
    · simpa [encode,Matrix.updateRow_ne hi] using congrArg (fun M : Mat ι => M i j) h
  have hb : A b = C b := by
    funext j
    have h0 := congrArg (fun M : Mat ι => M b j) h
    simpa [encode,hd] using h0
  ext i j
  have h₁ := congrArg (fun M : Mat ι => M i j) hd
  have h₂ := congrFun hb j
  change A i j-A b j=C i j-C b j at h₁
  omega

theorem translated_box_le (b : ι) (a : ι → ℤ) (h : ℤ) :
    (singularBox a h).card ≤ (singularBox (fun _ : ι => 0) (2*h)).card := by
  let S := singularBox a h
  apply Finset.card_le_card_of_injOn (encode S b) _ (encode_injective S b).injOn
  intro A hA
  let R := reference S b (diffs b A)
  obtain ⟨hR,hD⟩ := reference_spec S b hA
  obtain ⟨hAa,hdA⟩ := mem_box.mp hA
  obtain ⟨hRa,hdR⟩ := mem_box.mp hR
  apply mem_box.mpr
  constructor
  · intro i j
    have hx := hAa i j
    have hy := hAa b j
    have hz := hRa b j
    by_cases hi : i=b
    · subst i; simp only [encode,Matrix.updateRow_self,Pi.sub_apply,zero_sub,zero_add]; omega
    · simp only [encode,Matrix.updateRow_ne hi,diffs,Matrix.of_apply,zero_sub,zero_add]; omega
  · unfold encode
    change ((diffs b A).updateRow b (A b - R b)).det = 0
    have hRD : diffs b R = diffs b A := hD
    have hzero : ((diffs b A).updateRow b (R b)).det = 0 := by
      rw [← hRD,restore]
      exact hdR
    rw [det_sub_row,restore,hzero,hdA,sub_zero]

end WalkBoxes

namespace WalkLattice

variable {d : ℕ} {G : Type*} [AddCommGroup G]
abbrev Vec (d : ℕ) := Fin d → ℤ

noncomputable def cube (d H : ℕ) : Finset (Vec d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(H:ℤ)) (H:ℤ)

lemma mem_cube {H : ℕ} {x : Vec d} : x ∈ cube d H ↔ ∀ j, |x j| ≤ (H:ℤ) := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

lemma card_cube (d H : ℕ) : (cube d H).card = (2*H+1)^d := by
  simp [cube,Int.card_Icc,show (H:ℤ)+1 - (-(H:ℤ)) = (2*H+1:ℕ) by omega]
  congr 1

/-- Reducing coordinates modulo a short rational basis provides a short integer
representative of each class. The basis need only span a sublattice of the kernel. -/
lemma short_representatives (ρ : Vec d →+ G) (hs : Function.Surjective ρ)
    (w : Fin d → Vec d) (H : ℕ) (hw : ∀ i, w i ∈ cube d H)
    (hk : ∀ i, ρ (w i)=0)
    (hspan : ∀ x : Vec d, ∃ a : Fin d → ℚ, ∀ j, (x j : ℚ) = ∑ i, a i*(w i j:ℚ)) :
    ∀ g : G, ∃ u ∈ cube d (d*H), ρ u=g := by
  intro g
  obtain ⟨x,hx⟩ := hs g
  obtain ⟨a,ha⟩ := hspan x
  let u : Vec d := x - ∑ i, ⌊a i⌋ • w i
  refine ⟨u,mem_cube.mpr ?_,?_⟩
  · intro j
    have hu : (u j : ℚ) = ∑ i, Int.fract (a i)*(w i j : ℚ) := by
      simp only [u,Pi.sub_apply,Finset.sum_apply,zsmul_eq_mul,Int.cast_sub,
        Int.cast_sum,ha,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Int.self_sub_floor,sub_mul]
      simp
    have hb (i : Fin d) : |Int.fract (a i)*(w i j : ℚ)| ≤ (H:ℚ) := by
      rw [abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
      have hi : |(w i j : ℚ)| ≤ (H:ℚ) := by exact_mod_cast mem_cube.mp (hw i) j
      exact (mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (abs_nonneg _)).trans
        (by simpa using hi)
    have bound : |(u j : ℚ)| ≤ (d:ℚ)*H := calc
      _ = |∑ i, Int.fract (a i)*(w i j : ℚ)| := by rw [hu]
      _ ≤ ∑ i, |Int.fract (a i)*(w i j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (H:ℚ) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp
    exact_mod_cast bound
  · simp only [u,map_sub,map_sum,map_zsmul,hk,zsmul_zero,Finset.sum_const_zero,sub_zero,hx]

/-- Translating kernel points by short class representatives injects the product
into a larger cube. This bounds the number of points in any one kernel slice. -/
lemma kernel_packing [Fintype G] [DecidableEq G] (ρ : Vec d →+ G) (H R : ℕ)
    (hrep : ∀ g : G, ∃ u ∈ cube d R, ρ u=g) :
    ((cube d H).filter fun x => ρ x=0).card * Fintype.card G ≤ (2*(H+R)+1)^d := by
  classical
  choose rep hr hρ using hrep
  let S := (cube d H).filter fun x => ρ x=0
  let enc (p : Vec d × G) : Vec d := p.1 + rep p.2
  have hle : (S ×ˢ (Finset.univ : Finset G)).card ≤ (cube d (H+R)).card := by
    apply Finset.card_le_card_of_injOn enc
    · rintro ⟨x,g⟩ h
      obtain ⟨hx,_⟩ := Finset.mem_product.mp h
      apply mem_cube.mpr
      intro j
      have h1 := mem_cube.mp (Finset.mem_filter.mp hx).1 j
      have h2 := mem_cube.mp (hr g) j
      exact (abs_add_le (x j) (rep g j)).trans (by exact_mod_cast add_le_add h1 h2)
    · rintro ⟨x,g⟩ h ⟨y,t⟩ h' eq
      have hx := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      have hy := (Finset.mem_filter.mp (Finset.mem_product.mp h').1).2
      have hg : g=t := by simpa [enc,hx,hy,hρ] using congrArg ρ eq
      subst t
      exact Prod.ext (add_right_cancel eq) rfl
  simpa [S,card_cube] using hle

end WalkLattice

namespace WalkLattice
open Matrix
variable {d : ℕ}

def pairing (v x : Vec d) : ℤ := ∑ j, v j*x j

noncomputable def slice (v : Vec d) (H : ℕ) := (cube d H).filter fun x => pairing v x=0

def residue (v : Vec (d+1)) (p : Fin (d+1)) : Vec d →+ ZMod (v p).natAbs where
  toFun x := (pairing (p.removeNth v) x : ℤ)
  map_zero' := by simp [pairing]
  map_add' _ _ := by simp [pairing,mul_add,Finset.sum_add_distrib]

lemma pairing_split (v x : Vec (d+1)) (p : Fin (d+1)) :
    pairing v x = v p*x p + pairing (p.removeNth v) (p.removeNth x) := by
  exact Fin.sum_univ_succAbove _ p

lemma residue_projection (v x : Vec (d+1)) (p : Fin (d+1)) :
    residue v p (p.removeNth x) = (pairing v x : ZMod (v p).natAbs) := by
  have hz : (v p : ZMod (v p).natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_natAbs.mp (dvd_refl _))
  rw [pairing_split v x p,Int.cast_add,Int.cast_mul,hz,zero_mul,zero_add]
  rfl

lemma residue_surjective {v : Vec (d+1)} (p : Fin (d+1))
    (hu : ∃ u, pairing v u=1) : Function.Surjective (residue v p) := by
  obtain ⟨u,hu⟩ := hu
  have h1 : residue v p (p.removeNth u) = 1 := by rw [residue_projection,hu,Int.cast_one]
  intro g
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective g
  refine ⟨k • p.removeNth u,?_⟩
  rw [map_zsmul,h1,zsmul_eq_mul,mul_one]

lemma project_slice {v : Vec (d+1)} (p : Fin (d+1)) (hp : v p ≠ 0) (H : ℕ) :
    (slice v H).card ≤ ((cube d H).filter fun x => residue v p x=0).card := by
  apply Finset.card_le_card_of_injOn (fun x : Vec (d+1) => p.removeNth x)
  · intro x hx
    obtain ⟨hc,hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem_cube.mpr (fun i => mem_cube.mp hc _),
      by rw [residue_projection,hz,Int.cast_zero]⟩
  · intro x hx y hy eq
    have hx0 := (Finset.mem_filter.mp hx).2
    have hy0 := (Finset.mem_filter.mp hy).2
    change p.removeNth x = p.removeNth y at eq
    rw [pairing_split v x p] at hx0
    rw [pairing_split v y p,←eq] at hy0
    have hmul : v p*x p = v p*y p := by omega
    have hsame : x p=y p := mul_left_cancel₀ hp hmul
    funext i
    exact p.succAboveCases hsame (fun j => congrFun eq j) i

lemma span_of_det_ne (w : Fin d → Vec d) (hw : (Matrix.of w).det ≠ 0) :
    ∀ x : Vec d, ∃ a : Fin d → ℚ, ∀ j, (x j : ℚ) = ∑ i, a i*(w i j:ℚ) := by
  let M := (Matrix.of w).map (Int.castRingHom ℚ)
  have hdet : M.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (Matrix.of w)).det ≠ 0
    rw [←RingHom.map_det]
    change (((Matrix.of w).det : ℤ) : ℚ) ≠ 0
    exact_mod_cast hw
  have hs : Function.Surjective M.vecMul := Matrix.vecMul_surjective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  intro x
  obtain ⟨a,ha⟩ := hs (fun i => (x i:ℚ))
  exact ⟨a,fun j => (congrFun ha j).symm⟩

/-- Integer points on a primitive hyperplane with a spanning set of short
vectors get a full saving equal to the size of the chosen normal coordinate. -/
theorem slice_count {v : Vec (d+1)} (p : Fin (d+1)) (hp : v p ≠ 0)
    (hprim : ∃ u, pairing v u=1) (H : ℕ) (w : Fin d → Vec (d+1))
    (hw : ∀ i, w i ∈ slice v H)
    (hind : (Matrix.of fun i => p.removeNth (w i)).det ≠ 0) :
    (slice v H).card * (v p).natAbs ≤ (2*(H+d*H)+1)^d := by
  let : NeZero (v p).natAbs := ⟨by simpa using hp⟩
  let w' := fun i => p.removeNth (w i)
  have hs := short_representatives (residue v p) (residue_surjective p hprim) w' H
    (fun i => mem_cube.mpr (fun j => mem_cube.mp (Finset.mem_filter.mp (hw i)).1 _))
    (fun i => by rw [show w' i=p.removeNth (w i) from rfl,residue_projection,(Finset.mem_filter.mp (hw i)).2,Int.cast_zero])
    (span_of_det_ne w' hind)
  have hk := kernel_packing (residue v p) H (d*H) hs
  rw [ZMod.card] at hk
  exact (Nat.mul_le_mul_right _ (project_slice p hp H)).trans hk

end WalkLattice

namespace WalkBoxes
variable {n : ℕ}

def mask (s : Finset (Fin n)) : Mat (Fin n) :=
  Matrix.diagonal fun i => if i ∈ s then 1 else 0

lemma det_insert (A : Mat (Fin n)) (s : Finset (Fin n)) (i : Fin n) (hi : i∉s) :
    (A+mask (insert i s)).det = (A+mask s).det + (A+mask s).adjugate i i := by
  let B := A+mask s
  have he : A+mask (insert i s) = B.updateRow i (B i + Pi.single i 1) := by
    ext j k
    by_cases hj : j=i <;> by_cases hk : k=i <;> subst_vars <;>
      simp_all [B,mask,Matrix.diagonal_apply,Matrix.updateRow_apply] <;> split_ifs <;> simp_all
  rw [he,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,←Matrix.adjugate_apply]

/-- Unit changes on distinct diagonal entries always suffice for invertibility. -/
lemma exists_mask (A : Mat (Fin n)) : ∃ s, (A+mask s).det ≠ 0 := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (A.submatrix Fin.succ Fin.succ)
    let s := t.map (Fin.succEmb n)
    have hs : (0 : Fin (n+1)) ∉ s := by simp [s]
    have hminor : (A+mask s).submatrix Fin.succ Fin.succ =
        A.submatrix Fin.succ Fin.succ + mask t := by
      ext i j
      by_cases hij : i=j <;> simp_all [s,mask,Matrix.diagonal_apply,Matrix.submatrix_apply]
    have hcof : (A+mask s).adjugate 0 0 ≠ 0 := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      simpa [hminor] using ht
    by_cases hd : (A+mask s).det=0
    · exact ⟨insert 0 s,by rw [det_insert A s 0 hs,hd,zero_add]; exact hcof⟩
    · exact ⟨s,hd⟩

def regular (A : Mat (Fin n)) : Prop := A.det=0 ∧ ∃ i, A.adjugate i i ≠ 0

/-- Along any path of distinct unit diagonal increments from singular to
invertible, the last singular matrix has a nonzero principal cofactor. -/
lemma exists_regular_shift (A : Mat (Fin n)) (ha : A.det=0) : ∃ s, regular (A+mask s) := by
  obtain ⟨t,ht⟩ := exists_mask A
  induction t using Finset.induction_on with
  | empty =>
    have hz : mask (∅ : Finset (Fin n))=0 := by ext i j; simp [mask,Matrix.diagonal_apply]
    simp [hz,ha] at ht
  | insert i t hi ih =>
    by_cases h : (A+mask t).det=0
    · refine ⟨t,h,i,?_⟩
      rw [det_insert A t i hi,h,zero_add] at ht
      exact ht
    · exact ih h

noncomputable def chosenMask (A : Mat (Fin n)) :=
  if h : A.det=0 then (exists_regular_shift A h).choose else ∅

lemma chosen_spec (A : Mat (Fin n)) (ha : A.det=0) : regular (A+mask (chosenMask A)) := by
  simpa [chosenMask,ha] using (exists_regular_shift A ha).choose_spec

noncomputable def regularBox (n H : ℕ) : Finset (Mat (Fin n)) :=
  (singularBox (fun _ => 0) (H:ℤ)).filter fun A => ∃ i, A.adjugate i i ≠ 0

theorem regularize_count (n H : ℕ) :
    (singularBox (fun _ : Fin n => 0) (H:ℤ)).card ≤ 2^n*(regularBox n (H+1)).card := by
  classical
  let enc (A : Mat (Fin n)) := (chosenMask A, A+mask (chosenMask A))
  have hle : (singularBox (fun _ : Fin n => 0) (H:ℤ)).card ≤
      ((Finset.univ : Finset (Finset (Fin n))) ×ˢ regularBox n (H+1)).card := by
    apply Finset.card_le_card_of_injOn enc
    · intro A hA
      obtain ⟨hb,hd⟩ := mem_box.mp hA
      have hreg := chosen_spec A hd
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨mem_box.mpr ⟨?_,hreg.1⟩,hreg.2⟩⟩
      intro i j
      have h := hb i j
      simp only [enc,Matrix.add_apply,mask,Matrix.diagonal_apply,Nat.cast_add,Nat.cast_one]
      split_ifs <;> omega
    · intro A _ B _ h
      have hs := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      change chosenMask A = chosenMask B at hs
      change A+mask (chosenMask A) = B+mask (chosenMask B) at hv
      rw [hs] at hv
      exact add_right_cancel hv
  simpa using hle

end WalkBoxes

namespace WalkLattice
open WalkBoxes
variable {d : ℕ}

lemma primitive_part {z : Vec d} (hz : ∃ j, z j ≠ 0) :
    ∃ (g : ℤ) (v : Vec d), g ≠ 0 ∧ (∀ j, z j = g*v j) ∧ ∃ u, pairing v u=1 := by
  let g := Finset.univ.gcd z
  have hg : g ≠ 0 := by
    obtain ⟨j,hj⟩ := hz
    exact fun h => hj ((Finset.gcd_eq_zero_iff.mp h) j (Finset.mem_univ _))
  have hdvd (j : Fin d) : g ∣ z j := Finset.gcd_dvd (Finset.mem_univ j)
  choose v hv using hdvd
  obtain ⟨u,hu⟩ := Finset.univ.gcd_eq_sum_mul z
  refine ⟨g,v,hg,hv,u,?_⟩
  have he : g*pairing v u = g*1 := by
    rw [mul_one,show g*pairing v u = ∑ i, z i*u i by
      rw [pairing,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hv i,mul_assoc]]
    exact hu.symm
  exact mul_left_cancel₀ hg he

lemma pairing_factor {z v : Vec d} (g : ℤ) (h : ∀ i,z i=g*v i) (x : Vec d) :
    pairing z x = g*pairing v x := by
  simp only [pairing,Finset.mul_sum,h,mul_assoc]

/-- Every matrix in the regularized box has a primitive integral normal.
For every coordinate of this normal, its magnitude times the row-slice
cardinality is bounded by the same explicit power of the box width. -/
lemma normal_witness {H : ℕ} {A : Mat (Fin (d+1))} (hA : A ∈ regularBox (d+1) H) :
    ∃ v : Vec (d+1), (∃ j,v j≠0) ∧ (∀ r,A r ∈ slice v H) ∧
      ∀ p, (slice v H).card*(v p).natAbs ≤ (2*(H+d*H)+1)^d := by
  obtain ⟨hb,i,hi⟩ := Finset.mem_filter.mp hA
  obtain ⟨hc,hd⟩ := mem_box.mp hb
  let z : Vec (d+1) := fun j => A.adjugate j i
  obtain ⟨g,v,hg,hz,hprim⟩ := primitive_part (z:=z) ⟨i,hi⟩
  have rows (r : Fin (d+1)) : A r ∈ slice v H := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_cube.mpr (fun j => abs_le.mpr (by simpa using hc r j)),?_⟩
    have he : (A*A.adjugate) r i = 0 := by rw [Matrix.mul_adjugate,hd,zero_smul]; rfl
    have hpair : pairing z (A r) = 0 := by simpa [pairing,z,Matrix.mul_apply,mul_comm] using he
    rw [pairing_factor g hz] at hpair
    exact (mul_eq_zero.mp hpair).resolve_left hg
  refine ⟨v,⟨i,fun h => hi (by change z i=0; rw [hz i,h,mul_zero])⟩,rows,?_⟩
  intro p
  by_cases hp : v p=0
  · simp [hp]
  have hminor : (A.submatrix i.succAbove p.succAbove).det ≠ 0 := by
    have h : A.adjugate p i ≠ 0 := by
      change z p ≠ 0
      rw [hz p]
      exact mul_ne_zero hg hp
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
    exact fun he => h (by rw [he,mul_zero])
  exact slice_count p hp hprim H (fun k => A (i.succAbove k)) (fun k => rows _) hminor

end WalkLattice

namespace WalkLattice
open WalkBoxes

noncomputable def rowFamily {n : ℕ} (v : Vec n) (H : ℕ) : Finset (Mat (Fin n)) :=
  Fintype.piFinset fun _ => slice v H

lemma card_rowFamily {n : ℕ} (v : Vec n) (H : ℕ) :
    (rowFamily v H).card = (slice v H).card^n := Fintype.card_piFinset_const _ _

noncomputable def shellNormals (n H M b : ℕ) := (cube n (2^(b+1))).filter
  fun v => (slice v H).card*2^b ≤ M

noncomputable def shellMatrices (n H M b : ℕ) :=
  (shellNormals n H M b).biUnion fun v => rowFamily v H

lemma shell_bound (n H M b : ℕ) :
    (shellMatrices n H M b).card ≤ (5*M)^n := by
  let L := 2^b
  have hL : 0 < L := by dsimp [L]; positivity
  have hcnt : (shellNormals n H M b).card ≤ (5*L)^n := by
    apply (Finset.card_filter_le _ _).trans
    rw [card_cube,pow_succ]
    exact Nat.pow_le_pow_left (by dsimp [L]; omega) _
  have hx (v : Vec n) (hv : v ∈ shellNormals n H M b) :
      (rowFamily v H).card ≤ (M/L)^n := by
    rw [card_rowFamily]
    exact Nat.pow_le_pow_left ((Nat.le_div_iff_mul_le hL).mpr (Finset.mem_filter.mp hv).2) _
  calc
    (shellMatrices n H M b).card ≤ ∑ v ∈ shellNormals n H M b, (rowFamily v H).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ shellNormals n H M b, (M/L)^n := Finset.sum_le_sum hx
    _ = (shellNormals n H M b).card * (M/L)^n := by simp
    _ ≤ (5*L)^n*(M/L)^n := Nat.mul_le_mul_right _ hcnt
    _ = (5*(L*(M/L)))^n := by rw [←mul_pow,mul_assoc]
    _ ≤ (5*M)^n := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_div_le M L)) _

lemma zero_mem_slice {n : ℕ} (v : Vec n) (H : ℕ) : 0 ∈ slice v H := by
  exact Finset.mem_filter.mpr ⟨mem_cube.mpr (by simp),by simp [pairing]⟩

lemma regular_covered (d H : ℕ) :
    let n := d+1
    let M := (2*(H+d*H)+1)^d
    regularBox n H ⊆ (Finset.range (Nat.log 2 M+1)).biUnion (shellMatrices n H M) := by
  dsimp only
  intro A ha
  let M := (2*(H+d*H)+1)^d
  obtain ⟨v,⟨j,hj⟩,hrows,hbound⟩ := normal_witness ha
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => (v j).natAbs) Finset.univ_nonempty
  let m := (v p).natAbs
  have hpos : m ≠ 0 := by
    have h := hmax j (Finset.mem_univ j)
    have hj' : (v j).natAbs ≠ 0 := by simpa using hj
    dsimp [m]; omega
  have hc : 1 ≤ (slice v H).card := Finset.card_pos.mpr ⟨0,zero_mem_slice v H⟩
  have hm : m ≤ M := (show m ≤ (slice v H).card*m by simpa using Nat.mul_le_mul_right m hc).trans (hbound p)
  let b := Nat.log 2 m
  have hpow : 2^b ≤ m := Nat.pow_log_le_self 2 hpos
  have hupper : m < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) m
  apply Finset.mem_biUnion.mpr
  refine ⟨b,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm)),?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨v,Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,?_⟩,?_⟩
  · intro k
    have hnat := (hmax k (Finset.mem_univ k)).trans hupper.le
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hnat)
  · exact (Nat.mul_le_mul_left _ hpow).trans (hbound p)
  · exact Fintype.mem_piFinset.mpr hrows

theorem regular_count (d H : ℕ) :
    let M := (2*(H+d*H)+1)^d
    (regularBox (d+1) H).card ≤ (Nat.log 2 M+1)*(5*M)^(d+1) := by
  let M := (2*(H+d*H)+1)^d
  calc
    _ ≤ _ := Finset.card_le_card (regular_covered d H)
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Finset.range (Nat.log 2 M+1), (5*M)^(d+1) :=
      Finset.sum_le_sum fun b _ => shell_bound (d+1) H M b
    _ = _ := by simp [M]

/-- Explicit uniform bound for any box with identical row centers. In fixed
dimension n=d+1 it is O((H+1)^(n²−n) log(H+2)). -/
theorem translated_count (d H : ℕ) (a : Fin (d+1) → ℤ) :
    let S := 2*H+1
    let M := (2*(S+d*S)+1)^d
    (singularBox a (H:ℤ)).card ≤ 2^(d+1)*((Nat.log 2 M+1)*(5*M)^(d+1)) := by
  have htrans := translated_box_le (0 : Fin (d+1)) a (H:ℤ)
  have he : 2*(H:ℤ)=(2*H:ℕ) := by push_cast; rfl
  rw [he] at htrans
  exact htrans.trans ((regularize_count (d+1) (2*H)).trans (Nat.mul_le_mul_left _ (regular_count d (2*H+1))))

end WalkLattice

namespace WalkWords
open OMA.S_mo_453553 WalkProof
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def freq {k : ℕ} (w : Fin k → ι) : ι →₀ ℕ := ∑ s, Finsupp.single (w s) 1

noncomputable def wordCount (k : ℕ) (x : ι →₀ ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun w : Fin k → ι => freq w=x).card

omit [Fintype ι] in
lemma freq_apply {k : ℕ} (w : Fin k → ι) (c : ι) :
    freq w c = (Finset.univ.filter fun s : Fin k => w s=c).card := by
  classical
  simp [freq,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_boole]

lemma freq_total {k : ℕ} (w : Fin k → ι) : ∑ c, freq w c = k := by
  classical
  simp only [freq,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma word_monomial {k : ℕ} (w : Fin k → ι) (s : Finset (Fin k)) :
    (∏ i ∈ s, MvPolynomial.X (w i) : MvPolynomial ι ℕ) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (w i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,MvPolynomial.X,MvPolynomial.monomial_mul,one_mul]

lemma exact_word_count (k : ℕ) (x : ι →₀ ℕ) : wordCount k x =
    if (∑ c, x c)=k then Nat.multinomial Finset.univ x else 0 := by
  classical
  have hx := MvPolynomial.coeff_sum_X_pow_of_fintype (R:=ℕ) x k
  rw [Fintype.sum_pow, MvPolynomial.coeff_sum] at hx
  simp only [word_monomial,MvPolynomial.coeff_monomial,Finset.sum_boole] at hx
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hx
  rw [Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  simp only [Nat.cast_id] at hx
  convert hx using 1
  unfold wordCount
  congr 1

def endMatrix {n : ℕ} (A : Square n) (x : Cell n →₀ ℕ) : Square n :=
  A + Matrix.of fun i j => (x (i,j) : ℤ)

lemma from_last {n k : ℕ} (A : Square n) (w : Fin k → Cell n) :
    fromState A w k = endMatrix A (freq w) := by
  ext i j
  simp [fromState,endMatrix,freq_apply]

/-- All paths with singular endpoints are counted, including paths with a
singular prefix. This supplies the endpoint interpretation of the iteration. -/
lemma visits_count {n : ℕ} (k : ℕ) (A : Square n) :
    visits k A = ∑ w : Fin k → Cell n, if (fromState A w k).det=0 then 1 else 0 := by
  classical
  induction k generalizing A with
  | zero => simp [visits,from_zero]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Cell n)
    rw [visits,←e.sum_comp (fun w => if (fromState A w (k+1)).det=0 then 1 else 0)]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih]
    apply Finset.sum_congr rfl
    intro w _
    have ht : tail (e (c,w))=w := by funext i; simp [e,tail]
    have hh : e (c,w) 0=c := by simp [e]
    rw [from_succ,hh,ht]

lemma end_injective {n : ℕ} (A : Square n) : Function.Injective (endMatrix A) := by
  intro x y eq
  ext c
  obtain ⟨i,j⟩ := c
  have h := congrArg (fun B : Square n => B i j) eq
  simpa [endMatrix] using h

end WalkWords

namespace WalkWords
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Real

noncomputable def mass {k : ℕ} (S : Finset (Fin k → ι)) : ℝ :=
  (S.card:ℝ) / (Fintype.card ι : ℝ)^k

omit [DecidableEq ι] in
lemma mass_mono {k : ℕ} {S T : Finset (Fin k → ι)} (h : S⊆T) : mass S ≤ mass T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)

lemma mass_union {k : ℕ} (S T : Finset (Fin k → ι)) : mass (S∪T) ≤ mass S+mass T := by
  unfold mass
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_union_le S T

lemma mass_biUnion {α : Type*} {k : ℕ} (s : Finset α) (f : α → Finset (Fin k → ι)) :
    mass (s.biUnion f) ≤ ∑ i ∈ s, mass (f i) := by
  unfold mass
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_biUnion_le : (s.biUnion f).card ≤ ∑ i ∈ s, (f i).card)

omit [DecidableEq ι] in
lemma mean_exp_bound (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (hzero : ∑ i, z i=0)
    {t : ℝ} (ht : |t|≤1) :
    ∑ i, exp (t*z i) ≤ (Fintype.card ι:ℝ)*exp (t^2) := by
  have hp (i : ι) : exp (t*z i) ≤ 1+t*z i+t^2 := by
    have htz : |t*z i| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul ht (hz i) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    have hL := (abs_le.mp (abs_exp_sub_one_sub_id_le htz)).2
    have hq : (z i)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hz i)
    rw [mul_pow] at hL
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]
  calc
    _ ≤ ∑ i, (1+t*z i+t^2) := Finset.sum_le_sum fun i _ => hp i
    _ = (Fintype.card ι:ℝ)*(1+t^2) := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hzero]; simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t^2)]) (by positivity)

noncomputable def upperWords (k : ℕ) (z : ι → ℝ) (h : ℝ) : Finset (Fin k → ι) :=
  Finset.univ.filter fun w => h ≤ ∑ s, z (w s)

/-- Exponential Markov bound on a finite product of uniform alphabets. -/
lemma mass_upper [Nonempty ι] (k : ℕ) (z : ι → ℝ) (hz : ∀ i, |z i|≤1)
    (hzero : ∑ i, z i=0) (h t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    mass (upperWords k z h) ≤ exp ((k:ℝ)*t^2-t*h) := by
  let T := upperWords k z h
  let f (w : Fin k → ι) := ∏ s, exp (t*z (w s))
  have hd : 0<(Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcoef : (T.card:ℝ)*exp (t*h) ≤ ∑ w : Fin k → ι, f w := calc
    _ = ∑ _w ∈ T, exp (t*h) := by simp
    _ ≤ ∑ w ∈ T, f w := by
      apply Finset.sum_le_sum
      intro w hw
      unfold f
      rw [←Real.exp_sum,←Finset.mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => by dsimp [f]; positivity)
  have htotal : (∑ w : Fin k → ι, f w) ≤ (Fintype.card ι:ℝ)^k*exp ((k:ℝ)*t^2) := by
    rw [show (∑ w : Fin k → ι, f w)=(∑ i, exp (t*z i))^k from
        (Fintype.sum_pow (fun i => exp (t*z i)) k).symm]
    rw [Real.exp_nat_mul,←mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (Real.exp_pos (t*z i)).le)
      (mean_exp_bound z hz hzero (by rwa [abs_of_nonneg ht])) _
  have hfinal := hcoef.trans htotal
  change (T.card:ℝ)/(Fintype.card ι:ℝ)^k ≤ _
  rw [Real.exp_sub,div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
  linarith only [hfinal]

noncomputable def score (c i : ι) : ℝ :=
  (if i=c then 1 else 0) - 1/(Fintype.card ι : ℝ)

lemma score_sum [Nonempty ι] (c : ι) : ∑ i, score c i = 0 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [score,Finset.sum_sub_distrib,hd]

lemma score_bound [Nonempty ι] (c i : ι) : |score c i|≤1 := by
  have hd : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α:=ι)
  have hp : 0≤1/(Fintype.card ι : ℝ) := by positivity
  have hl : 1/(Fintype.card ι : ℝ)≤1 := (div_le_one (by linarith)).mpr hd
  unfold score
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma score_word {k : ℕ} (c : ι) (w : Fin k → ι) :
    ∑ s, score c (w s) = (freq w c:ℝ) - (k:ℝ)/(Fintype.card ι:ℝ) := by
  simp [score,Finset.sum_sub_distrib,freq_apply,div_eq_mul_inv]

noncomputable def bad (k : ℕ) (h : ℝ) : Finset (Fin k → ι) :=
  Finset.univ.filter fun w => ∃ c, h ≤ |(freq w c:ℝ)-(k:ℝ)/(Fintype.card ι:ℝ)|

lemma bound_bad [Nonempty ι] (k : ℕ) (h t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    mass (bad (ι:=ι) k h) ≤ 2*(Fintype.card ι:ℝ)*exp ((k:ℝ)*t^2-t*h) := by
  classical
  let U (c : ι) := upperWords k (score c) h ∪ upperWords k (fun i => -score c i) h
  have hsub : bad k h ⊆ Finset.univ.biUnion U := by
    intro w hw
    obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hw).2
    apply Finset.mem_biUnion.mpr
    refine ⟨c,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
    rw [←score_word] at hc
    rcases le_abs.mp hc with pos|neg
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using neg⟩)
  have hU (c : ι) : mass (U c) ≤ 2*exp ((k:ℝ)*t^2-t*h) := by
    have hp := mass_upper k (score c) (score_bound c) (score_sum c) h t ht ht1
    have hm := mass_upper k (fun i => -score c i) (by simpa using score_bound c)
      (by simp [score_sum]) h t ht ht1
    exact (mass_union _ _).trans (by linarith)
  calc
    _ ≤ _ := mass_mono hsub
    _ ≤ _ := mass_biUnion _ _
    _ ≤ ∑ _c : ι, 2*exp ((k:ℝ)*t^2-t*h) := Finset.sum_le_sum fun c _ => hU c
    _ = _ := by simp; ring

end WalkWords

namespace WalkWords
open OMA.S_mo_453553 WalkProof
variable {n : ℕ}

/-- A positive scalar matrix plus a nonnegative all-ones matrix tolerates
entrywise perturbations smaller than the scalar divided by the dimension. -/
lemma stable_det (B : Matrix (Fin n) (Fin n) ℝ) (K μ δ : ℝ)
    (hμ : 0≤μ) (hδ : 0≤δ) (hK : (n:ℝ)*δ < K)
    (herr : ∀ i j, |B i j-((if i=j then K else 0)+μ)|≤δ) : B.det ≠ 0 := by
  intro hsing
  obtain ⟨x,hx,hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  let E (i j : Fin n) := B i j-((if i=j then K else 0)+μ)
  let Q := ∑ i, (x i)^2
  let T := ∑ i, |x i|
  have hQ : 0<Q := by
    obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
      by_contra! h
      exact hx (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hT : T^2 ≤ (n:ℝ)*Q := by
    simpa [T,Q] using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => |x i|))
  have hbound (i j : Fin n) : -(δ * |x i| * |x j|) ≤ x i*E i j*x j := by
    have hle : |x i*E i j*x j| ≤ δ * |x i| * |x j| := by
      rw [abs_mul,abs_mul,mul_comm δ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (herr i j) (abs_nonneg _)) (abs_nonneg _)
    exact (abs_le.mp hle).1
  have htotal : -(δ*T^2) ≤ ∑ i, ∑ j, x i*E i j*x j := by
    calc
      _ = ∑ i, ∑ j, -(δ * |x i| * |x j|) := by
        simp only [Finset.sum_neg_distrib,←Finset.mul_sum]
        rw [← Finset.sum_mul,← Finset.mul_sum]
        dsimp [T]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
  have row (i : Fin n) : 0 = K*(x i)^2 + μ*x i*(∑ j, x j) + ∑ j, x i*E i j*x j := by
    have hz : ∑ j, B i j*x j = 0 := congrFun hBx i
    have hrew (j : Fin n) : x i*(B i j*x j) =
        (if i=j then K*(x i)^2 else 0) + μ*x i*x j + x i*E i j*x j := by
      by_cases h : i=j
      · subst j; simp [E]; ring
      · simp [E,h]; ring
    have h := congrArg (x i * ·) hz
    rw [Finset.mul_sum,mul_zero] at h
    simp only [hrew,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,←Finset.mul_sum] at h
    exact h.symm
  have hzero := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => row i
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,←Finset.mul_sum] at hzero
  have hcross : (∑ i, μ*x i*(∑ j, x j)) = μ*(∑ j, x j)^2 := by rw [←Finset.sum_mul,←Finset.mul_sum]; ring
  rw [hcross] at hzero
  change 0=K*Q+μ*(∑ j, x j)^2+_ at hzero
  nlinarith [mul_le_mul_of_nonneg_left hT hδ,mul_lt_mul_of_pos_right hK hQ,
    mul_nonneg hμ (sq_nonneg (∑ j, x j))]

lemma buffered_singular_bad {k : ℕ} (hn : 0<n) (K : ℕ) (w : Fin k → Cell n)
    (hs : (endMatrix (buffer (fun _ : Fin n => K)) (freq w)).det=0) :
    ∃ c, ((K:ℝ)+1)/(2*n) ≤ |(freq w c:ℝ)-(k:ℝ)/(Fintype.card (Cell n):ℝ)| := by
  by_contra! h
  let A := endMatrix (buffer (fun _ : Fin n => K)) (freq w)
  let B := A.map (Int.castRingHom ℝ)
  have hdet : B.det = 0 := by
    change ((Int.castRingHom ℝ).mapMatrix A).det = 0
    rw [←RingHom.map_det,show A.det=0 from hs,map_zero]
  apply stable_det B ((K:ℝ)+1) ((k:ℝ)/(Fintype.card (Cell n):ℝ)) (((K:ℝ)+1)/(2*n))
    (by positivity) (by positivity) _ _ hdet
  · have hn' : (0:ℝ)<n := by exact_mod_cast hn
    field_simp
    nlinarith
  · intro i j
    have hc := (h (i,j)).le
    have he : B i j - ((if i=j then (K:ℝ)+1 else 0)+(k:ℝ)/(Fintype.card (Cell n):ℝ)) =
        (freq w (i,j):ℝ)-(k:ℝ)/(Fintype.card (Cell n):ℝ) := by
      by_cases hij : i=j <;> simp [B,A,endMatrix,buffer,Matrix.diagonal_apply,hij] <;> ring
    rw [he]
    exact hc

end WalkWords

namespace WalkWords
open Real Stirling
open scoped Nat

noncomputable def poissonWeight (rate : ℝ) (m : ℕ) : ℝ :=
  exp (-rate)*rate^m/(Nat.factorial m : ℝ)

lemma weight_nonneg {rate : ℝ} (hrate : 0≤rate) (m : ℕ) : 0≤poissonWeight rate m := by
  unfold poissonWeight; positivity

lemma weight_le_diagonal {rate : ℝ} (hrate : 0≤rate) {m : ℕ} (hm : 0<m) :
    poissonWeight rate m ≤ poissonWeight m m := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hbase : rate/(m:ℝ) ≤ exp (rate/(m:ℝ)-1) := by linarith [add_one_le_exp (rate/(m:ℝ)-1)]
  have hpow := pow_le_pow_left₀ (div_nonneg hrate hm'.le) hbase m
  rw [div_pow,←exp_nat_mul,show (m:ℝ)*(rate/(m:ℝ)-1)=rate-m by field_simp] at hpow
  rw [div_le_iff₀ (by positivity)] at hpow
  unfold poissonWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ exp (-rate)*(exp (rate-m)*(m:ℝ)^m) := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = _ := by rw [←mul_assoc,←exp_add]; congr 2; ring

lemma diagonal_identity {m : ℕ} (hm : 0<m) :
    poissonWeight m m * stirlingSeq m * √(2*(m:ℝ)) = 1 := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hexp : exp (-(m:ℝ))=((exp 1)^m)⁻¹ := by rw [exp_neg,←exp_nat_mul,mul_one]
  unfold poissonWeight stirlingSeq
  rw [hexp,div_pow]
  field_simp

lemma weight_sqrt_upper {rate : ℝ} (hrate : 0≤rate) {m : ℕ} (hm : 0<m) :
    poissonWeight rate m * √(m:ℝ) ≤ 1 := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hd := diagonal_identity hm
  have hs : 1≤stirlingSeq m := (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])).trans
    (sqrt_pi_le_stirlingSeq hm.ne')
  have hrt : √(m:ℝ) ≤ √(2*(m:ℝ)) := Real.sqrt_le_sqrt (by linarith)
  calc
    _ ≤ poissonWeight m m * √(m:ℝ) :=
      mul_le_mul_of_nonneg_right (weight_le_diagonal hrate hm) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      have hpos := weight_nonneg hm'.le m
      calc
        _ ≤ poissonWeight m m * √(2*(m:ℝ)) := mul_le_mul_of_nonneg_left hrt hpos
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hpos (sqrt_nonneg (2*(m:ℝ)))) (sub_nonneg.mpr hs)]

lemma weight_sqrt_lower {k : ℕ} (hk : 0<k) :
    1 ≤ Real.exp 1 * √(k:ℝ) * poissonWeight k k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : stirlingSeq (m+1) ≤ exp 1 / √2 := by
    rw [←stirlingSeq_one]
    exact stirlingSeq'_antitone (Nat.zero_le m)
  have h := diagonal_identity (m:=m+1) (by omega)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at h
  have hr : 0 < √(2:ℝ) := by positivity
  rw [le_div_iff₀ hr] at hs
  have hp := mul_nonneg (weight_nonneg (by positivity : (0:ℝ)≤((m+1:ℕ):ℝ)) (m+1))
    (Real.sqrt_nonneg ((m+1:ℕ):ℝ))
  nlinarith [mul_le_mul_of_nonneg_right hs hp]

end WalkWords

namespace WalkWords
open WalkProof OMA.S_mo_453553 WalkBoxes
variable {n : ℕ}

def total (A : Square n) : ℤ := ∑ c : Cell n, A c.1 c.2

lemma total_end {k : ℕ} (A : Square n) (w : Fin k → Cell n) :
    total (endMatrix A (freq w)) = total A + (k:ℤ) := by
  simp only [endMatrix,total,Matrix.add_apply,Matrix.of_apply,Finset.sum_add_distrib]
  congr 1
  exact_mod_cast freq_total w

noncomputable def singularWords (k : ℕ) (A : Square n) : Finset (Fin k → Cell n) :=
  Finset.univ.filter fun w => (endMatrix A (freq w)).det=0

noncomputable def ending (k : ℕ) (A B : Square n) : Finset (Fin k → Cell n) :=
  Finset.univ.filter fun w => endMatrix A (freq w)=B

lemma visit_eq_mass (k : ℕ) (A : Square n) : visitProb A k = mass (singularWords k A) := by
  unfold visitProb mass singularWords
  rw [visits_count]
  simp [from_last,Cell,Finset.sum_boole]

lemma ending_eq_count {k : ℕ} (A : Square n) (w : Fin k → Cell n) :
    (ending k A (endMatrix A (freq w))).card = wordCount k (freq w) := by
  classical
  unfold ending wordCount
  congr 1
  ext z
  simp [(end_injective A).eq_iff]

lemma ending_time {k : ℕ} {A B : Square n} (h : (ending k A B).Nonempty) :
    k = (total B-total A).toNat := by
  obtain ⟨w,hw⟩ := h
  have he := (Finset.mem_filter.mp hw).2
  change endMatrix A (freq w)=B at he
  rw [←he,total_end]
  omega

/-- During a block of times a fixed matrix can be visited at only one time,
since each step increases the sum of the entries by exactly one. -/
lemma window_bound (I : Finset ℕ) (A : Square n) (S : Finset (Square n))
    (outside : ∀ k, Finset (Fin k → Cell n)) (U : ℝ) (hU : 0≤U)
    (hc : ∀ k ∈ I, ∀ w ∈ singularWords k A, w∉outside k → endMatrix A (freq w)∈S)
    (hp : ∀ k ∈ I, ∀ B ∈ S, mass (ending k A B) ≤ U) :
    ∑ k ∈ I, visitProb A k ≤ (∑ k ∈ I, mass (outside k)) + (S.card:ℝ)*U := by
  classical
  have hday (k : ℕ) (hk : k∈I) : visitProb A k ≤ mass (outside k) + ∑ B ∈ S, mass (ending k A B) := by
    rw [visit_eq_mass]
    have hs : singularWords k A ⊆ outside k ∪ S.biUnion (ending k A) := by
      intro w hw
      by_cases ho : w∈outside k
      · exact Finset.mem_union_left _ ho
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨_,hc k hk w hw ho,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
    exact (mass_mono hs).trans ((mass_union _ _).trans (add_le_add_right (mass_biUnion _ _) _))
  have hsum (B : Square n) (hB : B∈S) : ∑ k ∈ I, mass (ending k A B) ≤ U := by
    let t := (total B-total A).toNat
    calc
      _ ≤ ∑ k ∈ I, if k=t then U else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : k=t
        · simpa [h] using hp k hk B hB
        · have hem : ending k A B=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ne => h (ending_time ne))
          simp [hem,h,mass]
      _ ≤ U := by by_cases ht : t∈I <;> simp [ht,hU]
  calc
    _ ≤ _ := Finset.sum_le_sum hday
    _ = (∑ k ∈ I, mass (outside k)) + ∑ B ∈ S, ∑ k ∈ I, mass (ending k A B) := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=I) (t:=S)]
    _ ≤ _ := add_le_add_right (by simpa using (Finset.sum_le_sum hsum)) _

lemma early_visit {k : ℕ} (hn : 0<n) (K : ℕ) :
    visitProb (buffer (fun _ : Fin n => K)) k ≤
      mass (bad (ι:=Cell n) k (((K:ℝ)+1)/(2*n))) := by
  rw [visit_eq_mass]
  apply mass_mono
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,buffered_singular_bad hn K w (Finset.mem_filter.mp hw).2⟩

end WalkWords

namespace WalkWords
open Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma weight_recurrence (rate : ℝ) (k : ℕ) :
    poissonWeight rate (k+1) = poissonWeight rate k * rate / ((k:ℝ)+1) := by
  simp only [poissonWeight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

lemma weight_at_mode {rate : ℝ} (hr : 0≤rate) (m : ℕ) :
    poissonWeight rate m ≤ poissonWeight rate ⌊rate⌋₊ := by
  let N := ⌊rate⌋₊
  have hlo : (N:ℝ) ≤ rate := Nat.floor_le hr
  have hhi : rate < (N:ℝ)+1 := Nat.lt_floor_add_one rate
  have hfirst : Monotone (fun i => poissonWeight rate (min i N)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i<N
    · rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),weight_recurrence,le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hr i)
      have hb : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
      linarith
    · have h : N ≤ i := by omega
      have h' : N ≤ i+1 := by omega
      rw [min_eq_right h,min_eq_right h']
  have hlast : AntitoneOn (poissonWeight rate) {i | N ≤ i} := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro i hi
    rw [weight_recurrence,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg hr i)
    have hb : (N:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  rcases le_total m N with h|h
  · simpa [min_eq_left h] using hfirst h
  · exact hlast (show N≤N from le_rfl) h h

lemma weight_bound_scale {rate a : ℝ} (ha : 1≤a) (hr : a^2≤rate) (m : ℕ) :
    poissonWeight rate m*a ≤ 2 := by
  have hr1 : 1≤rate := by nlinarith
  have hpos : 0<⌊rate⌋₊ := Nat.floor_pos.mpr hr1
  have hfloor : a ≤ 2*√(⌊rate⌋₊:ℝ) := by
    have h1 : (1:ℝ)≤⌊rate⌋₊ := by exact_mod_cast hpos
    have h2 := Nat.lt_floor_add_one rate
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤⌊rate⌋₊ by positivity),Real.sqrt_nonneg (⌊rate⌋₊:ℝ)]
  have hl := weight_sqrt_upper (rate:=rate) (by linarith) hpos
  calc
    _ ≤ poissonWeight rate ⌊rate⌋₊ * a :=
      mul_le_mul_of_nonneg_right (weight_at_mode (by linarith) m) (by linarith)
    _ ≤ poissonWeight rate ⌊rate⌋₊ * (2*√(⌊rate⌋₊:ℝ)) :=
      mul_le_mul_of_nonneg_left hfloor (weight_nonneg (by linarith) _)
    _ ≤ _ := by linarith

/-- Conditioning independent Poisson counts on their total gives the exact
multinomial atom. This identity uses only finite products and factorials. -/
lemma poisson_product [Nonempty ι] {k : ℕ} (x : ι →₀ ℕ) (hx : ∑ i, x i = k) :
    ((wordCount k x:ℝ)/(Fintype.card ι:ℝ)^k)*poissonWeight k k =
      ∏ i, poissonWeight ((k:ℝ)/Fintype.card ι) (x i) := by
  let D := Fintype.card ι
  have hD : (D:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=ι)
  have hfactor : (∏ i, (Nat.factorial (x i):ℝ))*(wordCount k x:ℝ) = (Nat.factorial k:ℝ) := by
    rw [exact_word_count,if_pos hx]
    exact_mod_cast (hx ▸ Nat.multinomial_spec Finset.univ x)
  change ((wordCount k x:ℝ)/(D:ℝ)^k)*poissonWeight k k =
    ∏ i, poissonWeight ((k:ℝ)/D) (x i)
  simp only [poissonWeight,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Finset.prod_pow_eq_pow_sum,hx]
  rw [←Real.exp_nat_mul,div_pow]
  have he : (Fintype.card ι:ℝ)*(-((k:ℝ)/D)) = -(k:ℝ) := by change (D:ℝ)* _ = _; field_simp
  rw [he]
  have hprod : (∏ i, (Nat.factorial (x i):ℝ))≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hk : (Nat.factorial k:ℝ)≠0 := by positivity
  field_simp
  linear_combination hfactor

lemma multinomial_atom [Nonempty ι] {k : ℕ} (hk : 0<k) (x : ι →₀ ℕ) (hx : ∑ i, x i=k)
    {a : ℝ} (ha : 1≤a) (hr : a^2 ≤ (k:ℝ)/Fintype.card ι) :
    (wordCount k x:ℝ)/(Fintype.card ι:ℝ)^k ≤
      Real.exp 1*√(k:ℝ)*(2/a)^(Fintype.card ι) := by
  let P := (wordCount k x:ℝ)/(Fintype.card ι:ℝ)^k
  have hP : 0≤P := by dsimp [P]; positivity
  have hprod : ∏ i, poissonWeight ((k:ℝ)/Fintype.card ι) (x i) ≤ (2/a)^(Fintype.card ι) := by
    simpa only [Finset.prod_const,Finset.card_univ] using
      (Finset.prod_le_prod (s:=Finset.univ) (g:=fun _ : ι => 2/a)
        (fun i _ => weight_nonneg (by positivity) (x i))
        (fun i _ => (le_div_iff₀ (by linarith)).mpr (weight_bound_scale ha hr (x i))))
  rw [←poisson_product x hx] at hprod
  change P*poissonWeight k k ≤ _ at hprod
  have h1 := mul_le_mul_of_nonneg_left (weight_sqrt_lower hk) hP
  have h2 := mul_le_mul_of_nonneg_left hprod (show 0≤Real.exp 1*√(k:ℝ) by positivity)
  change P≤_
  linarith only [h1,h2]

end WalkWords

namespace WalkLattice
open WalkBoxes

lemma self_le_two_pow (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < 2^n := by positivity
    omega

/-- On a dyadic scale the logarithm in the lattice estimate becomes a factor
linear in the scale index, uniformly over all common row centers. -/
theorem power_box_bound (d : ℕ) : ∃ C : ℕ, ∀ (z : ℕ) (a : Fin (d+1) → ℤ),
    (singularBox a ((5*2^z:ℕ):ℤ)).card ≤ C*(z+1)*(2^z)^(d*(d+1)) := by
  let c := 24*(d+1)
  let F := (2^c)^d
  let P := 5*F
  refine ⟨2^(d+1)*((c+1)*(d+1)+1)*P^(d+1),?_⟩
  intro z a
  let t := 2^z
  let s := 2*(5*t)+1
  let m := (2*(s+d*s)+1)^d
  have ht : 1≤t := Nat.one_le_pow _ _ (by decide)
  have hc : 2*(s+d*s)+1 ≤ c*t := by dsimp [s,c]; nlinarith
  have hm : m ≤ F*t^d := by
    change (2*(s+d*s)+1)^d ≤ _
    rw [show F*t^d=(2^c*t)^d by rw [mul_pow]]
    exact Nat.pow_le_pow_left (hc.trans (Nat.mul_le_mul_right _ (self_le_two_pow c))) d
  have hlog : Nat.log 2 m ≤ (c+z)*d := by
    have hpow : F*t^d=2^((c+z)*d) := by
      change (2^c)^d*(2^z)^d=2^((c+z)*d)
      rw [←mul_pow,←pow_add,←pow_mul]
    have h := Nat.log_mono_right (b:=2) hm
    rwa [hpow,Nat.log_pow (by decide)] at h
  have hl : Nat.log 2 m + 1 ≤ ((c+1)*(d+1)+1)*(z+1) := calc
    _ ≤ (c+z)*d+1 := Nat.succ_le_succ hlog
    _ ≤ ((c+1)*(z+1))*(d+1)+(z+1) := Nat.add_le_add
      (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c*z)]) (by omega)) (by omega)
    _ = _ := by ring
  have hwidth : 5*m ≤ P*t^d := by simpa [P,mul_assoc] using Nat.mul_le_mul_left 5 hm
  have h := translated_count d (5*t) a
  change (singularBox a ((5*t:ℕ):ℤ)).card ≤ 2^(d+1)*((Nat.log 2 m+1)*(5*m)^(d+1)) at h
  calc
    _ ≤ _ := h
    _ ≤ 2^(d+1)*((((c+1)*(d+1)+1)*(z+1))*(P*t^d)^(d+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (Nat.pow_le_pow_left hwidth _))
    _ = _ := by rw [mul_pow,←pow_mul]; dsimp [t]; ring

end WalkLattice

namespace WalkWords
open WalkProof WalkBoxes OMA.S_mo_453553 Real
variable {n : ℕ}

lemma ending_block [Nonempty (Cell n)] (A C : Square n) (k B q : ℕ)
    (hDB : Fintype.card (Cell n)≤B) (hlo : B^2≤k) (hhi : k≤(q*B)^2) :
    mass (ending k A C) ≤ exp 1*(q:ℝ)*B*((2*(Fintype.card (Cell n):ℝ))/B)^(Fintype.card (Cell n)) := by
  let D := Fintype.card (Cell n)
  have hD : (0:ℝ)<D := by exact_mod_cast Fintype.card_pos
  have hDone : (1:ℝ)≤D := by exact_mod_cast Fintype.card_pos (α:=Cell n)
  have hB : 0<B := Fintype.card_pos.trans_le hDB
  have hk : 0<k := (Nat.pow_pos hB).trans_le hlo
  by_cases hw : (ending k A C).Nonempty
  · obtain ⟨w,hw⟩ := hw
    have he := (Finset.mem_filter.mp hw).2
    change endMatrix A (freq w)=C at he
    rw [←he,mass,ending_eq_count]
    have hs : ((B:ℝ)/D)^2 ≤ (k:ℝ)/D := calc
      _ = (((B:ℝ)^2/D)/D) := by ring
      _ ≤ (B:ℝ)^2/D := div_le_self (by positivity) hDone
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD.le
    have hp := multinomial_atom hk (freq w) (freq_total w)
      ((le_div_iff₀ hD).mpr (by simpa using (Nat.cast_le.mpr hDB : (D:ℝ)≤B))) hs
    have hroot : √(k:ℝ) ≤ (q:ℝ)*B := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hhi⟩
    have heq : 2/((B:ℝ)/D)=2*(D:ℝ)/B := by field_simp
    rw [heq] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hroot (exp_pos 1).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hw,mass]
    simp; positivity

lemma window_enclosure [Nonempty (Cell n)] {base B k K R : ℕ}
    (hlo : base≤k) (hhi : k<base+B) (hB : B≤R) (hK : K≤R) (hR : 0<R)
    (w : Fin k → Cell n) (hw : w∉bad (ι:=Cell n) k (R:ℝ))
    (hs : w∈singularWords k (buffer (fun _ : Fin n => K))) :
    endMatrix (buffer (fun _ : Fin n => K)) (freq w) ∈
      singularBox (fun _ => ⌊(base:ℝ)/(Fintype.card (Cell n):ℝ)⌋) ((5*R:ℕ):ℤ) := by
  let D := Fintype.card (Cell n)
  have hD : (0:ℝ)<D := by exact_mod_cast Fintype.card_pos
  have hD1 : (1:ℝ)≤D := by exact_mod_cast Fintype.card_pos (α:=Cell n)
  let a := ⌊(base:ℝ)/(D:ℝ)⌋
  have ha := Int.floor_le ((base:ℝ)/(D:ℝ))
  have ha' := Int.lt_floor_add_one ((base:ℝ)/(D:ℝ))
  have hlow : (a:ℝ) ≤ (k:ℝ)/D :=
    ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD.le)
  have hhigh : (k:ℝ)/D < (a:ℝ)+1+B := calc
    _ < ((base:ℝ)+B)/D := (div_lt_div_iff_of_pos_right hD).mpr (by exact_mod_cast hhi)
    _ = (base:ℝ)/D+(B:ℝ)/D := add_div .. 
    _ < _ := add_lt_add_of_lt_of_le ha' (div_le_self (by positivity) hD1)
  apply mem_box.mpr
  refine ⟨?_,(Finset.mem_filter.mp hs).2⟩
  intro i j
  have hgood : |(freq w (i,j):ℝ)-(k:ℝ)/D| < R := by
    by_contra! h
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(i,j),h⟩⟩)
  obtain ⟨h1,h2⟩ := abs_lt.mp hgood
  have hp : (1:ℝ)≤R := by exact_mod_cast hR
  have hb : (B:ℝ)≤R := by exact_mod_cast hB
  have hk : (K:ℝ)≤R := by exact_mod_cast hK
  have hlo' : (a:ℝ)-5*R ≤ (freq w (i,j):ℝ) := by linarith
  have hhi' : ((K:ℝ)+1)+(freq w (i,j):ℝ) ≤ (a:ℝ)+5*R := by linarith
  have hlow' : a-((5*R:ℕ):ℤ) ≤ (freq w (i,j):ℤ) := by exact_mod_cast hlo'
  have hdiag : ((K:ℤ)+1)+(freq w (i,j):ℤ) ≤ a+((5*R:ℕ):ℤ) := by exact_mod_cast hhi'
  change a-_ ≤ _ ∧ _ ≤ a+_
  by_cases hij : i=j <;> simp only [endMatrix,buffer,Matrix.add_apply,Matrix.diagonal_apply,Matrix.of_apply,hij,
      ite_true,ite_false] at * <;> omega

end WalkWords

namespace WalkWords
open WalkProof WalkBoxes WalkLattice OMA.S_mo_453553 Real
variable {d : ℕ}

lemma interval_for_div {k B j : ℕ} (hB : 0<B) (h : k/B=j) : j*B ≤ k ∧ k<j*B+B := by
  have he := Nat.mod_add_div k B
  have hlt := Nat.mod_lt k hB
  rw [h,mul_comm B j] at he
  omega

/-- The two contributions from one finite block: large deviations and
singular matrices inside translated windows, charged once per matrix. -/
lemma block_bound (C : ℕ)
    (hC : ∀ (z : ℕ) (a : Fin (d+1) → ℤ), (singularBox a ((5*2^z:ℕ):ℤ)).card ≤
      C*(z+1)*(2^z)^(d*(d+1)))
    (B q K z : ℕ) (hDB : Fintype.card (Cell (d+1)) ≤ B)
    (hBR : B≤2^z) (hKR : K≤2^z) :
    let D := Fintype.card (Cell (d+1))
    let R := 2^z
    let A := buffer (fun _ : Fin (d+1) => K)
    ∑ k ∈ Finset.Ico (B^2) ((q*B)^2), visitProb A k ≤
      (q:ℝ)^2*B*((B:ℝ)*(2*D*exp ((q:ℝ)^2-(R:ℝ)/B)) +
       (C:ℝ)*(z+1)*(R:ℝ)^(d*(d+1))*(exp 1*q*B*((2*(D:ℝ))/B)^D)) := by
  let D := Fintype.card (Cell (d+1))
  let R := 2^z
  let A := buffer (fun _ : Fin (d+1) => K)
  let I := Finset.Ico (B^2) ((q*B)^2)
  let Ij (j : ℕ) := I.filter fun k => k/B=j
  let V := 2*(D:ℝ)*exp ((q:ℝ)^2-(R:ℝ)/B)
  let U := exp 1*(q:ℝ)*B*((2*(D:ℝ))/B)^D
  have hB : 0<B := Fintype.card_pos.trans_le hDB
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hB1 : (1:ℝ)≤B := by exact_mod_cast hB
  have hV : 0≤V := by dsimp [V]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  have hR : 0<R := Nat.pow_pos (by decide)
  have hwindow (j : ℕ) : ∑ k ∈ Ij j, visitProb A k ≤
      (B:ℝ)*V+(C:ℝ)*(z+1)*(R:ℝ)^(d*(d+1))*U := by
    let S := singularBox (fun _ : Fin (d+1) => ⌊(j*B:ℕ)/(D:ℝ)⌋) ((5*R:ℕ):ℤ)
    have hbnd := window_bound (Ij j) A S (fun k => bad k (R:ℝ)) U hU
      (fun k hk w hw ho => by
        have h := interval_for_div hB (Finset.mem_filter.mp hk).2
        exact window_enclosure h.1 h.2 hBR hKR hR w ho hw)
      (fun k hk E _ => by
        obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
        exact ending_block A E k B q hDB hl hh.le)
    have hbad (k : ℕ) (hk : k∈Ij j) : mass (bad (ι:=Cell (d+1)) k (R:ℝ)) ≤ V := by
      obtain ⟨_,hlt⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have h := bound_bad (ι:=Cell (d+1)) k (R:ℝ) (1/(B:ℝ)) (by positivity)
        ((div_le_one hB').mpr hB1)
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have hk' : (k:ℝ)≤((q:ℝ)*B)^2 := by exact_mod_cast hlt.le
      have hsq : (k:ℝ)*(1/(B:ℝ))^2 ≤ (q:ℝ)^2 := by
        rw [one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
        simpa only [mul_pow] using hk'
      change _ ≤ (q:ℝ)^2-(R:ℝ)/B
      linarith only [hsq,show 1/(B:ℝ)*R=(R:ℝ)/B by ring]
    have hcard : (Ij j).card ≤ B := by
      have hf : Ij j ⊆ Finset.Ico (j*B) (j*B+B) := fun k hk =>
        Finset.mem_Ico.mpr (interval_for_div hB (Finset.mem_filter.mp hk).2)
      simpa using Finset.card_le_card hf
    have hs : (S.card:ℝ) ≤ (C:ℝ)*(z+1)*(R:ℝ)^(d*(d+1)) := by
      exact_mod_cast hC z (fun _ => ⌊(j*B:ℕ)/(D:ℝ)⌋)
    apply hbnd.trans
    apply add_le_add _ (mul_le_mul_of_nonneg_right hs hU)
    calc
      _ ≤ ∑ _k ∈ Ij j, V := Finset.sum_le_sum hbad
      _ = _ := by simp
      _ ≤ (B:ℝ)*V := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hV
  have hmaps (k : ℕ) (hk : k∈I) : k/B∈Finset.range (q^2*B) := by
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    rw [show q^2*B*B=(q*B)^2 by ring]
    exact (Finset.mem_Ico.mp hk).2
  calc
    _ = ∑ j ∈ Finset.range (q^2*B), ∑ k ∈ Ij j, visitProb A k :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _j ∈ Finset.range (q^2*B), ((B:ℝ)*V+(C:ℝ)*(z+1)*(R:ℝ)^(d*(d+1))*U) :=
      Finset.sum_le_sum fun j _ => hwindow j
    _ = _ := by simp [V,U,D,R]; ring

end WalkWords

namespace WalkWords
open Real

lemma succ_le_two_pow (b : ℕ) : b+1 ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    have h : 0<2^b := by positivity
    omega

/-- A single Taylor term bounds any polynomial times a decaying exponential. -/
lemma exp_decay (x c A : ℝ) (hx : 0≤x) (hc : 0<c) (r : ℕ) :
    x^r*exp (A-x/c) ≤ exp A*(c^r)*(Nat.factorial r:ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x/c) (div_nonneg hx hc.le) r
  rw [div_pow,div_div,div_le_iff₀ (by positivity)] at h
  rw [exp_sub,←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  calc
    _ = exp A*x^r := mul_comm _ _
    _ ≤ exp A*(exp (x/c)*(c^r*(Nat.factorial r:ℝ))) :=
      mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by ring

def degree (d : ℕ) := d*(d+1)
def exponent (d : ℕ) := degree d+2
def width (d b : ℕ) := (2^b)^(exponent d)
def cutoff (d b : ℕ) := (width d b)^2
def radius (d b : ℕ) := width d b * 2^b

lemma width_pos (d b : ℕ) : 0<width d b := by unfold width; positivity
lemma width_ge (d b : ℕ) : 2^b ≤ width d b := by
  unfold width
  simpa only [pow_one] using (Nat.pow_le_pow_right (by positivity : 0<2^b) (by dsimp [exponent]; omega : 1≤exponent d))

lemma width_mono (d : ℕ) : Monotone (width d) := by
  intro a b h
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) h) _

lemma radius_mono (d : ℕ) : Monotone (radius d) := by
  intro a b h
  exact Nat.mul_le_mul (width_mono d h) (Nat.pow_le_pow_right (by decide : 0<2) h)

lemma width_succ (d b : ℕ) : width d (b+1) = 2^(exponent d)*width d b := by
  simp only [width,pow_succ 2 b,mul_pow]; exact mul_comm _ _

lemma radius_pow (d b : ℕ) : radius d b=2^((exponent d+1)*b) := by
  dsimp only [radius,width]
  rw [←pow_mul,←pow_add]
  congr 1
  ring

lemma cutoff_ge (d b : ℕ) : b+1≤cutoff d b := by
  exact ((succ_le_two_pow b).trans (width_ge d b)).trans (by
    unfold cutoff
    have h := width_pos d b
    nlinarith [Nat.mul_le_mul_left (width d b) (show 1≤width d b from h)])

lemma geometric_factor (e n : ℕ) (hn : 3≤n) {u B z p : ℝ} (hu : 1≤u)
    (hB : B=u^(e+2)) (hz : z+1≤p*u) (hp : 0≤p) :
    (z+1)*B^2*(B*u)^e/B^(e+n) ≤ p/u := by
  have hpos : 0<u := by linarith
  have hB1 : 1≤B := by rw [hB]; exact one_le_pow₀ hu
  have hBp : 0<B := by linarith
  rw [div_le_div_iff₀ (pow_pos hBp _) hpos]
  calc
    _ ≤ p*u*B^2*(B*u)^e*u := by gcongr
    _ = p*B^(e+3) := by
      rw [mul_pow,pow_add,pow_three]
      have huB : u^e*(u*u)=B := by rw [hB,pow_add,pow_two]
      linear_combination (p*B^e*B^2)*huB
    _ ≤ p*B^(e+n) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) hp

end WalkWords

namespace WalkWords
open Real WalkProof OMA.S_mo_453553

/-- With p=e+2, a window radius u^(p+1) is sufficiently narrow that
the contribution of all singular endpoints in a block is O(1/u). -/
lemma raw_geometric (e n : ℕ) (hn : 3≤n) (C q : ℝ) (hC : 0≤C) (hq : 0≤q) :
    let p := e+2
    let D := e+n
    ∃ L : ℝ, 0≤L ∧ ∀ b : ℕ,
      let u := (2:ℝ)^b
      let B := u^p
      let z := ((p:ℝ)+1)*b
      q^2*B*(B*(2*(D:ℝ)*exp (q^2-u)) +
        C*(z+1)*(B*u)^e*(exp 1*q*B*((2*(D:ℝ))/B)^D)) ≤ L/u := by
  let p := e+2
  let D := e+n
  let cb := q^2*(2*(D:ℝ))
  let cg := q^2*C*exp 1*q*(2*(D:ℝ))^D
  let a := exp (q^2)*(Nat.factorial (2*p+1):ℝ)
  have hcb : 0≤cb := by dsimp [cb]; positivity
  have hcg : 0≤cg := by dsimp [cg]; positivity
  have ha : 0≤a := by dsimp [a]; positivity
  refine ⟨cb*a+cg*((p:ℝ)+1),by positivity,?_⟩
  intro b
  let u := (2:ℝ)^b
  let B := u^p
  let z := ((p:ℝ)+1)*(b:ℝ)
  have hu : 1≤u := one_le_pow₀ (by norm_num)
  have hup : 0<u := by dsimp [u]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hz : z+1 ≤ ((p:ℝ)+1)*u := by
    have he : (b:ℝ)+1≤u := by dsimp [u]; exact_mod_cast succ_le_two_pow b
    dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(p:ℝ)+1 by positivity)]
  have hrare : B^2*exp (q^2-u) ≤ a/u := by
    rw [le_div_iff₀ hup]
    have hp : B^2*u = u^(2*p+1) := by dsimp [B]; rw [←pow_mul,pow_succ,show p*2=2*p by omega]
    calc
      _ = u^(2*p+1)*exp (q^2-u) := by rw [←hp]; ring
      _ ≤ _ := by simpa [a] using exp_decay u 1 (q^2) hup.le (by norm_num) (2*p+1)
  have hgood := geometric_factor e n hn hu (B:=B) rfl hz (by positivity)
  change q^2*B*(B*(2*(D:ℝ)*exp (q^2-u)) +
    C*(z+1)*(B*u)^e*(exp 1*q*B*((2*(D:ℝ))/B)^D)) ≤ (cb*a+cg*((p:ℝ)+1))/u
  calc
    _ = cb*(B^2*exp (q^2-u))+cg*((z+1)*B^2*(B*u)^e/B^D) := by
      dsimp only [cb,cg]; rw [div_pow]; ring
    _ ≤ cb*(a/u)+cg*(((p:ℝ)+1)/u) :=
      add_le_add (mul_le_mul_of_nonneg_left hrare hcb) (mul_le_mul_of_nonneg_left hgood hcg)
    _ = _ := by ring

/-- Occupation in each full time block is bounded by a fixed geometric
sequence, uniformly for all diagonal buffers smaller than its window radius. -/
lemma late_geometric (d : ℕ) (hd : 2≤d) : ∃ L : ℝ, 0≤L ∧
    ∀ b K : ℕ, (d+1)^2≤width d b → K≤radius d b →
    ∑ k ∈ Finset.Ico (cutoff d b) (cutoff d (b+1)),
      visitProb (buffer (fun _ : Fin (d+1) => K)) k ≤ L/(2:ℝ)^b := by
  obtain ⟨C,hC⟩ := WalkLattice.power_box_bound d
  let q := 2^(exponent d)
  have hD : Fintype.card (Cell (d+1))=degree d+(d+1) := by simp [Cell,degree]; ring
  have hD' : Fintype.card (Cell (d+1))=(d+1)^2 := by simp [Cell,pow_two]
  obtain ⟨L,hL,hnum⟩ := raw_geometric (degree d) (d+1) (by omega) C q (by positivity) (by positivity)
  refine ⟨L,hL,?_⟩
  intro b K hB hK
  let z := (exponent d+1)*b
  have hr : 2^z=radius d b := (radius_pow d b).symm
  have hb : width d b ≤ 2^z := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have h := block_bound C hC (width d b) q K z (hD' ▸ hB) hb (hr ▸ hK)
  dsimp only at h
  have hr' : (2:ℝ)^z=(radius d b:ℝ) := by exact_mod_cast hr
  rw [hr',hD] at h
  have hend : cutoff d (b+1)=(q*width d b)^2 := by rw [cutoff,width_succ]
  rw [hend]
  apply h.trans
  have hu : (2:ℝ)^b ≠ 0 := by positivity
  have hw : (width d b:ℝ)≠0 := by exact_mod_cast (width_pos d b).ne'
  have he : (radius d b:ℝ)/(width d b:ℝ)=(2:ℝ)^b := by
    simp only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; field_simp
  rw [he]
  simpa only [radius,width,z,exponent,degree,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    using hnum b

end WalkWords

namespace WalkWords
open WalkProof OMA.S_mo_453553 Real

/-- Before the cutoff, singularity from the chosen diagonal requires a
deviation of order B*u. The same exponential parameter works for the whole
initial segment, including time zero. -/
lemma early_geometric (d : ℕ) : ∃ E : ℝ, 0≤E ∧ ∀ b : ℕ,
    ∑ k ∈ Finset.range (cutoff d b),
      visitProb (buffer (fun _ : Fin (d+1) => radius d b)) k ≤ E/(2:ℝ)^b := by
  let n := d+1
  let D := Fintype.card (Cell n)
  let p := exponent d
  let c := 2*(n:ℝ)
  have hc : 0<c := by dsimp [c,n]; positivity
  let G := exp 1*c^(2*p+1)*(Nat.factorial (2*p+1):ℝ)
  have hG : 0≤G := by dsimp [G]; positivity
  refine ⟨2*D*G,by positivity,?_⟩
  intro b
  let u := (2:ℝ)^b
  let B := (width d b:ℝ)
  let K := radius d b
  have hBp : 0<B := by dsimp [B]; exact_mod_cast width_pos d b
  have hB1 : 1≤B := by dsimp [B]; exact_mod_cast (show 1 ≤ width d b from width_pos d b)
  have hu : 0<u := by dsimp [u]; positivity
  have hK : (K:ℝ)=B*u := by simp [K,radius,B,u]
  have hs (k : ℕ) (hk : k∈Finset.range (cutoff d b)) :
      visitProb (buffer (fun _ : Fin n => K)) k ≤ 2*(D:ℝ)*exp (1-u/c) := by
    have hb := early_visit (n:=n) (k:=k) (by dsimp [n]; omega) K
    let h := ((K:ℝ)+1)/c
    have ht := bound_bad (ι:=Cell n) k h (1/B) (by positivity) ((div_le_one hBp).mpr hB1)
    apply hb.trans (ht.trans _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have hle : (k:ℝ)≤B^2 := by
      dsimp [B]
      exact_mod_cast (show k≤(width d b)^2 from (Finset.mem_range.mp hk).le)
    have hk' : (k:ℝ)*(1/B)^2 ≤ 1 := by
      rw [one_div,inv_pow,←div_eq_mul_inv,div_le_one (pow_pos hBp _)]
      exact hle
    have hdev : u/c ≤ (1/B)*h := by
      dsimp only [h]
      rw [hK]
      field_simp
      linarith
    linarith
  have hp : B^2*u = u^(2*p+1) := by
    have hpow : B=u^p := by simp [B,width,u,p]
    rw [hpow,←pow_mul,pow_succ,show p*2=2*p by omega]
  have htail : B^2*exp (1-u/c) ≤ G/u := by
    rw [le_div_iff₀ hu]
    calc
      _ = u^(2*p+1)*exp (1-u/c) := by rw [←hp]; ring
      _ ≤ _ := exp_decay u c 1 hu.le hc _
  calc
    _ ≤ ∑ _k ∈ Finset.range (cutoff d b), 2*(D:ℝ)*exp (1-u/c) := Finset.sum_le_sum hs
    _ = 2*(D:ℝ)*(B^2*exp (1-u/c)) := by simp [cutoff,B]; ring
    _ ≤ 2*(D:ℝ)*(G/u) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

end WalkWords

namespace WalkWords
open WalkProof OMA.S_mo_453553 Filter Topology

/-- A sufficiently distant diagonal buffer has fewer than one expected
unrestricted visit to singularity, summed over all discrete times. -/
theorem small_occupation (d : ℕ) (hd : 2≤d) :
    ∃ K : ℕ, let A := buffer (fun _ : Fin (d+1) => K)
      Summable (visitProb A) ∧ ∑' k, visitProb A k < 1 := by
  obtain ⟨E,hE,early⟩ := early_geometric d
  obtain ⟨L,hL,late⟩ := late_geometric d hd
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (E+2*L)
  let m := m₀+(d+1)^2
  let A := buffer (fun _ : Fin (d+1) => radius d m)
  let f := visitProb A
  let V := (E+2*L)/(2:ℝ)^m
  have hv : V<1 := by
    apply (div_lt_one (by positivity)).mpr
    have h₀ : (m₀:ℝ)≤m := by exact_mod_cast (show m₀≤m by dsimp [m]; omega)
    have h₁ : (m:ℝ)+1≤(2:ℝ)^m := by exact_mod_cast succ_le_two_pow m
    linarith
  have hf (k : ℕ) : 0≤f k := by dsimp [f,visitProb]; positivity
  have hpartial (t : ℕ) :
      (∑ k ∈ Finset.range (cutoff d (m+t)), f k) + 2*L/(2:ℝ)^(m+t) ≤ V := by
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have he := early m
      change (∑ k ∈ Finset.range (cutoff d m), f k) ≤ E/(2:ℝ)^m at he
      dsimp only [V]
      rw [add_div]
      linarith
    | succ t ih =>
      let b := m+t
      have hB : (d+1)^2≤width d b := by
        apply (show (d+1)^2≤b+1 by dsimp [b,m]; omega).trans
        exact (succ_le_two_pow b).trans (width_ge d b)
      have hK : radius d m≤radius d b := radius_mono d (by dsimp [b]; omega)
      have hl := late b (radius d m) hB hK
      change ∑ k ∈ Finset.Ico (cutoff d b) (cutoff d (b+1)), f k ≤ L/(2:ℝ)^b at hl
      change (∑ k ∈ Finset.range (cutoff d b), f k) + 2*L/(2:ℝ)^b ≤ V at ih
      change (∑ k ∈ Finset.range (cutoff d (b+1)), f k) + 2*L/(2:ℝ)^(b+1) ≤ V
      have hcut : cutoff d b ≤ cutoff d (b+1) := Nat.pow_le_pow_left (width_mono d (Nat.le_succ b)) _
      rw [←Finset.sum_range_add_sum_Ico f hcut,
        show 2*L/(2:ℝ)^(b+1)=L/(2:ℝ)^b by rw [pow_succ]; ring]
      calc
        _ ≤ (∑ k ∈ Finset.range (cutoff d b), f k)+L/(2:ℝ)^b+L/(2:ℝ)^b := by gcongr
        _ = (∑ k ∈ Finset.range (cutoff d b), f k)+2*L/(2:ℝ)^b := by ring
        _ ≤ V := ih
  have hbound (k : ℕ) : ∑ j ∈ Finset.range k, f j ≤ V := by
    have hlen : k≤cutoff d (m+k) := (show k≤m+k+1 by omega).trans (cutoff_ge d _)
    have short := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen) (f:=f) (fun j _ _ => hf j)
    have hnon : 0≤2*L/(2:ℝ)^(m+k) := by positivity
    linarith [hpartial k]
  have hs := summable_of_sum_range_le hf hbound
  refine ⟨radius d m,hs,?_⟩
  have hlim : Tendsto (fun k => ∑ j ∈ Finset.range k, f j) atTop (𝓝 (∑' j,f j)) :=
    hs.hasSum.tendsto_sum_nat
  exact (le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hbound).trans_lt hv

theorem full_escape : ∀ n : ℕ, 0<n →
    Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival n k) atTop atTop ∧
    Tendsto (survival n) atTop (𝓝 (escapeSeries n)) ∧
    (n=1 → escapeSeries n=1) ∧ (n=2 → escapeSeries n=0) ∧
    (3≤n → escapeSeries n ∈ Set.Ioo 0 1) := by
  intro n hn
  have high (h3 : 3≤n) : PositiveEscape (1 : Square n) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨K,hs,hlt⟩ := small_occupation d (by omega)
    exact buffer_to_identity hn (fun _ => K) (escape_of_visits_lt_one hn _ hs hlt)
  refine ⟨?_,survival_limit hn,fun h => h ▸ dimension_one.2,fun h => h ▸ escape_two,?_⟩
  · by_cases h1 : n=1
    · subst n; exact dimension_one.1
    by_cases h2 : n=2
    · subst n; exact mean_two
    obtain ⟨ε,he,hh⟩ := high (by omega)
    exact mean_of_uniform_lower he hh
  · intro h3
    exact ⟨positive_limit hn (high h3),escape_lt_one n (by omega)⟩

end WalkWords

theorem OMA.solution : type_of% @OMA.S_mo_453553.main := WalkWords.full_escape
