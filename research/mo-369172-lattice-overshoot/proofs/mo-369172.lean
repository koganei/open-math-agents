import OMAStatements.S_mo_369172

/-!
# Sharp two-sided hitting probabilities for the symmetric power-law lattice walk

The proof uses countable nonnegative kernels, first entrance in a smaller
domain, a log-convex renewal law, and a quadratic test function. It gives
uniform bounds down to the first lattice site, for every exponent in (0,2).
The original question and credit to its commenters are in the statement.
-/
namespace PotentialKernel
open Finset

open Finset
open scoped ENNReal
abbrev Weight := ℝ≥0∞
abbrev Row := ℕ → Weight
abbrev Kernel := ℕ → Row
noncomputable def act (K : Kernel) (f : Row) (x : ℕ) := ∑' y, K x y * f y
noncomputable def iterate (K : Kernel) (f : Row) : ℕ → Row
  | 0 => f
  | n+1 => act K (iterate K f n)
noncomputable def potential (K : Kernel) (f : Row) (x : ℕ) := ∑' n, iterate K f n x
noncomputable def atom (y : ℕ) (x : ℕ) : Weight := if x=y then 1 else 0
noncomputable def G (K : Kernel) (x y : ℕ) := potential K (atom y) x

lemma act_mono (K : Kernel) {f g : Row} (h : ∀ i, f i ≤ g i) (x : ℕ) :
    act K f x ≤ act K g x := ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (h i) _)
lemma act_add (K : Kernel) (f g : Row) (x : ℕ) :
    act K (fun i => f i + g i) x = act K f x + act K g x := by
  simp only [act,mul_add,ENNReal.tsum_add]
lemma act_add_kernel (K J : Kernel) (f : Row) (x : ℕ) :
    act (fun i j => K i j+J i j) f x = act K f x+act J f x := by
  simp only [act,add_mul,ENNReal.tsum_add]
lemma act_family (K : Kernel) (f : ℕ → Row) (x : ℕ) :
    act K (fun i => ∑' n, f n i) x = ∑' n, act K (f n) x := by
  simp only [act, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
lemma act_mul (K : Kernel) (f : Row) (c : Weight) (x : ℕ) :
    act K (fun i => f i*c) x = act K f x*c := by
  simp only [act,←mul_assoc,ENNReal.tsum_mul_right]
lemma act_finite (K : Kernel) (f : ℕ → Row) (n x : ℕ) :
    act K (fun i => ∑ k ∈ range n, f k i) x = ∑ k ∈ range n, act K (f k) x := by
  induction n with
  | zero => simp [act]
  | succ n h => simp only [sum_range_succ, act_add,h]
lemma potential_eq (K : Kernel) (f : Row) (x : ℕ) :
    potential K f x = f x + act K (potential K f) x := by
  unfold potential
  rw [act_family]
  exact tsum_eq_zero_add' (f := fun n : ℕ => iterate K f n x) ENNReal.summable
lemma potential_le (K : Kernel) (f w : Row) (hw : ∀ x, f x+act K w x ≤ w x) (x : ℕ) :
    potential K f x ≤ w x := by
  have h (n : ℕ) (i : ℕ) : ∑ k ∈ range n, iterate K f k i ≤ w i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', add_comm]
      change f i + (∑ k ∈ range n, act K (iterate K f k) i) ≤ _
      rw [← act_finite]
      exact (add_le_add (le_refl _) (act_mono K ih i)).trans (hw i)
  exact ENNReal.tsum_eq_iSup_nat.trans_le (iSup_le (fun n => h n x))

lemma potential_add (K : Kernel) (f g : Row) (x : ℕ) :
    potential K (fun i => f i+g i) x = potential K f x+potential K g x := by
  have h (n i : ℕ) : iterate K (fun j => f j+g j) n i = iterate K f n i+iterate K g n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [iterate, funext ih, act_add]
  simp only [potential,h,ENNReal.tsum_add]

lemma potential_family (K : Kernel) (f : ℕ → Row) (x : ℕ) :
    potential K (fun i => ∑' n, f n i) x = ∑' n, potential K (f n) x := by
  have h (n i : ℕ) : iterate K (fun j => ∑' k, f k j) n i = ∑' k, iterate K (f k) n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [iterate, funext ih, act_family]
  simp only [potential,h]
  exact ENNReal.tsum_comm

lemma potential_mul (K : Kernel) (f : Row) (c : Weight) (x : ℕ) :
    potential K (fun i => f i*c) x = potential K f x*c := by
  have h (n i : ℕ) : iterate K (fun j => f j*c) n i = iterate K f n i*c := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [iterate,funext ih,act_mul]
  simp only [potential,h,ENNReal.tsum_mul_right]

lemma potential_green (K : Kernel) (f : Row) (x : ℕ) :
    potential K f x = ∑' y, G K x y*f y := by
  have he : f = fun i => ∑' y, atom y i * f y := by
    funext i
    simp [atom,ite_mul]
  conv_lhs => rw [he]
  rw [potential_family]
  exact tsum_congr (fun y => potential_mul K (atom y) (f y) x)

/-- First entrance through the additional transitions J. Least
nonnegative solutions make this valid even for infinite occupation. -/
lemma sweep (K J : Kernel) (f : Row) (x : ℕ) :
    potential (fun i j => K i j+J i j) f x =
      potential K f x + potential K (act J (potential (fun i j => K i j+J i j) f)) x := by
  let T : Kernel := fun i j => K i j+J i j
  let s := potential T f
  let rhs := fun i => f i + act J s i
  let w := potential K rhs
  have he (i : ℕ) : rhs i+act K s i = s i := by
    dsimp [rhs,s]
    rw [potential_eq T f i,show act T (potential T f) i = _ from act_add_kernel K J (potential T f) i]
    ac_rfl
  have hws (i : ℕ) : w i ≤ s i := potential_le K rhs s (fun j => (he j).le) i
  have hsw (i : ℕ) : s i ≤ w i := by
    apply potential_le T f w _ i
    intro j
    have h := act_mono J hws j
    have hw := potential_eq K rhs j
    change w j = (f j+act J s j)+act K w j at hw
    change f j+act (fun i v => K i v + J i v) w j ≤ w j
    rw [act_add_kernel,hw]
    calc
      _ ≤ f j + (act K w j + act J s j) := add_le_add le_rfl (add_le_add le_rfl h)
      _ = _ := by ac_rfl
  have eqw := le_antisymm (hsw x) (hws x)
  exact eqw.trans (potential_add K f (act J s) x)

open Finset
open scoped ENNReal
lemma terminal (K : Kernel) (f : Row) (n x : ℕ) :
    iterate K f n x = ∑' y, iterate K (atom y) n x * f y := by
  induction n generalizing x with
  | zero => simp [iterate,atom,ite_mul]
  | succ n ih =>
    calc
      _ = ∑' z, K x z * ∑' y, iterate K (atom y) n z * f y := by
        change (∑' z, K x z*iterate K f n z) = _
        exact tsum_congr (fun z => by rw [ih])
      _ = ∑' y, ∑' z, K x z * (iterate K (atom y) n z * f y) := by
        simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ = _ := by simp only [iterate,act,← mul_assoc,ENNReal.tsum_mul_right]

lemma iterate_right (K : Kernel) (f : Row) (n x : ℕ) :
    iterate K f (n+1) x = iterate K (act K f) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change act K (iterate K f (n+1)) x = act K (iterate K (act K f) n) x
    rw [funext ih]
lemma power_succ (K : Kernel) (n x y : ℕ) :
    iterate K (atom y) (n+1) x = ∑' z, iterate K (atom z) n x * K z y := by
  rw [iterate_right,terminal]
  simp [act,atom,mul_ite]
lemma power_symm (K : Kernel) (sym : ∀ i j, K i j=K j i) (n x y : ℕ) :
    iterate K (atom y) n x = iterate K (atom x) n y := by
  induction n generalizing x y with
  | zero => simp [iterate,atom,eq_comm]
  | succ n ih =>
    rw [power_succ]
    change _ = ∑' z, K y z*iterate K (atom x) n z
    exact tsum_congr (fun z => by rw [ih x z,sym z y,mul_comm])
lemma green_symm (K : Kernel) (sym : ∀ i j, K i j=K j i) (x y : ℕ) : G K x y=G K y x :=
  tsum_congr (fun n => power_symm K sym n x y)

noncomputable def mask (K : Kernel) (D : ℕ → Prop) [DecidablePred D] (x y : ℕ) :=
  if D y then K x y else 0
noncomputable def flux (K : Kernel) (D : ℕ → Prop) [DecidablePred D] (x z : ℕ) :=
  ∑' i, G (mask K D) x i*K i z

lemma power_outside (K : Kernel) (D : ℕ → Prop) [DecidablePred D] {x y : ℕ}
    (hx : D x) (hy : ¬D y) (n : ℕ) : iterate (mask K D) (atom y) n x=0 := by
  cases n with
  | zero => simp [iterate,atom,show x≠y from fun h => hy (h ▸ hx)]
  | succ n => rw [power_succ]; simp [mask,hy]
lemma green_outside (K : Kernel) (D : ℕ → Prop) [DecidablePred D] {x y : ℕ}
    (hx : D x) (hy : ¬D y) : G (mask K D) x y=0 := by
  simp only [G,potential,power_outside K D hx hy,tsum_zero]

lemma green_sweep (K : Kernel) (D : ℕ → Prop) [DecidablePred D] (x y : ℕ) :
    G K x y = G (mask K D) x y + ∑' z, if D z then 0 else flux K D x z*G K z y := by
  let L := mask K D
  let J : Kernel := fun i z => if D z then 0 else K i z
  have he : (fun i j => L i j+J i j) = K := by funext i j; dsimp [L,J,mask]; split <;> simp
  have sw := sweep L J (atom y) x
  rw [he] at sw
  change G K x y = G L x y + potential L (act J (fun z => G K z y)) x at sw
  rw [sw, potential_green]
  congr 1
  simp only [act,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro z
  by_cases hz : D z
  · simp [J,hz]
  · simp only [J,hz,if_false,flux,L,← mul_assoc,ENNReal.tsum_mul_right]

lemma remove_initial (m : ℕ) (f : Row) (h : ∀ j < m, f j=0) :
    ∑' j, f j = ∑' j, f (j+m) := by
  have he := (ENNReal.summable (f:=fun j => f (j+m))).sum_add_tsum_nat_add' (f:=f) (k:=m)
  rw [sum_eq_zero (fun i hi => h i (mem_range.1 hi)),zero_add] at he
  exact he.symm

lemma move_up (K : Kernel) (shift : ∀ m x y, K (x+m) (y+m)=K x y) (m n x y : ℕ) :
    iterate (mask K (fun j => m≤j)) (atom (y+m)) n (x+m) = iterate K (atom y) n x := by
  induction n generalizing x with
  | zero => simp [iterate,atom]
  | succ n ih =>
    change (∑' j, mask K (fun j => m≤j) (x+m) j * _) = ∑' j, K x j*iterate K (atom y) n j
    rw [remove_initial m _ (fun i hi => by simp [mask,show ¬ (m ≤ i) by omega])]
    apply tsum_congr
    intro j
    simp [mask,shift,ih]
lemma green_move (K : Kernel) (shift : ∀ m x y, K (x+m) (y+m)=K x y) (m x y : ℕ) :
    G (mask K (fun j => m≤j)) (x+m) (y+m) = G K x y := tsum_congr (fun n => move_up K shift m n x y)
end PotentialKernel
namespace Overshoot
open Finset

noncomputable def scale (k : ℕ) (p : ℝ) := ((k:ℝ)+1)^p
lemma scale_pos (k : ℕ) (p : ℝ) : 0 < scale k p := Real.rpow_pos_of_pos (by positivity) _
lemma scale_add (k : ℕ) (x y : ℝ) : scale k (x+y) = scale k x * scale k y :=
  Real.rpow_add (by positivity) _ _
lemma scale_one (k : ℕ) : scale k 1 = (k:ℝ)+1 := Real.rpow_one _
lemma scale_mono {k l : ℕ} (h : k ≤ l) {p : ℝ} (hp : 0 ≤ p) : scale k p ≤ scale l p := by
  unfold scale
  gcongr
lemma scale_anti {k l : ℕ} (h : k ≤ l) {p : ℝ} (hp : p ≤ 0) : scale l p ≤ scale k p := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
  exact_mod_cast (by omega : k+1 ≤ l+1)
lemma scale_double {j n : ℕ} (h : j ≤ 2*n+1) (p : ℝ) (hp : 0 ≤ p) :
    scale j p ≤ 2^p * scale n p := by
  rw [scale, scale, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact_mod_cast (by omega : j+1 ≤ 2*(n+1))
lemma scale_double_neg {j n : ℕ} (h : j ≤ 2*n+1) (p : ℝ) (hp : p ≤ 0) :
    2^p * scale n p ≤ scale j p := by
  rw [scale, scale, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
  exact_mod_cast (by omega : j+1 ≤ 2*(n+1))

/-- Uniform finite-sum estimate for the tail of the shifted p-series. -/
lemma tail_sum {b : ℝ} (hb : 0<b) (d m : ℕ) :
    ∑ j ∈ range m, scale (d+j) (-1-b) ≤ (1+1/b)*scale d (-b) := by
  let r : ℝ := (d:ℝ)+1
  have hr : 0<r := by dsimp [r]; positivity
  have hsum := (show AntitoneOn (fun x:ℝ => x^(-1-b)) (Set.Icc r (r+(m:ℝ))) from
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hr.trans_le hx.1) hxy (by linarith)).sum_le_integral
  have he : -1-b+1 = -b := by ring
  rw [integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m] : r ≤ r+↑m)]; simp [hr.not_ge]⟩), he] at hsum
  have hpart : ∑ j ∈ range m, scale (d+(j+1)) (-1-b) ≤ r^(-b)/b := by
    calc
      _ = ∑ j ∈ range m, (r+↑(j+1))^(-1-b) := by simp [scale,r]; congr 1; ext j; ring_nf
      _ ≤ _ := hsum
      _ ≤ _ := by have hpos := Real.rpow_pos_of_pos (show 0<r+(m:ℝ) by positivity) (-b)
                  rw [div_neg, ← neg_div]; apply (div_le_div_iff_of_pos_right hb).2; linarith
  have h0 : scale d (-1-b) ≤ scale d (-b) := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  have hle := sum_le_sum_of_subset_of_nonneg (show range m ⊆ range (m+1) by simp) (fun j _ _ => (scale_pos (d+j) (-1-b)).le)
  rw [sum_range_succ'] at hle
  simp only [Nat.add_zero] at hle
  dsimp [r] at hpart
  change _ ≤ scale d (-b)/b at hpart
  calc
    _ ≤ _ := hle
    _ ≤ scale d (-b)/b + scale d (-b) := add_le_add hpart h0
    _ = _ := by ring
lemma scale_half_neg {j n : ℕ} (h : n ≤ 2*j+1) (p : ℝ) (hp : p ≤ 0) :
    scale j p ≤ 2^(-p) * scale n p := by
  have hh := scale_double_neg h p hp
  calc
    _ = 2^(-p) * (2^p * scale j p) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : 0<(2:ℝ))]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)

lemma sum_height (m : ℕ) : ∑ j ∈ range (m+1), ((j:ℝ)+1) =
    ((m:ℝ)+1)*((m:ℝ)+2)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_power_lower {b : ℝ} (hb : b ≤ 1) (m : ℕ) :
    scale m (1+b)/2 ≤ ∑ j ∈ range (m+1), scale j b := by
  have hterm (j : ℕ) (hj : j ∈ range (m+1)) :
      ((j:ℝ)+1)*scale m (b-1) ≤ scale j b := by
    calc
      _ ≤ ((j:ℝ)+1)*scale j (b-1) :=
        mul_le_mul_of_nonneg_left (scale_anti (by simpa using hj) (by linarith)) (by positivity)
      _ = _ := by rw [← scale_one, ← scale_add]; congr 1; ring
  have hh := sum_le_sum hterm
  rw [← sum_mul, sum_height] at hh
  have e : scale m (1+b) = ((m:ℝ)+1)^2 * scale m (b-1) := by
    rw [show 1+b = 1+(1+(b-1)) by ring, scale_add, scale_add, scale_one]; ring
  rw [e]
  nlinarith [scale_pos m (b-1), mul_pos (show 0<(m:ℝ)+1 by positivity) (scale_pos m (b-1))]

open Finset
noncomputable def convolution (g : ℕ → ℝ) (b : ℝ) (N d : ℕ) :=
  ∑ j ∈ range (2*N+1), g j * scale (d+j) (-1-2*b)

noncomputable def shape (b : ℝ) (N d : ℕ) :=
  if d ≤ N then scale N (b-1)*scale d (-b) else scale N (2*b)*scale d (-1-2*b)

/-- A lower estimate on the right half of the interval suffices at every landing distance. -/
lemma lower_transfer {b L : ℝ} (hb : 0 < b) (h1 : b < 1) (hL : 0<L)
    (N d : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (wall : ∀ j ≤ N, L*scale N (b-1)*scale j b ≤ g j) :
    (L*2^(-1-2*b)/2)*shape b N d ≤ convolution g b N d := by
  let m := min N d
  let p := -1-2*b
  have hp : p ≤ 0 := by dsimp [p]; linarith
  let A := L*scale N (b-1)*(2^p*scale d p)
  have hA : 0 ≤ A := by dsimp [A,scale]; positivity
  have hpiece (j : ℕ) (hj : j ∈ range (m+1)) :
      A * scale j b ≤ g j*scale (d+j) p := by
    have hj' : j ≤ min N d := by simpa [m] using hj
    have hs := scale_double_neg (show d+j ≤ 2*d+1 by omega) p hp
    calc
      _ = (L * scale N (b-1) * scale j b) * (2^p * scale d p) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul (wall j (by omega)) hs (by unfold scale; positivity) (hg j)
  have hsub : range (m+1) ⊆ range (2*N+1) := by intro j; simp [m]; omega
  have hsum := sum_le_sum hpiece
  rw [← mul_sum] at hsum
  have hmain : A*(scale m (1+b)/2) ≤ convolution g b N d := by
    refine (mul_le_mul_of_nonneg_left (sum_power_lower h1.le m) hA).trans (hsum.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg (hg j) (scale_pos _ _).le)
  have prod (k : ℕ) (s t : ℝ) := (scale_add k s t).symm
  by_cases hd : d ≤ N
  · rw [shape, if_pos hd]
    dsimp [A,m,p] at hmain
    rw [min_eq_right hd] at hmain
    convert hmain using 1
    have h := prod d (-1-2*b) (1+b)
    rw [show -1-2*b+(1+b) = -b by ring] at h
    rw [← h]; ring
  · rw [shape, if_neg hd]
    dsimp [A,m,p] at hmain
    rw [min_eq_left (by omega : N ≤ d)] at hmain
    convert hmain using 1
    have h := prod N (b-1) (1+b)
    rw [show b-1+(1+b)=2*b by ring] at h
    rw [← h]; ring

lemma upper_transfer {b U T : ℝ} (hb : 0<b) (h1 : b<1) (hU : 0<U) (hT : 0<T)
    (N d : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (wall : ∀ j, 2*j ≤ N → g j ≤ U*scale N (b-1)*scale j b)
    (total : ∑ j ∈ range (2*N+1), g j ≤ T*scale N (2*b)) :
    convolution g b N d ≤ (U*(1+1/b)+T*2^(1+2*b)+T) * shape b N d := by
  let p := -1-2*b
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have h2 : 0 < (2:ℝ)^(1+2*b) := Real.rpow_pos_of_pos (by norm_num) _
  have hU' : 0 < U*(1+1/b) := by positivity
  by_cases hd : d ≤ N
  · rw [shape, if_pos hd]
    let A := U*scale N (b-1)
    let B := (2:ℝ)^(1+2*b)*scale N p
    have ha : 0 ≤ A := mul_nonneg hU.le (scale_pos _ _).le
    have hB : 0 ≤ B := mul_nonneg h2.le (scale_pos _ _).le
    have ht (j : ℕ) (_ : j ∈ range (2*N+1)) :
        g j*scale (d+j) p ≤ A*scale (d+j) (-1-b) + g j*B := by
      by_cases hj : 2*j ≤ N
      · have hn := scale_mono (show j ≤ d+j by omega) hb.le
        have he : b+p = -1-b := by dsimp [p]; ring
        have hh := mul_le_mul_of_nonneg_right ((wall j hj).trans (mul_le_mul_of_nonneg_left hn ha)) (scale_pos (d+j) p).le
        change _ ≤ A*scale (d+j) b * scale (d+j) p at hh
        rw [mul_assoc, ← scale_add, he] at hh
        linarith [mul_nonneg (hg j) hB]
      · have hh := scale_half_neg (show N ≤ 2*(d+j)+1 by omega) p hp
        change scale (d+j) p ≤ (2:ℝ)^(-p)*scale N p at hh
        rw [show -p = 1+2*b by dsimp [p]; ring] at hh
        linarith [mul_le_mul_of_nonneg_left hh (hg j), mul_nonneg ha (scale_pos (d+j) (-1-b)).le]
    have hs := sum_le_sum ht
    rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
    have htail := mul_le_mul_of_nonneg_left (tail_sum hb d (2*N+1)) ha
    have htotal := mul_le_mul_of_nonneg_right total hB
    have hid : scale N (2*b)*scale N p = scale N (-1) := by rw [← scale_add]; congr 1; dsimp [p]; ring
    have hshape : scale N (-1) ≤ scale N (b-1) * scale d (-b) := by
      calc
        _ = scale N (b-1)*scale N (-b) := by rw [← scale_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (scale_anti hd (by linarith)) (scale_pos _ _).le
    have hbig : (T*scale N (2*b))*B ≤ T*(2:ℝ)^(1+2*b)*(scale N (b-1)*scale d (-b)) := by
      calc
        _ = T*(2:ℝ)^(1+2*b)*(scale N (2*b)*scale N p) := by dsimp [B]; ring
        _ ≤ _ := by rw [hid]; exact mul_le_mul_of_nonneg_left hshape (mul_nonneg hT.le h2.le)
    calc
      _ ≤ _ := hs
      _ ≤ _ := add_le_add htail (htotal.trans hbig)
      _ ≤ _ := by dsimp [A]; nlinarith [mul_nonneg hT.le (mul_nonneg (scale_pos N (b-1)).le (scale_pos d (-b)).le)]
  · rw [shape, if_neg hd]
    have hh := sum_le_sum (s := range (2*N+1)) (fun j _ => mul_le_mul_of_nonneg_left (scale_anti (show d ≤ d+j by omega) hp) (hg j))
    rw [← sum_mul] at hh
    calc
      _ ≤ _ := hh
      _ ≤ _ := mul_le_mul_of_nonneg_right total (scale_pos d p).le
      _ ≤ _ := by
        change T * scale N (2*b) * scale d p ≤ _ * (scale N (2*b) * scale d p)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)
        linarith [mul_pos hT h2]

open Finset

/-- The half-line Green factorization written in symmetric normalization. -/
noncomputable def half (u : ℕ → ℝ) (s j : ℕ) :=
  ∑ k ∈ range (min s j+1), u (s-k)*u (j-k)

lemma half_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (s j : ℕ) : 0 ≤ half u s j :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (hu _)

lemma half_compare {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (anti : Antitone u)
    {j s t : ℕ} (hjs : j ≤ s) (hst : s ≤ t) : half u t j ≤ half u s j := by
  simp only [half, min_eq_right (hjs.trans hst), min_eq_right hjs]
  exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (anti (by omega)) (hu _))

/-- Removing the far wall costs at most half the half-line Green function on
the half of the interval facing the landing site. The weights are the exact
probabilities of exiting through the opposite wall. -/
lemma wall_sandwich {u w g : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (anti : Antitone u)
    (hw : ∀ i, 0 ≤ w i) (mass : HasSum w (1/2:ℝ)) (N j : ℕ)
    (exit : HasSum (fun d => w d * half u (2*N+1+d) j) (half u N j-g j)) :
    g j ≤ half u N j ∧ (j ≤ N → half u N j/2 ≤ g j) := by
  have he : 0 ≤ half u N j-g j := by
    rw [← exit.tsum_eq]
    exact tsum_nonneg (fun _ => mul_nonneg (hw _) (half_nonneg hu _ _))
  refine ⟨by linarith, fun hj => ?_⟩
  have h := hasSum_le (fun d => mul_le_mul_of_nonneg_left
    (half_compare hu anti hj (show N ≤ 2*N+1+d by omega)) (hw d)) exit (mass.mul_right (half u N j))
  linarith

lemma prefix_reflect (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), u (n-k) = ∑ k ∈ range (n+1), u k := by
  simpa using sum_range_reflect u (n+1)

/-- First-coordinate estimate at every site on the near half of the interval. -/
lemma half_lower {u : ℕ → ℝ} {b L : ℝ} (anti : Antitone u)
    (hl : 0 < L) (lo : ∀ k, L * scale k (b-1) ≤ u k) (N j : ℕ) (hj : j ≤ N) :
    L^2*scale N (b-1)*scale j b ≤ half u N j := by
  have hu (k : ℕ) : 0 ≤ u k := (mul_pos hl (scale_pos k _)).le.trans (lo k)
  have h := sum_le_sum (s := range (j+1)) (fun k _ =>
    mul_le_mul ((lo N).trans (anti (Nat.sub_le N k))) ((lo j).trans (anti (Nat.sub_le j k)))
      (mul_pos hl (scale_pos _ _)).le (hu (N-k)))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  rw [half, min_eq_right hj]
  calc
    _ = ((j:ℝ)+1)*(L*scale N (b-1)*(L*scale j (b-1))) := by
      have he : scale j b = ((j:ℝ)+1)*scale j (b-1) := by
        rw [← scale_one, ← scale_add]; congr 1; ring
      rw [he]; ring
    _ ≤ _ := h

lemma half_upper {u : ℕ → ℝ} {b U V : ℝ} (hb : b<1) (hU : 0<U)
    (hu : ∀ k, 0≤u k) (up : ∀ k, u k ≤ U*scale k (b-1))
    (cum : ∀ k, ∑ i ∈ range (k+1), u i ≤ V*scale k b)
    (N j : ℕ) (hj : 2*j ≤ N) :
    half u N j ≤ U*2^(1-b)*V * scale N (b-1)*scale j b := by
  let A := U * 2^(1-b)*scale N (b-1)
  have hA : 0≤A := by dsimp [A,scale]; positivity
  have ht (k : ℕ) (hk : k ∈ range (j+1)) :
      u (N-k)*u (j-k) ≤ A * u (j-k) := by
    have hk' : k≤j := by simpa using hk
    have hh := scale_half_neg (j := N-k) (n := N) (by omega) (b-1) (by linarith)
    rw [show -(b-1)=1-b by ring] at hh
    apply mul_le_mul_of_nonneg_right _ (hu _)
    calc
      _ ≤ _ := up _
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hU.le
      _ = _ := by dsimp [A]; ring
  rw [half,min_eq_right (by omega : j≤N)]
  have hs := sum_le_sum ht
  rw [← mul_sum, prefix_reflect] at hs
  calc
    _ ≤ _ := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left (cum j) hA
    _ = _ := by dsimp [A]; ring

lemma shifted_prefix (u : ℕ → ℝ) (hu : ∀ i, 0≤u i) (k M : ℕ) :
    ∑ j ∈ range M, (if k ≤ j then u (j-k) else 0) ≤ ∑ j ∈ range M, u j := by
  rw [← sum_filter]
  have he : (range M).filter (fun j => k ≤ j) = Ico k M := by ext; simp; tauto
  rw [he, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun i _ _ => hu i)

lemma half_total {u : ℕ → ℝ} (hu : ∀ k, 0≤u k) (N M : ℕ) :
    ∑ j ∈ range M, half u N j ≤ (∑ k ∈ range (N+1), u k)*(∑ j ∈ range M, u j) := by
  have hr (j : ℕ) : half u N j = ∑ k ∈ range (N+1),
      u (N-k)*(if k≤j then u (j-k) else 0) := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    have he : (range (N+1)).filter (fun k => k≤j) = range (min N j+1) := by
      ext k; simp
    rw [he]; rfl
  simp_rw [hr]
  rw [sum_comm, ← prefix_reflect u N, sum_mul]
  apply sum_le_sum
  intro k _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (shifted_prefix u hu k M) (hu (N-k))

open Finset OMA.S_mo_369172

lemma jump_series {a : ℝ} (ha : 0<a) :
    Summable (fun k : ℕ => scale k (-(1+a))) := by
  have h := (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow).2 (show -(1+a)< -1 by linarith))
  simpa [scale] using h
lemma norm_pos {a : ℝ} (ha : 0<a) : 0<normConst a := by
  have h := (jump_series ha).tsum_pos (fun k => (scale_pos k _).le) 0 (scale_pos 0 _)
  dsimp [normConst]; dsimp [scale] at h; positivity
lemma jump_pos_size {a : ℝ} (ha : 0<a) (k : ℕ) : 0<jump a (k+1) := by
  simp only [jump,Nat.add_one_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  exact mul_pos (norm_pos ha) (scale_pos k _)
lemma jump_nn {a : ℝ} (ha : 0<a) (k : ℕ) : 0≤jump a k := by
  cases k with
  | zero => simp [jump]
  | succ k => exact (jump_pos_size ha k).le
lemma jump_eq (a : ℝ) (k : ℕ) : jump a (k+1) = normConst a * scale k (-(1+a)) := by
  simp [jump, scale]

lemma half_jump_mass {a : ℝ} (ha : 0<a) :
    HasSum (fun k : ℕ => jump a (k+1)) (1/2:ℝ) := by
  simp_rw [jump_eq]
  have h := (jump_series ha).hasSum.mul_left (normConst a)
  have hp := (jump_series ha).tsum_pos (fun k => (scale_pos k _).le) 0 (scale_pos 0 _)
  have he : normConst a * (∑' k, scale k (-(1+a))) = 1/2 := by
    change (2*(∑' k, scale k (-(1+a))))⁻¹ * _ = _
    field_simp [hp.ne']
  rwa [he] at h

lemma live_nn {a : ℝ} (ha : 0<a) (N t j : ℕ) : 0≤live a N t j := by
  induction t generalizing j with
  | zero => simp [live]; split <;> norm_num
  | succ t ih =>
    simp only [live]
    split
    · exact sum_nonneg (fun i _ => mul_nonneg (ih i) (jump_nn ha _))
    · exact le_rfl
lemma green_nn {a : ℝ} (ha : 0<a) (N j : ℕ) : 0≤green a N j :=
  tsum_nonneg (fun t => live_nn ha N t j)
lemma exit_nn {a : ℝ} (ha : 0<a) (N d : ℕ) : 0≤exitMass a N d :=
  sum_nonneg (fun j _ => mul_nonneg (green_nn ha N j) (jump_nn ha _))

/-- Split a finite killed row into its two possible jump directions. -/
lemma row_split (a : ℝ) (N i : ℕ) (hi : i ≤ 2*N) (v : ℕ → ℝ) :
    ∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*v j =
    (∑ k ∈ range i, jump a (k+1)*v (i-(k+1))) +
    ∑ k ∈ range (2*N-i), jump a (k+1)*v (i+(k+1)) := by
  let f := fun j => jump a (Nat.dist i j)*v j
  have hsplit := sum_range_add_sum_Ico f (show i+1≤2*N+1 by omega)
  rw [← hsplit, sum_range_succ, sum_Ico_eq_sum_range]
  dsimp [f]
  simp only [Nat.dist_self, jump, if_true, zero_mul, add_zero]
  congr 1
  · rw [← sum_range_reflect (fun j => (if Nat.dist i j = 0 then 0 else normConst a * (Nat.dist i j:ℝ)^(-(1+a)))*v j) i]
    apply sum_congr rfl
    intro k hk
    have hk' : k < i := mem_range.1 hk
    have he : i-1-k = i-(k+1) := by omega
    have hd : Nat.dist i (i-1-k)=k+1 := by unfold Nat.dist; omega
    rw [hd, he]
  · rw [show 2*N+1-(i+1)=2*N-i by omega]
    apply sum_congr rfl
    intro k _
    have hd : Nat.dist i (i+1+k) = k+1 := by unfold Nat.dist; omega
    rw [hd, show i+1+k=i+(k+1) by omega]

open Finset OMA.S_mo_369172 Filter

lemma head_sum {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ range (N+1), scale k (b-1) ≤ (1+1/b)*scale N b := by
  have hn : 0<(N:ℝ)+1 := by positivity
  by_cases hp : 0 ≤ b-1
  · have hh := sum_le_sum (s := range (N+1)) (fun i hi => scale_mono (show i≤N by simpa using hi) hp)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
    have e : ((N:ℝ)+1)*scale N (b-1) = scale N b := by rw [← scale_one, ← scale_add]; congr 1; ring
    rw [e] at hh
    nlinarith [mul_nonneg (show 0 ≤ 1/b by positivity) (scale_pos N b).le]
  · have anti : AntitoneOn (fun x:ℝ => x^(b-1)) (Set.Icc 1 (1+(N:ℝ))) :=
      fun x hx _ _ h => Real.rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<1).trans_le hx.1) h (by linarith)
    have hh := anti.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith)), show b-1+1=b by ring, Real.one_rpow] at hh
    have hc : ∑ i ∈ range N, scale (i+1) (b-1) ≤ (scale N b-1)/b := by
      simpa [scale,Nat.cast_add,add_comm,add_left_comm,add_assoc] using hh
    rw [sum_range_succ']
    have he : scale 0 (b-1)=1 := by simp [scale]
    rw [he]
    have hpow : 1 ≤ scale N b := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hb.le
    have h := (le_div_iff₀ hb).1 hc
    apply (le_of_mul_le_mul_right _ hb)
    field_simp; nlinarith

lemma tail_mass {a : ℝ} (ha : 0<a) (N : ℕ) :
    1 - 2 * ∑ k ∈ range (N+1), jump a (k+1) ≤
      2*normConst a*(1+1/a)*scale N (-a) := by
  let f := fun k : ℕ => jump a (k+1)
  have hs := (half_jump_mass ha).summable
  have hshift := (summable_nat_add_iff (f:=f) (N+1)).2 hs
  have ht : ∑' i, f (i+(N+1)) ≤ normConst a*((1+1/a)*scale N (-a)) := by
    apply le_of_tendsto hshift.hasSum.tendsto_sum_nat
    apply Eventually.of_forall
    intro m
    have h := sum_le_sum (s := range m) (fun j _ => mul_le_mul_of_nonneg_left
      (scale_anti (show N+j ≤ j+(N+1) by omega) (show -1-a ≤ 0 by linarith)) (norm_pos ha).le)
    rw [← mul_sum, ← mul_sum] at h
    calc
      _ = normConst a * ∑ j ∈ range m, scale (j+(N+1)) (-1-a) := by
        simp [f,jump_eq,mul_sum,show -(1+a) = -1-a by ring]
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum ha N m) (norm_pos ha).le
  have he := hs.sum_add_tsum_nat_add (N+1)
  rw [(half_jump_mass ha).tsum_eq] at he
  dsimp [f] at ht
  linarith

lemma small_variance {a : ℝ} (ha : 0<a) (h2 : a<2) (N : ℕ) :
    ∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2 ≤
      normConst a*(1+1/(2-a))*scale N (2-a) := by
  have he (k : ℕ) : jump a (k+1)*((k:ℝ)+1)^2 = normConst a * scale k ((2-a)-1) := by
    rw [jump_eq, sq, ← scale_one, ← mul_assoc, mul_assoc (normConst a),
      ← scale_add, mul_assoc, ← scale_add]; congr 2; ring
  simp_rw [he]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (head_sum (by linarith : 0<2-a) N) (norm_pos ha).le

open Finset OMA.S_mo_369172
noncomputable def killRate (a : ℝ) (N : ℕ) :=
  normConst a * 4^(-(1+a)) * scale N (-a)
lemma killRate_pos {a : ℝ} (ha : 0<a) (N : ℕ) : 0<killRate a N :=
  mul_pos (mul_pos (norm_pos ha) (Real.rpow_pos_of_pos (by norm_num) _)) (scale_pos _ _)

lemma direction_defect {a : ℝ} (ha : 0<a) (N i : ℕ) (hi : i≤2*N) :
    (∑ k ∈ range i, jump a (k+1)) + killRate a N ≤ 1/2 := by
  let p := -(1+a)
  have hp : p≤0 := by dsimp [p]; linarith
  have bound (k : ℕ) (hk : k ∈ range (N+1)) :
      normConst a * ((4:ℝ)^p * scale N p) ≤ jump a (i+k+1) := by
    rw [jump_eq]
    apply mul_le_mul_of_nonneg_left _ (norm_pos ha).le
    dsimp [scale]
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
    exact_mod_cast (by simp_all; omega : i+k+1 ≤ 4*(N+1))
  have hh := sum_le_sum bound
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  have he : ((N:ℝ)+1)*scale N p = scale N (-a) := by rw [← scale_one, ← scale_add]; congr 1; dsimp [p]; ring
  have hlo : killRate a N ≤ ∑ k ∈ range (N+1), jump a (i+k+1) := by
    dsimp [killRate]; rw [← he]; dsimp [p] at *; linarith
  have hsum := (half_jump_mass ha).summable.sum_le_tsum (range (i+(N+1))) (fun k _ => jump_nn ha _)
  rw [(half_jump_mass ha).tsum_eq, sum_range_add] at hsum
  linarith

lemma row_defect {a : ℝ} (ha : 0<a) (N i : ℕ) (hi : i≤2*N) :
    ∑ j ∈ range (2*N+1), jump a (Nat.dist i j) ≤ 1-killRate a N := by
  have h := row_split a N i hi (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  linarith [direction_defect ha N i hi, direction_defect ha N (2*N-i) (Nat.sub_le ..), killRate_pos ha N]

noncomputable def liveMass (a : ℝ) (N t : ℕ) := ∑ j ∈ range (2*N+1), live a N t j
lemma liveMass_zero (a : ℝ) (N : ℕ) : liveMass a N 0=1 := by
  simp [liveMass,live,show N < 2*N+1 by omega]
lemma mass_succ_le {a : ℝ} (ha : 0<a) (N t : ℕ) :
    liveMass a N (t+1) ≤ liveMass a N t*(1-killRate a N) := by
  have ht : liveMass a N (t+1) = ∑ i ∈ range (2*N+1), live a N t i * ∑ j ∈ range (2*N+1), jump a (Nat.dist i j) := by
    dsimp [liveMass]; simp_rw [mul_sum]; rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    simp [live,show j≤2*N by simpa using hj]
  rw [ht,liveMass,sum_mul]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (row_defect ha N i (by simpa using hi)) (live_nn ha N t i))

lemma survival {a : ℝ} (ha : 0<a) (N : ℕ) :
    0 ≤ 1-killRate a N ∧ ∀ t, liveMass a N t ≤ (1-killRate a N)^t := by
  have hr := (sum_nonneg (s := range (2*N+1)) (fun j _ => jump_nn ha (Nat.dist N j))).trans (row_defect ha N N (by omega))
  refine ⟨hr, fun t => ?_⟩
  induction t with
  | zero => rw [liveMass_zero, pow_zero]
  | succ t ih => rw [pow_succ]; exact (mass_succ_le ha N t).trans (mul_le_mul_of_nonneg_right ih hr)

lemma summable_liveMass {a : ℝ} (ha : 0<a) (N : ℕ) : Summable (liveMass a N) :=
  (summable_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N])).of_nonneg_of_le
    (fun t => sum_nonneg (fun j _ => live_nn ha N t j)) (survival ha N).2

lemma summable_live {a : ℝ} (ha : 0<a) (N j : ℕ) (hj : j≤2*N) :
    Summable (fun t => live a N t j) :=
  (summable_liveMass ha N).of_nonneg_of_le (fun t => live_nn ha N t j)
    (fun t => single_le_sum (fun i _ => live_nn ha N t i) (show j ∈ range (2*N+1) by simpa using hj))

lemma total_upper {a : ℝ} (ha : 0<a) (N : ℕ) :
    ∑ j ∈ range (2*N+1), green a N j ≤ (normConst a * 4^(-(1+a)))⁻¹ * scale N a := by
  have he : ∑ j ∈ range (2*N+1), green a N j = ∑' t, liveMass a N t := by
    unfold green liveMass
    rw [Summable.tsum_finsetSum]
    intro j hj
    exact summable_live ha N j (by simpa using hj)
  rw [he]
  have hh := (summable_liveMass ha N).tsum_le_tsum (survival ha N).2
    (summable_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N]))
  rw [tsum_geometric_of_lt_one (survival ha N).1 (by linarith [killRate_pos ha N])] at hh
  rw [sub_sub_cancel] at hh
  refine hh.trans_eq ?_
  dsimp [killRate,scale]
  rw [Real.rpow_neg (by positivity : 0 ≤ (N:ℝ)+1) a, mul_inv_rev, inv_inv, mul_comm]

lemma green_equation {a : ℝ} (ha : 0<a) (N j : ℕ) (hj : j≤2*N) :
    green a N j = (if j=N then 1 else 0) +
      ∑ i ∈ range (2*N+1), green a N i * jump a (Nat.dist i j) := by
  have h := (summable_live ha N j hj).tsum_eq_zero_add
  rw [green,h]
  simp only [live,hj,if_true]
  rw [Summable.tsum_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro i hi
    exact ((summable_live ha N i (by simpa using hi)).hasSum.mul_right _).tsum_eq
  · intro i hi
    exact (summable_live ha N i (by simpa using hi)).mul_right _

open Finset OMA.S_mo_369172

noncomputable def parabola (N : ℕ) (x : ℝ) := (x+1)*(2*(N:ℝ)+1-x)
lemma para_center (N : ℕ) : parabola N N = ((N:ℝ)+1)^2 := by unfold parabola; ring
lemma para_upper (N : ℕ) (x : ℝ) : parabola N x ≤ ((N:ℝ)+1)^2 := by
  unfold parabola; nlinarith [sq_nonneg (x-N)]
lemma para_nn (N i : ℕ) (hi : i ≤ 2*N) : 0 ≤ parabola N i := by
  unfold parabola
  apply mul_nonneg (by positivity)
  have h : (i:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hi
  linarith
lemma para_pair (N : ℕ) (x h : ℝ) :
    parabola N (x-h) + parabola N (x+h) = 2*parabola N x - 2*h^2 := by
  unfold parabola; ring

lemma sum_peak (f : ℕ → ℝ) (k m : ℕ) (pos : ∀ i < k, 0 ≤ f i) (neg : ∀ i, k ≤ i → f i ≤ 0) :
    ∑ i ∈ range m, f i ≤ ∑ i ∈ range k, f i := by
  by_cases h : m ≤ k
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i hi _ => pos i (mem_range.1 hi)
  · have hh := sum_range_add_sum_Ico f (show k ≤ m by omega)
    have hn := sum_nonpos (s:= Ico k m) (fun i hi => neg i (mem_Ico.1 hi).1)
    linarith

lemma quadratic_row {a : ℝ} (ha : 0 < a) (N i : ℕ) (hi : i ≤ 2*N) :
    2*(∑ k ∈ range (N+1), jump a (k+1))*parabola N i -
    2*(∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2) ≤ ∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*parabola N j := by
  let f := fun k : ℕ => jump a (k+1)*parabola N ((i:ℝ)-((k:ℝ)+1))
  let g := fun k : ℕ => jump a (k+1)*parabola N ((i:ℝ)+((k:ℝ)+1))
  have hl (k : ℕ) (hk : k < i) : parabola N ((i:ℝ)-((k:ℝ)+1)) = parabola N (i-(k+1):ℕ) := by
    rw [Nat.cast_sub (by omega : k+1 ≤ i)]; push_cast; rfl
  have hr (k : ℕ) : parabola N ((i:ℝ)+((k:ℝ)+1)) = parabola N (i+(k+1):ℕ) := by
    push_cast; rfl
  have hf := sum_peak f i (N+1)
    (fun k hk => by dsimp [f]; rw [hl k hk]; exact mul_nonneg (jump_nn ha _) (para_nn _ _ (by omega)))
    (fun k hk => by dsimp [f,parabola]; apply mul_nonpos_of_nonneg_of_nonpos (jump_nn ha _)
                    have h : (i:ℝ) ≤ k := by exact_mod_cast hk
                    apply mul_nonpos_of_nonpos_of_nonneg <;> linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hg := sum_peak g (2*N-i) (N+1)
    (fun k hk => by dsimp [g]; rw [hr]; exact mul_nonneg (jump_nn ha _) (para_nn _ _ (by omega)))
    (fun k hk => by dsimp [g,parabola]; apply mul_nonpos_of_nonneg_of_nonpos (jump_nn ha _)
                    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
                    have h : 2*(N:ℝ) ≤ (i:ℝ)+k := by exact_mod_cast (show 2*N ≤ i+k by omega)
                    linarith)
  rw [row_split a N i hi]
  have he : ∑ k ∈ range i, f k = ∑ k ∈ range i, jump a (k+1)*parabola N (i-(k+1):ℕ) := by
    apply sum_congr rfl; intro k hk; dsimp [f]; rw [hl k (mem_range.1 hk)]
  rw [he] at hf
  simp only [g,hr] at hg
  have heq : ∑ k ∈ range (N+1), (f k+g k) =
      2*(∑ k ∈ range (N+1), jump a (k+1))*parabola N i -
      2*(∑ k ∈ range (N+1), jump a (k+1)*((k:ℝ)+1)^2) := by
    calc
      _ = ∑ k ∈ range (N+1), (jump a (k+1)*(2*parabola N i)-2*(jump a (k+1)*((k:ℝ)+1)^2)) := by
        apply sum_congr rfl
        intro k _; dsimp [f,g]; rw [← mul_add,para_pair]; ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul,← mul_sum]; ring
  rw [← heq,sum_add_distrib]
  exact add_le_add hf (by simpa only [g,hr] using hg)

noncomputable def momentConst (a : ℝ) :=
  2*normConst a*((1+1/a)+(1+1/(2-a)))
lemma momentConst_pos {a : ℝ} (ha : 0 < a) (h2 : a < 2) : 0 < momentConst a := by
  have := norm_pos ha
  have : 0 < 2-a := by linarith
  dsimp [momentConst]; positivity

lemma barrier_defect {a : ℝ} (ha : 0 < a) (h2 : a < 2) (N i : ℕ) (hi : i ≤ 2*N) :
    parabola N i-∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*parabola N j ≤ momentConst a * scale N (2-a) := by
  have hrow := quadratic_row ha N i hi
  have ht := mul_le_mul_of_nonneg_right (tail_mass ha N) (para_nn N i hi)
  have hp := mul_le_mul_of_nonneg_left (para_upper N i)
      (show 0 ≤ 2*normConst a*(1+1/a)*scale N (-a) by have := norm_pos ha; dsimp [scale]; positivity)
  have he : scale N (-a)*((N:ℝ)+1)^2 = scale N (2-a) := by
    rw [sq, ← scale_one, ← mul_assoc, ← scale_add, ← scale_add]; congr 1; ring
  have hv := small_variance ha h2 N
  calc
    _ ≤ (2*normConst a*(1+1/a))*(scale N (-a)*((N:ℝ)+1)^2) +
             2*(normConst a*(1+1/(2-a))*scale N (2-a)) := by linarith
    _ = _ := by rw [he]; dsimp [momentConst]; ring

lemma occupation_test {a : ℝ} (ha : 0 < a) (N : ℕ) (v : ℕ → ℝ) :
    v N = ∑ i ∈ range (2*N+1), green a N i *
      (v i-∑ j ∈ range (2*N+1), jump a (Nat.dist i j)*v j) := by
  have eq (j : ℕ) (hj : j ∈ range (2*N+1)) :
      green a N j*v j = (if j=N then v j else 0) +
        ∑ i ∈ range (2*N+1), green a N i * (jump a (Nat.dist i j)*v j) := by
    rw [green_equation ha N j (by simpa using hj), add_mul, sum_mul]
    simp only [ite_mul,one_mul,zero_mul,mul_assoc]
  have hs := sum_congr rfl eq
  rw [sum_add_distrib, sum_ite_eq', if_pos (by simp; omega : N ∈ range (2*N+1)), sum_comm] at hs
  simp_rw [mul_sub,mul_sum]
  rw [sum_sub_distrib]
  linarith

lemma total_lower {a : ℝ} (ha : 0 < a) (h2 : a < 2) (N : ℕ) :
    (momentConst a)⁻¹ * scale N a ≤ ∑ j ∈ range (2*N+1), green a N j := by
  have h := sum_le_sum (s:=range (2*N+1)) (fun i hi => mul_le_mul_of_nonneg_left
    (barrier_defect ha h2 N i (by simpa using hi)) (green_nn ha N i))
  rw [← occupation_test ha N (fun i => parabola N i), para_center, ← sum_mul] at h
  have he : scale N a*scale N (2-a) = ((N:ℝ)+1)^2 := by
    rw [← scale_add,show a+(2-a)=2 by ring]; simp [scale]
  rw [← he] at h
  apply (le_of_mul_le_mul_left _ (momentConst_pos ha h2))
  rw [← mul_assoc,mul_inv_cancel₀ (momentConst_pos ha h2).ne',one_mul]
  apply (le_of_mul_le_mul_right _ (scale_pos N (2-a)))
  linarith

open Finset PotentialKernel OMA.S_mo_369172
open scoped ENNReal
noncomputable def kernel (a : ℝ) (i j : ℕ) : Weight := ENNReal.ofReal (jump a (Nat.dist i j))
noncomputable def P (a : ℝ) (k : ℕ) : Weight := ENNReal.ofReal (jump a (k+1))
noncomputable def tail (a : ℝ) (i : ℕ) : Weight := ∑' d, P a (d+i)
noncomputable def halfGreen (a : ℝ) (i j : ℕ) : ℝ := (G (kernel a) i j).toReal

lemma kernel_sym (a : ℝ) (i j : ℕ) : kernel a i j=kernel a j i := by simp [kernel,Nat.dist_comm i j]
lemma kernel_shift (a : ℝ) (m i j : ℕ) : kernel a (i+m) (j+m)=kernel a i j := by
  unfold kernel Nat.dist; congr 2; omega
lemma P_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < P a k := ENNReal.ofReal_pos.2 (jump_pos_size ha k)
lemma P_half {a : ℝ} (ha : 0 < a) : ∑' k, P a k = ENNReal.ofReal (1/2) := by
  unfold P
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => jump_nn ha _) (half_jump_mass ha).summable,
      (half_jump_mass ha).tsum_eq]

lemma leaked (a : ℝ) (ha : 0 < a) (i : ℕ) :
    tail a i + act (kernel a) (fun _ => 1) i = 1 := by
  have hp := (ENNReal.summable (f:=fun k => P a (k+i))).sum_add_tsum_nat_add' (f:=P a) (k:=i)
  change (∑ k ∈ range i, P a k)+tail a i = ∑' k, P a k at hp
  have hrow := (ENNReal.summable (f:=fun k => kernel a i (k+(i+1)))).sum_add_tsum_nat_add' (f:=kernel a i) (k:=i+1)
  have hr (k : ℕ) : kernel a i (k+(i+1))=P a k := by
    unfold kernel P; congr 2; unfold Nat.dist; omega
  simp only [hr] at hrow
  have hl : ∑ k ∈ range (i+1), kernel a i k = ∑ k ∈ range i, P a k := by
    rw [sum_range_succ]
    simp only [kernel,Nat.dist_self,jump,if_true,ENNReal.ofReal_zero,add_zero]
    rw [← sum_range_reflect (fun k => ENNReal.ofReal (if Nat.dist i k=0 then 0 else normConst a*(Nat.dist i k:ℝ)^(-(1+a)))) i]
    apply sum_congr rfl; intro k hk
    have hd : Nat.dist i (i-1-k)=k+1 := by unfold Nat.dist; have := mem_range.1 hk; omega
    rw [hd]; rfl
  rw [hl] at hrow
  simp only [act,mul_one,←hrow]
  rw [← add_assoc,add_comm (tail a i),hp,P_half ha]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
lemma bounded_flux {a : ℝ} (ha : 0 < a) (x : ℕ) :
    (∑' j, G (kernel a) x j*tail a j) ≤ 1 := by
  rw [← potential_green]
  exact potential_le _ _ (fun _ => 1) (fun i => (leaked a ha i).le) x
lemma tail_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < tail a j :=
  (P_pos ha (0+j)).trans_le (ENNReal.le_tsum (f:=fun d => P a (d+j)) 0)
lemma green_finite {a : ℝ} (ha : 0 < a) (x j : ℕ) : G (kernel a) x j ≠ ∞ := by
  have h := (ENNReal.le_tsum (f:=fun k => G (kernel a) x k*tail a k) j).trans (bounded_flux ha x)
  intro ht
  rw [ht,ENNReal.top_mul (tail_pos ha j).ne'] at h
  exact (not_le_of_gt ENNReal.one_lt_top) h
lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < halfGreen a 0 0 := by
  apply ENNReal.toReal_pos _ (green_finite ha 0 0)
  have hh := ENNReal.le_tsum (f:=fun n => iterate (kernel a) (atom 0) n 0) 0
  change (1:Weight) ≤ G (kernel a) 0 0 at hh
  exact (lt_of_lt_of_le zero_lt_one hh).ne'
lemma halfGreen_sym (a : ℝ) (x j : ℕ) : halfGreen a x j = halfGreen a j x :=
  congrArg ENNReal.toReal (green_symm (kernel a) (kernel_sym a) x j)

/-- The project forward path recursion agrees with the killed matrix powers. -/
lemma finite_power {a : ℝ} (ha : 0 < a) (N t j : ℕ) :
    iterate (mask (kernel a) (fun k => k≤2*N)) (atom j) t N = ENNReal.ofReal (live a N t j) := by
  let D := fun k => k≤2*N
  induction t generalizing j with
  | zero =>
    change atom j N = _
    by_cases hj : j=N
    · subst j; simp [live,atom]
    · simp [live,atom,hj,Ne.symm hj]
  | succ t ih =>
    rw [power_succ]
    by_cases hj : j≤2*N
    · simp only [live,hj,if_true,mask]
      rw [tsum_eq_sum (s:=range (2*N+1)) (fun i hi => by
        rw [power_outside (kernel a) (fun k => k≤2*N) (x:=N) (by omega) (by simpa using hi) t,zero_mul])]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (live_nn ha N t i) (jump_nn ha _))]
      apply sum_congr rfl
      intro i _
      rw [ih,ENNReal.ofReal_mul (live_nn ha N t i)]; rfl
    · simp [live,mask,hj]
lemma finite_green {a : ℝ} (ha : 0 < a) (N j : ℕ) (hj : j≤2*N) :
    G (mask (kernel a) (fun k => k≤2*N)) N j = ENNReal.ofReal (green a N j) := by
  simp only [G,potential,finite_power ha,green, ENNReal.ofReal_tsum_of_nonneg (fun t => live_nn ha N t j) (summable_live ha N j hj)]

open Finset PotentialKernel OMA.S_mo_369172
open scoped ENNReal
lemma live_reflect (a : ℝ) (N t j : ℕ) (hj : j ≤ 2*N) :
    live a N t (2*N-j) = live a N t j := by
  induction t generalizing j with
  | zero => simp only [live]; have h : 2*N-j=N ↔ j=N := by omega
            simp only [h]
  | succ t ih =>
    simp only [live,hj,Nat.sub_le,if_true]
    rw [← sum_range_reflect (fun i => live a N t i * jump a (Nat.dist i (2*N-j))) (2*N+1)]
    apply sum_congr rfl
    intro i hi
    have hi' : i≤2*N := by simpa using hi
    simp only [Nat.add_sub_cancel, ih i hi']
    have hd : Nat.dist (2*N-i) (2*N-j) = Nat.dist i j := by unfold Nat.dist; omega
    rw [hd]
lemma green_reflect (a : ℝ) (N j : ℕ) (hj : j≤2*N) : green a N (2*N-j) = green a N j :=
  tsum_congr (fun t => live_reflect a N t j hj)
lemma reflected_mass (a : ℝ) (N d : ℕ) :
    ∑ j ∈ range (2*N+1), green a N j * jump a (2*N-j+d+1) = exitMass a N d := by
  rw [← sum_range_reflect _ (2*N+1)]
  apply sum_congr rfl
  intro j hj
  have hj' : j≤2*N := by simpa using hj
  simp only [Nat.add_sub_cancel,green_reflect a N j hj',show 2*N-(2*N-j)=j by omega]

lemma exit_half {a : ℝ} (ha : 0 < a) (N : ℕ) : HasSum (exitMass a N) (1/2:ℝ) := by
  let tailR := fun j : ℕ => ∑' d, jump a (j+d+1)
  have ts (j : ℕ) : HasSum (fun d => jump a (j+d+1)) (tailR j) := by
    apply Summable.hasSum
    simpa only [Nat.add_comm j] using (summable_nat_add_iff (f:=fun k => jump a (k+1)) j).2 (half_jump_mass ha).summable
  have he (j : ℕ) : (∑ k ∈ range j, jump a (k+1)) + tailR j = 1/2 := by
    simpa [tailR,Nat.add_comm j] using ((half_jump_mass ha).summable.sum_add_tsum_nat_add j).trans (half_jump_mass ha).tsum_eq
  have hrow (j : ℕ) (hj : j≤2*N) :
      1 - (∑ i ∈ range (2*N+1), jump a (Nat.dist j i)) = tailR j+tailR (2*N-j) := by
    have h := row_split a N j hj (fun _ => 1)
    simp only [mul_one] at h
    linarith [he j,he (2*N-j)]
  have occ := occupation_test ha N (fun _ => 1)
  simp only [mul_one] at occ
  have hs : 1 = (∑ i ∈ range (2*N+1), green a N i * tailR i) +
     ∑ i ∈ range (2*N+1), green a N i * tailR (2*N-i) := by
    rw [← sum_add_distrib]
    refine occ.trans (sum_congr rfl ?_)
    intro i hi; rw [hrow i (by simpa using hi),mul_add]
  have leftH := hasSum_sum (s:=range (2*N+1)) (fun j _ => (ts j).mul_left (green a N j))
  have rightH := hasSum_sum (s:=range (2*N+1)) (fun j _ => (ts (2*N-j)).mul_left (green a N j))
  change HasSum (exitMass a N) _ at leftH
  simp_rw [reflected_mass] at rightH
  have heq := leftH.unique rightH
  have hhalf : (∑ i ∈ range (2*N+1), green a N i*tailR i)=1/2 := by linarith
  rwa [hhalf] at leftH

lemma finite_flux {a : ℝ} (ha : 0 < a) (N d : ℕ) :
    flux (kernel a) (fun k => k ≤ 2*N) N (2*N+1+d) = ENNReal.ofReal (exitMass a N d) := by
  unfold flux
  rw [tsum_eq_sum (s:=range (2*N+1)) (fun k hk => by
    rw [green_outside (kernel a) (fun i => i≤2*N) (x:=N) (by omega) (by simpa using hk),zero_mul])]
  rw [← reflected_mass,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (green_nn ha N i) (jump_nn ha _))]
  apply sum_congr rfl
  intro i hi
  have hi' : i≤2*N := by simpa using hi
  have hd : Nat.dist i (2*N+1+d)=2*N-i+d+1 := by unfold Nat.dist; omega
  rw [finite_green ha _ _ hi',ENNReal.ofReal_mul (green_nn ha N i)]
  simp [kernel,hd]

lemma finite_sweep {a : ℝ} (ha : 0 < a) (N j : ℕ) (hj : j≤2*N) :
    HasSum (fun d => exitMass a N d * halfGreen a (2*N+1+d) j)
      (halfGreen a N j - green a N j) := by
  let f := fun d => ENNReal.ofReal (exitMass a N d) * G (kernel a) (2*N+1+d) j
  have hh : G (kernel a) N j = ENNReal.ofReal (green a N j) + ∑' d, f d := by
    have sw := green_sweep (kernel a) (fun k => k ≤ 2*N) N j
    rw [finite_green ha N j hj] at sw
    rw [sw]; congr 1
    rw [remove_initial (2*N+1) _ (fun k hk => by simp [show k≤2*N by omega])]
    apply tsum_congr
    intro d
    rw [if_neg (by omega),Nat.add_comm d,finite_flux ha]
  have hfin : (∑' d, f d) ≠ ∞ := by
    intro h; rw [h,add_top] at hh; exact green_finite ha N j hh
  have h := (ENNReal.summable_toReal hfin).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun d => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (green_finite ha _ j))] at h
  have ht := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,ENNReal.toReal_ofReal (green_nn ha N j)] at ht
  have he : (∑' d, f d).toReal = halfGreen a N j-green a N j := by dsimp [halfGreen]; linarith
  rw [he] at h
  simpa only [f,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exit_nn ha N _),halfGreen] using h

open Finset PotentialKernel OMA.S_mo_369172
open scoped ENNReal
noncomputable def downE (a : ℝ) (k : ℕ) : Weight :=
  ∑' j, G (kernel a) 0 j * P a (j+k)
noncomputable def down (a : ℝ) (k : ℕ) : ℝ := (downE a k).toReal
noncomputable def renewal (a : ℝ) (k : ℕ) := halfGreen a 0 k/Real.sqrt (halfGreen a 0 0)

lemma down_subprob {a : ℝ} (ha : 0 < a) : (∑' k, downE a k) ≤ 1 := by
  unfold downE
  rw [ENNReal.tsum_comm]
  simpa [tail, Nat.add_comm,ENNReal.tsum_mul_left] using bounded_flux ha 0
lemma down_finite {a : ℝ} (ha : 0 < a) (k : ℕ) : downE a k ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum k).trans (down_subprob ha))
lemma down_summable {a : ℝ} (ha : 0 < a) : Summable (down a) :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (down_subprob ha))
lemma down_mass {a : ℝ} (ha : 0 < a) : (∑' k, down a k) ≤ 1 := by
  simp only [down,← ENNReal.tsum_toReal_eq (down_finite ha)]
  simpa using (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (down_subprob ha)) ENNReal.one_ne_top).2 (down_subprob ha)
lemma down_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < down a k := by
  apply ENNReal.toReal_pos _ (down_finite ha _)
  have hb := base_pos ha
  have hg : G (kernel a) 0 0 ≠ 0 := by intro h; simp [halfGreen,h] at hb
  have h := ENNReal.le_tsum (f:=fun j => G (kernel a) 0 j * P a (j+k)) 0
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hg (P_pos ha _).ne')) h).ne'
lemma renewal_nn {a : ℝ} (_ha : 0 < a) (k : ℕ) : 0 ≤ renewal a k :=
  div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

lemma descending_flux (a : ℝ) (m z : ℕ) (hz : z < m) :
    flux (kernel a) (fun i => m ≤ i) m z = downE a (m-1-z) := by
  unfold flux downE
  rw [remove_initial m _ (fun i hi => by rw [green_outside _ _ (le_refl m) (not_le.2 hi),zero_mul])]
  apply tsum_congr
  intro i
  have h := green_move (kernel a) (kernel_shift a) m 0 i
  rw [Nat.zero_add] at h
  have hd : Nat.dist (i+m) z = i+(m-1-z)+1 := by unfold Nat.dist; omega
  rw [h]
  simp [kernel,P,hd]
lemma remove_lower (a : ℝ) (m x y : ℕ) :
    G (kernel a) x y = G (mask (kernel a) (fun i => m ≤ i)) x y +
      ∑ z ∈ range m, flux (kernel a) (fun i => m ≤ i) x z * G (kernel a) z y := by
  rw [green_sweep (kernel a) (fun i => m ≤ i) x y]
  congr 1
  rw [tsum_eq_sum (s:=range m) (fun z hz => by simp [show m ≤ z by simpa using hz])]
  apply sum_congr rfl; intro z hz; simp [not_le.2 (mem_range.1 hz)]
lemma renewal_equation {a : ℝ} (ha : 0 < a) (n : ℕ) :
    renewal a (n+1) = ∑ k ∈ range (n+1), down a k * renewal a (n-k) := by
  have he := remove_lower a (n+1) (n+1) 0
  rw [green_outside _ _ (le_refl _) (by omega : ¬ n+1 ≤ 0),zero_add] at he
  have he' : G (kernel a) (n+1) 0 = ∑ z ∈ range (n+1), downE a (n-z)*G (kernel a) z 0 := by
    refine he.trans (sum_congr rfl ?_)
    intro z hz; rw [descending_flux a _ _ (mem_range.1 hz),Nat.add_sub_cancel]
  have ht := congrArg ENNReal.toReal he'
  rw [ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (down_finite ha _) (green_finite ha _ _))] at ht
  have hr : halfGreen a 0 (n+1) = ∑ z ∈ range (n+1), down a (n-z)*halfGreen a 0 z := by
    rw [halfGreen_sym a 0]
    refine ht.trans (sum_congr rfl ?_)
    intro z _; rw [ENNReal.toReal_mul,halfGreen_sym a 0 z]; rfl
  unfold renewal
  rw [hr,Finset.sum_div,← sum_range_reflect (fun k => down a k * (halfGreen a 0 (n-k) / Real.sqrt (halfGreen a 0 0))) (n+1)]
  apply sum_congr rfl
  intro z hz
  have hz' : z≤n := by simpa using hz
  rw [Nat.add_sub_cancel,show n-(n-z)=z by omega]; ring

lemma step_factor {a : ℝ} (ha : 0 < a) (x y : ℕ) :
    halfGreen a (x+1) (y+1) = halfGreen a x y+renewal a (x+1)*renewal a (y+1) := by
  let A := flux (kernel a) (fun i => 1 ≤ i) (x+1) 0
  have h0 := remove_lower a 1 (x+1) 0
  rw [green_outside _ _ (by omega : 1 ≤ x+1) (by omega : ¬ 1 ≤ 0),zero_add,sum_range_one] at h0
  change G (kernel a) (x+1) 0 = A*G (kernel a) 0 0 at h0
  have h := remove_lower a 1 (x+1) (y+1)
  rw [green_move _ (kernel_shift a) 1 x y,sum_range_one] at h
  have hg0 : G (kernel a) 0 0 ≠ 0 := by intro h'; have hp := base_pos ha; simp [halfGreen,h'] at hp
  have hA : A ≠ ∞ := by
    intro h'; rw [h',ENNReal.top_mul hg0] at h0; exact green_finite ha _ _ h0
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (green_finite ha _ _) (ENNReal.mul_ne_top hA (green_finite ha _ _)),ENNReal.toReal_mul] at ht
  have ht0 := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_mul] at ht0
  change halfGreen a (x+1) 0=A.toReal*halfGreen a 0 0 at ht0
  change halfGreen a (x+1) (y+1)=halfGreen a x y+A.toReal*halfGreen a 0 (y+1) at ht
  rw [ht,renewal,renewal,halfGreen_sym a 0 (x+1),ht0]
  have hs := Real.sqrt_pos.2 (base_pos ha)
  have he := Real.sq_sqrt (base_pos ha).le
  field_simp; nlinarith [congrArg (fun z : ℝ => A.toReal*halfGreen a 0 (y+1)*z) he]

lemma spitzer_exact {a : ℝ} (ha : 0 < a) (x y : ℕ) :
    halfGreen a x y = half (renewal a) x y := by
  have edge (i : ℕ) : renewal a i * renewal a 0 = halfGreen a 0 i := by
    unfold renewal; have hp := Real.sqrt_pos.2 (base_pos ha)
    have he := Real.sq_sqrt (base_pos ha).le; field_simp; rw [he]
  induction x generalizing y with
  | zero => simp [half,mul_comm (renewal a 0),edge]
  | succ x ih =>
    cases y with
    | zero => simp [half,edge,halfGreen_sym a (x+1) 0]
    | succ y =>
      rw [step_factor ha,ih]
      unfold half
      rw [show min (x+1) (y+1)=min x y+1 by omega,sum_range_succ' (n:=min x y+1)]
      simp [add_comm]

open Finset
/-- A renewal sequence with a positive log-convex survival sequence is
decreasing. This also covers a defective interarrival law. -/
lemma renewal_antitone (u f T : ℕ → ℝ) (hu : 0 ≤ u 0) (h0 : T 0=1)
    (ht : ∀ n, 0 < T n) (diff : ∀ n, T (n+1)=T n-f n)
    (convex : ∀ n, T (n+1)^2 ≤ T n*T (n+2))
    (rec : ∀ n, u (n+1)=∑ k ∈ range (n+1), f k*u (n-k)) : Antitone u := by
  let b := fun k => u k-u (k+1)
  have rec' (n : ℕ) : ∑ k ∈ range (n+1), u k*f (n-k)=u (n+1) := by
    rw [rec, ←sum_range_reflect (fun k => f k*u (n-k)) (n+1)]
    apply sum_congr rfl
    intro k hk; have hk' : k≤n := by simpa using hk
    rw [Nat.add_sub_cancel,show n-(n-k)=k by omega,mul_comm]
  have conserve (n : ℕ) : ∑ k ∈ range (n+1), u k*T (n-k) = u 0 := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [sum_range_succ, Nat.sub_self,h0,mul_one]
      have h : ∑ k ∈ range (n+1), u k*T (n+1-k) =
          ∑ k ∈ range (n+1), (u k*T (n-k)-u k*f (n-k)) := by
        apply sum_congr rfl
        intro k hk
        have hk' : k≤n := by simpa using hk
        rw [show n+1-k=n-k+1 by omega,diff,mul_sub]
      rw [h,sum_sub_distrib,ih,rec']; ring
  have inverse (n : ℕ) : ∑ k ∈ range (n+1), b k*T (n-k) = u 0*T (n+1) := by
    have hs := conserve (n+1)
    rw [sum_range_succ'] at hs
    simp only [Nat.add_sub_add_right,Nat.sub_zero] at hs
    simp only [b,sub_mul,sum_sub_distrib,conserve]
    linarith
  have ratio : Monotone (fun k => T (k+1)/T k) := by
    apply monotone_nat_of_le_succ
    intro k; apply (div_le_div_iff₀ (ht k) (ht (k+1))).2
    nlinarith [convex k]
  have pos (n : ℕ) : 0 ≤ b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => have h : b 0 = u 0*T 1 := by simpa [h0] using inverse 0
                rw [h]; exact mul_nonneg hu (ht _).le
      | succ n =>
        have hh := inverse (n+1)
        rw [sum_range_succ,Nat.sub_self,h0,mul_one] at hh
        let r := T (n+2)/T (n+1)
        have he : r*T (n+1)=T (n+2) := div_mul_cancel₀ _ (ht _).ne'
        have term (k : ℕ) (hk : k ∈ range (n+1)) :
            b k*T (n+1-k) ≤ r*(b k*T (n-k)) := by
          have hk' : k≤n := by simpa using hk
          have hr := ratio (show n-k ≤ n+1 by omega)
          change T (n-k+1)/T (n-k) ≤ r at hr
          have hl := (div_le_iff₀ (ht _)).1 hr
          rw [show n+1-k=n-k+1 by omega]
          exact (mul_le_mul_of_nonneg_left hl (ih k (by omega))).trans_eq (by ring)
        have hs := sum_le_sum term
        rw [← mul_sum, inverse, show r*(u 0*T (n+1))=u 0*T (n+2) by rw [← he]; ring] at hs
        linarith
  exact antitone_nat_of_succ_le (fun i => by have h := pos i; dsimp [b] at h; linarith)

/-- Log-convexity survives a countable sum. This version needs only real
summability and positivity of the sum in the left column. -/
lemma logconvex_sum {A B C : ℕ → ℝ} (sa : Summable A) (sb : Summable B) (sc : Summable C)
    (ap : ∀ i, 0 ≤ A i) (cp : ∀ i, 0 ≤ C i) (localBound : ∀ i, (B i)^2 ≤ A i*C i)
    (Apos : 0 < ∑' i, A i) :
    (∑' i, B i)^2 ≤ (∑' i, A i)*(∑' i, C i) := by
  let t := (∑' i, B i)/(∑' i, A i)
  have hterm (i : ℕ) : 0 ≤ A i*t^2-2*t*B i+C i := by
    by_cases hh : 0 < A i
    · apply le_of_mul_le_mul_left _ hh
      nlinarith [sq_nonneg (A i*t-B i),localBound i]
    · have he : A i=0 := by linarith [ap i]
      have hc := localBound i
      rw [he,zero_mul] at hc
      have hz : B i=0 := by exact sq_eq_zero_iff.1 (le_antisymm hc (sq_nonneg _))
      simp [he,hz,cp i]
  have hh : 0 ≤ ∑' i, (A i*t^2-2*t*B i+C i) := tsum_nonneg hterm
  rw [Summable.tsum_add ((sa.mul_right _).sub (sb.mul_left _)) sc,
      Summable.tsum_sub (sa.mul_right _) (sb.mul_left _),sa.tsum_mul_right,sb.tsum_mul_left] at hh
  have he : (∑' i,A i)*t=∑' i,B i := by dsimp [t]; field_simp
  rw [← he] at hh ⊢
  nlinarith [mul_nonneg Apos.le hh]

open Finset PotentialKernel OMA.S_mo_369172
open scoped ENNReal

lemma jump_logconvex {a : ℝ} (ha : 0 < a) (k : ℕ) :
    jump a (k+1+1)^2 ≤ jump a (k+1)*jump a (k+2+1) := by
  let p := -(1+a)
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have h : scale (k+1) p * scale (k+1) p ≤ scale k p * scale (k+2) p := by
    simp only [scale,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp
    nlinarith
  simp only [jump_eq]
  change (normConst a * scale (k+1) p)^2 ≤ normConst a*scale k p*(normConst a*scale (k+2) p)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (normConst a))]

lemma down_rep {a : ℝ} (ha : 0 < a) (k : ℕ) :
    HasSum (fun j => halfGreen a 0 j*jump a (j+k+1)) (down a k) := by
  have hh := (ENNReal.summable_toReal (down_finite ha k)).hasSum
  change HasSum (fun j => (G (kernel a) 0 j*P a (j+k)).toReal) _ at hh
  have fin (j : ℕ) : G (kernel a) 0 j * P a (j+k) ≠ ∞ := ENNReal.mul_ne_top (green_finite ha _ _) ENNReal.ofReal_ne_top
  rw [← ENNReal.tsum_toReal_eq fin] at hh
  simpa only [halfGreen,P, ENNReal.toReal_mul,ENNReal.toReal_ofReal (jump_nn ha _),down,downE] using hh

lemma down_logconvex {a : ℝ} (ha : 0 < a) (n : ℕ) : down a (n+1)^2 ≤ down a n*down a (n+2) := by
  let w := halfGreen a 0
  let f := fun k j => w j*jump a (j+k+1)
  have hs (k : ℕ) : HasSum (f k) (down a k) := down_rep ha k
  have hh (j : ℕ) : (f (n+1) j)^2 ≤ f n j*f (n+2) j := by
    have h := jump_logconvex ha (j+n)
    dsimp [f]
    simp only [← Nat.add_assoc]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (w j))]
  have hn (k j : ℕ) : 0≤f k j := mul_nonneg ENNReal.toReal_nonneg (jump_nn ha _)
  have h := logconvex_sum (hs n).summable (hs (n+1)).summable (hs (n+2)).summable
    (hn n) (hn (n+2)) hh (by rw [(hs n).tsum_eq]; exact down_pos ha n)
  simpa only [(hs n).tsum_eq,(hs (n+1)).tsum_eq,(hs (n+2)).tsum_eq] using h

lemma antitone_ladder {a : ℝ} (ha : 0 < a) : Antitone (renewal a) := by
  let f := down a
  let Q := fun n : ℕ => ∑' j, f (j+n)
  let D := 1-∑' j, f j
  let T := fun n => D+Q n
  have fs (n : ℕ) : Summable (fun j => f (j+n)) := (summable_nat_add_iff n).2 (down_summable ha)
  have hD : 0≤D := by dsimp [D,f]; linarith [down_mass ha]
  have hQ (n : ℕ) : 0 < Q n := (fs n).tsum_pos (fun j => (down_pos ha _).le) 0 (down_pos ha _)
  have Qstep (n : ℕ) : Q n = f n+Q (n+1) := by
    have h := (fs n).tsum_eq_zero_add
    simpa only [Q,Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 n] using h
  have Qconv (n : ℕ) : (Q (n+1))^2 ≤ Q n*Q (n+2) := by
    apply logconvex_sum (fs n) (fs (n+1)) (fs (n+2)) (fun j => (down_pos ha _).le)
      (fun j => (down_pos ha _).le) _ (hQ n)
    intro j; simpa only [f,← Nat.add_assoc] using down_logconvex ha (j+n)
  apply renewal_antitone (renewal a) f T (renewal_nn ha 0) _ _ _ _ (renewal_equation ha)
  · dsimp [T,D,Q]; simp
  · exact fun n => add_pos_of_nonneg_of_pos hD (hQ n)
  · intro n; dsimp [T]; linarith [Qstep n]
  · intro n
    have hq := Qconv n
    have ham : 2*Q (n+1) ≤ Q n+Q (n+2) := by
      apply (sq_le_sq₀ (mul_nonneg (by norm_num) (hQ _).le) (add_nonneg (hQ _).le (hQ _).le)).1
      nlinarith [sq_nonneg (Q n-Q (n+2))]
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_left ham hD]

open Finset
noncomputable def renewalSum (u : ℕ → ℝ) (N : ℕ) := ∑ j ∈ range (N+1), u j
lemma prefix_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0≤u j) (N : ℕ) : 0 ≤ renewalSum u N :=
  sum_nonneg (fun j _ => hu j)

lemma prefix_double {u : ℕ → ℝ} (hu : ∀ j, 0≤u j) (anti : Antitone u) (N : ℕ) :
    renewalSum u (2*N) ≤ 2*renewalSum u N := by
  have h := sum_le_sum (s := range (N+1)) (fun j _ => anti (show j ≤ N+1+j by omega))
  have hsub : range (2*N+1) ⊆ range ((N+1)+(N+1)) := range_mono (by omega)
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hu j)
  rw [sum_range_add u (N+1) (N+1)] at hle
  dsimp [renewalSum]; linarith

lemma triangle_identity (u : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), half u N j = ∑ i ∈ range (N+1), u i * renewalSum u i := by
  have hr (j : ℕ) : half u N j = ∑ k ∈ range (N+1),
      u (N-k)*(if k≤j then u (j-k) else 0) := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    have he : (range (N+1)).filter (fun k => k≤j) = range (min N j+1) := by ext k; simp
    rw [he]; rfl
  simp_rw [hr]
  rw [sum_comm, ← prefix_reflect (fun i => u i * renewalSum u i) N]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sum, ← sum_filter]
  have hk' : k≤N := by simpa using hk
  have he : (range (N+1)).filter (fun j => k ≤ j) = Ico k (N+1) := by ext; simp; tauto
  rw [he, sum_Ico_eq_sum_range, show N+1-k = N-k+1 by omega]
  simp [renewalSum]

lemma triangle_lower (u : ℕ → ℝ) (N : ℕ) :
    (renewalSum u N)^2 ≤ 2 * ∑ i ∈ range (N+1), u i * renewalSum u i := by
  induction N with
  | zero => simp [renewalSum]; nlinarith [sq_nonneg (u 0)]
  | succ n ih =>
    rw [sum_range_succ]
    have he : renewalSum u (n+1) = renewalSum u n+u (n+1) := sum_range_succ ..
    rw [he]
    nlinarith [sq_nonneg (u (n+1))]

lemma time_compare {u g : ℕ → ℝ} (hu : ∀ i,0 ≤ u i) (anti : Antitone u)
    (hg : ∀ i,0≤g i) (N : ℕ)
    (hi : ∀ j < 2*N+1, g j ≤ half u N j)
    (lo : ∀ j ≤ N, half u N j/2 ≤ g j) :
    (renewalSum u N)^2 ≤ 4*∑ j ∈ range (2*N+1), g j ∧
    (∑ j ∈ range (2*N+1), g j) ≤ 2*(renewalSum u N)^2 := by
  constructor
  · have hh := sum_le_sum (s := range (N+1)) (fun j hj => lo j (by simpa using hj))
    rw [← sum_div, triangle_identity] at hh
    have hsub : range (N+1) ⊆ range (2*N+1) := range_mono (by omega)
    have he := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg j)
    linarith [triangle_lower u N]
  · have hh := (sum_le_sum (s := range (2*N+1)) (fun j hj => hi j (by simpa using hj))).trans
                  (half_total hu N (2*N+1))
    change _ ≤ renewalSum u N * renewalSum u (2*N) at hh
    nlinarith [mul_le_mul_of_nonneg_left (prefix_double hu anti N) (prefix_nonneg hu N)]

lemma square_scale (n : ℕ) (b : ℝ) : scale n (2*b) = (scale n b)^2 := by
  rw [two_mul, scale_add, sq]

lemma cumulative_growth {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (b : ℝ)
    {A B : ℝ} (ha : 0<A) (hb : 0<B)
    (squares : ∀ n, A*scale n (2*b) ≤ 2*(renewalSum u n)^2 ∧
                     (renewalSum u n)^2 ≤ 4*(B*scale n (2*b))) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n, c*scale n b ≤ renewalSum u n ∧ renewalSum u n ≤ C*scale n b := by
  let c := Real.sqrt (A/2)
  let C := 2*Real.sqrt B
  have hc : 0<c := Real.sqrt_pos.2 (by positivity)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨c,C,hc,hC,fun n => ?_⟩
  have hs := squares n
  rw [square_scale] at hs
  have h1 : c^2 = A/2 := Real.sq_sqrt (by positivity)
  have h2 : C^2 = 4*B := by dsimp [C]; rw [mul_pow, Real.sq_sqrt hb.le]; ring
  constructor
  · apply (sq_le_sq₀ (mul_nonneg hc.le (scale_pos _ _).le) (prefix_nonneg hu n)).1
    rw [mul_pow,h1]; linarith [hs.1]
  · apply (sq_le_sq₀ (prefix_nonneg hu n) (mul_nonneg hC.le (scale_pos _ _).le)).1
    rw [mul_pow,h2]; linarith [hs.2]

/-- A monotone density estimate at a fixed dilation; only two-sided
power bounds on the cumulative mass are needed. -/
lemma local_growth {u : ℕ → ℝ} (anti : Antitone u) {b c C : ℝ} (hb : 0<b)
    (hc : 0<c) (hC : 0<C) (cum : ∀ n, c*scale n b ≤ renewalSum u n ∧ renewalSum u n ≤ C*scale n b) :
    ∃ L : ℝ, 0<L ∧ ∀ n, L*scale n (b-1) ≤ u n ∧ u n ≤ C*scale n (b-1) := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*C/c)^(b⁻¹))
  have hKpos : 0<(K:ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans hK
  have hpow : 2*C ≤ c*((K:ℝ)+1)^b := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (show 0≤2*C/c by positivity) _) (show (2*C/c)^(b⁻¹) ≤ (K:ℝ)+1 by linarith) hb.le
    rw [Real.rpow_inv_rpow (by positivity) hb.ne'] at h
    exact (div_le_iff₀ hc).1 h |>.trans_eq (mul_comm ..)
  refine ⟨C/(K:ℝ), by positivity, fun n => ?_⟩
  let M := n+K*(n+1)
  have hn : 0<(n:ℝ)+1 := by positivity
  have he : ((n:ℝ)+1)*scale n (b-1) = scale n b := by
    rw [← scale_one, ← scale_add]; congr 1; ring
  have hM : scale M b = ((K:ℝ)+1)^b * scale n b := by
    dsimp [M, scale]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    push_cast; congr 1; ring
  have hhigh := (cum M).1
  rw [hM] at hhigh
  have hlow : renewalSum u M ≤ C*scale n b+(K:ℝ)*((n:ℝ)+1)*u n := by
    dsimp [renewalSum,M]
    rw [show n+K*(n+1)+1=(n+1)+K*(n+1) by omega, sum_range_add]
    have h := sum_le_sum (s := range (K*(n+1))) (fun i _ => anti (show n ≤ n+1+i by omega))
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    exact add_le_add (cum n).2 h
  have hdisc := mul_le_mul_of_nonneg_right hpow (scale_pos n b).le
  have hlocal : C*scale n b ≤ (K:ℝ)*((n:ℝ)+1)*u n := by nlinarith
  rw [← he] at hlocal
  have hbound := sum_le_sum (s := range (n+1)) (fun i hi => anti (show i≤n by simpa using hi))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hbound
  have hbound' := hbound.trans (cum n).2
  rw [← he] at hbound'
  constructor
  · apply (le_of_mul_le_mul_left _ hn)
    apply (le_of_mul_le_mul_left _ hKpos)
    field_simp at *; nlinarith
  · apply (le_of_mul_le_mul_left _ hn); nlinarith

open Finset OMA.S_mo_369172

def FluctuationInput (a : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ Antitone u ∧ ∀ N : ℕ,
    HasSum (exitMass a N) (1/2:ℝ) ∧ ∀ j, j ≤ 2*N →
      HasSum (fun d => exitMass a N d * half u (2*N+1+d) j)
        (half u N j - green a N j)

def LifetimeInput (a : ℝ) : Prop :=
  ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ N : ℕ,
    A*scale N a ≤ ∑ j ∈ range (2*N+1), green a N j ∧
    (∑ j ∈ range (2*N+1), green a N j) ≤ B*scale N a

theorem walk_transfer (a : ℝ) (ha : 0<a) (h2 : a<2)
    (fluc : FluctuationInput a) (life : LifetimeInput a) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ N d : ℕ,
       c*profile a N d ≤ exitMass a N d ∧ exitMass a N d ≤ C*profile a N d := by
  let b := a/2
  have hb : 0 < b := by dsimp [b]; linarith
  have h1 : b < 1 := by dsimp [b]; linarith
  have hab : 2*b=a := by dsimp [b]; ring
  obtain ⟨u,hu,anti,hf⟩ := fluc
  obtain ⟨A,B,hA,hB,ht⟩ := life
  have hsand (N j : ℕ) (hj : j ≤ 2*N) :=
    wall_sandwich hu anti (exit_nn ha N) (hf N).1 N j ((hf N).2 j hj)
  have sqs (N : ℕ) : A * scale N (2*b) ≤ 2*(renewalSum u N)^2 ∧
      (renewalSum u N)^2 ≤ 4*(B * scale N (2*b)) := by
    have hh := time_compare hu anti (green_nn ha N) N (fun j hj => (hsand N j (by omega)).1)
      (fun j hj => (hsand N j (by omega)).2 hj)
    rw [hab]
    constructor
    · exact (ht N).1.trans hh.2
    · linarith [hh.1, (ht N).2]
  obtain ⟨c,C,hc,hC,hcum⟩ := cumulative_growth hu b hA hB sqs
  obtain ⟨L,hL,hlocal⟩ := local_growth anti hb hc hC hcum
  let lo := L^2/2
  let up := C*2^(1-b)*C
  have hlo : 0<lo := by dsimp [lo]; positivity
  have hup : 0<up := by dsimp [up]; positivity
  let J := normConst a
  have hJ : 0<J := norm_pos ha
  let lower := lo*2^(-1-2*b)/2
  let upper := up*(1+1/b)+B*2^(1+2*b)+B
  have hlow : 0<lower := by dsimp [lower]; positivity
  have hupp : 0<upper := by dsimp [upper]; positivity
  refine ⟨J*lower,J*upper,mul_pos hJ hlow,mul_pos hJ hupp,fun N d => ?_⟩
  have hlwall (j : ℕ) (hj : j≤N) :
      lo*scale N (b-1)*scale j b ≤ green a N j := by
    have hlw := half_lower anti hL (fun k => (hlocal k).1) N j hj
    have hh := (hsand N j (by omega)).2 hj
    dsimp [lo]; linarith
  have huwall (j : ℕ) (hj : 2*j≤N) :
      green a N j ≤ up*scale N (b-1)*scale j b := by
    exact (hsand N j (by omega)).1.trans (half_upper h1 hC hu (fun k => (hlocal k).2)
      (fun k => (hcum k).2) N j hj)
  have hlow' := lower_transfer hb h1 hlo N d (green a N) (green_nn ha N) hlwall
  have hupp' := upper_transfer hb h1 hup hB N d (green a N) (green_nn ha N) huwall (by rw [hab]; exact (ht N).2)
  have hprof : profile a N d = shape b N d := by
    unfold profile shape; rw [hab]; dsimp [b,scale]; split <;> ring_nf
  have hm : exitMass a N d = J*convolution (green a N) b N d := by
    simp only [exitMass, convolution, mul_sum, jump_eq]
    apply sum_congr rfl
    intro j _
    rw [hab, show -1-a = -(1+a) by ring, Nat.add_comm d j]
    dsimp [J]; ring
  rw [hm,hprof,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlow' hJ.le,mul_le_mul_of_nonneg_left hupp' hJ.le⟩
end Overshoot

open Overshoot OMA.S_mo_369172 in
theorem OMA.solution : type_of% @OMA.S_mo_369172.main := by
  intro a ha h2
  apply walk_transfer a ha h2
  · refine ⟨renewal a,renewal_nn ha,antitone_ladder ha,fun N => ⟨exit_half ha N,fun j hj => ?_⟩⟩
    simpa only [← spitzer_exact ha] using finite_sweep ha N j hj
  · refine ⟨(momentConst a)⁻¹,(normConst a*4^(-(1+a)))⁻¹,
      inv_pos.2 (momentConst_pos ha h2),inv_pos.2 (mul_pos (norm_pos ha) (Real.rpow_pos_of_pos (by norm_num) _)),
      fun N => ⟨total_lower ha h2 N,total_upper ha N⟩⟩
