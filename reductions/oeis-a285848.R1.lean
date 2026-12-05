import OMAStatements.S_oeis_a285848

/-!
# Reduction to a one-sided prefix-maximum estimate

The greedy routing identity H1 and interval sieve H2 turn any output far below
twice its index into an excessive prefix maximum at an earlier time. Hence it
suffices to bound the positive excess of the maximum in H3.
-/

open Filter Topology OMA.S_oeis_a285848
namespace OMA.R_oeis_a285848_R1

/-- Every coprime even input that precedes a delayed output consumes a distinct earlier hole. -/
def H1 : Prop :=
  let F := fun (a : ℕ → ℕ) (m : ℕ) => (Finset.Icc 1 m).sup a
  ∀ a, IsA285848 a → ∀ m n, m < n → a n < 2*m →
    2*(((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))).card)+2*m ≤ F a m+1

/-- A uniform lower bound on the number of coprime even inputs in an interval. -/
def H2 : Prop :=
  let W := fun (m : ℕ) => 1+Real.log (2*(m:ℝ))/Real.log 2
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ n y : ℕ, m < n → 0 < y → y < 2*m →
    (n:ℝ)-m ≤ 2*W m*((((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime y)).card):ℝ)+δ*m

/-- The maximal output in a prefix has sublinear excess, with one logarithm of saving. -/
def H3 : Prop :=
  let F := fun (a : ℕ → ℕ) (m : ℕ) => (Finset.Icc 1 m).sup a
  let W := fun (m : ℕ) => 1+Real.log (2*(m:ℝ))/Real.log 2
  ∀ a, IsA285848 a → ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    W m * ((F a m+1-2*m : ℕ):ℝ) ≤ δ*m

theorem values_escape {a : ℕ → ℕ} (hi : ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j) :
    Tendsto a atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Function.Injective.nat_tendsto_atTop
  intro i j h
  have := hi (i+1) (j+1) (by omega) (by omega) h
  omega

theorem assemble (frontier : (ℕ → ℕ) → ℕ → ℕ) (W : ℕ → ℝ)
    (frontier_le : ∀ (a : ℕ → ℕ) n, 0 < n → a n ≤ frontier a n)
    (wge : ∀ {m}, 0 < m → 1 ≤ W m) {a : ℕ → ℕ} (ha : Admissible a)
    (waitBound : ∀ m n, m<n → a n<2*m →
      2*(((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))).card)+2*m ≤ frontier a m+1)
    (supply : ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop, ∀ n y : ℕ,
      m<n → 0<y → y<2*m → (n:ℝ)-m ≤ 2*W m*
        ((((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime y)).card):ℝ)+δ*m)
    (upper : ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop,
      W m * ((frontier a m+1-2*m : ℕ):ℝ) ≤ δ*m) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => 2*(n:ℝ)) := by
  let idx := fun n => a n / 2 + 1
  have ti : Tendsto idx atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(values_escape ha.2.1).eventually_ge_atTop (2*b)] with n hn
    dsimp [idx]; omega
  apply Asymptotics.IsLittleO.of_bound
  intro ε e
  let δ := ε/4
  have dp : 0 < δ := by dsimp [δ]; positivity
  have addBound : ∀ᶠ n : ℕ in atTop, 2 ≤ δ*(n:ℝ) :=
    (Filter.Tendsto.const_mul_atTop dp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 1,upper δ dp,ti.eventually (upper δ dp),
    ti.eventually (supply δ dp),addBound] with n hn hu hU hs hab
  have leF : a n ≤ frontier a n := frontier_le a n hn
  have u : (a n:ℝ)-2*n ≤ δ*n := by
    have h : a n ≤ (frontier a n+1-2*n) + 2*n := by omega
    have hr : (a n:ℝ) ≤ ((frontier a n+1-2*n:ℕ):ℝ)+2*n := by exact_mod_cast h
    have w := mul_le_mul_of_nonneg_right (wge hn)
      (Nat.cast_nonneg (α:=ℝ) (frontier a n+1-2*n))
    linarith
  have l : 2*(n:ℝ)-(a n:ℝ) ≤ 5*δ*n := by
    let m := idx n
    have an : a n < 2*m ∧ 2*m ≤ a n+2 := by dsimp [m,idx]; omega
    by_cases hmn : m<n
    · let C := (((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))).card)
      have hb := waitBound m n hmn an.1
      have cnt : 2*C ≤ frontier a m+1-2*m := by dsimp [C]; omega
      have cntR : 2*(C:ℝ) ≤ ((frontier a m+1-2*m:ℕ):ℝ) := by exact_mod_cast cnt
      have sw := hs n (a n) hmn (ha.1 n hn) an.1
      have wpos := wge (show 0 < m by dsimp [m,idx]; omega)
      have prod := mul_le_mul_of_nonneg_left cntR (show 0 ≤ W m by linarith)
      change (n:ℝ)-m ≤ 2*W m*(C:ℝ)+δ*m at sw
      change W m * _ ≤ δ*m at hU
      have distance : (n:ℝ)-m ≤ 2*δ*m := by linarith
      have comp := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hmn.le) dp.le
      have hmA : 2*(m:ℝ) ≤ (a n:ℝ)+2 := by exact_mod_cast an.2
      linarith
    · have hw : 2*n ≤ a n+2 := by omega
      have hr : 2*(n:ℝ) ≤ (a n:ℝ)+2 := by exact_mod_cast hw
      linarith [mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) n)]
  change ‖(a n:ℝ)-2*(n:ℝ)‖ ≤ ε*‖2*(n:ℝ)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ 2*n by positivity),abs_le]
  dsimp [δ] at *
  constructor <;> nlinarith [mul_nonneg e.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a285848.main := by
  intro h1 h2 h3 a ha
  apply assemble (fun (a : ℕ → ℕ) (m : ℕ) => (Finset.Icc 1 m).sup a) (fun (m : ℕ) => 1+Real.log (2*(m:ℝ))/Real.log 2) ?_ ?_ ha.1 (h1 a ha) h2 (h3 a ha)
  · exact fun b n hn => Finset.le_sup (f := b) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  · intro m hm
    have h : (1:ℝ) ≤ 2*m := by exact_mod_cast (show 1 ≤ 2*m by omega)
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num)))

end OMA.R_oeis_a285848_R1
