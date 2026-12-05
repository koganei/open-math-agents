import OMAReductions.R_oeis_a285848_R1

namespace GreedyOrbit.Sieve

def sift (P : Finset ℕ) (u v : ℕ) :=
  (Finset.Ioc u v).filter (fun k => ∀ q ∈ P, ¬q ∣ k)

noncomputable def density (P : Finset ℕ) : ℝ := ∏ q ∈ P, (1 - 1/(q : ℝ))

theorem density_range (P : Finset ℕ) : 0 ≤ density P ∧ density P ≤ 1 := by
  exact ⟨Finset.prod_nonneg fun q _ => Nat.one_sub_one_div_cast_nonneg q,
    Finset.prod_le_one (fun q _ => Nat.one_sub_one_div_cast_nonneg q)
      (fun q _ => Nat.one_sub_one_div_cast_le_one q)⟩

theorem sift_rec {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (fresh : p ∉ P)
    (primes : ∀ q ∈ P, Nat.Prime q) (u v : ℕ) :
    (sift (insert p P) u v).card + (sift P (u/p) (v/p)).card = (sift P u v).card := by
  classical
  have removed : (sift P u v).filter (fun k => p ∣ k) =
      (sift P (u/p) (v/p)).image (fun j => j*p) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hk,hpk⟩ := Finset.mem_filter.mp hk
      obtain ⟨j,rfl⟩ := hpk
      obtain ⟨hI,hcop⟩ := Finset.mem_filter.mp hk
      obtain ⟨l,r⟩ := Finset.mem_Ioc.mp hI
      refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,Nat.mul_comm _ _⟩
      · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.mul_comm p j ▸ l)
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.mul_comm p j ▸ r)
      · intro q hq hd; exact hcop q hq (dvd_mul_of_dvd_right hd p)
    · intro hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hi,hfree⟩ := Finset.mem_filter.mp hj
      obtain ⟨l,r⟩ := Finset.mem_Ioc.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨
        (Nat.div_lt_iff_lt_mul hp.pos).mp l,(Nat.le_div_iff_mul_le hp.pos).mp r⟩,?_⟩,dvd_mul_left p j⟩
      intro q hq hd
      rcases (primes q hq).dvd_mul.mp hd with hj | hpq
      · exact hfree q hq hj
      · have eq := ((Nat.dvd_prime hp).mp hpq).resolve_left (primes q hq).ne_one
        exact fresh (eq ▸ hq)
  have kept : (sift P u v).filter (fun k => ¬p ∣ k) = sift (insert p P) u v := by
    ext k; simp [sift,and_assoc,and_comm,and_left_comm]
  have eq := Finset.card_filter_add_card_filter_not (s := sift P u v) (fun k => p ∣ k)
  rw [removed,kept,Finset.card_image_of_injective] at eq
  · omega
  · exact fun i j h => Nat.eq_of_mul_eq_mul_right hp.pos h

theorem div_round (t : ℕ) {p : ℕ} (hp : 0 < p) :
    (t : ℝ)/p - 1 ≤ ((t/p : ℕ) : ℝ) ∧ ((t/p : ℕ) : ℝ) ≤ (t : ℝ)/p := by
  refine ⟨?_, Nat.cast_div_le⟩
  have h : t < (t/p + 1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h' : (t:ℝ) < (((t/p:ℕ):ℝ)+1)*(p:ℝ) := by exact_mod_cast h
  have := (div_lt_iff₀ (show (0:ℝ) < p by exact_mod_cast hp)).mpr h'
  linarith

theorem sift_estimate (P : Finset ℕ) (primes : ∀ q ∈ P, Nat.Prime q)
    (u v : ℕ) (huv : u ≤ v) :
    |((sift P u v).card : ℝ) - ((v : ℝ)-u)*density P| ≤ (2:ℝ)^P.card-1 := by
  induction P using Finset.induction_on generalizing u v with
  | empty =>
    simp [sift,density,Nat.card_Ioc,Nat.cast_sub huv]
  | @insert p P fresh ih =>
    have hp := primes p (Finset.mem_insert_self _ _)
    have hP : ∀ q ∈ P, Nat.Prime q := fun q hq => primes q (Finset.mem_insert_of_mem hq)
    have large := abs_le.mp (ih hP u v huv)
    have small := abs_le.mp (ih hP (u/p) (v/p) (Nat.div_le_div_right huv))
    have rec' := sift_rec hp fresh hP u v
    have recR : ((sift (insert p P) u v).card:ℝ) + (sift P (u/p) (v/p)).card =
        (sift P u v).card := by exact_mod_cast rec'
    have ru := div_round u hp.pos
    have rv := div_round v hp.pos
    have err : |(((v/p:ℕ):ℝ)-(u/p:ℕ))-((v:ℝ)-u)/p| ≤ 1 := by
      rw [sub_div,abs_le]; constructor <;> linarith
    obtain ⟨dpos,dle⟩ := density_range P
    have eprod := abs_le.mp (show
        |((((v/p:ℕ):ℝ)-(u/p:ℕ))-((v:ℝ)-u)/p)*density P| ≤ 1 by
      rw [abs_mul,abs_of_nonneg dpos]; exact mul_le_one₀ err dpos dle)
    have dst : density (insert p P) = (1-1/(p:ℝ))*density P :=
      Finset.prod_insert fresh
    rw [dst,Finset.card_insert_of_notMem fresh,pow_succ,abs_le]
    rw [div_eq_mul_inv] at eprod
    simp only [one_div] at *
    constructor <;> nlinarith only [large.1,large.2,small.1,small.2,recR,eprod.1,eprod.2]
end GreedyOrbit.Sieve

namespace GreedyOrbit.Sieve

theorem density_lower (P : Finset ℕ) (primes : ∀ q ∈ P, Nat.Prime q) :
    1/((P.card:ℝ)+1) ≤ density P := by
  induction P using Finset.induction_on_max with
  | empty => simp [density]
  | insert p P hlt ih =>
    have hp := primes p (Finset.mem_insert_self _ _)
    have hP : ∀ q ∈ P, Nat.Prime q := fun q hq => primes q (Finset.mem_insert_of_mem hq)
    have sub : P ⊆ Finset.Ico 2 p := fun q hq => Finset.mem_Ico.mpr ⟨(hP q hq).two_le,hlt q hq⟩
    have le := Finset.card_le_card sub
    rw [Nat.card_Ico] at le
    have pbound : (P.card:ℝ)+2 ≤ p := by
      exact_mod_cast (show P.card+2 ≤ p by have := hp.two_le; omega)
    have fresh : p ∉ P := fun h => (hlt p h).false
    have fac : ((P.card:ℝ)+1)/(P.card+2) ≤ 1-1/(p:ℝ) := by
      have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
      field_simp
      nlinarith
    rw [show density (insert p P) = (1-1/(p:ℝ))*density P from Finset.prod_insert fresh,
      Finset.card_insert_of_notMem fresh,Nat.cast_add_one]
    calc
      1 / ((P.card:ℝ)+1+1) = (((P.card:ℝ)+1)/(P.card+2)) * (1/(P.card+1)) := by
        field_simp; ring
      _ ≤ _ := mul_le_mul fac (ih hP) (by positivity) (Nat.one_sub_one_div_cast_nonneg p)

theorem factor_bounds {y : ℕ} (hy : 0 < y) :
    (y.primeFactors.card:ℝ) ≤ Real.log y / Real.log 2 ∧
    (2:ℝ)^y.primeFactors.card ≤ 4*Real.sqrt y := by
  classical
  let P := y.primeFactors
  let A := P.filter (4 ≤ ·)
  have total : ∏ q ∈ P, q ≤ y := Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd _)
  have bound2 : 2^P.card ≤ y := by
    calc
      _ = ∏ _ ∈ P, (2:ℕ) := by simp
      _ ≤ ∏ q ∈ P, q := Finset.prod_le_prod' fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
      _ ≤ y := total
  have small : (P.filter fun q => ¬4 ≤ q) ⊆ Finset.Ico 2 4 := by
    intro q h
    obtain ⟨hq,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hq).two_le,Nat.lt_of_not_ge hl⟩
  have aCard : P.card ≤ A.card+2 := by
    have h := Finset.card_filter_add_card_filter_not (s := P) (4 ≤ ·)
    have hle := Finset.card_le_card small
    rw [Nat.card_Ico] at hle
    dsimp [A]; omega
  have bound4 : 4^A.card ≤ y := by
    calc
      _ = ∏ _ ∈ A, (4:ℕ) := by simp
      _ ≤ ∏ q ∈ A, q := Finset.prod_le_prod' fun _ h => (Finset.mem_filter.mp h).2
      _ ≤ y := Nat.le_of_dvd hy <| (Finset.prod_dvd_prod_of_subset A P (fun q => q)
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have powbd : 4^P.card ≤ 16*y := calc
    _ ≤ 4^(A.card+2) := Nat.pow_le_pow_right (by decide) aCard
    _ ≤ 16*y := by rw [pow_add]; norm_num; omega
  constructor
  · apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have b : (2:ℝ)^P.card ≤ y := by exact_mod_cast bound2
    have h := Real.log_le_log (by positivity) b
    rwa [Real.log_pow] at h
  · have b : (4:ℝ)^P.card ≤ 16*(y:ℝ) := by exact_mod_cast powbd
    have bp : ((2:ℝ)^P.card)^2 ≤ 16*(y:ℝ) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num; exact b
    have hr := Real.sq_sqrt (Nat.cast_nonneg y)
    change (2:ℝ)^P.card ≤ _
    nlinarith [Real.sqrt_nonneg (y:ℝ),show (0:ℝ) < 2^P.card by positivity]

theorem sift_primeFactors (y u v : ℕ) (hy : 0 < y) :
    sift y.primeFactors u v = (Finset.Ioc u v).filter (Nat.Coprime y) := by
  ext j
  simp only [sift,Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra! hn
    obtain ⟨q,qp,qy,qj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h q (qp.mem_primeFactors qy hy.ne') qj
  · intro cp q hq hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,Nat.prime_of_mem_primeFactors hq,
      Nat.dvd_of_mem_primeFactors hq,hd⟩) cp

theorem interval_capacity {u v y : ℕ} (hy : 0 < y) (huv : u ≤ v) :
    (v:ℝ)-u ≤ (1+Real.log y/Real.log 2) *
      ((((Finset.Ioc u v).filter (Nat.Coprime y)).card:ℝ)+4*Real.sqrt y) := by
  let P := y.primeFactors
  have pr : ∀ q ∈ P, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors h
  have estimate := (abs_le.mp (sift_estimate P pr u v huv)).1
  have lower := density_lower P pr
  have width : (0:ℝ) ≤ v-u := by exact_mod_cast (sub_nonneg.mpr (show (u:ℝ) ≤ v by exact_mod_cast huv))
  have den : 0 < (P.card:ℝ)+1 := by positivity
  have scaled := mul_le_mul_of_nonneg_left lower width
  have bound : ((v:ℝ)-u)/((P.card:ℝ)+1) ≤ ((sift P u v).card:ℝ)+2^P.card := by
    rw [div_eq_mul_inv]; simp only [one_div] at scaled; linarith
  have b := (div_le_iff₀ den).mp bound
  rw [mul_comm,show sift P u v = _ from sift_primeFactors y u v hy] at b
  obtain ⟨logbound,sqbound⟩ := factor_bounds hy
  apply le_trans b
  apply mul_le_mul (by dsimp [P]; linarith) (by dsimp [P]; linarith) (by positivity)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast hy)
  positivity
end GreedyOrbit.Sieve

namespace GreedyOrbit.Sieve
open Filter Topology

noncomputable def weight (m : ℕ) : ℝ := 1+Real.log (2*(m:ℝ))/Real.log 2

theorem weight_ge {m : ℕ} (hm : 0 < m) : 1 ≤ weight m := by
  have h : (1:ℝ) ≤ 2*m := by exact_mod_cast (show 1 ≤ 2*m by omega)
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num)))

theorem remainder_limit : Tendsto (fun m : ℕ => (2+8*weight m*Real.sqrt (2*m))/(m:ℝ))
    atTop (𝓝 0) := by
  let x := fun m : ℕ => 2*(m:ℝ)
  have tx : Tendsto x atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have invx : Tendsto (fun m => (Real.sqrt (x m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tx)
  have logs : Tendsto (fun m => Real.log (x m)/Real.sqrt (x m)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp tx)
  have hz : Tendsto (fun m : ℕ => 2*(m:ℝ)⁻¹+
      16*((Real.sqrt (x m))⁻¹+(Real.log (x m)/Real.sqrt (x m))/Real.log 2))
      atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2).add
      ((invx.add (logs.div_const (Real.log 2))).const_mul 16)
    simpa only [Function.comp_apply,mul_zero,zero_div,add_zero] using h
  apply hz.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have xp : 0 < x m := by dsimp [x]; positivity
  have s := Real.sq_sqrt xp.le
  have sp := Real.sqrt_pos.mpr xp
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  dsimp [x,weight] at *
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*(Real.log 2)) s,
    congrArg (fun z : ℝ => z*(Real.log (2*m))) s]

/-- A macroscopic interval supplies many even inputs coprime to any specified smaller output.
The uniform error is o(m), after weighting the number of inputs by a logarithm. -/
theorem even_supply (ε : ℝ) (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ n y : ℕ,
    m < n → 0 < y → y < 2*m →
    (n:ℝ)-m ≤ 2*weight m*((((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime y)).card):ℝ)+ε*m := by
  have sm := remainder_limit.eventually (gt_mem_nhds e)
  filter_upwards [sm,eventually_ge_atTop 1] with m hsm hm n y hmn hy hsmall
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have rem := (div_lt_iff₀ mp).mp hsm
  let C := (((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime y)).card:ℝ)
  have sieve := interval_capacity (u := m/2) (v := (n-1)/2) hy (by omega)
  have hlog : 1 + Real.log y / Real.log 2 ≤ weight m := by
    unfold weight
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hy)
      (by exact_mod_cast hsmall.le)) (Real.log_nonneg (by norm_num))
  have hsqrt : Real.sqrt (y:ℝ) ≤ Real.sqrt (2*m) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
  have wy := (weight_ge hm)
  have cmp : (1+Real.log y/Real.log 2)*(C+4*Real.sqrt y) ≤ weight m*(C+4*Real.sqrt (2*m)) :=
    mul_le_mul hlog (by linarith) (by dsimp [C]; positivity) (by linarith)
  have wn : n+m/2*2 ≤ 2*((n-1)/2)+m+2 := by omega
  have rr : (n:ℝ)+((m/2:ℕ):ℝ)*2 ≤ 2*(((n-1)/2:ℕ):ℝ)+m+2 := by exact_mod_cast wn
  change (n:ℝ)-m ≤ 2*weight m*C+ε*m
  change ((_:ℕ):ℝ)-_ ≤ _*(C+_) at sieve
  linarith
end GreedyOrbit.Sieve

theorem OMA.solution : OMA.R_oeis_a285848_R1.H2 :=
  GreedyOrbit.Sieve.even_supply
