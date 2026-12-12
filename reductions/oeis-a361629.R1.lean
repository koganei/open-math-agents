import OMAStatements.S_oeis_a361629

/-!
# The prime order and the exact obstruction in A361629

David James Sycamore's [A361629](https://oeis.org/A361629), formalized
by Sudharsan Rajendiran. This uses the greatest-prime rule as written.
The entry's Mathematica implementation uses the product of the common
prime support in a tie. After 46 and 92 that gives driver 46 and term
138 at n = 89 in the extended [table](https://oeis.org/A361629/b361629.txt).
The stated rule chooses 23 and gives 115, certified by `term_89`. The two versions must be
distinguished throughout.

The entry describes the prime blocks. See [the desk notes](https://lefttosolve.com/p/oeis-a361629)
by @perturbedmuffin (#509673) on powers of two, @Brean0 (#785254) on
[the necessary special-prime condition](https://github.com/Brean0/open-math-agents/blob/21270baf48bcb7ee4caa94cb8a0cc761003cda7d/research/a361629-special-primes/README.md),
and @wzwzwz9394 (#2395474) on the dependence on the introducing factor.
Here we give proofs in Lean, including the exact two-way criterion.

* Every prime r occurs by position r²+2. Primes appear in order.
* Arbitrarily long blocks exist. The first introduction of r costs
  at least r positions, and Chebyshev's bound makes primes sparse.
  While r is the largest prime seen, every adjacent pair contains
  a multiple of r. After the opening, their coefficients increase,
  skipping only the opening coefficient. Thus a long block forces
  every fixed smaller odd prime p to drive a step, either at entry
  or in a pair involving rp. This proves coverage of every positive
  integer having an odd prime factor.
* For a prime r greater than 3, consider the multiplier in the term
  immediately before r. Omitting it reverses the parity of the pair
  starts. A second reversal occurs exactly for multiplier 3, when
  2r and 4r have identical prime support. This determines which side
  of r² can give a return to driver 2.
* The remaining tests are necessary as well as sufficient. There
  must be arbitrarily large primes matching the orientation in H1.
  Whenever one of them has its square after the next prime, some
  larger matched prime must have its square before the next prime.
  The squares in this comparison all occur unconditionally.

The infinitude and order tests remain open. In particular, a positive
solution would imply infinitely many primes one away from powers of two.

The optional finite extrapolation bound64 is conditional on three
finite observations. They were independently checked by exact
simulations, not certified by the Lean kernel. Neither this bound nor
those inputs are used in the permutation reduction.
-/

namespace PrimeBlocks
open OMA.S_oeis_a361629

theorem best_spec {x y : ℕ} (hx : 0 < x) (hy : 1 < y) :
    (bestPrime x y).Prime ∧ bestPrime x y ∣ x * y ∧
    (∀ p : ℕ, p.Prime → cnt x y p = 1 →
      cnt x y (bestPrime x y) = 1 ∧ p ≤ bestPrime x y) := by
  let P := (x * y).primeFactors
  let S := if ∃ p ∈ P, cnt x y p = 1 then 1 else 2
  let F := P.filter fun p => cnt x y p = S
  have hp : 0 < x * y := Nat.mul_pos hx (by omega)
  have hF : F.Nonempty := by
    by_cases hs : ∃ p ∈ P, cnt x y p = 1
    · obtain ⟨p, h, e⟩ := hs
      exact ⟨p, Finset.mem_filter.mpr ⟨h, e.trans (if_pos ⟨p,h,e⟩).symm⟩⟩
    obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have h : p ∈ P := Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_right dvd x, hp.ne'⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨h, ?_⟩⟩
    have ne : cnt x y p ≠ 1 := fun e => hs ⟨p,h,e⟩
    rw [show S = 2 from if_neg hs]
    simp only [cnt, if_pos dvd] at ne ⊢
    by_cases hd : p ∣ x <;> simp [hd] at ne ⊢
  have mem : bestPrime x y ∈ F := by
    obtain ⟨p, h, e⟩ := Finset.sup_mem_of_nonempty (f := id) hF
    change p = bestPrime x y at e
    exact e ▸ h
  obtain ⟨h, eq⟩ := Finset.mem_filter.mp mem
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp h
  refine ⟨pr, dv, fun p pp he => ?_⟩
  have hpm : p ∈ P := by
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, hp.ne'⟩
    rw [pp.dvd_mul]
    by_contra! hn
    simp [cnt, hn.1, hn.2] at he
  have hs : S = 1 := if_pos ⟨p, hpm, he⟩
  exact ⟨eq.trans hs, Finset.le_sup (f := id)
    (show p ∈ F from Finset.mem_filter.mpr ⟨hpm, he.trans hs.symm⟩)⟩

theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

theorem term (n : ℕ) : a (n+1) = «next» (tab n) := by
  unfold a
  rw [tab, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by simp [tab_length]),
    List.getElem_append_right (by rw [tab_length])]
  simp [tab_length]

theorem mem_tab {n m : ℕ} : m ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, List.mem_append, ih, List.mem_singleton, ← term]
    constructor
    · rintro (⟨i,h,l,e⟩|e)
      · exact ⟨i,h,by omega,e⟩
      · exact ⟨n+1,by omega,by omega,e.symm⟩
    · rintro ⟨i,h,l,e⟩
      rcases Nat.eq_or_lt_of_le l with rfl | lt
      · exact Or.inr e.symm
      · exact Or.inl ⟨i,h,by omega,e⟩

theorem entry {n i : ℕ} (hi : 1 ≤ i) (le : i ≤ n) :
    (tab n).getD (i-1) 0 = a i := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [tab, List.getD_append _ _ _ _ (by rw [tab_length]; omega), ih]

theorem first : a 1 = 1 := by rw [term 0]; rfl
theorem second : a 2 = 2 := by rw [term 1]; rfl

theorem greedy {n : ℕ} (hn : 3 ≤ n) (hy : 1 < a (n-1)) (hx : 0 < a (n-2)) :
    1 < a n ∧ a n ∉ tab (n-1) ∧ bestPrime (a (n-2)) (a (n-1)) ∣ a n ∧
    ∀ m, 0 < m → bestPrime (a (n-2)) (a (n-1)) ∣ m → m ∉ tab (n-1) → a n ≤ m := by
  obtain ⟨pr, _, _⟩ := best_spec hx hy
  change (bestPrime (a (n-2)) (a (n-1))).Prime at pr
  let F := {m : ℕ | 1 ≤ m ∧ bestPrime (a (n-2)) (a (n-1)) ∣ m ∧ m ∉ tab (n-1)}
  have e : a n = sInf F := by
    rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), term]
    unfold «next»
    rw [tab_length, if_neg (by omega), entry (i:=n-1) (by omega) (by omega),
      show n-1-2 = n-2-1 by omega, entry (i:=n-2) (by omega) (by omega)]
  have ex : F.Nonempty := by
    let s := (tab (n-1)).toFinset
    let b := s.sup id + 1
    have le : b ≤ bestPrime (a (n-2)) (a (n-1)) * b := Nat.le_mul_of_pos_left _ pr.pos
    refine ⟨bestPrime (a (n-2)) (a (n-1)) * b, le_trans (show 1 ≤ b by unfold b; omega) le, dvd_mul_right _ _, ?_⟩
    intro h
    have hl : bestPrime (a (n-2)) (a (n-1)) * b ≤ s.sup id :=
      Finset.le_sup (f := id) (show bestPrime (a (n-2)) (a (n-1)) * b ∈ s from List.mem_toFinset.mpr h)
    unfold b at *
    omega
  have mem : a n ∈ F := e.symm ▸ Nat.sInf_mem ex
  obtain ⟨pos, dv, fresh⟩ := mem
  exact ⟨pr.one_lt.trans_le (Nat.le_of_dvd pos dv), fresh, dv,
    fun m hm d f => e.le.trans (Nat.sInf_le (s := F) ⟨hm,d,f⟩)⟩

theorem positive (n : ℕ) (hn : 1 ≤ n) : 0 < a n ∧ (2 ≤ n → 1 < a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1,first]
    by_cases h2 : n = 2
    · simp [h2,second]
    have h := (greedy (by omega : 3 ≤ n) ((ih (n-1) (by omega) (by omega)).2 (by omega))
      (ih (n-2) (by omega) (by omega)).1).1
    exact ⟨by omega, fun _ => h⟩

theorem step {n : ℕ} (hn : 3 ≤ n) :
    a n ∉ tab (n-1) ∧ bestPrime (a (n-2)) (a (n-1)) ∣ a n ∧
    ∀ m, 0 < m → bestPrime (a (n-2)) (a (n-1)) ∣ m → m ∉ tab (n-1) → a n ≤ m :=
  (greedy hn ((positive _ (by omega : 1 ≤ n-1)).2 (by omega))
    (positive _ (by omega : 1 ≤ n-2)).1).2

theorem driver {n : ℕ} (hn : 3 ≤ n) : (bestPrime (a (n-2)) (a (n-1))).Prime ∧
    (bestPrime (a (n-2)) (a (n-1)) ∣ a (n-2) ∨ bestPrime (a (n-2)) (a (n-1)) ∣ a (n-1)) ∧
    (∀ p : ℕ, p.Prime → cnt (a (n-2)) (a (n-1)) p = 1 →
      cnt (a (n-2)) (a (n-1)) (bestPrime (a (n-2)) (a (n-1))) = 1 ∧ p ≤ bestPrime (a (n-2)) (a (n-1))) := by
  obtain ⟨pr,dv,rule⟩ := best_spec (positive _ (by omega : 1 ≤ n-2)).1
    ((positive _ (by omega : 1 ≤ n-1)).2 (by omega))
  exact ⟨pr, pr.dvd_mul.mp dv, rule⟩

theorem unique {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) : a i ≠ a j := by
  intro e
  by_cases h : 3 ≤ j
  · exact (step h).1 (mem_tab.mpr ⟨i,hi,by omega,e⟩)
  rw [show i = 1 by omega, show j = 2 by omega, first, second] at e
  omega

theorem injective : Set.InjOn a {i : ℕ | 1 ≤ i} := by
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (unique hi l e).elim
  · exact l
  · exact (unique hj l e.symm).elim

theorem used {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) (dv : bestPrime (a (n-2)) (a (n-1)) ∣ m) (lt : m < a n) :
    m ∈ tab (n-1) := by
  by_contra fresh
  exact (step hn).2.2 m hm dv fresh |>.not_gt lt

theorem in_tab {i n : ℕ} (hi : 1 ≤ i) (le : i ≤ n) : a i ∈ tab n :=
  mem_tab.mpr ⟨i,hi,le,rfl⟩

theorem earlier {i n m : ℕ} (le : i ≤ n) (h : m ∈ tab i) : m ∈ tab n := by
  obtain ⟨j,hj,l,e⟩ := mem_tab.mp h
  exact mem_tab.mpr ⟨j,hj,l.trans le,e⟩

theorem seen_iff {n p : ℕ} :
    (∃ z ∈ tab n, p ∣ z) ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ p ∣ a i := by
  constructor
  · rintro ⟨b,h,d⟩
    obtain ⟨i,hi,l,rfl⟩ := mem_tab.mp h
    exact ⟨i,hi,l,d⟩
  · rintro ⟨i,hi,l,d⟩
    exact ⟨a i,in_tab hi l,d⟩

theorem seen_mono {m n p : ℕ} (le : m ≤ n) (h : (∃ z ∈ tab m, p ∣ z)) : (∃ z ∈ tab n, p ∣ z) :=
  h.imp fun _ hb => ⟨earlier le hb.1, hb.2⟩

theorem driver_seen {n : ℕ} (hn : 3 ≤ n) : (∃ z ∈ tab (n-1), (bestPrime (a (n-2)) (a (n-1))) ∣ z) := by
  rcases (driver hn).2.1 with h|h
  · exact seen_iff.mpr ⟨n-2, by omega, by omega, h⟩
  · exact seen_iff.mpr ⟨n-1, by omega, le_rfl, h⟩

theorem first_time {n p : ℕ} (h : (∃ z ∈ tab n, p ∣ z)) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ p ∣ a i ∧ ¬(∃ z ∈ tab (i-1), p ∣ z) := by
  classical
  let Q := fun i => 1 ≤ i ∧ i ≤ n ∧ p ∣ a i
  have hQ : ∃ i, Q i := seen_iff.mp h
  obtain ⟨hi,l,d⟩ := Nat.find_spec hQ
  refine ⟨Nat.find hQ,hi,l,d,?_⟩
  intro old
  obtain ⟨j,hj,jl,jd⟩ := seen_iff.mp old
  have : Nat.find hQ ≤ j := Nat.find_min' hQ ⟨hj,by omega,jd⟩
  omega

theorem opens {i r : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (dv : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) : a i = bestPrime (a (i-2)) (a (i-1)) * r := by
  have pt := (driver hi).1
  have ne : r ≠ bestPrime (a (i-2)) (a (i-1)) := fun eq => new (eq.symm ▸ driver_seen hi)
  obtain ⟨k,e⟩ := (step hi).2.1
  have d : r ∣ k := (pr.dvd_mul.mp (e ▸ dv : r ∣ bestPrime (a (i-2)) (a (i-1)) * k)).resolve_left
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr pt).mp d))
  refine le_antisymm ((step hi).2.2 _ (Nat.mul_pos pt.pos pr.pos) (dvd_mul_right _ _)
    (fun h => new ⟨_,h,dvd_mul_left _ _⟩)) ?_
  apply Nat.le_of_dvd (positive _ (by omega : 1 ≤ i)).1
  rw [e]
  exact Nat.mul_dvd_mul_left _ d

/-- A first appearance as a divisor costs at least r positions. -/
theorem seen_bound {n r : ℕ} (pr : r.Prime) (seen : (∃ z ∈ tab n, r ∣ z)) : r ≤ n := by
  obtain ⟨i,hi,l,dv,new⟩ := first_time seen
  by_cases h : 3 ≤ i
  · have e := opens h pr dv new
    have pt := (driver h).1
    have hle : (Finset.range (r-1)).card ≤ (tab (i-1)).toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun j => bestPrime (a (i-2)) (a (i-1)) * (j+1))
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine List.mem_toFinset.mpr (used h (Nat.mul_pos pt.pos (Nat.succ_pos j))
          (dvd_mul_right _ _) ?_)
        rw [e]
        exact Nat.mul_lt_mul_of_pos_left (by omega) pt.pos
      · intro j _ k _ eq
        exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left pt.pos eq)
    have b := hle.trans (List.toFinset_card_le _)
    rw [Finset.card_range, tab_length] at b
    omega
  have b := Nat.le_of_dvd (positive _ hi).1 dv
  rcases (by omega : i = 1 ∨ i = 2) with rfl|rfl
  · rw [first] at b
    omega
  · rw [second] at b
    omega

theorem initial_segment {r n p : ℕ} (pr : r.Prime) (h : (∃ z ∈ tab n, r ∣ z))
    (pp : p.Prime) (lt : p < r) :
    ∃ i, 3 ≤ i ∧ i ≤ n ∧ r ∣ a i ∧ (∃ z ∈ tab (i-1), p ∣ z) := by
  obtain ⟨i,hi,l,dv,new⟩ := first_time h
  have b := seen_bound pr (seen_iff.mpr ⟨i,hi,le_rfl,dv⟩)
  have h3 : 3 ≤ i := by have := pp.two_le; omega
  have e := opens h3 pr dv new
  have pt := (driver h3).1
  refine ⟨i,h3,l,dv,bestPrime (a (i-2)) (a (i-1)) * p,used h3 (Nat.mul_pos pt.pos pp.pos)
    (dvd_mul_right _ _) ?_,dvd_mul_left _ _⟩
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left lt pt.pos

theorem old_lt {r n p : ℕ} (pr : r.Prime) (new : ¬(∃ z ∈ tab n, r ∣ z))
    (pp : p.Prime) (seen : (∃ z ∈ tab n, p ∣ z)) : p < r := by
  rcases lt_trichotomy p r with lt|rfl|lt
  · exact lt
  · exact (new seen).elim
  obtain ⟨i,_,l,_,s⟩ := initial_segment pp seen pr lt
  exact (new (seen_mono (by omega) s)).elim

/-- The entire first n terms are bounded whenever r is still unseen. -/
theorem before {r n : ℕ} (pr : r.Prime) (new : ¬(∃ z ∈ tab n, r ∣ z)) :
    n ≤ r * r := by
  have b : (Finset.range n).card ≤ (Finset.range (r * r)).card := by
    apply Finset.card_le_card_of_injOn (fun j => a (j+1))
    · intro j hj
      have l := Finset.mem_range.mp hj
      apply Finset.mem_range.mpr
      change a (j+1) < r*r
      by_cases h : 3 ≤ j+1
      · have pt := (driver h).1
        have lt := old_lt pr new pt (seen_mono (by omega) (driver_seen h))
        refine lt_of_le_of_lt ((step h).2.2 _ (Nat.mul_pos pt.pos pr.pos) (dvd_mul_right _ _)
          (fun he => new ⟨_,earlier (by omega) he,dvd_mul_left _ _⟩))
          (Nat.mul_lt_mul_of_pos_right lt pr.pos)
      have h4 := Nat.mul_le_mul pr.two_le pr.two_le
      rcases (by omega : j+1 = 1 ∨ j+1 = 2) with e|e
      · rw [e,first]; omega
      · rw [e,second]; omega
    · intro i _ j _ e
      exact Nat.succ.inj (injective (show 1 ≤ i+1 by omega) (show 1 ≤ j+1 by omega) e)
  simpa using b

theorem by_square {r : ℕ} (pr : r.Prime) : (∃ z ∈ tab (r*r+1), r ∣ z) := by
  by_contra h
  have := before pr h
  omega

theorem mixed {r n : ℕ} (hn : 3 ≤ n) (pr : r.Prime)
    (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab (n-1), p ∣ z) → p ≤ r)
    (one : cnt (a (n-2)) (a (n-1)) r = 1) : bestPrime (a (n-2)) (a (n-1)) = r :=
  le_antisymm (maxi _ (driver hn).1 (driver_seen hn)) ((driver hn).2.2 r pr one).2

theorem maximum_at_entry {i r : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (_dv : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) :
    ∀ p : ℕ, p.Prime → (∃ z ∈ tab i, p ∣ z) → p ≤ r := by
  intro p pp h
  by_contra! lt
  obtain ⟨j,_,l,_,s⟩ := initial_segment pp h pr lt
  exact new (seen_mono (by omega) s)

theorem follows {i r : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (dv : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) : a (i+1) = r := by
  have h3 : 3 ≤ i+1 := by omega
  have absent : ¬ r ∣ a (i-1) := fun d =>
    new (seen_iff.mpr ⟨i-1,by omega,le_rfl,d⟩)
  have e : bestPrime (a (i+1-2)) (a (i+1-1)) = r := by
    apply mixed h3 pr
    · simpa using maximum_at_entry hi pr dv new
    simp [cnt,absent,dv,show i+1-2 = i-1 by omega]
  have fresh : r ∉ tab i := by
    intro h
    obtain ⟨j,hj,l,ej⟩ := mem_tab.mp h
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · have big := Nat.mul_lt_mul_of_pos_right (driver hi).1.one_lt pr.pos
      rw [← opens hi pr dv new, ej, one_mul] at big
      omega
    exact new (seen_iff.mpr ⟨j,hj,by omega,ej.symm.dvd⟩)
  have hs := step h3
  rw [e,Nat.add_sub_cancel] at hs
  exact le_antisymm (hs.2.2 _ pr.pos dvd_rfl fresh)
    (Nat.le_of_dvd (positive _ (by omega : 1 ≤ i+1)).1 hs.2.1)

theorem every_prime {r : ℕ} (pr : r.Prime) :
    ∃ i, 1 ≤ i ∧ i ≤ r*r+2 ∧ a i = r := by
  obtain ⟨i,hi,l,dv,new⟩ := first_time (by_square pr)
  have b := seen_bound pr (seen_iff.mpr ⟨i,hi,le_rfl,dv⟩)
  by_cases h : 3 ≤ i
  · exact ⟨i+1,by omega,by omega,follows h pr dv new⟩
  have := pr.two_le
  exact ⟨2,by omega,by omega,second.trans (by omega)⟩

theorem primes_ordered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (pi : (a i).Prime)
    (pj : (a j).Prime) (lt : a i < a j) : i < j := by
  have h3j : 3 ≤ j := by
    have := seen_bound pj (show (∃ z ∈ tab j, (a j) ∣ z) from ⟨_,in_tab hj le_rfl,dvd_rfl⟩)
    have := pi.two_le
    omega
  have hs := driver_seen h3j
  rw [(Nat.prime_dvd_prime_iff_eq (driver h3j).1 pj).mp (step h3j).2.1] at hs
  obtain ⟨k,hk,lk,_,s⟩ := initial_segment pj hs pi lt
  obtain ⟨u,hu,lu,du,new⟩ := first_time s
  by_cases h3 : 3 ≤ u
  · have he := injective (show 1 ≤ u+1 by omega) hi (follows h3 pi du new)
    omega
  have h2 := seen_bound pi (seen_iff.mpr ⟨u,hu,le_rfl,du⟩)
  have := pi.two_le
  have he := injective (show 1 ≤ 2 by omega) hi (second.trans (by omega : 2 = a i))
  omega

open Filter

theorem sparse (B : ℕ) (hb : 1 ≤ B) : ∃ k : ℕ, 0 < k ∧ (k*B).primeCounting < k := by
  have h : Tendsto (fun k : ℕ => ((k*B : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp (f := fun k : ℕ => k * B)
    exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hb) tendsto_id
  have g := h.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  have f := (Real.tendsto_log_atTop.comp h).eventually
    (eventually_gt_atTop ((Real.log 4+1) * B))
  obtain ⟨k,hk,h1,h2⟩ := ((eventually_gt_atTop 0).and (g.and f)).exists
  dsimp only [Function.comp_apply] at h1 h2
  rw [Nat.floor_natCast] at h1
  have h0 : 0 < Real.log ((k*B : ℕ) : ℝ) :=
    lt_trans (by have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity) h2
  refine ⟨k,hk,?_⟩
  have e : ((k*B).primeCounting : ℝ) < k := by
    apply lt_of_le_of_lt h1
    rw [div_lt_iff₀ h0,Nat.cast_mul]
    have hh := mul_lt_mul_of_pos_left h2 (show 0 < (k:ℝ) by exact_mod_cast hk)
    rw [Nat.cast_mul] at hh
    linarith
  exact_mod_cast e

theorem primes_increase {s r : ℕ} (ps : s.Prime) (lt : r < s) :
    r.primeCounting + 1 ≤ s.primeCounting := by
  have e : s.primeCounting = s.primeCounting' + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, if_pos ps]
  rw [e]
  exact Nat.add_le_add_right (Nat.monotone_primeCounting' (show r+1 ≤ s from lt)) 1

/-- New largest primes leave arbitrarily long intervals without any further introduction. -/
theorem long_block (M L : ℕ) : ∃ i r : ℕ,
    3 ≤ i ∧ M < r ∧ r.Prime ∧ r ∣ a i ∧ ¬(∃ z ∈ tab (i-1), r ∣ z) ∧
    ∀ p : ℕ, p.Prime → (∃ z ∈ tab (i+L), p ∣ z) → p ≤ r := by
  by_contra! short
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (M+3)
  obtain ⟨j,hj,_,dj,new⟩ := first_time (by_square pr)
  have lj := seen_bound pr (seen_iff.mpr ⟨j,hj,le_rfl,dj⟩)
  let B := j + L
  have chain (k : ℕ) : ∃ i p : ℕ, 3 ≤ i ∧ M < p ∧ p.Prime ∧ p ∣ a i ∧ ¬(∃ z ∈ tab (i-1), p ∣ z) ∧
      i ≤ (k+1)*B ∧ k+1 ≤ p.primeCounting := by
    induction k with
    | zero =>
      refine ⟨j,r,by omega,by omega,pr,dj,new,by simp [B],?_⟩
      exact le_trans (Nat.le_add_left _ _) (primes_increase pr (show 1 < r from pr.one_lt))
    | succ k ih =>
      obtain ⟨i,p,hi,hp,pp,dp,np,li,c⟩ := ih
      obtain ⟨q,pq,sq,lq⟩ := short i p hi hp pp dp (fun b h d => np ⟨b,h,d⟩)
      obtain ⟨t,ht,tl,dt,nt⟩ := first_time sq
      have lb := seen_bound pq (seen_iff.mpr ⟨t,ht,le_rfl,dt⟩)
      have := pp.two_le
      refine ⟨t,q,by omega,by omega,pq,dt,nt,?_,(Nat.add_le_add_right c 1).trans
        (primes_increase pq lq)⟩
      rw [Nat.succ_mul]
      have : L ≤ B := Nat.le_add_left _ _
      omega
  obtain ⟨k,hk,low⟩ := sparse B (by unfold B; omega)
  obtain ⟨i,p,hi,_,pp,dv,_,l,c⟩ := chain (k-1)
  rw [Nat.sub_add_cancel hk] at l c
  have le := seen_bound pp (seen_iff.mpr ⟨i,by omega,le_rfl,dv⟩)
  exact low.not_ge (c.trans (Nat.monotone_primeCounting (le.trans l)))

/-- Once r*t has occurred, a t-step cannot reach another r-multiple in
a block where r is the largest prime. There is an unused smaller candidate tq. -/
theorem no_return {n r : ℕ} (hn : 3 ≤ n) (pr : r.Prime)
    (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab (n-1), p ∣ z) → p ≤ r)
    (ne : bestPrime (a (n-2)) (a (n-1)) ≠ r) (old : r * bestPrime (a (n-2)) (a (n-1)) ∈ tab (n-1)) : ¬r ∣ a n := by
  intro d
  have pt := (driver hn).1
  obtain ⟨q,pq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul r pr.ne_zero
  have strict : q < 2*r := by
    rcases le.eq_or_lt with e|lt'
    · have he : r ∣ q := e.symm ▸ dvd_mul_left _ _
      exact (lt.ne ((Nat.prime_dvd_prime_iff_eq pr pq).mp he)).elim
    exact lt'
  have upper := (step hn).2.2 _ (Nat.mul_pos pt.pos pq.pos) (dvd_mul_right _ _)
    (fun h => lt.not_ge (maxi q pq ⟨_,h,dvd_mul_left _ _⟩))
  have div : r * bestPrime (a (n-2)) (a (n-1)) ∣ a n := by
    obtain ⟨k,hk⟩ := d
    have dt := (step hn).2.1
    rw [hk] at dt ⊢
    exact Nat.mul_dvd_mul_left _ ((pt.dvd_mul.mp dt).resolve_left
      (fun e => ne ((Nat.prime_dvd_prime_iff_eq pt pr).mp e)))
  have bound : a n < 2 * (r * bestPrime (a (n-2)) (a (n-1))) := by
    refine lt_of_le_of_lt upper ?_
    rw [mul_comm (bestPrime (a (n-2)) (a (n-1))), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right strict pt.pos
  exact (step hn).1 ((Nat.eq_of_dvd_of_lt_two_mul (positive _ (by omega : 1 ≤ n)).1.ne'
    div bound).symm ▸ old)

/-- A small prime factor of a previous r-multiple has already been paired with r. -/
theorem pair_used {i k r p : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (di : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (pp : p.Prime) (ne : p ≠ r)
    (hk : i ≤ k) (drv : i < k → bestPrime (a (k-2)) (a (k-1)) = r) (d : r ∣ a k) (dp : p ∣ a k) :
    r * p ∈ tab k := by
  obtain ⟨c,e⟩ := d
  rw [e] at dp
  have div := (pp.dvd_mul.mp dp).resolve_left
    (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp pr).mp h))
  have pos := (positive k (by omega)).1
  rw [e] at pos
  have l := Nat.le_of_dvd (Nat.pos_of_mul_pos_left pos) div
  rcases l.eq_or_lt with eq|lt
  · rw [eq,← e]
    exact in_tab (by omega) le_rfl
  by_cases eq : i = k
  · subst k
    have h := opens hi pr di new
    rw [e,mul_comm (bestPrime (a (i-2)) (a (i-1)))] at h
    have pc : c.Prime := (Nat.eq_of_mul_eq_mul_left pr.pos h).symm ▸ (driver hi).1
    exact (lt.ne ((Nat.prime_dvd_prime_iff_eq pp pc).mp div)).elim
  have u := used (by omega : 3 ≤ k) (Nat.mul_pos pr.pos pp.pos)
    (by rw [drv (by omega)]; exact dvd_mul_right _ _)
    (by rw [e]; exact Nat.mul_lt_mul_of_pos_left lt pr.pos)
  exact earlier (by omega) u

/-- Every adjacent pair contains an r-multiple. After the opening term,
every r-multiple is produced by a step driven by r itself. -/
theorem dominates {i r b : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (di : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    {j : ℕ} (lo : i ≤ j) (up : j ≤ b) :
    (r ∣ a (j-1) ∨ r ∣ a j) ∧ (i < j → r ∣ a j → bestPrime (a (j-2)) (a (j-1)) = r) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lo.eq_or_lt with rfl|lt
    · exact ⟨Or.inr di,by omega⟩
    have h3 : 3 ≤ j := by omega
    have maxj : ∀ p : ℕ, p.Prime → (∃ z ∈ tab (j-1), p ∣ z) → p ≤ r :=
      fun p hp s => maxi p hp (seen_mono (by omega) s)
    have hj := ih (j-1) (by omega) (by omega) (by omega)
    rw [show j-1-1 = j-2 by omega] at hj
    by_cases one : cnt (a (j-2)) (a (j-1)) r = 1
    · have t := mixed h3 pr maxj one
      have d := (step h3).2.1
      rw [t] at d
      exact ⟨Or.inr d,fun _ _ => t⟩
    have both : r ∣ a (j-2) ∧ r ∣ a (j-1) := by
      rcases hj.1 with d|d
      · exact ⟨d, by by_contra hn; simp [cnt,d,hn] at one⟩
      · exact ⟨by by_contra hn; simp [cnt,d,hn] at one, d⟩
    refine ⟨Or.inl both.2,fun _ d => ?_⟩
    by_contra ne
    apply no_return h3 pr maxj ne _ d
    have hp := driver h3
    rcases hp.2.1 with dp|dp
    · have l : i ≤ j-2 := by
        by_contra! l
        exact new (seen_iff.mpr ⟨j-2,by omega,by omega,both.1⟩)
      have h2 := ih (j-2) (by omega) l (by omega)
      exact earlier (show j-2 ≤ j-1 by omega)
        (pair_used hi pr di new hp.1 ne l (fun h => h2.2 h both.1) both.1 dp)
    · exact pair_used hi pr di new hp.1 ne (by omega) (fun h => hj.2 h both.2) both.2 dp

theorem after_intro {i k r c : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (hk : 1 ≤ k) (eq : a k = r*c)
    (ne : bestPrime (a (i-2)) (a (i-1)) ≠ c) : i < k := by
  rcases lt_trichotomy i k with l|e|l
  · exact l
  · subst k
    have h := opens hi pr di new
    rw [eq, mul_comm (bestPrime (a (i-2)) (a (i-1)))] at h
    exact (ne (Nat.eq_of_mul_eq_mul_left pr.pos h).symm).elim
  · exact (new ⟨_,earlier (by omega : k ≤ i-1) (in_tab hk le_rfl),eq.symm ▸ dvd_mul_right r c⟩).elim

/-- Multipliers strictly increase, except for the opening term. -/
theorem increases {j k r c d : ℕ} (_pr : r.Prime) (hj : 3 ≤ j) (lt : j < k)
    (tj : bestPrime (a (j-2)) (a (j-1)) = r) (ej : a j = r*c) (ek : a k = r*d) : c < d := by
  have dv : bestPrime (a (j-2)) (a (j-1)) ∣ a k := by rw [tj,ek]; exact dvd_mul_right _ _
  have le := (step hj).2.2 _ (positive k (by omega)).1 dv (by
    intro old
    exact (step (by omega : 3 ≤ k)).1 (earlier (by omega) old))
  have h := lt_of_le_of_ne le (unique (by omega) lt)
  rw [ej,ek] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- The coefficient omitted by the increasing list can only be the one
used on entry. -/
theorem no_hole {i r b j k u v w : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    (lo : i < j) (lt : j < k) (up : k ≤ b)
    (ej : a j = r*u) (ek : a k = r*v) (uw : u < w) (wv : w < v)
    (skip : bestPrime (a (i-2)) (a (i-1)) ≠ w) :
    ∃ l, j < l ∧ l < k ∧ a l = r*w := by
  have t := (dominates hi pr di new maxi (j:=k) (by omega) up).2 (by omega)
    (by rw [ek]; exact dvd_mul_right _ _)
  have old := used (by omega : 3 ≤ k) (Nat.mul_pos pr.pos (show 0 < w by omega))
    (by rw [t]; exact dvd_mul_right _ _)
    (by rw [ek]; exact Nat.mul_lt_mul_of_pos_left wv pr.pos)
  obtain ⟨l,hl,ll,el⟩ := mem_tab.mp old
  have il := after_intro hi pr di new hl el skip
  refine ⟨l,?_,by omega,el⟩
  rcases lt_trichotomy j l with h|h|h
  · exact h
  · subst l
    exact (uw.ne (Nat.eq_of_mul_eq_mul_left pr.pos (ej.symm.trans el))).elim
  · have tl := (dominates hi pr di new maxi (j:=l) (by omega) (by omega)).2 il
      (by rw [el]; exact dvd_mul_right _ _)
    exact (uw.not_gt (increases pr (by omega) h tl el ej)).elim

/-- A coefficient c is reached within 2c positions of the opening if
there has been no larger prime by then. -/
theorem reached {i r b c : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    (hc : 0 < c) (up : i+2*c ≤ b) : r*c ∈ tab (i+2*c) := by
  by_contra miss
  have many (k : ℕ) (hk : k ≤ c) : ∃ j d, i ≤ j ∧ j ≤ i+2*k ∧ k ≤ d ∧ a j = r*d ∧
      (k > 0 → i < j) := by
    induction k with
    | zero => exact ⟨i,bestPrime (a (i-2)) (a (i-1)),le_rfl,by simp,by omega,(opens hi pr di new).trans
        (mul_comm _ _),by omega⟩
    | succ k ih =>
      obtain ⟨j,d,_,jl,kd,ej,inc⟩ := ih (by omega)
      obtain ⟨l,lo,lu,dv⟩ : ∃ l, i+2*k < l ∧ l ≤ i+2*(k+1) ∧ r ∣ a l := by
        rcases (dominates hi pr di new maxi (j:=i+2*(k+1)) (by omega) (by omega)).1 with h|h
        · exact ⟨_,by omega,by omega,h⟩
        · exact ⟨_,by omega,by omega,h⟩
      obtain ⟨d',el⟩ := dv
      refine ⟨l,d',by omega,lu,?_,el,fun _ => by omega⟩
      by_cases k0 : k = 0
      · have pos := (positive l (by omega)).1
        rw [el] at pos
        have := Nat.pos_of_mul_pos_left pos
        omega
      have ij := inc (by omega)
      have tj := (dominates hi pr di new maxi (j:=j) (by omega) (by omega)).2 ij
        (by rw [ej]; exact dvd_mul_right _ _)
      have := increases pr (by omega) (by omega : j < l) tj ej el
      omega
  obtain ⟨j,d,_,l,cd,e,inc⟩ := many c le_rfl
  have ij := inc hc
  have tj := (dominates hi pr di new maxi (j:=j) (by omega) (by omega)).2 ij
    (by rw [e]; exact dvd_mul_right _ _)
  rcases cd.eq_or_lt with eq|lt
  · exact miss (mem_tab.mpr ⟨j,by omega,l,eq.symm ▸ e⟩)
  · exact miss (earlier (show j-1 ≤ i+2*c by omega)
      (used (by omega) (Nat.mul_pos pr.pos hc)
        (by rw [tj]; exact dvd_mul_right _ _)
        (by rw [e]; exact Nat.mul_lt_mul_of_pos_left lt pr.pos)))

theorem plus_one {p : ℕ} (pp : p.Prime) (hp : 2 < p) : ¬ (p+1).Prime := by
  intro pr
  have odd := pp.eq_two_or_odd.resolve_left (by omega)
  rcases pr.eq_two_or_odd with h|h <;> omega

/-- If rp is paired with a multiple rs of the same r, and p is the
largest prime in either coefficient, occurring only in p, it drives the next step. -/
theorem drives_pair {x y p r s : ℕ} (hx : 0 < x) (hy : 1 < y)
    (pp : p.Prime) (hp : 2 < p) (lt : p < r) (pr : r.Prime)
    (hs : 1 ≤ s) (small : s < p ∨ s = p+1)
    (pair : (x = r*p ∧ y = r*s) ∨ (x = r*s ∧ y = r*p)) :
    bestPrime x y = p := by
  have npr : ¬p ∣ r := fun d => lt.ne ((Nat.prime_dvd_prime_iff_eq pp pr).mp d)
  have ns : ¬p ∣ s := by
    rcases small with l | e
    · exact fun d => l.not_ge (Nat.le_of_dvd hs d)
    · rw [e,Nat.dvd_add_right dvd_rfl]
      exact pp.not_dvd_one
  have one : cnt x y p = 1 := by
    have no : ¬p ∣ r*s := fun d => (pp.dvd_mul.mp d).elim npr ns
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cnt,no]
  obtain ⟨pt,dv,rule⟩ := best_spec hx hy
  obtain ⟨cntt,le⟩ := rule p pp one
  set t := bestPrime x y
  have ne : t ≠ r := by
    intro eq
    rw [eq] at cntt
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cnt] at cntt
  have nr : ¬t ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq pt pr).mp d)
  have h : t ∣ p ∨ t ∣ s := by
    rw [pt.dvd_mul] at dv
    rcases pair with ⟨ex,ey⟩|⟨ex,ey⟩ <;>
      rw [ex,ey,pt.dvd_mul,pt.dvd_mul] at dv <;> tauto
  rcases h with d|d
  · exact (Nat.prime_dvd_prime_iff_eq pt pp).mp d
  have u := Nat.le_of_dvd hs d
  have nc := plus_one pp hp
  rcases small with l|e
  · omega
  have ne' : t ≠ p+1 := fun eq => nc (eq ▸ pt)
  omega

/-- Every sufficiently long block forces a p-step for each fixed odd
prime p. At the opening this is immediate when the cofactor equals p.
Otherwise rp occurs in the increasing list, paired on one side.
If its partner comes later, the coefficient p+1 cannot be skipped. -/
theorem forces_odd {i p r b : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ q : ℕ, q.Prime → (∃ z ∈ tab b, q ∣ z) → q ≤ r)
    (pp : p.Prime) (hp : 2 < p) (lt : p < r) (long : i+2*p+1 ≤ b) :
    ∃ n, i ≤ n ∧ n ≤ i+2*p+2 ∧ bestPrime (a (n-2)) (a (n-1)) = p := by
  by_cases opening : bestPrime (a (i-2)) (a (i-1)) = p
  · exact ⟨i,le_rfl,by omega,opening⟩
  obtain ⟨j,hj,jl,ej⟩ := mem_tab.mp (reached hi pr di new maxi pp.pos (by omega))
  have ij := after_intro hi pr di new hj ej opening
  have dj : r ∣ a j := by rw [ej]; exact dvd_mul_right _ _
  have tj := (dominates hi pr di new maxi (j:=j) (by omega) (by omega)).2 ij dj
  have gap : i+1 < j := by
    by_contra! l
    have h := follows hi pr di new
    rw [show i+1 = j by omega,ej] at h
    have := Nat.mul_lt_mul_of_pos_left pp.one_lt pr.pos
    omega
  by_cases prev : r ∣ a (j-1)
  · have t := (dominates hi pr di new maxi (j:=j-1) (by omega) (by omega)).2 (by omega) prev
    obtain ⟨s,es⟩ := prev
    have ps := (positive (j-1) (by omega)).1
    rw [es] at ps
    have l := increases pr (by omega) (by omega : j-1 < j) t es ej
    refine ⟨j+1,by omega,by omega,?_⟩
    rw [show j+1-2 = j-1 by omega, Nat.add_sub_cancel]
    exact drives_pair (positive _ (by omega : 1 ≤ j-1)).1 ((positive j hj).2 (by omega))
      pp hp lt pr (Nat.pos_of_mul_pos_left ps) (Or.inl l) (Or.inr ⟨es,ej⟩)
  have t : bestPrime (a (j+1-2)) (a (j+1-1)) = r := by
    apply mixed (by omega) pr
    · exact fun q hq h => maxi q hq (seen_mono (by omega) h)
    simp [cnt, show j+1-2 = j-1 by omega, prev, dj]
  have d := (step (by omega : 3 ≤ j+1)).2.1
  rw [t] at d
  obtain ⟨s,es⟩ := d
  have ps := increases pr (by omega) (by omega : j < j+1) tj ej es
  have eq : s = p+1 := by
    by_contra h
    have nc : bestPrime (a (i-2)) (a (i-1)) ≠ p+1 := fun e => plus_one pp hp (e ▸ (driver hi).1)
    obtain ⟨k,kl,ku,_⟩ := no_hole hi pr di new maxi ij (by omega : j < j+1)
      (by omega) ej es (by omega : p < p+1) (by omega) nc
    omega
  refine ⟨j+2,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel, show j+2-1 = j+1 by omega]
  exact drives_pair (positive j hj).1 ((positive (j+1) (by omega)).2 (by omega))
    pp hp lt pr (by omega) (Or.inr eq) (Or.inl ⟨ej,es⟩)

theorem infinitely_often {p : ℕ} (pp : p.Prime) (hp : 2 < p) (N : ℕ) :
    ∃ n, N < n ∧ 3 ≤ n ∧ bestPrime (a (n-2)) (a (n-1)) = p := by
  obtain ⟨i,r,hi,l,pr,di,new,maxi⟩ := long_block (p+N) (2*p+1)
  have b := seen_bound pr (seen_iff.mpr ⟨i,by omega,le_rfl,di⟩)
  obtain ⟨n,hn,_,e⟩ := forces_odd hi pr di new maxi pp hp (by omega) (by omega)
  exact ⟨n,by omega,by omega,e⟩

/-- Recurrence of a driver sweeps through all of its positive multiples. -/
theorem covers {p : ℕ} (often : ∀ N : ℕ, ∃ n, N < n ∧ 3 ≤ n ∧ bestPrime (a (n-2)) (a (n-1)) = p)
    {m : ℕ} (pos : 0 < m) (dvd : p ∣ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  have large (M : ℕ) : ∃ n, 3 ≤ n ∧ bestPrime (a (n-2)) (a (n-1)) = p ∧ M ≤ a n := by
    induction M with
    | zero =>
      obtain ⟨n,_,h,e⟩ := often 0
      exact ⟨n,h,e,by omega⟩
    | succ M ih =>
      obtain ⟨i,hi,t,l⟩ := ih
      obtain ⟨j,ij,hj,e⟩ := often i
      have d := (step hj).2.1
      rw [e,← t] at d
      have u := (step hi).2.2 _ (positive j (by omega)).1 d
        (fun old => (step hj).1 (earlier (by omega) old))
      have := unique (by omega) ij
      exact ⟨j,hj,e,by omega⟩
  obtain ⟨n,h,t,l⟩ := large (m+1)
  obtain ⟨i,hi,_,e⟩ := mem_tab.mp (used h pos (by rw [t]; exact dvd) (by omega))
  exact ⟨i,hi,e⟩

theorem beyond_two {m : ℕ} (hm : 0 < m) (nonpow : ¬∃ k : ℕ, m = 2^k) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨k,u,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ne : u ≠ 1 := by
    intro h
    exact nonpow ⟨k,by simpa [h] using e⟩
  obtain ⟨p,pp,d⟩ := Nat.exists_prime_and_dvd ne
  have hp : 2 < p := by
    have n := Nat.not_even_iff_odd.mpr odd
    have := pp.two_le
    by_contra! h
    exact n (even_iff_two_dvd.mpr ((by omega : p = 2) ▸ d))
  exact covers (infinitely_often pp hp) hm (by rw [e]; exact dvd_mul_of_dvd_right d _)

theorem support_tie {x y r : ℕ} (hx : 0 < x) (hy : 1 < y)
    (dx : r ∣ x) (dy : r ∣ y) (eq : bestPrime x y = r) :
    ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y) := by
  intro p pp
  have ne : cnt x y p ≠ 1 := by
    intro one
    have h := ((best_spec hx hy).2.2 p pp one).1
    simp [eq,cnt,dx,dy] at h
  by_cases l : p ∣ x <;> by_cases u : p ∣ y <;> simp [cnt,l,u] at ne ⊢

theorem tie_wins {x y r : ℕ} (pr : r.Prime) (hx : 0 < x) (hy : 1 < y)
    (dx : r ∣ x) (dy : r ∣ y) (maxi : bestPrime x y ≤ r)
    (same : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y)) : bestPrime x y = r := by
  have no : ¬∃ p ∈ (x*y).primeFactors, cnt x y p = 1 := by
    rintro ⟨p,h,e⟩
    have he := same _ (Nat.mem_primeFactors.mp h).1
    simp only [cnt,he] at e
    split at e <;> omega
  apply le_antisymm maxi
  simp only [bestPrime,if_neg no]
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pr,dvd_mul_of_dvd_left dx y,(Nat.mul_pos hx (by omega)).ne'⟩,by simp [cnt,dx,dy]⟩)

theorem tie_24 (p r : ℕ) (pp : p.Prime) :
    p ∣ r*2 ↔ p ∣ r*4 := by
  have h : p ∣ 4 ↔ p ∣ 2 := by
    rw [show 4 = 2*2 by rfl,pp.dvd_mul,or_self]
  rw [pp.dvd_mul,pp.dvd_mul,h]

theorem consecutive_no_tie {r u v : ℕ} (pr : r.Prime) (hr : 3 < r)
    (hu : 0 < u) (e : v = u+1)
    (same : ∀ p : ℕ, p.Prime → (p ∣ r*u ↔ p ∣ r*v)) : False := by
  have ne : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → False := by
    intro p pp du dv
    rw [e,Nat.dvd_add_right du] at dv
    exact pp.not_dvd_one dv
  obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have dr := (pp.dvd_mul.mp ((same _ pp).mpr (dvd_mul_of_dvd_right dv r))).resolve_right
    (fun du => ne p pp du dv)
  have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp dr
  subst p
  by_cases one : u = 1
  · have := Nat.le_of_dvd (by omega : 0 < v) dv
    omega
  obtain ⟨q,pq,du⟩ := Nat.exists_prime_and_dvd one
  have d := (pq.dvd_mul.mp ((same _ pq).mp (dvd_mul_of_dvd_right du r))).resolve_right
    (ne q pq du)
  exact ne r pr (((Nat.prime_dvd_prime_iff_eq pq pr).mp d) ▸ du) dv

theorem skipped_tie {r c u v : ℕ} (pr : r.Prime) (hr : 3 < r)
    (pc : c.Prime) (lc : c < r) (hu : 0 < u) (e : c = u+1) (f : v = u+2)
    (same : ∀ p : ℕ, p.Prime → (p ∣ r*u ↔ p ∣ r*v)) : u = 2 ∧ v = 4 ∧ c = 3 := by
  have lv : v < r := by
    have h := pr.eq_two_or_odd
    have g := pc.eq_two_or_odd
    omega
  have prime_of (z : ℕ) (hz : z = u ∨ z = v) (p : ℕ) (pp : p.Prime) (d : p ∣ z) : p = 2 := by
    have le := Nat.le_of_dvd (by omega : 0 < z) d
    have nr : ¬p ∣ r := fun h => (show p < r by omega).ne
      ((Nat.prime_dvd_prime_iff_eq pp pr).mp h)
    have hs := same p pp
    rw [pp.dvd_mul,pp.dvd_mul,or_iff_right nr,or_iff_right nr] at hs
    have du : p ∣ u := hz.elim (fun e => e ▸ d) (fun e => hs.mpr (e ▸ d))
    have dv := hs.mp du
    rw [f,Nat.dvd_add_right du] at dv
    exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv
  have eu := Nat.eq_prime_pow_of_unique_prime_dvd hu.ne'
    (fun h d => prime_of u (Or.inl rfl) _ h d)
  have ev := Nat.eq_prime_pow_of_unique_prime_dvd (show v ≠ 0 by omega)
    (fun h d => prime_of v (Or.inr rfl) _ h d)
  have div : u ∣ v := by
    conv_lhs => rw [eu]
    conv_rhs => rw [ev]
    apply Nat.pow_dvd_pow
    by_contra! h
    have le := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h.le
    omega
  rw [f,Nat.dvd_add_right dvd_rfl] at div
  have ub := Nat.le_of_dvd (by decide : 0 < 2) div
  by_cases one : u = 1
  · have imp := prime_of v (Or.inr rfl) 3 Nat.prime_three (by rw [show v=3 by omega])
    omega
  omega

theorem consecutive_coeffs {i j k b r u v : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    (l : i < j) (lt : j < k) (up : k ≤ b) (ej : a j = r*u) (ek : a k = r*v)
    (between : ∀ t, j < t → t < k → ¬r ∣ a t) :
    v ≠ bestPrime (a (i-2)) (a (i-1)) ∧ (v = u+1 ∨ (bestPrime (a (i-2)) (a (i-1)) = u+1 ∧ v = u+2)) := by
  have dv : r ∣ a j := ej.symm ▸ dvd_mul_right _ _
  have tj := (dominates hi pr di new maxi (j:=j) (by omega) (by omega)).2 l dv
  have uv := increases pr (by omega) lt tj ej ek
  have rule (w : ℕ) (uw : u < w) (wv : w < v) : bestPrime (a (i-2)) (a (i-1)) = w := by
    by_contra skip
    obtain ⟨t,jt,tk,et⟩ := no_hole hi pr di new maxi l lt up ej ek uw wv skip
    exact between t jt tk (by rw [et]; exact dvd_mul_right _ _)
  have ne : v ≠ bestPrime (a (i-2)) (a (i-1)) := by
    intro h
    have e := opens hi pr di new
    rw [← h,mul_comm,← ek] at e
    exact unique (by omega) (l.trans lt) e
  refine ⟨ne,?_⟩
  by_cases h : u+1 < v
  · have e := rule (u+1) (by omega) h
    by_cases g : u+2 < v
    · have := rule (u+2) (by omega) g
      omega
    omega
  omega

theorem repeated {i j b r v : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (hr : 3 < r)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    (l : i < j) (up : j+1 ≤ b) (ej : a j = r*v) (prev : r ∣ a (j-1)) :
    r ∣ a (j+1) ↔ bestPrime (a (i-2)) (a (i-1)) = 3 ∧ v = 4 := by
  have hj : 3 ≤ j+1 := by omega
  have hd : r ∣ a j := by rw [ej]; exact dvd_mul_right _ _
  have ub : bestPrime (a (j+1-2)) (a (j+1-1)) ≤ r := maxi _ (driver hj).1 (seen_mono (by omega) (driver_seen hj))
  have st : r ∣ a (j+1) ↔ bestPrime (a (j-1)) (a j) = r := by
    have e : bestPrime (a (j+1-2)) (a (j+1-1)) = bestPrime (a (j-1)) (a j) := by
      rw [show j+1-2 = j-1 by omega, Nat.add_sub_cancel]
    rw [← e]
    exact ⟨(dominates hi pr di new maxi (by omega) up).2 (by omega),
      fun eq => by rw [← eq]; exact (step hj).2.1⟩
  rw [st]
  have hx := (positive (j-1) (by omega)).1
  have hy := (positive j (by omega)).2 (by omega)
  have pc := (driver hi).1
  have lc := old_lt pr new pc (driver_seen hi)
  by_cases introPair : j = i+1
  · subst j
    rw [Nat.add_sub_cancel] at *
    have ev := follows hi pr di new
    have val : v = 1 := Nat.eq_of_mul_eq_mul_left pr.pos
      (by rw [← ej,ev,mul_one])
    have nc : ¬ bestPrime (a (i-2)) (a (i-1)) ∣ r := fun d => lc.ne ((Nat.prime_dvd_prime_iff_eq pc pr).mp d)
    constructor
    · intro e
      have div := (support_tie hx hy di hd e _ pc).mp (step hi).2.1
      rw [ev] at div
      exact (nc div).elim
    rintro ⟨_,h⟩
    omega
  obtain ⟨u,eu⟩ := prev
  have stepc := consecutive_coeffs hi pr di new maxi (by omega : i < j-1)
    (by omega : j-1 < j) (by omega) eu ej (by intro t h g; omega)
  have pu : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ hx : 0 < r*u)
  constructor
  · intro h
    have same := support_tie hx hy (show r ∣ a (j-1) by rw [eu]; exact dvd_mul_right _ _) hd h
    rw [eu,ej] at same
    rcases stepc.2 with e | ⟨e,f⟩
    · exact (consecutive_no_tie pr hr pu e same).elim
    · have ht := skipped_tie pr hr pc lc pu e f same
      exact ⟨ht.2.2,ht.2.1⟩
  rintro ⟨c3,h4⟩
  have u2 : u = 2 := by
    have ne : u ≠ bestPrime (a (i-2)) (a (i-1)) := by
      intro he
      have op := opens hi pr di new
      rw [← he,mul_comm,← eu] at op
      exact unique (by omega) (by omega : i < j-1) op
    omega
  have hmax : bestPrime (a (j-1)) (a j) ≤ r := by
    rwa [show j+1-2 = j-1 by omega, Nat.add_sub_cancel] at ub
  apply tie_wins pr hx hy (by rw [eu]; exact dvd_mul_right _ _) hd hmax
  rw [eu,ej,u2,h4]
  exact fun p hp => tie_24 p r hp

theorem pattern_step {u v c : ℕ} (pc : c.Prime) (hu : 0 < u)
    (_ne : u ≠ c) (nv : v ≠ c) (step : v = u+1 ∨ c = u+1 ∧ v = u+2) :
    (if v < c ∨ c = 3 ∧ 4 < v then v % 2 = 1 else v % 2 = 0) ↔
      (¬(if u < c ∨ c = 3 ∧ 4 < u then u % 2 = 1 else u % 2 = 0) ∨ c = 3 ∧ u = 4) := by
  have := pc.two_le
  have := pc.eq_two_or_odd
  split_ifs <;> omega

/-- Pair positions. The entry multiplier c is omitted. Its omission
flips the parity of the pair starts. Exactly for c=3 there is a second
flip, because 2r and 4r have identical prime support. -/
theorem phase {i r b : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (hr : 3 < r)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab b, p ∣ z) → p ≤ r)
    {j v : ℕ} (l : i < j) (up : j ≤ b) (ej : a j = r*v) :
    r ∣ a (j-1) ↔
      (if v < bestPrime (a (i-2)) (a (i-1)) ∨ bestPrime (a (i-2)) (a (i-1)) = 3 ∧ 4 < v then v % 2 = 1 else v % 2 = 0) := by
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih =>
    have pc := (driver hi).1
    have pc2 := pc.two_le
    by_cases init : j = i+1
    · subst j
      have val : v = 1 := Nat.eq_of_mul_eq_mul_left pr.pos
        (by rw [← ej,follows hi pr di new,mul_one])
      rw [val,Nat.add_sub_cancel,if_pos (Or.inl (by omega))]
      exact iff_of_true di rfl
    obtain ⟨k,ik,kj,d,inter⟩ : ∃ k, i < k ∧ k < j ∧ r ∣ a k ∧
        ∀ t, k < t → t < j → ¬r ∣ a t := by
      by_cases prev : r ∣ a (j-1)
      · exact ⟨j-1,by omega,by omega,prev,by intro t ht h; omega⟩
      have h := (dominates hi pr di new maxi (j:=j-1) (by omega) (by omega)).1.resolve_right prev
      rw [show j-1-1 = j-2 by omega] at h
      have f := follows hi pr di new
      have gap : i < j-2 := by
        by_contra! h'
        apply prev
        rw [show j-1 = i+1 by omega,f]
      refine ⟨j-2,gap,by omega,h,?_⟩
      intro t l u
      rwa [show t = j-1 by omega]
    obtain ⟨u,ek⟩ := d
    have g := consecutive_coeffs hi pr di new maxi ik kj up ek ej inter
    have hu := (positive k (by omega)).1
    rw [ek] at hu
    have ne : u ≠ bestPrime (a (i-2)) (a (i-1)) := by
      intro eq
      have h := opens hi pr di new
      rw [← eq,mul_comm,← ek] at h
      exact unique (by omega) ik h
    rw [pattern_step pc (Nat.pos_of_mul_pos_left hu) ne g.1 g.2,← ih k kj ik (by omega) ek]
    have eq : r ∣ a (j-1) ↔ r ∣ a (k+1) := by
      by_cases e : k+1 = j
      · subst j
        rw [Nat.add_sub_cancel,ek,ej]
        exact iff_of_true (dvd_mul_right _ _) (dvd_mul_right _ _)
      exact iff_of_false (inter _ (by omega) (by omega)) (inter _ (by omega) (by omega))
    rw [eq]
    by_cases prev : r ∣ a (k-1)
    · simp only [prev,not_true_eq_false,false_or]
      exact repeated hi pr hr di new maxi ik (by omega) ek prev
    have t : bestPrime (a (k+1-2)) (a (k+1-1)) = r := by
      apply mixed (by omega) pr
      · exact fun p hp s => maxi p hp (seen_mono (by omega) s)
      simp [cnt,show k+1-2 = k-1 by omega,prev,ek]
    exact iff_of_true (by rw [← t]; exact (step (by omega : 3 ≤ k+1)).2.1) (Or.inl prev)

theorem special_pair {x y r e : ℕ} (pr : r.Prime) (hr : 3 < r) (he : 0 < e)
    (pair : (x = r*r ∧ y = r*2^e) ∨ (x = r*2^e ∧ y = r*r)) :
    bestPrime x y = 2 := by
  have p : 0 < (2:ℕ)^e := by positivity
  have big : 1 < r*2^e := (show 1 < r by omega).trans_le (Nat.le_mul_of_pos_right _ p)
  have big' : 1 < r*r := pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ pr.pos)
  have hx : 0 < x := by rcases pair with h|h <;> omega
  have hy : 1 < y := by rcases pair with h|h <;> omega
  have nr : ¬2 ∣ r := fun d => (show 2 ≠ r by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d)
  have nr' : ¬2 ∣ r*r := fun d => (Nat.prime_two.dvd_mul.mp d).elim nr nr
  have yes : 2 ∣ r*2^e := dvd_mul_of_dvd_right (dvd_pow_self 2 he.ne') _
  have one : cnt x y 2 = 1 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cnt,yes,nr']
  obtain ⟨pt,d,rule⟩ := best_spec hx hy
  have tn := (rule 2 Nat.prime_two one).1
  set t := bestPrime x y
  have diff : t ≠ r := by
    intro eq
    rw [eq] at tn
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cnt] at tn
  have nd : ¬t ∣ r := fun h => diff ((Nat.prime_dvd_prime_iff_eq pt pr).mp h)
  have d2 : t ∣ 2^e := by
    rw [pt.dvd_mul] at d
    rcases pair with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k,pt.dvd_mul,pt.dvd_mul] at d <;> tauto
  exact (Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow d2)

theorem after_square {i j r : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab j, p ∣ z) → p ≤ r)
    (l : i < j) (sq : a j = r*r) (prev : ¬r ∣ a (j-1)) :
    a (j+1) = r*(r+1) := by
  have h3 : 3 ≤ j+1 := by omega
  have t : bestPrime (a (j+1-2)) (a (j+1-1)) = r := by
    apply mixed h3 pr
    · simpa using maxi
    simp [cnt,show j+1-2 = j-1 by omega,prev,sq]
  have tj := (dominates hi pr di new maxi (j:=j) l.le le_rfl).2 l
    (by rw [sq]; exact dvd_mul_right _ _)
  have old : r*(r+1) ∉ tab j := by
    intro h
    obtain ⟨u,hu,lu,eu⟩ := mem_tab.mp h
    have hc := old_lt pr new (driver hi).1 (driver_seen hi)
    have iu := after_intro hi pr di new hu eu (by omega)
    rcases lu.eq_or_lt with eq|lt
    · subst u
      have := Nat.eq_of_mul_eq_mul_left pr.pos (eu.symm.trans sq)
      omega
    have tu := (dominates hi pr di new maxi (j:=u) iu.le lu).2 iu
      (by rw [eu]; exact dvd_mul_right _ _)
    have := increases pr (by omega) lt tu eu sq
    omega
  have d := (step h3).2.1
  rw [t] at d
  obtain ⟨v,ev⟩ := d
  have inc := increases pr (by omega) (by omega : j < j+1) tj sq ev
  have ub := (step h3).2.2 _ (Nat.mul_pos pr.pos (Nat.succ_pos r))
    (by rw [t]; exact dvd_mul_right _ _) (by simpa using old)
  exact le_antisymm ub (by rw [ev]; exact Nat.mul_le_mul_left r inc)

/-- A square in the block with the matching orientation supplies a 2-step. -/
theorem success {i j r e : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (hr : 3 < r)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab j, p ∣ z) → p ≤ r)
    (l : i < j) (sq : a j = r*r)
    (matchup : (bestPrime (a (i-2)) (a (i-1)) ≠ 3 ∧ r+1 = 2^e) ∨ (bestPrime (a (i-2)) (a (i-1)) = 3 ∧ r = 2^e+1)) :
    ∃ n, j < n ∧ n ≤ j+2 ∧ bestPrime (a (n-2)) (a (n-1)) = 2 := by
  have lc := old_lt pr new (driver hi).1 (driver_seen hi)
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have hr5 : 4 < r := by omega
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero] at matchup
    omega
  have ph := phase hi pr hr di new maxi l le_rfl sq
  rcases matchup with ⟨c,pow⟩ | ⟨c,pow⟩
  · have prev : ¬r ∣ a (j-1) := by rw [ph,if_neg (by omega)]; omega
    have eq := after_square hi pr di new maxi l sq prev
    rw [pow] at eq
    refine ⟨j+2,by omega,by omega,?_⟩
    rw [Nat.add_sub_cancel,show j+2-1 = j+1 by omega]
    exact special_pair pr hr he (Or.inl ⟨sq,eq⟩)
  have prev : r ∣ a (j-1) := ph.mpr (by rw [if_pos (by omega)]; exact odd)
  have gap : i < j-1 := by
    by_contra! h
    have eq := follows hi pr di new
    rw [show i+1 = j by omega,sq] at eq
    have := Nat.mul_lt_mul_of_pos_left pr.one_lt pr.pos
    omega
  obtain ⟨u,eu⟩ := prev
  have g := consecutive_coeffs hi pr di new maxi gap (by omega : j-1 < j) le_rfl eu sq
    (by intro t l h; omega)
  have eq : u = 2^e := by omega
  rw [eq] at eu
  refine ⟨j+1,by omega,by omega,?_⟩
  rw [show j+1-2 = j-1 by omega,Nat.add_sub_cancel]
  exact special_pair pr hr he (Or.inr ⟨eu,sq⟩)

theorem multiplier_bound {k r c : ℕ} (hk : 3 ≤ k) (pr : r.Prime)
    (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab k, p ∣ z) → p ≤ r)
    (tk : bestPrime (a (k-2)) (a (k-1)) = r) (ek : a k = r*c) : c < 2*r := by
  obtain ⟨q,pq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul r pr.ne_zero
  have fresh : r*q ∉ tab k := fun h => lt.not_ge (maxi q pq ⟨_,h,dvd_mul_left _ _⟩)
  have ub := (step hk).2.2 _ (Nat.mul_pos pr.pos pq.pos) (by rw [tk]; exact dvd_mul_right _ _)
    (fun h => fresh (earlier (by omega) h))
  have h : a k < r*q := lt_of_le_of_ne ub (fun e => fresh (mem_tab.mpr ⟨k,by omega,le_rfl,e⟩))
  rw [ek] at h
  exact (Nat.lt_of_mul_lt_mul_left h).trans_le le

theorem two_only {x y r : ℕ} (pr : r.Prime) (hr : 3 < r) (hx : 0 < x) (hy : 1 < y)
    (dx : r ∣ x) (dy : r ∣ y) (t : bestPrime x y = 2) :
    cnt x y 2 = 1 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → (p ∣ x ↔ p ∣ y) := by
  have all : ∀ p : ℕ, p.Prime → cnt x y p = 1 → cnt x y 2 = 1 ∧ p ≤ 2 := by
    have e := (best_spec hx hy).2.2
    rwa [t] at e
  have same (p : ℕ) (pp : p.Prime) (no : cnt x y p ≠ 1) : p ∣ x ↔ p ∣ y := by
    by_cases u : p ∣ x <;> by_cases v : p ∣ y <;> simp [cnt,u,v] at no ⊢
  constructor
  · by_contra h
    have g := tie_wins pr hx hy dx dy (by omega : bestPrime x y ≤ r)
      (fun p pp => same p pp (fun e => h (all p pp e).1))
    omega
  exact fun p pp ne => same p pp (fun e => ne (le_antisymm (all p pp e).2 pp.two_le))

theorem parts {r u v : ℕ} (pr : r.Prime) (hr : 3 < r)
    (u1 : 1 < u) (l : u < v) (b : v < 2*r) (gap : v ≤ u+2)
    (t : bestPrime (r*u) (r*v) = 2) :
    v = u+1 ∧ ((u = r ∧ ∃ e : ℕ, v = 2^e) ∨ (v = r ∧ ∃ e : ℕ, u = 2^e)) := by
  have hx := Nat.mul_pos pr.pos (show 0 < u by omega)
  have hy := pr.one_lt.trans_le (Nat.le_mul_of_pos_right r (by omega : 0 < v))
  obtain ⟨one,same⟩ := two_only pr hr hx hy (dvd_mul_right _ _) (dvd_mul_right _ _) t
  have nr : ¬2 ∣ r := fun d => (show 2 ≠ r by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d)
  simp only [cnt,Nat.prime_two.dvd_mul,or_iff_right nr] at one
  have diff : (2 ∣ u ∧ ¬2 ∣ v) ∨ (2 ∣ v ∧ ¬2 ∣ u) := by
    split_ifs at one <;> omega
  have eq : v = u+1 := by omega
  have factors (p : ℕ) (pp : p.Prime) (ne : p ≠ 2) (d : p ∣ u ∨ p ∣ v) : p = r := by
    by_contra h
    have nd : ¬p ∣ r := fun z => h ((Nat.prime_dvd_prime_iff_eq pp pr).mp z)
    have e := same p pp ne
    rw [pp.dvd_mul,pp.dvd_mul,or_iff_right nd,or_iff_right nd] at e
    have du := d.elim id e.mpr
    have dv := e.mp du
    rw [eq,Nat.dvd_add_right du] at dv
    exact pp.not_dvd_one dv
  have split (x y : ℕ) (pair : x=u ∧ y=v ∨ x=v ∧ y=u) (no : ¬2 ∣ x) :
      x = r ∧ ∃ e : ℕ, y = 2^e := by
    obtain ⟨p,pp,d⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have e := factors p pp (fun h => no (h ▸ d))
      (pair.elim (fun h => Or.inl (h.1 ▸ d)) (fun h => Or.inr (h.1 ▸ d)))
    have ex := Nat.eq_of_dvd_of_lt_two_mul (by omega : x ≠ 0) (e ▸ d : r ∣ x) (by omega)
    have ny : y ≠ r := by omega
    refine ⟨ex,_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega : y ≠ 0) ?_⟩
    intro q pq dy
    by_contra ne
    have er := factors q pq ne (pair.elim (fun h => Or.inr (h.2 ▸ dy)) (fun h => Or.inl (h.2 ▸ dy)))
    exact ny (Nat.eq_of_dvd_of_lt_two_mul (by omega : y ≠ 0) (er ▸ dy : r ∣ y) (by omega))
  refine ⟨eq,?_⟩
  rcases diff with ⟨_,h⟩|⟨_,h⟩
  · exact Or.inr (split v u (Or.inr ⟨rfl,rfl⟩) h)
  · exact Or.inl (split u v (Or.inl ⟨rfl,rfl⟩) h)

theorem inherited {i j r : ℕ} (hi : 3 ≤ i) (pr : r.Prime)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (eq : j-1 = i+1) (eu : a (j-1) = r) :
    bestPrime (a (j-2)) (a (j-1)) = bestPrime (a (i-2)) (a (i-1)) := by
  have ti := (driver hi).1
  have lc := old_lt pr new ti (driver_seen hi)
  have oi := opens hi pr di new
  have tc := (driver (by omega : 3 ≤ j))
  have nd : ¬bestPrime (a (i-2)) (a (i-1)) ∣ r := fun d => lc.ne ((Nat.prime_dvd_prime_iff_eq ti pr).mp d)
  have hw := tc.2.2 _ ti (show cnt (a (j-2)) (a (j-1)) (bestPrime (a (i-2)) (a (i-1))) = 1 by
    rw [show j-2 = i by omega,eu]
    simp [cnt,(step hi).2.1,nd])
  set u := bestPrime (a (j-2)) (a (j-1))
  have dn : ¬u ∣ r := by
    intro d
    have := hw.1
    rw [show j-2 = i by omega,eu,oi] at this
    simp [cnt,d,dvd_mul_of_dvd_right d (bestPrime (a (i-2)) (a (i-1)))] at this
  rw [show j-2 = i by omega,eu,oi] at tc
  exact (Nat.prime_dvd_prime_iff_eq tc.1 ti).mp
    ((tc.1.dvd_mul.mp (tc.2.1.resolve_right dn)).resolve_right dn)

theorem late_two {i j r : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (hr : 3 < r)
    (di : r ∣ a i) (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab j, p ∣ z) → p ≤ r)
    (l : i+1 < j) (t : bestPrime (a (j+1-2)) (a (j+1-1)) = 2) :
    ∃ k e : ℕ, i < k ∧ k ≤ j ∧ a k = r*r ∧
      ((bestPrime (a (i-2)) (a (i-1)) ≠ 3 ∧ r+1 = 2^e) ∨ (bestPrime (a (i-2)) (a (i-1)) = 3 ∧ r = 2^e+1)) := by
  have dv := (dominates hi pr di new maxi (j:=j) (by omega) le_rfl).1
  have no : cnt (a (j-1)) (a j) r ≠ 1 := by
    intro one
    have h := mixed (by omega : 3 ≤ j+1) pr (by simpa using maxi)
      (by rw [show j+1-2 = j-1 by omega,Nat.add_sub_cancel]; exact one)
    omega
  have both : r ∣ a (j-1) ∧ r ∣ a j := by
    rcases dv with d|d
    · exact ⟨d, by by_contra hn; simp [cnt,d,hn] at no⟩
    · exact ⟨by by_contra hn; simp [cnt,d,hn] at no, d⟩
  have tj := (dominates hi pr di new maxi (j:=j) (by omega) le_rfl).2 (by omega) both.2
  obtain ⟨u,eu⟩ := both.1
  obtain ⟨v,ev⟩ := both.2
  have b := multiplier_bound (by omega : 3 ≤ j) pr maxi tj ev
  have c := consecutive_coeffs hi pr di new maxi (by omega : i < j-1)
    (by omega : j-1 < j) le_rfl eu ev (by intro k lo up; omega)
  have u1 : 1 < u := by
    have pu := (positive (j-1) (by omega)).1
    rw [eu] at pu
    have pos := Nat.pos_of_mul_pos_left pu
    by_contra! h
    rw [show u=1 by omega,mul_one] at eu
    have eq := injective (by omega : 1 ≤ j-1) (by omega : 1 ≤ i+1) (eu.trans (follows hi pr di new).symm)
    have t0 := inherited hi pr di new eq eu
    have := old_lt pr new (driver hi).1 (driver_seen hi)
    omega
  rw [show j+1-2 = j-1 by omega,Nat.add_sub_cancel,eu,ev] at t
  obtain ⟨adj,cases⟩ := parts pr hr u1 (by omega) b (by omega) t
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have lc := old_lt pr new (driver hi).1 (driver_seen hi)
  have ph := (phase hi pr hr di new maxi (by omega : i < j) le_rfl ev).mp both.1
  rcases cases with ⟨rfl,e,ep⟩|⟨rfl,e,ep⟩
  · refine ⟨j-1,e,by omega,by omega,eu,Or.inl ?_⟩
    split at ph <;> omega
  · refine ⟨j,e,by omega,le_rfl,ev,Or.inr ?_⟩
    split at ph <;> omega

theorem power_step (all : Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m}) (N : ℕ) :
    ∃ m e : ℕ, N < m ∧ 3 ≤ m ∧ a m = 2^e ∧ bestPrime (a (m-2)) (a (m-1)) = 2 := by
  let b := (tab (N+2)).toFinset.sup id
  have h : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  obtain ⟨m,hm,he⟩ := all h
  change 1 ≤ m at hm
  have l : N+2 < m := by
    by_contra! l
    have le : a m ≤ b := Finset.le_sup (f:=id)
      (List.mem_toFinset.mpr (in_tab hm l))
    rw [he] at le
    exact (Nat.lt_two_pow_self (n:=b)).not_ge le
  have d := (step (by omega : 3 ≤ m)).2.1
  have pt := (driver (by omega : 3 ≤ m)).1
  rw [he] at d
  exact ⟨m,b,by omega,by omega,he,(Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp
    (pt.dvd_of_dvd_pow d)⟩

theorem largest {p j : ℕ} (pp : p.Prime) (seen : (∃ z ∈ tab j, p ∣ z)) :
    ∃ r : ℕ, p ≤ r ∧ r.Prime ∧ (∃ z ∈ tab j, r ∣ z) ∧ ∀ q : ℕ, q.Prime → (∃ z ∈ tab j, q ∣ z) → q ≤ r := by
  classical
  let P := fun q : ℕ => q.Prime ∧ (∃ z ∈ tab j, q ∣ z)
  let r := Nat.findGreatest P j
  have h : P r := Nat.findGreatest_spec (P:=P) (seen_bound pp seen) ⟨pp,seen⟩
  have ub (q : ℕ) (pq : q.Prime) (sq : (∃ z ∈ tab j, q ∣ z)) : q ≤ r := by
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=P) lt (seen_bound pq sq) ⟨pq,sq⟩
  exact ⟨r,ub _ pp seen,h.1,h.2,ub⟩

/-- The first 2-step after a late pure power of two cannot be inherited. -/
theorem necessary (all : Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m}) (N : ℕ) :
    ∃ r i k e : ℕ, N < r ∧ 3 < r ∧ r.Prime ∧ 3 ≤ i ∧ r ∣ a i ∧ ¬(∃ z ∈ tab (i-1), r ∣ z) ∧
      i < k ∧ a k = r*r ∧ (∀ p : ℕ, p.Prime → (∃ z ∈ tab k, p ∣ z) → p ≤ r) ∧
      ((bestPrime (a (i-2)) (a (i-1)) ≠ 3 ∧ r+1 = 2^e) ∨ (bestPrime (a (i-2)) (a (i-1)) = 3 ∧ r = 2^e+1)) := by
  classical
  obtain ⟨p,lp,pp⟩ := Nat.exists_infinite_primes (N+4)
  obtain ⟨m,f,lm,hm,em,_⟩ := power_step all (p*p+1)
  have ex : ∃ n, m < n ∧ bestPrime (a (n-2)) (a (n-1)) = 2 := by
    obtain ⟨n,_,l,_,_,t⟩ := power_step all m
    exact ⟨n,l,t⟩
  let j := Nat.find ex - 1
  have en : Nat.find ex = j+1 := (Nat.sub_add_cancel (by have := (Nat.find_spec ex).1; omega)).symm
  have fnd := Nat.find_spec ex
  rw [en] at fnd
  obtain ⟨r,lr,pr,sr,maxi⟩ := largest pp (seen_mono (by omega : p*p+1 ≤ j) (by_square pp))
  obtain ⟨i,li,ij,di,new⟩ := first_time sr
  have ri := seen_bound pr (seen_iff.mpr ⟨i,li,le_rfl,di⟩)
  have hi : 3 ≤ i := by omega
  have hr : 3 < r := by omega
  have no : ¬ r ∣ a m := by
    rw [em]
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)
    omega
  have l : i+1 < j := by
    by_contra! l
    have h := follows hi pr di new
    rcases ij.eq_or_lt with e|lt
    · have d := (step (by omega : 3 ≤ j+1)).2.1
      rw [fnd.2,← e,h] at d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d
      omega
    have hij : j = i+1 := by omega
    have t := inherited (j:=j+1) hi pr di new (by omega)
      (by rw [Nat.add_sub_cancel,hij,h])
    have mi : m < i := by
      by_contra! l
      apply no
      rcases l.eq_or_lt with e|g
      · rwa [← e]
      rw [show m = i+1 by omega,h]
    exact Nat.find_min ex (by omega : i < Nat.find ex) ⟨mi,t.symm.trans fnd.2⟩
  obtain ⟨k,e,ik,kj,ek,good⟩ := late_two hi pr hr di new maxi l fnd.2
  exact ⟨r,i,k,e,by omega,hr,pr,hi,di,new,ik,ek,
    fun q h s => maxi q h (seen_mono kj s),good⟩

theorem square_eventually {r : ℕ} (pr : r.Prime) (hr : 3 < r) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = r*r :=
  covers (infinitely_often pr (by omega)) (Nat.mul_pos pr.pos pr.pos) (dvd_mul_right _ _)

/-- The test uses only prime terms, not the entire set of divisors
that have occurred. A square cannot introduce a larger prime. -/
theorem prime_test {j r : ℕ} (pr : r.Prime) (hr : 3 < r) (sq : a j = r*r) :
    (∀ p : ℕ, p.Prime → (∃ z ∈ tab j, p ∣ z) → p ≤ r) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ j → (a k).Prime → a k ≤ r := by
  constructor
  · exact fun h k hk l pp => h _ pp ⟨a k,in_tab hk l,dvd_rfl⟩
  intro h p pp seen
  by_contra! l
  obtain ⟨i,li,ij,di,new⟩ := first_time seen
  have := seen_bound pp (seen_iff.mpr ⟨i,li,le_rfl,di⟩)
  have hi : 3 ≤ i := by omega
  rcases ij.eq_or_lt with e|lt
  · rw [e,sq,pp.dvd_mul,or_self] at di
    exact l.ne ((Nat.prime_dvd_prime_iff_eq pp pr).mp di).symm
  have e := follows hi pp di new
  have hl := h (i+1) (by omega) (by omega) (by rw [e]; exact pp)
  omega

theorem opening {r t : ℕ} (pr : r.Prime) (hr : 3 < r) (ht : 1 ≤ t) (et : a t = r) :
    ∃ i, 3 ≤ i ∧ r ∣ a i ∧ ¬(∃ z ∈ tab (i-1), r ∣ z) ∧ t = i+1 ∧ (a (t-1) = 3*r ↔ bestPrime (a (i-2)) (a (i-1)) = 3) := by
  obtain ⟨i,li,_,di,new⟩ := first_time (by_square pr)
  have := seen_bound pr (seen_iff.mpr ⟨i,li,le_rfl,di⟩)
  have hi : 3 ≤ i := by omega
  have eq := injective ht (show 1 ≤ i+1 by omega) (et.trans (follows hi pr di new).symm)
  refine ⟨i,hi,di,new,eq,?_⟩
  rw [eq,Nat.add_sub_cancel,opens hi pr di new]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_right pr.pos e,fun e => by rw [e]⟩

/-- Each arithmetically matched prime whose square comes before the
next prime yields a return to driver 2. -/
theorem test_ok {r t e j : ℕ} (hr : 3 < r) (pr : r.Prime)
    (ht : 1 ≤ t) (et : a t = r)
    (orient : (a (t-1) ≠ 3*r ∧ r+1 = 2^e) ∨ (a (t-1) = 3*r ∧ r = 2^e+1))
    (hj : 1 ≤ j) (sq : a j = r*r)
    (check : ∀ k : ℕ, 1 ≤ k → k ≤ j → (a k).Prime → a k ≤ r) :
    ∃ n, r < n ∧ 3 ≤ n ∧ bestPrime (a (n-2)) (a (n-1)) = 2 := by
  obtain ⟨i,hi,di,new,_,rule⟩ := opening pr hr ht et
  have ri := seen_bound pr (seen_iff.mpr ⟨i,by omega,le_rfl,di⟩)
  have ij := after_intro hi pr di new hj sq
    (old_lt pr new (driver hi).1 (driver_seen hi)).ne
  have ma := (prime_test pr hr sq).mpr check
  obtain ⟨n,l,_,h⟩ := success (e:=e) hi pr hr di new ma ij sq (by
    simpa only [ne_eq,rule] using orient)
  exact ⟨n,by omega,by omega,h⟩

theorem test_required (all : Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m}) (N : ℕ) :
    ∃ r t e : ℕ, N < r ∧ 3 < r ∧ r.Prime ∧ 1 ≤ t ∧ a t = r ∧
      ((a (t-1) ≠ 3*r ∧ r+1 = 2^e) ∨ (a (t-1) = 3*r ∧ r = 2^e+1)) ∧
      ∃ j : ℕ, 1 ≤ j ∧ a j = r*r ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ j → (a k).Prime → a k ≤ r := by
  obtain ⟨r,i,j,e,l,hr,pr,hi,di,new,ij,sq,h,orient⟩ := necessary all N
  refine ⟨r,i+1,e,l,hr,pr,by omega,follows hi pr di new,?_,
    j,by omega,sq,(prime_test pr hr sq).mp h⟩
  rw [Nat.add_sub_cancel,opens hi pr di new]
  have rule : bestPrime (a (i-2)) (a (i-1))*r = 3*r ↔ bestPrime (a (i-2)) (a (i-1)) = 3 := ⟨fun h => Nat.eq_of_mul_eq_mul_right pr.pos h,
    fun h => by rw [h]⟩
  simpa only [ne_eq,rule] using orient

/-- Before r², all r-1 earlier multiples must fit in this block. -/
theorem square_cost {i r k : ℕ} (hi : 3 ≤ i) (pr : r.Prime) (di : r ∣ a i)
    (new : ¬(∃ z ∈ tab (i-1), r ∣ z)) (ik : i < k) (sq : a k = r*r)
    (maxi : ∀ p : ℕ, p.Prime → (∃ z ∈ tab k, p ∣ z) → p ≤ r) : i+r ≤ k+1 := by
  have t := (dominates hi pr di new maxi (j:=k) ik.le le_rfl).2 ik
    (by rw [sq];exact dvd_mul_right _ _)
  have sub : (Finset.Ico 1 r).image (fun u => r*u) ⊆ (Finset.Ico i k).image a := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,g⟩ := Finset.mem_Ico.mp hu
    have old := used (by omega : 3 ≤ k) (Nat.mul_pos pr.pos l)
      (by rw [t]; exact dvd_mul_right _ _)
      (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left g pr.pos)
    obtain ⟨j,hj,jk,ej⟩ := mem_tab.mp old
    have le : i ≤ j := by
      by_contra! lt
      exact new (seen_iff.mpr ⟨j,hj,by omega,by rw [ej];exact dvd_mul_right _ _⟩)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Ico.mpr ⟨le,by omega⟩,ej⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left pr.pos e),
    Nat.card_Ico, Nat.card_Ico] at h
  omega

theorem special_gap {r e : ℕ} (pr : r.Prime) (lr : 524309 ≤ r)
    (spec : r+1 = 2^e ∨ r = 2^e+1) : 2147483647 ≤ r := by
  by_contra! lt
  have l : 20 ≤ e := by
    by_contra! small
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 19 by omega)
    norm_num at h
    omega
  have u : e ≤ 30 := by
    by_contra! big
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 31 ≤ e by omega)
    norm_num at h
    omega
  have h : ¬(2^e-1).Prime ∧ ¬(2^e+1).Prime := by
    interval_cases e <;> constructor <;> norm_num
  rcases spec with eq|eq
  · exact h.1 (by rwa [← eq,Nat.add_sub_cancel])
  · exact h.2 (eq ▸ pr)

/-- A finite-to-global bound. The two numerical premises concern only
the finite prefix. They are inputs here, not kernel-certified data. -/
theorem next_window (crossing : 524309 ∣ a 18538563)
    (quiet : ∀ n, 976 < n → n ≤ 20000000 → bestPrime (a (n-2)) (a (n-1)) ≠ 2)
    {n : ℕ} (lo : 976 < n) (tn : bestPrime (a (n-2)) (a (n-1)) = 2) : 4294967294 ≤ n := by
  classical
  have ex : ∃ m, 976 < m ∧ bestPrime (a (m-2)) (a (m-1)) = 2 := ⟨n,lo,tn⟩
  let j := Nat.find ex - 1
  have en : Nat.find ex = j+1 := (Nat.sub_add_cancel (by have := (Nat.find_spec ex).1; omega)).symm
  have fnd := Nat.find_spec ex
  rw [en] at fnd
  have big : 20000000 < j+1 := by
    by_contra! h
    exact quiet _ fnd.1 h fnd.2
  have p : Nat.Prime 524309 := by norm_num
  obtain ⟨r,lr,pr,sr,maxi⟩ := largest p
    (seen_iff.mpr ⟨18538563,by omega,(by omega : 18538563 ≤ j),crossing⟩)
  obtain ⟨i,li,ij,di,new⟩ := first_time sr
  have ri := seen_bound pr (seen_iff.mpr ⟨i,li,le_rfl,di⟩)
  have hi : 3 ≤ i := by omega
  have hr : 3 < r := by omega
  have l : i+1 < j := by
    by_contra! l
    have h := follows hi pr di new
    rcases ij.eq_or_lt with e|lt
    · have d := (step (by omega : 3 ≤ j+1)).2.1
      rw [fnd.2,← e,h] at d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d
      omega
    have t := inherited (j:=j+1) hi pr di new (by omega)
      (by rw [Nat.add_sub_cancel,show j = i+1 by omega,h])
    exact Nat.find_min ex (by omega : i < Nat.find ex) ⟨by omega,t.symm.trans fnd.2⟩
  obtain ⟨k,e,ik,kj,ek,good⟩ := late_two hi pr hr di new maxi l fnd.2
  have lb := special_gap (e:=e) pr lr (by omega)
  have c := square_cost hi pr di new ik ek (fun q h s => maxi q h (seen_mono kj s))
  have nn := Nat.find_min' ex (show 976 < n ∧ bestPrime (a (n-2)) (a (n-1)) = 2 from ⟨lo,tn⟩)
  omega

/-- Three finite observations suffice to exclude 64 throughout this
much longer range. See the independent simulations for those inputs. -/
theorem bound64 (h32 : a 976 = 32) (crossing : 524309 ∣ a 18538563)
    (quiet : ∀ n, 976 < n → n ≤ 20000000 → bestPrime (a (n-2)) (a (n-1)) ≠ 2)
    {n : ℕ} (hn : 1 ≤ n) (eq : a n = 64) : 4294967294 ≤ n := by
  have h : 3 ≤ n := by
    by_contra! l
    rcases (by omega : n = 1 ∨ n = 2) with e | e
    · rw [e,first] at eq
      omega
    · rw [e,second] at eq
      omega
  have p := (driver h).1
  have dv := (step h).2.1
  rw [eq,show 64 = 2^6 by rfl] at dv
  have t := (Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp (p.dvd_of_dvd_pow dv)
  obtain ⟨i,li,l,ei⟩ := mem_tab.mp
    (used h (show 0 < 32 by decide) (by rw [t];decide) (by omega))
  have e := injective li (show 1 ≤ 976 by decide) (ei.trans h32.symm)
  exact next_window crossing quiet (by omega) t

/-- Finite certificate using the displayed terms as hints. Check the
driver, freshness and all smaller multiples. Index 0 is a dummy zero. -/
theorem prefix_sound (s : List ℕ) (h0 : s.getD 0 0 = 0) (h1 : s.getD 1 0 = 1)
    (h2 : s.getD 2 0 = 2)
    (cert : (List.range s.length).all (fun i =>
      if i < 3 then true else
        let p := bestPrime (s.getD (i-2) 0) (s.getD (i-1) 0)
        let m := s.getD i 0
        decide (0 < m) && decide (p ∣ m) && decide (m ∉ s.take i) &&
        (List.range (m/p)).all (fun k => decide (p*k ∈ s.take i))) = true) :
    ∀ i : ℕ, 1 ≤ i → i < s.length → a i = s.getD i 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi l
    by_cases one : i = 1
    · rw [one,first,h1]
    by_cases two : i = 2
    · rw [two,second,h2]
    have h3 : 3 ≤ i := by omega
    have eq : bestPrime (s.getD (i-2) 0) (s.getD (i-1) 0) = bestPrime (a (i-2)) (a (i-1)) := by
      rw [← ih (i-2) (by omega) (by omega) (by omega),← ih (i-1) (by omega) (by omega) (by omega)]
    have test := List.all_eq_true.mp cert i (List.mem_range.mpr l)
    simp only [if_neg (not_lt.mpr h3),eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
    obtain ⟨⟨⟨pos,d⟩,fresh⟩,lower⟩ := test
    have old (x : ℕ) (px : 0 < x) : x ∈ s.take i ↔ x ∈ tab (i-1) := by
      rw [List.mem_iff_getElem,mem_tab]
      constructor
      · rintro ⟨j,hj,ej⟩
        have lt : j < i := by rw [List.length_take] at hj; omega
        rw [List.getElem_take,← List.getD_eq_getElem _ 0 (by omega)] at ej
        by_cases z : j = 0
        · rw [z,h0] at ej
          omega
        exact ⟨j,by omega,by omega,(ih j lt (by omega) (by omega)).trans ej⟩
      · rintro ⟨j,hj,u,e⟩
        refine ⟨j,by rw [List.length_take]; omega,?_⟩
        rw [List.getElem_take,← List.getD_eq_getElem _ 0 (by omega),← ih j (by omega) hj (by omega),e]
    apply le_antisymm ((step h3).2.2 _ pos d (fun h => fresh ((old _ pos).mpr h)))
    by_contra! lt
    obtain ⟨k,ek⟩ := (step h3).2.1
    obtain ⟨m,em⟩ := d
    have pt := (driver h3).1
    have km : k < s.getD i 0 / bestPrime (a (i-2)) (a (i-1)) := by
      rw [em,Nat.mul_div_cancel_left _ pt.pos]
      rw [ek,em] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    exact (step h3).1 ((old _ (positive i hi).1).mp (by rw [ek];exact lower k (List.mem_range.mpr km)))

/- The first divergence from the extended table. In particular,
the common prime support at indices 87 and 88 is {2,23}. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem term_89 : a 87 = 46 ∧ a 88 = 92 ∧ bestPrime (a 87) (a 88) = 23 ∧ a 89 = 115 := by
  let s : List ℕ :=
    [0, 1, 2, 4, 6, 3, 8, 9, 12, 10, 5, 14, 7, 16, 21,
    28, 15, 35, 42, 20, 49, 56, 18, 63, 70, 25, 77, 11, 84, 22,
    33, 24, 44, 55, 30, 66, 88, 27, 99, 110, 40, 121, 132, 36, 143,
    13, 154, 26, 39, 45, 52, 65, 50, 78, 91, 98, 104, 117, 48, 130,
    156, 60, 169, 182, 105, 195, 208, 75, 221, 17, 234, 34, 51, 54, 68,
    85, 80, 102, 119, 112, 136, 153, 57, 19, 69, 23, 72, 46, 92, 115]
  have h : ∀ i : ℕ, 1 ≤ i → i < s.length → a i = s.getD i 0 := by
    unfold s
    exact prefix_sound _ rfl rfl rfl (by decide +kernel)
  have h87 : a 87 = 46 := h 87 (by decide) (by unfold s; decide +kernel)
  have h88 : a 88 = 92 := h 88 (by decide) (by unfold s; decide +kernel)
  exact ⟨h87,h88,by rw [h87,h88]; decide +kernel,h 89 (by decide) (by unfold s; decide +kernel)⟩

end PrimeBlocks

namespace OMA.R_oeis_a361629_R1
open PrimeBlocks OMA.S_oeis_a361629

/-- Arbitrarily large primes one away from powers of two, with the
matching opening. A Mersenne prime must enter via a multiplier other
than 3. A Fermat prime must enter via 3. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ r t e : ℕ, N < r ∧ 3 < r ∧ r.Prime ∧ 1 ≤ t ∧ a t = r ∧
    ((a (t-1) ≠ 3*r ∧ r+1 = 2^e) ∨ (a (t-1) = 3*r ∧ r = 2^e+1))

/-- After each matched prime whose square comes too late, a larger
matched prime has its square before the next prime. Both the primes
and their squares occur unconditionally. -/
def H2 : Prop :=
  ∀ r t e : ℕ, 3 < r → r.Prime → 1 ≤ t → a t = r →
    ((a (t-1) ≠ 3*r ∧ r+1 = 2^e) ∨ (a (t-1) = 3*r ∧ r = 2^e+1)) →
    (∃ j k : ℕ, 1 ≤ k ∧ k ≤ j ∧ a j = r*r ∧ (a k).Prime ∧ r < a k) →
    ∃ s u f : ℕ, r < s ∧ s.Prime ∧ 1 ≤ u ∧ a u = s ∧
      ((a (u-1) ≠ 3*s ∧ s+1 = 2^f) ∨ (a (u-1) = 3*s ∧ s = 2^f+1)) ∧
      ∃ j : ℕ, 1 ≤ j ∧ a j = s*s ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ j → (a k).Prime → a k ≤ s

theorem necessary_tests (h : Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m}) : H1 ∧ H2 := by
  constructor
  · intro N
    obtain ⟨r,t,e,l,hr,pr,ht,et,good,_⟩ := test_required h N
    exact ⟨r,t,e,l,hr,pr,ht,et,good⟩
  · intro r _ _ _ _ _ _ _ _
    obtain ⟨s,t,e,l,_,ps,ht,et,good,ok⟩ := test_required h r
    exact ⟨s,t,e,l,ps,ht,et,good,ok⟩

theorem returns (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∃ n, N < n ∧ 3 ≤ n ∧ bestPrime (a (n-2)) (a (n-1)) = 2 := by
  obtain ⟨r,t,e,l,hr,pr,ht,et,orient⟩ := h₁ N
  obtain ⟨j,hj,sq⟩ := square_eventually pr hr
  by_cases check : ∀ k : ℕ, 1 ≤ k → k ≤ j → (a k).Prime → a k ≤ r
  · obtain ⟨n,rn,hn,tn⟩ := test_ok hr pr ht et orient hj sq check
    exact ⟨n,l.trans rn,hn,tn⟩
  push Not at check
  obtain ⟨k,hk,le,pk,rk⟩ := check
  obtain ⟨s,u,f,rs,ps,hu,eu,m,i,hi,si,h⟩ := h₂ r t e hr pr ht et orient ⟨j,k,hk,le,sq,pk,rk⟩
  obtain ⟨n,sn,hn,tn⟩ := test_ok (hr.trans rs) ps hu eu m hi si h
  exact ⟨n,(l.trans rs).trans sn,hn,tn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361629.main := by
  intro h₁ h₂
  refine ⟨⟨fun i hi => (positive i hi).1,injective,?_⟩,fun _ _ h g => primes_ordered h g⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases pow : ∃ k : ℕ, m = 2^k
  · obtain ⟨k,rfl⟩ := pow
    by_cases z : k = 0
    · exact ⟨1,show 1 ≤ (1:ℕ) from le_rfl,first.trans (by rw [z,pow_zero])⟩
    exact covers (returns h₁ h₂) hm (dvd_pow_self _ z)
  exact beyond_two hm pow

end OMA.R_oeis_a361629_R1
