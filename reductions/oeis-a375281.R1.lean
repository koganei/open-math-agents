import OMAStatements.S_oeis_a375281

/-!
# A375281 via first crossings of the number of prime factors

Source: https://oeis.org/A375281 by David James Sycamore.
Michael De Vlieger observed increasing order for each fixed prime support.
The prime-divisor deadlines of @jh005479-sudo let us search a bounded
prefix for each factor-count record. His earlier reduction left recurrence
of a fixed support and the out-of-order internal prime gap.

Here we use two different tests, both on bounded initial segments.
Every positive factor count k is reached without a jump. Its first
representative is squarefree. For each prime p ≥ 7 set k equal to the
number of primes strictly below p. The first k-factor term is the product
of these primes exactly when its predecessor has no missing prime at or
above p below its largest prime factor. H1 asserts this local test.
It implies surjectivity on its own. H2 counts compatible turns for
composite m < p up to that crossing. This forces sufficiently early
placement of the composites. Strong induction then puts p no later than
the next term, before any larger prime can occur.

H1 and H2 remain conjectural. The two tests are stronger than the
requested conclusion. Neither is assumed for the unconditional record
theorems or the initial segment through the occurrence of 5.
-/

-- The lemmas in ParallelPrimorial are extracted with credit to @jh005479-sudo.
-- Source: https://github.com/jh005479-sudo/open-math-agents/blob/1236bca7f3b3dfc337f7a1b6c6b861e3ff982032/reductions/oeis-a375281.R1.lean


namespace ParallelPrimorial
open OMA.S_oeis_a375281 Nat Finset

theorem adjacency {x y : ℕ} (xp : 0< x) (yp : 0< y) :
    Adj x y ↔ x.primeFactors.card≠y.primeFactors.card ∧
      ∃k : ℕ,x.primeFactors ∪ y.primeFactors = primesLE k := by
  unfold Adj rad
  rw [Nat.primeFactors_mul xp.ne' yp.ne']
  refine and_congr_right fun _ => exists_congr fun k => ?_
  constructor
  · intro h
    have e := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod (fun p hp => (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors),primeFactors_primorial] at e
  · intro h
    rw [h,primorial_eq_prod_primesLE]

theorem far {x p : ℕ} (xp : 0< x) (pp : p.Prime) (lt : x< p) : Adj x (primorial p) := by
  have sub : x.primeFactors ⊆ primesLE p := by
    intro r hr
    exact mem_primesLE.mpr ⟨(le_of_mem_primeFactors hr).trans lt.le,prime_of_mem_primeFactors hr⟩
  have proper : x.primeFactors ⊂ primesLE p := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro e
    have key : p ∈ x.primeFactors := e ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩
    exact (not_le_of_gt lt) (le_of_mem_primeFactors key)⟩
  rw [adjacency xp (primorial_pos p),primeFactors_primorial]
  exact ⟨(card_lt_card proper).ne,⟨p,Finset.union_eq_right.mpr sub⟩⟩

theorem local_le {a : ℕ→ℕ} (lex : IsLexEarliest a) (n x : ℕ) (xp : 0< x)
    (fresh : ∀i< n, a i≠x) (prev : ∀i, i+1=n → Adj (a i) x) : a n≤ x := by
  let jump (k : ℕ) := primorial (Classical.choose (Nat.exists_infinite_primes (k+1)))
  have jump_gt (k : ℕ) : k< jump k :=
    lt_of_lt_of_le (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1 le_primorial_self
  have jump_adj {u k : ℕ} (up : 0< u) (uk : u≤ k) : Adj u (jump k) :=
    far up (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).2
      (lt_of_le_of_lt uk (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1)
  let tower (m k : ℕ) := jump^[k] m
  have nextTower (m k : ℕ) : tower m (k+1)=jump (tower m k) := Function.iterate_succ_apply' _ _ _
  have tower_mono (m : ℕ) : StrictMono (tower m) :=
    strictMono_nat_of_lt_succ (fun k => (nextTower m k).symm ▸ jump_gt _)
  let B := max x ((range n).sup a)
  let f (i:ℕ) := if i< n then a i else if i=n then x else tower B (i-n)
  have bpos : 0< B := lt_of_lt_of_le xp (le_max_left _ _)
  have sep (i) (hi : i< n) : a i≤ B := (Finset.le_sup (mem_range.mpr hi)).trans (le_max_right _ _)
  have head (i) (hi : i< n) : f i=a i := if_pos hi
  have mid : f n=x := by simp [f]
  have tail (i) (hi : n< i) : f i=tower B (i-n) := by simp [f,show ¬i< n by omega,hi.ne']
  have top (i) (hi : n< i) : B< f i := by
    rw [tail i hi]
    exact tower_mono B (show 0< i-n by omega)
  have left (i) (hi : i≤ n) : f i≤ B := by
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [mid];exact le_max_left _ _
    · rw [head _ lt];exact sep _ lt
  have pos (i) : 0< f i := by
    rcases lt_trichotomy i n with lt|rfl|gt
    · rw [head _ lt];exact lex.1.1 i
    · simpa only [mid] using xp
    · exact bpos.trans (top _ gt)
  have diff (i j:ℕ) (lt:i< j) : f i≠f j := by
    by_cases jn : j< n
    · rw [head _ (by omega),head _ jn]
      exact fun e => lt.ne (lex.1.2.1 e)
    by_cases eqn : j=n
    · subst j
      rw [head _ lt,mid]
      exact fresh i lt
    have jgt : n< j := by omega
    by_cases in_ : i≤ n
    · exact (lt_of_le_of_lt (left _ in_) (top _ jgt)).ne
    · rw [tail _ (by omega),tail _ jgt]
      exact (tower_mono B (show i-n< j-n by omega)).ne
  have full : Valid f := by
    refine ⟨pos,(fun {i j} e => by rcases lt_trichotomy i j with h|h|h;exact False.elim (diff _ _ h e);exact h;exact False.elim (diff _ _ h e.symm)),?_⟩
    intro i
    rcases lt_trichotomy (i+1) n with h|h|h
    · rw [head _ (by omega),head _ h];exact lex.1.2.2 i
    · rw [head _ (by omega),h,mid];exact prev i h
    · by_cases eqn : i=n
      · subst i;rw [mid,tail _ h];simp only [Nat.add_sub_cancel_left,nextTower]
        change Adj x (jump B)
        exact jump_adj xp (le_max_left _ _)
      · have gt : n< i := by omega
        rw [tail _ gt,tail _ h,show i+1-n=(i-n)+1 by omega,nextTower]
        exact jump_adj (by simpa only [tail _ gt] using pos i) le_rfl
  rw [lex.2 n]
  exact Nat.sInf_le ⟨f,full,head,mid⟩

theorem start {a : ℕ→ℕ} (lex : IsLexEarliest a) : a 0=1 := by
  have h := local_le lex 0 1 (by decide) (by omega) (by omega)
  have := lex.1.1 0
  omega

theorem escapes {a : ℕ→ℕ} (inj : Function.Injective a) (x:ℕ) : ∃N : ℕ,∀i≥ N,x< a i := by
  have f : {i:ℕ | a i≤ x}.Finite := (Set.finite_Iic x).preimage inj.injOn
  obtain ⟨K,hK⟩ := f.bddAbove
  refine ⟨K+1,?_⟩
  intro i hi
  by_contra! bad
  exact (by have := hK (show i ∈ {i:ℕ | a i≤ x} from bad);omega)

theorem symmetric {x y : ℕ} (xp : 0< x) (yp : 0< y) : Adj x y ↔ Adj y x := by
  rw [adjacency xp yp,adjacency yp xp,Finset.union_comm,ne_comm]

theorem frequent_neighbor {a : ℕ→ℕ} (lex : IsLexEarliest a) {x : ℕ} (xp : 0< x)
    (freq : ∀B : ℕ,∃i≥ B,Adj (a i) x) : ∃j,a j=x := by
  by_contra! gone
  obtain ⟨B,big⟩ := escapes lex.1.2.1 x
  obtain ⟨i,ib,hit⟩ := freq B
  have le := local_le lex (i+1) x xp (fun j _ => gone j) (by
    rintro j e
    have ji : j=i := by omega
    simpa only [ji] using hit)
  have := big (i+1) (by omega)
  omega

theorem initial_support {x z k : ℕ} (xp : 0< x) (zp : 0< z)
    (eqn : z.primeFactors=primesLE k) (proper : x.primeFactors⊂primesLE k) : Adj x z := by
  rw [adjacency xp zp,eqn]
  exact ⟨(card_lt_card proper).ne,⟨k,union_eq_right.mpr (Finset.ssubset_iff_subset_ne.mp proper).1⟩⟩

theorem smooth_pair {x y q : ℕ} (xp : 0< x) (yp : 0< y) (pp : q.Prime)
    (adj : Adj x y) (nx : ¬q∣x) (ny : ¬q∣y) :
    x.primeFactors ⊂ primesLE q ∧ y.primeFactors ⊂ primesLE q := by
  obtain ⟨_,k,eqn⟩ := (adjacency xp yp).mp adj
  have qout : q∉x.primeFactors ∪ y.primeFactors := by
    simp only [mem_union,not_or]
    exact ⟨fun h => nx (dvd_of_mem_primeFactors h),fun h => ny (dvd_of_mem_primeFactors h)⟩
  rw [eqn] at qout
  have below : k< q := by by_contra! large;exact qout (mem_primesLE.mpr ⟨large,pp⟩)
  have small (S : Finset ℕ) (sub : S⊆primesLE k) : S⊂primesLE q := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun p hp => ?_,?_⟩
    · obtain ⟨pl,pp⟩ := mem_primesLE.mp (sub hp)
      exact mem_primesLE.mpr ⟨pl.trans below.le,pp⟩
    · intro e
      exact qout (sub (e ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩))
  rw [←eqn] at small
  exact ⟨small _ subset_union_left,small _ subset_union_right⟩

theorem bounded_first {a : ℕ→ℕ} (lex:IsLexEarliest a) {q : ℕ} (pp:q.Prime) :
    ∃i≤ primorial q,q∣a i := by
  classical
  let z := primorial q
  have zp : 0< z := primorial_pos _
  have qz := pp.dvd_primorial
  by_contra! missing
  have bound (i : ℕ) (ih:i≤ z) : a i≤ z := by
    cases i with
    | zero => rw [start lex];exact zp
    | succ i =>
      apply local_le lex _ _ zp (fun j hj eqn => missing j (by omega) (eqn ▸ qz))
      intro j ej
      have eqn : j=i := by omega
      subst j
      exact initial_support (lex.1.1 _) zp (primeFactors_primorial q)
        (smooth_pair (lex.1.1 _) (lex.1.1 _) pp (lex.1.2.2 i)
          (missing i (by omega)) (missing (i+1) ih)).1
  have cnt := @card_le_card_of_injOn ℕ ℕ (range (z+1)) (Icc 1 z) a
    (fun i hi => mem_Icc.mpr ⟨lex.1.1 _,bound i (by have := mem_range.mp hi;omega)⟩) lex.1.2.1.injOn
  simp only [card_range,Nat.card_Icc] at cnt
  omega

end ParallelPrimorial

namespace PrimorialRecords
open OMA.S_oeis_a375281 ParallelPrimorial Nat Finset
variable {a : ℕ → ℕ} {k n : ℕ}

theorem crossing_by (lex : IsLexEarliest a) (hk : 0 < k)
    {q : ℕ} (pq : q.Prime) (big : 2*k ≤ (primesLE q).card) :
    ∃ n < primorial q, ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card) := by
  obtain ⟨i,hi,di⟩ := bounded_first lex pq
  have witness : ∃ j, k ≤ (a j).primeFactors.card ∧ j ≤ primorial q := by
    cases i with
    | zero => rw [start lex] at di; exact (pq.not_dvd_one di).elim
    | succ i =>
      obtain ⟨_,r,e⟩ := (adjacency (lex.1.1 i) (lex.1.1 (i+1))).mp (lex.1.2.2 i)
      have qr : q ≤ r := (mem_primesLE.mp (e ▸ mem_union_right _ (pq.mem_primeFactors di (lex.1.1 _).ne'))).1
      have sub : primesLE q ⊆ (a i).primeFactors ∪ (a (i+1)).primeFactors := by
        rw [e]
        intro p h
        obtain ⟨lt,pr⟩ := mem_primesLE.mp h
        exact mem_primesLE.mpr ⟨lt.trans qr,pr⟩
      have cnt := (big.trans (card_le_card sub)).trans (card_union_le _ _)
      by_cases h : k ≤ (a i).primeFactors.card
      · exact ⟨i,h,by omega⟩
      · exact ⟨i+1,by omega,hi⟩
  obtain ⟨j,⟨hit,le⟩,early⟩ := Nat.find_spec witness |>.elim
    (fun h g => show ∃ j, (k ≤ (a j).primeFactors.card ∧ j ≤ primorial q) ∧
      ∀ i < j, ¬ (k ≤ (a i).primeFactors.card ∧ i ≤ primorial q) from
      ⟨_,⟨h,g⟩,fun i v => Nat.find_min witness v⟩)
  cases j with
  | zero => simp [start lex] at hit; omega
  | succ j =>
    refine ⟨j,le,?_,hit⟩
    intro i hi
    exact lt_of_not_ge (fun bad => early i (by omega) ⟨bad,by omega⟩)

theorem crossing_exists (lex : IsLexEarliest a) (hk : 0 < k) : ∃ n, ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card) := by
  obtain ⟨s,hs,sz⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (2*k)
  obtain ⟨q,le,pr⟩ := Nat.exists_infinite_primes (s.sup id)
  have sub : s ⊆ primesLE q := fun p hp =>
    mem_primesLE.mpr ⟨(Finset.le_sup (f := id) hp).trans le,hs hp⟩
  obtain ⟨n,_,hit⟩ := crossing_by lex hk pr (sz ▸ card_le_card sub)
  exact ⟨n,hit⟩

theorem record_le (lex : IsLexEarliest a) (h : ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card)) (T : Finset ℕ)
    (ht : ∀ p ∈ T, Nat.Prime p) (large : k ≤ T.card)
    (pref : ∃ r, (a n).primeFactors ∪ T = primesLE r) :
    a (n+1) ≤ ∏ p ∈ T, p := by
  have hp : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p h => (ht p h).pos
  apply local_le lex _ _ hp
  · intro i l eq
    have x := h.1 i (by omega)
    rw [eq,Nat.primeFactors_prod ht] at x
    omega
  intro i l
  have : i=n := by omega
  subst i
  rw [adjacency (lex.1.1 _) hp,Nat.primeFactors_prod ht]
  exact ⟨((h.1 n le_rfl).trans_le large).ne,pref⟩

theorem record_squarefree (lex : IsLexEarliest a) (h : ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card)) :
    a (n+1) = ∏ p ∈ (a (n+1)).primeFactors, p := by
  obtain ⟨_,pr⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
  exact Nat.le_antisymm (record_le lex h _ (fun _ => prime_of_mem_primeFactors) h.2 pr)
    (Nat.le_of_dvd (lex.1.1 _) (Nat.prod_primeFactors_dvd _))

lemma earlier_covers (lex : IsLexEarliest a) (h : ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card)) :
    ∃ B : Finset ℕ, B.card < k ∧ ∃ b, (a n).primeFactors ∪ B = primesLE b := by
  cases n with
  | zero =>
    refine ⟨∅,lt_of_le_of_lt (Nat.zero_le _) (h.1 0 le_rfl),0,?_⟩
    rw [start lex]
    simp
  | succ n =>
    obtain ⟨_,b,e⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
    exact ⟨_,h.1 n (by omega),b,(Finset.union_comm _ _).trans e⟩

lemma deletable (lex : IsLexEarliest a) (h : ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card)) :
    ∃ p ∈ (a (n+1)).primeFactors, ∃ r,
      (a n).primeFactors ∪ (a (n+1)).primeFactors.erase p = primesLE r := by
  obtain ⟨_,r,e⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
  obtain ⟨B,bk,b,prev⟩ := earlier_covers lex h
  by_cases common : ∃ p ∈ (a (n+1)).primeFactors, p ∈ (a n).primeFactors
  · obtain ⟨p,hp,pa⟩ := common
    refine ⟨p,hp,r,?_⟩
    rw [← e]
    ext t
    by_cases a : t = p
    · simp [a,pa]
    · simp [a]
  have dis : ∀ p ∈ (a (n+1)).primeFactors, p ∉ (a n).primeFactors :=
    fun p hp ha => common ⟨p,hp,ha⟩
  obtain ⟨z,hz,zb⟩ := exists_mem_notMem_of_card_lt_card (bk.trans_le h.2)
  have above : b < z := by
    by_contra! hle
    have hz' := mem_primesLE.mpr ⟨hle,prime_of_mem_primeFactors hz⟩
    rw [←prev] at hz'
    exact (mem_union.mp hz').elim (dis z hz) zb
  have ne : (a (n+1)).primeFactors.Nonempty := ⟨z,hz⟩
  let p := (a (n+1)).primeFactors.max' ne
  have zp : z ≤ p := le_max' _ z hz
  have pin : p ∈ (a (n+1)).primeFactors := max'_mem _ ne
  have pr : p ≤ r := (mem_primesLE.mp (e ▸ mem_union_right _ pin)).1
  refine ⟨p,pin,p-1,?_⟩
  ext t
  constructor
  · intro ht
    rcases mem_union.mp ht with ha|hd
    · have hb := mem_primesLE.mp (prev ▸ mem_union_left B ha)
      exact mem_primesLE.mpr ⟨by omega,hb.2⟩
    obtain ⟨neq,mem⟩ := mem_erase.mp hd
    have tp : t ≤ p := le_max' _ _ mem
    exact mem_primesLE.mpr ⟨by omega,prime_of_mem_primeFactors mem⟩
  intro ht
  obtain ⟨lt,tp⟩ := mem_primesLE.mp ht
  have ha : t ∈ primesLE r := mem_primesLE.mpr ⟨by omega,tp⟩
  rw [←e] at ha
  exact (mem_union.mp ha).elim (mem_union_left _) (fun h =>
    mem_union_right _ (mem_erase.mpr ⟨by omega,h⟩))

/-- No positive level is ever skipped. -/
theorem no_jump (lex : IsLexEarliest a) (h : ((∀ i ≤ n, (a i).primeFactors.card < k) ∧ k ≤ (a (n+1)).primeFactors.card)) :
    (a (n+1)).primeFactors.card = k := by
  by_contra bad
  obtain ⟨p,hp,pref⟩ := deletable lex h
  have big : k ≤ ((a (n+1)).primeFactors.erase p).card := by
    rw [card_erase_of_mem hp]
    have := h.2
    omega
  have le := record_le lex h _ (fun _ h => prime_of_mem_primeFactors (mem_erase.mp h).2) big pref
  have pp := (prime_of_mem_primeFactors hp).one_lt
  have rew := record_squarefree lex h
  rw [← prod_erase_mul _ _ hp] at rew
  have le := rew.symm.trans_le le
  have pos : 0 < ∏ t ∈ (a (n+1)).primeFactors.erase p, t :=
    prod_pos fun t ht => (prime_of_mem_primeFactors (mem_erase.mp ht).2).pos
  exact (not_lt_of_ge le) (by simpa using Nat.mul_lt_mul_of_pos_left pp pos)
end PrimorialRecords

namespace PrimorialRecords
open OMA.S_oeis_a375281 ParallelPrimorial Nat Finset
variable {a : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
theorem initial_eq (lex : IsLexEarliest a) (i : ℕ) (hi : i ≤ 11) : a i = [1,2,6,3,10,9,12,4,15,8,18,5][i]?.getD 0 := by
  let compatible (x y : ℕ) : Bool :=
    decide (x.primeFactors.card ≠ y.primeFactors.card) &&
      (List.range (max x y + 1)).any fun r =>
        decide (x.primeFactors ∪ y.primeFactors = primesLE r)

  have compatible_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      compatible x y = true ↔ Adj x y := by
    rw [adjacency hx hy]
    simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
    apply and_congr_right
    intro _
    constructor
    · exact fun ⟨r,_,e⟩ => ⟨r,e⟩
    rintro ⟨r,hr⟩
    refine ⟨min r (max x y),by omega,?_⟩
    ext p
    constructor
    · intro hp
      have b : p ≤ max x y := (mem_union.mp hp).elim
        (fun h => (le_of_mem_primeFactors h).trans (le_max_left _ _))
        (fun h => (le_of_mem_primeFactors h).trans (le_max_right _ _))
      obtain ⟨l,t⟩ := mem_primesLE.mp (hr ▸ hp)
      exact mem_primesLE.mpr ⟨le_min l b,t⟩
    intro hp
    obtain ⟨l,t⟩ := mem_primesLE.mp hp
    rw [hr]
    exact mem_primesLE.mpr ⟨l.trans (min_le_left _ _),t⟩

  let initial (i : ℕ) : ℕ := [1,2,6,3,10,9,12,4,15,8,18,5][i]?.getD 0

  let initialTest (i : ℕ) : Bool :=
    let x := initial i
    let y := initial (i+1)
    decide (0 < y) && compatible x y &&
      ((List.range (i+1)).all fun j => decide (initial j ≠ y)) &&
      ((List.range y).all fun z => decide (z=0) || !compatible x z ||
        (List.range (i+1)).any fun j => decide (initial j = z))

  have start_checked : (List.range 11).all initialTest = true := by decide +kernel

  change a i = initial i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [start lex];rfl
    | succ i =>
      have hs := List.all_eq_true.mp start_checked i (List.mem_range.mpr (by omega))
      simp only [initialTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,Bool.or_eq_true,List.any_eq_true] at hs
      obtain ⟨⟨⟨pos,ok⟩,fresh⟩,small⟩ := hs
      have e := ih i (by omega) (by omega)
      have pi := lex.1.1 i
      rw [e] at pi
      apply Nat.le_antisymm
      · apply local_le lex _ _ pos
        · intro j hj
          rw [ih j hj (by omega)]
          exact fresh j hj
        rintro j eq
        have : j=i := by omega
        subst j
        rw [e]
        exact (compatible_iff pi pos).mp ok
      by_contra! bad
      have nz := lex.1.1 (i+1)
      have ed := lex.1.2.2 i
      rw [e] at ed
      rcases small _ bad with (z|nc)|⟨j,hj,eq⟩
      · omega
      · simp [(compatible_iff pi nz).mpr ed] at nc
      · rw [← ih j hj (by omega)] at eq
        have := lex.1.2.1 eq
        omega

theorem early_ranks (lex : IsLexEarliest a) (i : ℕ) (hi : i ≤ 11) :
    (a i).primeFactors.card ≤ 2 := by
  rw [initial_eq lex i hi]
  let initial (i : ℕ) : ℕ := [1,2,6,3,10,9,12,4,15,8,18,5][i]?.getD 0
  have ok : (List.range 12).all (fun j => decide ((initial j).primeFactors.card ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))
end PrimorialRecords

namespace PrimorialRecords
open OMA.S_oeis_a375281 ParallelPrimorial Nat Finset
variable {a : ℕ → ℕ} {p n : ℕ}

/-- Among all sets of this cardinality the initial set of primes is the
unique minimizer of the product. -/
lemma least_product (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q)
    (card : T.card = (primesBelow p).card)
    (prod : (∏ q ∈ T, q) ≤ ∏ q ∈ primesBelow p, q) :
    T = primesBelow p := by
  let B := primesBelow p
  have cr : (B \ T).card = (T \ B).card := by
    rw [card_sdiff,card_sdiff,inter_comm,card]
  by_contra h
  have ne : (B \ T).Nonempty := by
    by_contra! empty
    have sub : B ⊆ T := by
      intro q hq
      by_contra bad
      exact (Finset.not_nonempty_iff_eq_empty.mpr empty) ⟨q,mem_sdiff.mpr ⟨hq,bad⟩⟩
    exact h (eq_of_subset_of_card_le sub card.le).symm
  have less : (∏ q ∈ B \ T, q) < ∏ q ∈ T \ B, q := by
    calc
      _ < ∏ _q ∈ B \ T, p :=
        prod_lt_prod_of_nonempty (fun _ h => (mem_primesBelow.mp (mem_sdiff.mp h).1).2.pos)
          (fun _ h => (mem_primesBelow.mp (mem_sdiff.mp h).1).1) ne
      _ = ∏ _q ∈ T \ B, p := by simp [cr]
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        by_contra! bad
        exact (mem_sdiff.mp hq).2 (mem_primesBelow.mpr ⟨bad,pr _ (mem_sdiff.mp hq).1⟩)
  have positive : 0 < ∏ q ∈ B ∩ T, q :=
    prod_pos fun q hq => (pr _ (mem_inter.mp hq).2).pos
  have fin := Nat.mul_lt_mul_of_pos_right less positive
  rw [← prod_union (disjoint_sdiff_inter B T),sdiff_union_inter,inter_comm,
    ← prod_union (disjoint_sdiff_inter T B),sdiff_union_inter] at fin
  exact (not_lt_of_ge prod) fin

theorem prefix_iff {x : ℕ} :
    (∀ r ∈ x.primeFactors, ∀ q : ℕ, Nat.Prime q → p ≤ q → q < r → q ∈ x.primeFactors) ↔ ∃ r, x.primeFactors ∪ primesBelow p = primesLE r := by
  constructor
  · intro h
    let S := x.primeFactors ∪ primesBelow p
    refine ⟨S.sup id,?_⟩
    ext q
    constructor
    · intro hq
      exact mem_primesLE.mpr ⟨Finset.le_sup (f := id) hq,
        (mem_union.mp hq).elim prime_of_mem_primeFactors (fun h => (mem_primesBelow.mp h).2)⟩
    intro hq
    obtain ⟨le,pq⟩ := mem_primesLE.mp hq
    by_cases lt : q < p
    · exact mem_union_right _ (mem_primesBelow.mpr ⟨lt,pq⟩)
    have ex : ∃ r ∈ S, q ≤ r := by
      by_contra! no
      have small : S.sup id ≤ q-1 := Finset.sup_le (fun r hr => Nat.le_sub_one_of_lt (no r hr))
      have := pq.pos
      omega
    obtain ⟨r,hr,qr⟩ := ex
    rcases qr.eq_or_lt with rfl|lt'
    · exact hr
    rcases mem_union.mp hr with xx|bb
    · exact mem_union_left _ (h r xx q pq (le_of_not_gt lt) lt')
    · exact (lt (lt'.trans (mem_primesBelow.mp bb).1)).elim
  rintro ⟨m,e⟩ r hr q pq pq' qr
  have high : r ≤ m := (mem_primesLE.mp (e ▸ mem_union_left _ hr)).1
  have el : q ∈ primesLE m := mem_primesLE.mpr ⟨qr.le.trans high,pq⟩
  rw [← e] at el
  exact (mem_union.mp el).resolve_right (fun h => (mem_primesBelow.mp h).1.not_ge pq')

theorem primorial_criterion (lex : IsLexEarliest a)
    (hit : ((∀ i ≤ n, (a i).primeFactors.card < (primesBelow p).card) ∧ (primesBelow p).card ≤ (a (n+1)).primeFactors.card)) :
    (∀ r ∈ (a n).primeFactors, ∀ q : ℕ, Nat.Prime q → p ≤ q → q < r → q ∈ (a n).primeFactors) ↔ a (n+1) = primorial (p-1) := by
  constructor
  · intro ng
    have le := record_le lex hit (primesBelow p) (fun _ h => (mem_primesBelow.mp h).2)
      le_rfl (prefix_iff.mp ng)
    have le' := (record_squarefree lex hit).symm.trans_le le
    have same := least_product _ (fun _ => prime_of_mem_primeFactors) (no_jump lex hit) le'
    exact (record_squarefree lex hit).trans (by rw [same,primesBelow_eq_primesLE_sub_one];rfl)
  · intro eq
    obtain ⟨_,m,e⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
    rw [eq,primeFactors_primorial,← primesBelow_eq_primesLE_sub_one] at e
    exact prefix_iff.mpr ⟨m,e⟩
end PrimorialRecords

namespace OMA.R_oeis_a375281_R1
open OMA.S_oeis_a375281 Nat

/-- At the first occurrence of k distinct factors, for k the number of primes
below p, the predecessor has no gap at or above p. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∀ n : ℕ, ((∀ i ≤ n, (a i).primeFactors.card < (primesBelow p).card) ∧
      (primesBelow p).card ≤ (a (n+1)).primeFactors.card) →
    ∀ r ∈ (a n).primeFactors, ∀ q : ℕ, Nat.Prime q → p ≤ q → q < r → q ∈ (a n).primeFactors

/-- Every composite below p has enough opportunities before the record. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∀ n : ℕ, ((∀ i ≤ n, (a i).primeFactors.card < (primesBelow p).card) ∧
      (primesBelow p).card ≤ (a (n+1)).primeFactors.card) →
    ∀ m : ℕ, 1 < m → m < p → ¬m.Prime →
      ∃ U : Finset ℕ, m ≤ U.card ∧ ∀ i ∈ U, i ≤ n ∧ Adj (a i) m

end OMA.R_oeis_a375281_R1

open OMA.R_oeis_a375281_R1

namespace PrimorialRecords
open OMA.S_oeis_a375281 ParallelPrimorial Nat Finset
variable {a : ℕ → ℕ} {p n : ℕ}

/-- Each missed opportunity spends one distinct positive number strictly
below the requested one. -/
theorem opportunity_bound (lex : IsLexEarliest a) {m : ℕ} (hm : 0 < m)
    (many : ∃ U : Finset ℕ, m ≤ U.card ∧ ∀ i ∈ U, i < n ∧ Adj (a i) m) : ∃ j ≤ n, a j = m := by
  obtain ⟨U,many,test⟩ := many
  by_contra! gone
  have map : Set.MapsTo (fun i => a (i+1)) (U : Set ℕ) (Finset.Ico 1 m : Set ℕ) := by
    intro i hi
    obtain ⟨lt,ok⟩ := test i hi
    have le := local_le lex (i+1) m hm (fun j l => gone j (by omega)) (by
      intro j e
      have : j=i := by omega
      subst j
      exact ok)
    exact mem_Ico.mpr ⟨lex.1.1 _,lt_of_le_of_ne le (gone _ lt)⟩
  have cnt := Finset.card_le_card_of_injOn (fun i => a (i+1)) map
    (fun i _ j _ e => Nat.succ.inj (lex.1.2.1 e))
  rw [Nat.card_Ico] at cnt
  omega

theorem ranks_mono {p q : ℕ} (hp : Nat.Prime p) (lt : p < q) :
    (primesBelow p).card < (primesBelow q).card := by
  apply card_lt_card
  have sub : primesBelow p ⊆ primesBelow q := by
    intro i hi
    obtain ⟨a,b⟩ := mem_primesBelow.mp hi
    exact mem_primesBelow.mpr ⟨a.trans lt,b⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨p,mem_primesBelow.mpr ⟨lt,hp⟩,fun h => lt_irrefl p (mem_primesBelow.mp h).1⟩

theorem three (hp : 7 ≤ p) : 3 ≤ (primesBelow p).card := by
  have s : primesBelow 7 ⊆ primesBelow p := by
    intro i hi
    obtain ⟨x,t⟩ := mem_primesBelow.mp hi
    exact mem_primesBelow.mpr ⟨x.trans_le hp,t⟩
  exact (show 3 ≤ (primesBelow 7).card by decide).trans (card_le_card s)

theorem small_prime (lex : IsLexEarliest a) {q : ℕ} (pr : q.Prime) (l : q < 7) :
    ∃ i ≤ 11, a i = q := by
  have disj : q = 2 ∨ q = 3 ∨ q = 5 := by
    interval_cases q <;> first | decide | exfalso; exact (by decide : ¬Nat.Prime _) pr
  rcases disj with rfl|rfl|rfl
  · exact ⟨1,by decide,initial_eq lex 1 (by decide)⟩
  · exact ⟨3,by decide,initial_eq lex 3 (by decide)⟩
  · exact ⟨11,by decide,initial_eq lex 11 (by decide)⟩

/-- One support condition on the predecessors of records already suffices
for the entire permutation assertion, independently of prime ordering. -/
theorem coverage (gap : H1) (lex : IsLexEarliest a) {m : ℕ} (hm : 1 ≤ m) :
    ∃ i, a i = m := by
  apply frequent_neighbor lex hm
  intro B
  obtain ⟨q,qm,pq⟩ := Nat.exists_infinite_primes (m+1)
  obtain ⟨p,le,pr⟩ := Nat.exists_infinite_primes (max (max (q+1) 7) ((range B).sup a + 2))
  have lp : 7 ≤ p := by omega
  obtain ⟨n,h⟩ := crossing_exists lex (lt_of_lt_of_le (by decide : 0 < 3) (three lp))
  have eq := (primorial_criterion lex h).mp (gap a lex p pr lp n h)
  have bi : B ≤ n+1 := by
    by_contra! bad
    have adv : a (n+1) ≤ (range B).sup a := le_sup (mem_range.mpr bad)
    have low : p-1 ≤ primorial (p-1) := le_primorial_self
    omega
  refine ⟨n+1,bi,(symmetric (lex.1.1 _) hm).mpr ?_⟩
  rw [eq]
  apply initial_support hm (primorial_pos _) (primeFactors_primorial _)
  have sub : m.primeFactors ⊆ primesLE (p-1) := by
    intro t ht
    exact mem_primesLE.mpr ⟨(le_of_mem_primeFactors ht).trans (by omega),prime_of_mem_primeFactors ht⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨q,mem_primesLE.mpr ⟨by omega,pq⟩,fun h => (Nat.not_le_of_gt (show m < q from qm)) (le_of_mem_primeFactors h)⟩

theorem prime_deadline (gap : H1) (opps : H2)
    (lex : IsLexEarliest a) (hp : p.Prime) (lp : 7 ≤ p)
    (hit : ((∀ i ≤ n, (a i).primeFactors.card < (primesBelow p).card) ∧ (primesBelow p).card ≤ (a (n+1)).primeFactors.card)) :
    ∃ i ≤ n+2, a i = p := by
  induction p using Nat.strong_induction_on generalizing n with
  | h p ih =>
    have long : 11 < n+1 := by
      by_contra! bad
      have := (three lp).trans (hit.2.trans (early_ranks lex _ bad))
      omega
    have small (m : ℕ) (pos : 0 < m) (mp : m < p) : ∃ j ≤ n+1, a j = m := by
      by_cases pm : m.Prime
      · by_cases low : m < 7
        · obtain ⟨j,jl,e⟩ := small_prime lex pm low
          exact ⟨j,by omega,e⟩
        have l : 7 ≤ m := le_of_not_gt low
        obtain ⟨s,hh⟩ := crossing_exists lex (lt_of_lt_of_le (by decide : 0 < 3) (three l))
        have sn : s < n := by
          by_contra! no
          rcases no.eq_or_lt with rfl|lt
          · have e := no_jump lex hh
            have := (ranks_mono pm mp).trans_le hit.2
            omega
          have v := hh.1 (n+1) lt
          have := (ranks_mono pm mp).trans_le hit.2
          omega
        obtain ⟨j,jl,e⟩ := ih m mp pm l hh
        exact ⟨j,by omega,e⟩
      rcases (show 1 ≤ m from pos).eq_or_lt with rfl|big
      · exact ⟨0,Nat.zero_le _,start lex⟩
      obtain ⟨u,c,t⟩ := opps a lex _ hp lp _ hit m big mp pm
      exact opportunity_bound lex pos ⟨u,c,fun i h => ⟨Nat.lt_succ_of_le (t i h).1,(t i h).2⟩⟩
    by_cases seen : ∃ i ≤ n+1, a i=p
    · obtain ⟨i,l,e⟩ := seen
      exact ⟨i,by omega,e⟩
    push Not at seen
    have prev := (primorial_criterion lex hit).mp (gap a lex _ hp lp _ hit)
    have allowed : Adj (a (n+1)) p := by
      rw [adjacency (lex.1.1 _) hp.pos,prev,primeFactors_primorial,← primesBelow_eq_primesLE_sub_one,
        hp.primeFactors,card_singleton]
      refine ⟨by have := three lp;omega,p,?_⟩
      ext t
      simp only [mem_union,mem_primesBelow,mem_singleton,mem_primesLE]
      constructor
      · rintro (⟨l,h⟩|rfl)
        · exact ⟨l.le,h⟩
        · exact ⟨le_rfl,hp⟩
      rintro ⟨le,tpr⟩
      exact le.eq_or_lt.elim Or.inr (fun l => Or.inl ⟨l,tpr⟩)
    have up := local_le lex (n+2) p hp.pos (fun j l => seen j (by omega)) (by
      intro j e
      have : j=n+1 := by omega
      rwa [this])
    refine ⟨n+2,le_rfl,up.eq_or_lt.resolve_right ?_⟩
    intro low
    obtain ⟨j,jl,e⟩ := small _ (lex.1.1 _) low
    have := lex.1.2.1 e
    omega
end PrimorialRecords

namespace PrimorialRecords
open OMA.S_oeis_a375281 ParallelPrimorial Nat Finset
variable {a : ℕ → ℕ} {q n : ℕ}

/-- Regardless of any conjecture, a prime term forces its predecessor
to contain all the smaller primes. -/
theorem before_prime (lex : IsLexEarliest a) (pr : (a (n+1)).Prime) :
    primesBelow (a (n+1)) ⊆ (a n).primeFactors := by
  obtain ⟨_,r,u⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
  rw [pr.primeFactors] at u
  have qr : a (n+1) ≤ r := (mem_primesLE.mp
    (u ▸ mem_union_right _ (mem_singleton_self _))).1
  intro t ht
  obtain ⟨l,hp⟩ := mem_primesBelow.mp ht
  have tr := mem_primesLE.mpr ⟨l.le.trans qr,hp⟩
  rw [←u,mem_union,mem_singleton] at tr
  exact tr.resolve_right l.ne

theorem ordered (gap : H1) (opps : H2)
    (lex : IsLexEarliest a) (i j : ℕ)
    (pi : (a i).Prime) (pj : (a j).Prime) (lt : a i < a j) : i < j := by
  by_cases small : a i < 7
  · obtain ⟨u,ul,eu⟩ := small_prime lex pi small
    have ui := lex.1.2.1 eu
    by_contra! bad
    have il : i ≤ 11 := by omega
    have jl : j ≤ 11 := by omega
    rw [initial_eq lex _ il] at pi lt
    rw [initial_eq lex _ jl] at pj lt
    let initial (i : ℕ) : ℕ := [1,2,6,3,10,9,12,4,15,8,18,5][i]?.getD 0
    have sorted : ∀ u ∈ range 12, ∀ v ∈ range 12,
        (initial u).Prime → (initial v).Prime → initial u < initial v → u < v := by
      decide +kernel
    exact (not_lt_of_ge bad) (sorted i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) pi pj lt)
  have high := le_of_not_gt small
  obtain ⟨s,hit⟩ := crossing_exists lex (lt_of_lt_of_le (by decide : 0 < 3) (three high))
  obtain ⟨u,ul,eu⟩ := prime_deadline gap opps lex pi high hit
  have ui := lex.1.2.1 eu
  cases j with
  | zero => rw [start lex] at pj; exact (Nat.not_prime_one pj).elim
  | succ j =>
    have large := (ranks_mono pi lt).trans_le (card_le_card (before_prime lex pj))
    by_contra! bad
    have : j ≤ s+1 := by omega
    rcases this.eq_or_lt with e|l
    · rw [e,no_jump lex hit] at large
      omega
    · have := hit.1 j (by omega)
      omega

end PrimorialRecords

namespace OMA.R_oeis_a375281_R1
open OMA.S_oeis_a375281 PrimorialRecords Nat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375281.main := by
  intro gap opps a lex
  exact ⟨fun _ h => coverage gap lex h, ordered gap opps lex⟩

end OMA.R_oeis_a375281_R1
