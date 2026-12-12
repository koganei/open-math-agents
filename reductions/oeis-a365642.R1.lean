import OMAStatements.S_oeis_a365642

/-!
# Prime terms in the greedy radical sequence A365642

Source https://oeis.org/A365642 by Michael De Vlieger. Statement by
@max-otc. See the desk https://lefttosolve.com/p/oeis-a365642 for
@alinamuliak's early support and greedy lemmas (#2207948), and
@wzwzwz9394's suggestion to investigate S-units (#2391403).

Unconditionally, every prefix of length n with k prime entries satisfies
n ≤ 2^(2^(60 k²)). In particular infinitely many distinct primes occur.
This does not assume an S-unit theorem. We give an elementary, explicit
count for the primitive smooth triples in each height interval that
arises in the proof. For background on global bounds see Beukers and
Schlickewei, The equation x + y = 1 in finitely generated groups,
https://webspace.science.uu.nl/~beuke106/s-units.pdf .

The argument has three parts.

* At a first crossing of a threshold D, look at the preceding two
  terms x,y. They are coprime. Every prime divisor of x+y must already
  have appeared by the crossing. If p divides x+y and is still unused,
  then the crossing value is at most p, so p>D. Since x+y ≤ 2D, this
  forces x+y=p and the next value is p. A power of any prime divisor
  of x+y just above D bounds the crossing. This matters because x+y
  may itself have been used and the next term can far exceed it.
* For two primitive triples x+y=z, X+Y=Z, their determinant is divisible
  by gcd(x,X) gcd(y,Y) gcd(z,Z). Round the binary logarithm of each
  prime power in the three factorizations into bins of width w.
  If the records agree and both heights exceed 2^(3kw), the product
  of the gcds is too large for a nonzero determinant. Stars and bars
  bounds the number of records up to height 2^(6kw) in this interval.
  Doubling w repeatedly proves the count in SmoothSpacing.tally.
* Before any particular prime term, at most k−1 of the k primes have
  occurred. Induction bounds the two terms that can introduce that
  prime, hence bounds all primes by Q. Crossings of Q, Q², ... then
  give distinct triples by the first part. Their count cannot exceed
  the second part's estimate. See RadicalSequence.height.

The two remaining tests concern the first m³ prime positions j.
For prime powers, count how often a(j+1) ≡ -r a(j) modulo m for
each residue r. For coprime products, ask that simultaneous counts
inherit the marginal lower bounds. The sample always exists by
prime_deadline. The tests have bounded search ranges for each m.
Both still need proofs. The class r=1 yields at least m opportunities
for m, forcing its appearance via the greedy rule.
-/

namespace RadicalSequence
open OMA.S_oeis_a365642 Finset Nat

theorem cons_exists (i : ℕ) : ∃ v, lst (i+1) = v :: lst i := by
  have h : ∀ j, ∃ x y t, lst j = x :: y :: t := by
    intro j
    induction j with
    | zero => exact ⟨2,1,[],rfl⟩
    | succ j ih =>
      obtain ⟨x,y,t,e⟩ := ih
      rw [lst,e,step]
      exact ⟨_,_,_,rfl⟩
  obtain ⟨x,y,t,e⟩ := h i
  rw [lst,e,step]
  exact ⟨_,rfl⟩

theorem size (i : ℕ) : (lst i).length=i+2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨v,h⟩ := cons_exists i
    rw [h,List.length_cons,ih]

theorem stable {i j n : ℕ} (l : i ≤ j) (b : n < i+2) :
    (lst j).reverse.getD n 0 = (lst i).reverse.getD n 0 := by
  induction j,l using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    obtain ⟨v,e⟩ := cons_exists j
    rw [e,List.reverse_cons,List.getD_append _ _ _ _ (by rw [List.length_reverse,size];omega)]
    exact ih

theorem first : a 1 = 1 := stable (i:=0) (j:=1) (n:=0) (by decide) (by decide)
theorem second : a 2 = 2 := stable (i:=0) (j:=2) (n:=1) (by decide) (by decide)

theorem cons (i : ℕ) : lst (i+1) = a (i+3) :: lst i := by
  obtain ⟨v,e⟩ := cons_exists i
  have h : a (i+3) = v := by
    unfold a
    rw [show i+3-1=i+2 by omega,stable (i:=i+1) (by omega) (by omega),e,
      List.reverse_cons,List.getD_append_right _ _ _ _ (by rw [List.length_reverse,size]),
      List.length_reverse,size,Nat.sub_self]
    rfl
  rw [e,h]

theorem pair (i : ℕ) : ∃ t, lst i = a (i+2) :: a (i+1) :: t := by
  induction i with
  | zero => rw [zero_add,zero_add,first,second];exact ⟨[],rfl⟩
  | succ i ih =>
    obtain ⟨t,h⟩ := ih
    rw [cons,h]
    exact ⟨_,rfl⟩

theorem listed {m i : ℕ} : m ∈ lst i ↔ ∃ j, 1 ≤ j ∧ j ≤ i+2 ∧ a j = m := by
  induction i with
  | zero =>
    rw [lst]
    constructor
    · intro h
      simp at h
      rcases h with rfl|rfl
      · exact ⟨2,by decide,by decide,second⟩
      · exact ⟨1,by decide,by decide,first⟩
    · rintro ⟨j,l,u,rfl⟩
      interval_cases j <;> simp [first,second]
  | succ i ih =>
    rw [cons,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,l,r,f⟩)
      · exact ⟨i+3,by omega,le_rfl,e.symm⟩
      · exact ⟨j,l,by omega,f⟩
    · rintro ⟨j,l,r,rfl⟩
      by_cases h : j=i+3
      · exact Or.inl (congrArg a h)
      exact Or.inr ⟨j,l,by omega,rfl⟩

theorem value (i : ℕ) : a (i+3) =
    sInf {m : ℕ | 0 < m ∧ m.primeFactors ⊆ (a (i+2) + a (i+1)).primeFactors ∧
      m ∉ lst i} := by
  obtain ⟨t,h⟩ := pair i
  have e := cons i
  rw [lst,h,step] at e
  rw [h]
  exact (List.cons.inj e).1.symm

theorem least {i m : ℕ} (p : 0 < m)
    (rad : m.primeFactors ⊆ (a (i+2) + a (i+1)).primeFactors) (fresh : m ∉ lst i) :
    a (i+3) ≤ m := by
  rw [value]
  exact Nat.sInf_le (s:={m : ℕ | 0 < m ∧ m.primeFactors ⊆
    (a (i+2) + a (i+1)).primeFactors ∧ m ∉ lst i}) ⟨p,rad,fresh⟩

theorem grow {D p : ℕ} (hd : 1 ≤ D) (pr : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ D < p^k ∧ p^k ≤ D*p := by
  have h : ∃ j : ℕ, D < p^j :=
    ⟨D,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left pr.two_le _)⟩
  let k := Nat.find h
  have big : D < p^k := Nat.find_spec h
  have pos : 0 < k := by
    by_contra! w
    rw [show k=0 by omega,pow_zero] at big
    omega
  have prev : p^(k-1) ≤ D := le_of_not_gt (Nat.find_min h (show k-1 < k by omega))
  refine ⟨k,pos,big,?_⟩
  calc
    _ = p^(k-1)*p := by rw [← pow_succ,Nat.sub_add_cancel pos]
    _ ≤ _ := Nat.mul_le_mul_right _ prev

theorem spec (i : ℕ) : 0 < a (i+1) ∧ 2 ≤ a (i+2) ∧
    2 ≤ a (i+3) ∧ (a (i+3)).primeFactors ⊆ (a (i+2) + a (i+1)).primeFactors ∧
      a (i+3) ∉ lst i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have pp : 0 < a (i+1) ∧ 2 ≤ a (i+2) := by
      cases i with
      | zero => rw [zero_add,zero_add,first,second];decide
      | succ j =>
        have t := ih j (by omega)
        exact ⟨t.2.1.trans_lt' (by decide : 0 < 2),t.2.2.1⟩
    obtain ⟨x,y⟩ := pp
    let s := a (i+2) + a (i+1)
    have ss : 2 ≤ s := by unfold s;omega
    obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
    obtain ⟨k,pos,big,_⟩ := grow (show 1 ≤ (lst i).sum+1 by omega) pr
    have fresh : p^k ∉ lst i := fun h => by have := List.le_sum_of_mem h;omega
    have sub : (p^k).primeFactors ⊆ s.primeFactors := by
      rw [Nat.primeFactors_pow _ pos.ne',pr.primeFactors]
      exact singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨pr,pd,by omega⟩)
    have h : 0 < a (i+3) ∧ (a (i+3)).primeFactors ⊆ s.primeFactors ∧ a (i+3) ∉ lst i := by
      rw [value]
      exact Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ m.primeFactors ⊆ s.primeFactors ∧ m ∉ lst i})
        ⟨p^k,by omega,sub,fresh⟩
    have ne : a (i+3) ≠ 1 :=
      fun e => h.2.2 (listed.mpr ⟨1,le_rfl,by omega,first.trans e.symm⟩)
    exact ⟨x,y,by omega,h.2⟩

theorem positive {n : ℕ} (h : 1 ≤ n) : 0 < a n := by
  have z := (spec (n-1)).1
  rwa [Nat.sub_add_cancel h] at z

theorem no_repeat {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 2
  · rw [show i=1 by omega,show j=2 by omega,first,second]
    decide
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  exact fun e => (spec k).2.2.2.2 (listed.mpr ⟨i,hi,by omega,e⟩)

theorem injective : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact (no_repeat hi lt eq).elim
  · exact e
  · exact (no_repeat hj gt eq.symm).elim

theorem adjacent (i : ℕ) : (a (i+2)).Coprime (a (i+1)) := by
  induction i with
  | zero => rw [zero_add,zero_add,first,second];decide
  | succ i ih =>
    apply Nat.coprime_of_dvd'
    intro p pr d e
    have w := (spec i).2.2.2.1
      (Nat.mem_primeFactors.mpr ⟨pr,d,(positive (show 1 ≤ i+3 by omega)).ne'⟩)
    have h := (Nat.mem_primeFactors.mp w).2.1
    change p ∣ a (i+2) at e
    have g : p ∣ a (i+1) := (Nat.dvd_add_iff_right e).mpr h
    have b := Nat.dvd_gcd e g
    rwa [ih.gcd_eq_one] at b

/-- Every prime divisor of a term occurs as a term no later than it. -/
theorem introduced {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ (a n).primeFactors) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = p := by
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : n ≤ 2
  · have le := Nat.le_of_dvd (positive hn) pd
    have lo := pr.two_le
    interval_cases n
    · rw [first] at le
      omega
    · exact ⟨2,by decide,le_rfl,by rw [second] at le ⊢;omega⟩
  obtain ⟨i,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
  by_cases old : p ∈ lst i
  · obtain ⟨j,l,r,e⟩ := listed.mp old
    exact ⟨j,l,by omega,e⟩
  have rad : p.primeFactors ⊆ (a (i+2)+a (i+1)).primeFactors := by
    rw [pr.primeFactors]
    exact singleton_subset_iff.mpr ((spec i).2.2.2.1 hp)
  exact ⟨i+3,hn,le_rfl,le_antisymm (least pr.pos rad old) (Nat.le_of_dvd (positive hn) pd)⟩

/-- At the first crossing of D, every prime factor of the governing
sum has already occurred, or is the crossing term itself. -/
theorem paid {i p D : ℕ} (high : D < a (i+3))
    (early : ∀ j, 1 ≤ j → j < i+3 → a j ≤ D)
    (hp : p ∈ (a (i+2)+a (i+1)).primeFactors) :
    ∃ j, 1 ≤ j ∧ j ≤ i+3 ∧ a j = p := by
  by_cases old : p ∈ lst i
  · obtain ⟨j,l,r,e⟩ := listed.mp old
    exact ⟨j,l,by omega,e⟩
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have le : a (i+3) ≤ p := least pr.pos (by rw [pr.primeFactors];exact singleton_subset_iff.mpr hp) old
  have s : a (i+2)+a (i+1) = p := by
    have t := early (i+2) (by omega) (by omega)
    have u := early (i+1) (by omega) (by omega)
    have v := (spec i).1
    obtain ⟨e,h⟩ := d
    have one : e=1 := by
      have hlt : e < 2 := Nat.lt_of_mul_lt_mul_left (a:=p) (by omega)
      have hne : e ≠ 0 := by intro z;rw [z,mul_zero] at h;omega
      omega
    rwa [one,mul_one] at h
  have sub := (spec i).2.2.2.1
  rw [s,pr.primeFactors] at sub
  obtain ⟨q,qpr,dq⟩ := Nat.exists_prime_and_dvd (show a (i+3) ≠ 1 by have := (spec i).2.2.1;omega)
  have e : q = p := mem_singleton.mp
    (sub (Nat.mem_primeFactors.mpr ⟨qpr,dq,(positive (by omega : 1 ≤ i+3)).ne'⟩))
  have lo := Nat.le_of_dvd (positive (by omega : 1 ≤ i+3)) dq
  exact ⟨i+3,by omega,le_rfl,by omega⟩

theorem record_le {i D Q : ℕ} (base : 2 ≤ D) (high : D < a (i+3))
    (early : ∀ j, 1 ≤ j → j < i+3 → a j ≤ D)
    (bound : ∀ j, 1 ≤ j → j ≤ i+3 → (a j).Prime → a j ≤ Q) :
    a (i+3) ≤ D*Q := by
  have h := (spec i).1
  have u := (spec i).2.1
  have v : 1 < a (i+2)+a (i+1) := by omega
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd v.ne'
  have hp := Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩
  obtain ⟨j,l,r,e⟩ := paid high early hp
  have b : p ≤ Q := by simpa only [e] using bound j l r (e.symm ▸ pr)
  obtain ⟨k,pos,small,big⟩ := grow (show 1 ≤ D by omega) pr
  have fresh : p^k ∉ lst i := by
    intro z
    obtain ⟨t,l,r,f⟩ := listed.mp z
    have := early t l (by omega)
    omega
  have rad : (p^k).primeFactors ⊆ (a (i+2)+a (i+1)).primeFactors := by
    rw [Nat.primeFactors_pow _ pos.ne',pr.primeFactors]
    exact singleton_subset_iff.mpr hp
  exact (least (by omega) rad fresh).trans (big.trans (Nat.mul_le_mul_left D b))

theorem crossing {D n : ℕ} (start : 2 ≤ D) (hn : 1 ≤ n) (endpt : D < a n) :
    ∃ i, i+3 ≤ n ∧ D < a (i+3) ∧ ∀ j, 1 ≤ j → j < i+3 → a j ≤ D := by
  have ex : ∃ j, 1 ≤ j ∧ D < a j := ⟨n,hn,endpt⟩
  obtain ⟨l,u⟩ := Nat.find_spec ex
  have low : 3 ≤ Nat.find ex := by
    have t := first
    have v := second
    by_contra! z
    rcases show Nat.find ex = 1 ∨ Nat.find ex = 2 by omega with w|w <;> rw [w] at u <;> omega
  obtain ⟨i,e⟩ : ∃ i, Nat.find ex=i+3 := ⟨Nat.find ex-3,by omega⟩
  rw [e] at u
  have b := Nat.find_min' ex (show 1 ≤ n ∧ D < a n from ⟨hn,endpt⟩)
  exact ⟨i,by omega,u,fun j hj lt => le_of_not_gt fun gt =>
    Nat.find_min ex (show j < Nat.find ex by omega) ⟨hj,gt⟩⟩

end RadicalSequence

namespace SmoothSpacing
open Finset Nat

theorem prod_full {n : ℕ} (hn : 0 < n) {P : Finset ℕ} (h : n.primeFactors ⊆ P) :
    ∏ p ∈ P, p ^ n.factorization p = n := by
  refine Eq.trans (prod_subset (f:=fun p => p ^ n.factorization p) h ?_).symm
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  intro p _ hp
  have e : n.factorization p = 0 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
    exact not_not.mp hp
  rw [e,pow_zero]

theorem weight_lower {w t : ℕ} (pos : 0 < t) :
    2 ^ ((Nat.log 2 t / w)*w) ≤ t :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 pos.ne')

theorem weight_upper {w t : ℕ} (pw : 0 < w) :
    t < 2 ^ ((Nat.log 2 t / w)*w) * 2^w := by
  rw [← pow_add]
  refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).trans_le
    (Nat.pow_le_pow_right (by decide) ?_)
  have z := Nat.lt_mul_div_succ (Nat.log 2 t) pw
  rw [mul_add,mul_one,mul_comm w] at z
  exact z

theorem similar {w p a b : ℕ} (pw : 0 < w) (hp : 0 < p)
    (same : Nat.log 2 (p^a) / w = Nat.log 2 (p^b) / w) :
    p^a ≤ p^(min a b) * 2^w := by
  rcases le_total a b with l|l
  · rw [min_eq_left l]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · rw [min_eq_right l]
    have u := weight_upper (t:=p^a) pw
    rw [same] at u
    exact u.le.trans (Nat.mul_le_mul_right _ (weight_lower (by positivity)))

theorem gcd_size {P : Finset ℕ} {w a b : ℕ} (pw : 0 < w)
    (pp : ∀ p ∈ P, 0 < p) (ha : 0 < a) (hb : 0 < b) (sa : a.primeFactors ⊆ P)
    (same : ∀ p ∈ P, Nat.log 2 (p^a.factorization p) / w =
      Nat.log 2 (p^b.factorization p) / w) :
    a ≤ a.gcd b * 2^(P.card*w) := by
  have pg := Nat.gcd_pos_of_pos_left b ha
  have sg : (a.gcd b).primeFactors ⊆ P :=
    Subset.trans (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) ha.ne') sa
  have h : ∏ p ∈ P, p^a.factorization p ≤
      ∏ p ∈ P, (p^(a.gcd b).factorization p * 2^w) := by
    apply prod_le_prod'
    intro p hp
    rw [Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]
    exact similar pw (pp p hp) (same p hp)
  rw [prod_full ha sa,prod_mul_distrib,prod_full pg sg,prod_const,← pow_mul,mul_comm w] at h
  exact h

theorem weight_sum {P : Finset ℕ} {w a b : ℕ} (pw : 0 < w)
    (pp : ∀ p ∈ P, 0 < p) (ha : 0 < a) (sa : a.primeFactors ⊆ P)
    (small : a ≤ 2^(b*w)) :
    ∑ p ∈ P, (Nat.log 2 (p^a.factorization p) / w) ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ pw
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [sum_mul,← prod_pow_eq_pow_sum]
  apply le_trans _ small
  refine le_trans ?_ (prod_full ha sa).le
  exact prod_le_prod' (fun i hi => weight_lower (pow_pos (pp i hi) _))

theorem determinant {a b x y : ℕ} (cop : a.Coprime b) :
    a.gcd x * b.gcd y * (a+b).gcd (x+y) ∣ a*y - b*x := by
  have d₁ := Nat.gcd_dvd_left a x
  have d₂ := Nat.gcd_dvd_left b y
  have d₃ := Nat.gcd_dvd_left (a+b) (x+y)
  have c₁ := Nat.Coprime.of_dvd d₁ d₂ cop
  have c₂ := Nat.Coprime.of_dvd d₁ d₃ (Nat.coprime_self_add_right.mpr cop)
  have c₃ := Nat.Coprime.of_dvd d₂ d₃ (Nat.coprime_add_self_right.mpr cop.symm)
  apply (c₂.mul_left c₃).mul_dvd_of_dvd_of_dvd
  · apply c₁.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_sub (dvd_mul_of_dvd_left d₁ _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    · exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_left d₂ _)
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left d₃ y)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (a+b) (x+y)) b)
  rw [add_mul,mul_add,Nat.add_sub_add_right] at h
  exact h

theorem forbid {a b x y R : ℕ} (cop : a.Coprime b)
    (sa : a ≤ a.gcd x * R) (sy : y ≤ y.gcd b * R)
    (sc : a+b ≤ (a+b).gcd (x+y)*R) (big : R^3 < a+b) :
    a*y ≤ b*x := by
  by_contra! lt
  have d := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (determinant (x:=x) (y:=y) cop)
  rw [Nat.gcd_comm y b] at sy
  have w := Nat.mul_le_mul (Nat.mul_le_mul sa sy) sc
  have t : a*y * (a+b) ≤ a*y * R^3 := by
    calc
      _ ≤ _ := w
      _ = (a.gcd x * b.gcd y * (a+b).gcd (x+y))*R^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (d.trans (Nat.sub_le _ _))
  exact big.not_ge (Nat.le_of_mul_le_mul_left t (by omega))

theorem unique {a b x y : ℕ} (ha : 0 < a) (_hx : 0 < x)
    (cop : a.Coprime b) (cop' : x.Coprime y) (same : a*y=b*x) :
    a=x ∧ b=y := by
  have d : a ∣ x := cop.dvd_of_dvd_mul_left (same ▸ dvd_mul_right a y : a ∣ b*x)
  have e : x ∣ a := cop'.dvd_of_dvd_mul_right (same.symm ▸ dvd_mul_left x b : x ∣ a*y)
  have ax := Nat.dvd_antisymm d e
  subst x
  rw [mul_comm b a] at same
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left ha same).symm⟩
/-- Stars and bars, with one extra letter for unspent weight. -/
theorem pack {P : Finset ℕ} {b : ℕ} (f : ℕ → ℕ) (h : ∑ i ∈ P, f i ≤ b) :
    ∃ z : Sym (Option ↥P) b, ∀ i : ↥P, (Sym.equivNatSum _ _ z).val (some i) = f i := by
  classical
  let g : Option ↥P → ℕ
    | none => b - ∑ i ∈ P, f i
    | some x => f x
  let t : Option ↥P →₀ ℕ := Finsupp.equivFunOnFinite.symm g
  have vt : t.sum (fun _ => id) = b := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have eq (i) : t i = g i := by
      change Finsupp.equivFunOnFinite t i = _
      simp [t]
    simp only [id_eq,eq,Fintype.sum_option]
    change b - (∑ i ∈ P, f i) + (∑ i : ↥P, f i) = b
    rw [sum_coe_sort,Nat.sub_add_cancel h]
  refine ⟨(Sym.equivNatSum _ _).symm ⟨t,vt⟩,fun i => ?_⟩
  rw [Equiv.apply_symm_apply]
  change Finsupp.equivFunOnFinite t (some i) = g (some i)
  simp [t]

theorem labels {P : Finset ℕ} {w a b : ℕ} (pw : 0 < w)
    (pp : ∀ p ∈ P, 0 < p) (ha : 0 < a) (sa : a.primeFactors ⊆ P)
    (small : a ≤ 2^(b*w)) :
    ∃ z : Sym (Option ↥P) b, ∀ i : ↥P, (Sym.equivNatSum _ _ z).val (some i) =
      Nat.log 2 (i.val^a.factorization i.val) / w :=
  pack _ (weight_sum pw pp ha sa small)

theorem meet {P : Finset ℕ} {w a d b : ℕ} (pw : 0 < w)
    (pp : ∀ p ∈ P, 0 < p) (ha : 0 < a) (hd : 0 < d) (sa : a.primeFactors ⊆ P)
    {s t : Sym (Option ↥P) b}
    (hs : ∀ i : ↥P, (Sym.equivNatSum _ _ s).val (some i) =
      Nat.log 2 (i.val^a.factorization i.val) / w)
    (ht : ∀ i : ↥P, (Sym.equivNatSum _ _ t).val (some i) =
      Nat.log 2 (i.val^d.factorization i.val) / w) (e : s=t) :
    a ≤ a.gcd d * 2^(P.card*w) := by
  subst t
  exact gcd_size pw pp ha hd sa (fun p hp => (hs ⟨p,hp⟩).symm.trans (ht ⟨p,hp⟩))

/-- A bound for primitive smooth triples in a multiplicative interval.
It does not depend on the width parameter w, nor on the individual primes. -/
theorem window {P : Finset ℕ} {w n b : ℕ} (pw : 0 < w) (pp : ∀ p ∈ P, 0 < p)
    (x y : Fin n → ℕ) (xa : ∀ i, 0 < x i) (ya : ∀ i, 0 < y i)
    (cop : ∀ i, (x i).Coprime (y i))
    (sx : ∀ i, (x i).primeFactors ⊆ P) (sy : ∀ i, (y i).primeFactors ⊆ P)
    (sc : ∀ i, (x i + y i).primeFactors ⊆ P)
    (large : ∀ i, (2^(P.card*w))^3 < x i + y i)
    (small : ∀ i, x i + y i ≤ 2^(b*w))
    (distinct : Function.Injective x) :
    n ≤ 2^((P.card+b)*3) := by
  classical
  have xc (i) := (Nat.le_add_right (x i) (y i)).trans (small i)
  have yc (i) := (Nat.le_add_left (y i) (x i)).trans (small i)
  have ca (i) : 0 < x i + y i := Nat.add_pos_left (xa i) _
  choose X H using fun i => labels pw pp (xa i) (sx i) (xc i)
  choose Y K using fun i => labels pw pp (ya i) (sy i) (yc i)
  choose Z L using fun i => labels pw pp (ca i) (sc i) (small i)
  let f := fun i => (X i,Y i,Z i)
  have inj : Function.Injective f := by
    intro i j e
    have z : X i=X j ∧ Y i=Y j ∧ Z i=Z j := by simpa [f] using e
    have a : x i * y j ≤ y i * x j :=
      forbid (cop i) (meet pw pp (xa i) (xa j) (sx i) (H i) (H j) z.1)
        (meet pw pp (ya j) (ya i) (sy j) (K j) (K i) z.2.1.symm)
        (meet pw pp (ca i) (ca j) (sc i) (L i) (L j) z.2.2) (large i)
    have d : x j * y i ≤ y j * x i :=
      forbid (cop j) (meet pw pp (xa j) (xa i) (sx j) (H j) (H i) z.1.symm)
        (meet pw pp (ya i) (ya j) (sy i) (K i) (K j) z.2.1)
        (meet pw pp (ca j) (ca i) (sc j) (L j) (L i) z.2.2.symm) (large j)
    rw [mul_comm (x j),mul_comm (y j)] at d
    obtain ⟨hx,_⟩ := unique (xa i) (xa j) (cop i) (cop j) (le_antisymm a d)
    exact distinct hx
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,Sym.card_sym_eq_choose,
      Fintype.card_option,Fintype.card_coe,show P.card+1+b-1=P.card+b by omega] at count
  have u := Nat.choose_le_two_pow (P.card+b) b
  rw [Nat.pow_mul,pow_succ,pow_two,mul_assoc]
  exact count.trans (Nat.mul_le_mul u (Nat.mul_le_mul u u))

/-- Count solutions up to a given height by doubling the logarithm of
the height. Each block is handled by the determinant estimate. -/
theorem tally {α : Type} (P : Finset ℕ) (pp : ∀ p ∈ P, 0 < p)
    (x y : α → ℕ) (r : ℕ) (I : Finset α)
    (xa : ∀ i ∈ I, 0 < x i) (ya : ∀ i ∈ I, 0 < y i)
    (cop : ∀ i ∈ I, (x i).Coprime (y i))
    (sx : ∀ i ∈ I, (x i).primeFactors ⊆ P) (sy : ∀ i ∈ I, (y i).primeFactors ⊆ P)
    (sc : ∀ i ∈ I, (x i + y i).primeFactors ⊆ P)
    (small : ∀ i ∈ I, x i + y i ≤ 2^(3*P.card*2^r))
    (distinct : Set.InjOn x (↑I : Set α)) :
    I.card ≤ (r+1)*2^(21*P.card) := by
  classical
  induction r generalizing I with
  | zero =>
    have h : Set.MapsTo x (↑I : Set α) (↑(range (2^(3*P.card))) : Set ℕ) := by
      intro i hi
      have z := small i hi
      rw [pow_zero,mul_one] at z
      have := ya i hi
      exact mem_range.mpr (by omega)
    have l := card_le_card_of_injOn x h distinct
    rw [card_range] at l
    rw [zero_add,one_mul]
    exact l.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ r ih =>
    let J := I.filter (fun i => x i + y i ≤ 2^(3*P.card*2^r))
    let K := I.filter (fun i => ¬ x i + y i ≤ 2^(3*P.card*2^r))
    have sub : J ⊆ I := filter_subset _ _
    have hj := ih J (fun i h => xa i (sub h)) (fun i h => ya i (sub h))
      (fun i h => cop i (sub h)) (fun i h => sx i (sub h)) (fun i h => sy i (sub h))
      (fun i h => sc i (sub h)) (fun _ h => (mem_filter.mp h).2)
      (distinct.mono (by exact fun _ h => sub h))
    let e := K.equivFin.symm
    let g : Fin K.card → α := fun i => (e i).val
    have m (i : Fin K.card) : g i ∈ I := (mem_filter.mp (e i).property).1
    have large (i : Fin K.card) : (2^(P.card * 2^r))^3 < x (g i) + y (g i) := by
      rw [← pow_mul,show P.card*2^r*3=3*P.card*2^r by ring]
      exact lt_of_not_ge (mem_filter.mp (e i).property).2
    have far (i : Fin K.card) : x (g i)+y (g i) ≤ 2^((6*P.card)*2^r) := by
      rw [show 6*P.card*2^r=3*P.card*2^(r+1) by ring]
      exact small _ (m i)
    have hk := window (by positivity : 0 < 2^r) pp (fun i => x (g i)) (fun i => y (g i))
      (fun i => xa _ (m i)) (fun i => ya _ (m i)) (fun i => cop _ (m i))
      (fun i => sx _ (m i)) (fun i => sy _ (m i)) (fun i => sc _ (m i)) large far
      (fun i j h => e.injective (Subtype.ext (distinct (m i) (m j) h)))
    rw [show (P.card+6*P.card)*3=21*P.card by ring] at hk
    have eq : J.card + K.card = I.card := card_filter_add_card_filter_not (s:=I) (fun i => x i + y i ≤ 2^(3*P.card*2^r))
    rw [add_mul (r+1) 1,one_mul,← eq]
    exact Nat.add_le_add hj hk

end SmoothSpacing

namespace RadicalSequence
open OMA.S_oeis_a365642 SmoothSpacing Finset Nat

theorem count_margin {k : ℕ} (pos : 1 ≤ k) :
    (60*k^2+1)*2^(21*k) < 2^(50*k) := by
  have small : k^2 < 2^(k*2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have a : 60*k^2+1 < 2^(29*k) := by
    calc
      _ < 2^6 * 2^(k*2) := by norm_num;omega
      _ = 2^(6+k*2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < 2^(21*k))
  rwa [← pow_add,show 29*k+21*k=50*k by omega] at h

theorem height_step {k : ℕ} (pos : 1 ≤ k) :
    (2^(2^(60*(k-1)^2)+1))^(2^(50*k)) ≤ 2^(2^(60*k^2)) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have t : 2^(60*(k-1)^2)+1 ≤ 2^(60*(k-1)^2+1) := by
    rw [pow_succ (2:ℕ) (60*(k-1)^2)]
    have : 0 < 2^(60*(k-1)^2) := by positivity
    omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [h,Nat.succ_sub_one,Nat.succ_eq_add_one]
  nlinarith

theorem ceiling {P : Finset ℕ} {Q n : ℕ} (pp : ∀ p ∈ P, 0 < p) (nn : 1 ≤ n)
    (two : 2 ≤ Q) (pos : 1 ≤ P.card)
    (small : Q^(2^(50*P.card)) ≤ 2^(2^(60*P.card^2)))
    (h : ∀ j, 1 ≤ j → j ≤ n → (a j).Prime → a j ∈ P ∧ a j ≤ Q) :
    a n ≤ 2^(2^(60*P.card^2)) := by
  by_contra! high
  let k := P.card
  let R := 2^(50*k)
  have level (i : Fin R) := Nat.pow_le_pow_right (show 0 < Q by omega) (show i.val+1 ≤ R from i.isLt)
  have thresholds (i : Fin R) : Q^(i.val+1) < a n :=
    ((level i).trans small).trans_lt high
  have start (i : Fin R) : 2 ≤ Q^(i.val+1) := two.trans (Nat.le_self_pow (by omega) _)
  choose f fbound large early using fun i : Fin R => crossing (start i) nn (thresholds i)
  have upper (i : Fin R) : a (f i+3) ≤ Q^(i.val+1)*Q :=
    record_le (start i) (large i) (early i)
      (fun j l r pr => (h j l (r.trans (fbound i)) pr).2)
  have sep (i j : Fin R) (lt : i < j) : a (f i+3) < a (f j+3) := by
    have z := upper i
    rw [← pow_succ] at z
    have aij : i.val < j.val := lt
    exact (z.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt (large j)
  have finj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt|e|gt
    · have w := sep i j lt
      rw [eq] at w
      exact (lt_irrefl _ w).elim
    · exact e
    · have w := sep j i gt
      rw [eq] at w
      exact (lt_irrefl _ w).elim
  have old {p i : ℕ} (pr : p.Prime) (w : ∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = p) (r : i ≤ n) :
      p ∈ P := by
    obtain ⟨j,l,b,e⟩ := w
    subst p
    exact (h j l (b.trans r) pr).1
  have support (t : ℕ) (l : 1 ≤ t) (b : t ≤ n) : (a t).primeFactors ⊆ P :=
    fun _ hp => old (Nat.mem_primeFactors.mp hp).1 (introduced l hp) b
  let x := fun i => a (f i+2)
  let y := fun i => a (f i+1)
  have sc (i : Fin R) : (x i + y i).primeFactors ⊆ P :=
    fun _ hp => old (Nat.mem_primeFactors.mp hp).1 (paid (large i) (early i) hp) (fbound i)
  have sl (i : Fin R) : x i+y i ≤ 2^(3*P.card*2^(60*P.card^2)) := by
    have g := (level i).trans small
    have m : x i ≤ 2^(2^(60*P.card^2)) := (early i _ (by omega : 1 ≤ f i+2) (by omega)).trans g
    have t : y i ≤ 2^(2^(60*P.card^2)) := (early i _ (by omega : 1 ≤ f i+1) (by omega)).trans g
    calc
      _ ≤ _ := Nat.add_le_add m t
      _ = 2^(2^(60*P.card^2)+1) := by rw [pow_succ (2:ℕ) (2^(60*P.card^2)),mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have a1 : 0 < 2^(60*P.card^2) := by positivity
        have := Nat.mul_le_mul_right (2^(60*P.card^2)) (show 2 ≤ 3*P.card by omega)
        omega)
  have inj : Function.Injective x := by
    intro i j z
    have ij : f i+2 = f j+2 :=
      injective (show 1 ≤ f i+2 by omega) (show 1 ≤ f j+2 by omega) z
    exact finj (by omega)
  have c := tally P pp x y (60*P.card^2) univ
    (fun _ _ => positive (by omega)) (fun _ _ => positive (by omega))
    (fun i _ => adjacent (f i))
    (fun i _ => support _ (by omega) (by have := fbound i;omega))
    (fun i _ => support _ (by omega) (by have := fbound i;omega))
    (fun i _ => sc i) (fun i _ => sl i) inj.injOn
  rw [Finset.card_univ,Fintype.card_fin] at c
  exact (count_margin pos).not_ge c

theorem height {P : Finset ℕ} {n : ℕ} (pp : ∀ p ∈ P, 0 < p) (hn : 1 ≤ n)
    (primes : ∀ j, 1 ≤ j → j ≤ n → (a j).Prime → a j ∈ P) :
    a n ≤ 2^(2^(60*P.card^2)) := by
  induction P using Finset.strongInductionOn generalizing n with
  | _ P ih =>
    by_cases h : n=1
    · rw [h,first]
      exact Nat.one_le_pow _ _ (by decide)
    have ma := primes 2 (by decide) (by omega) (by rw [second];decide)
    have pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨_,ma⟩
    let L := 2^(60*(P.card-1)^2)
    have q : 2 ≤ 2^(L+1) := Nat.le_self_pow (Nat.succ_ne_zero L) 2
    apply ceiling pp hn q pos (height_step pos)
    intro j l r pr
    have mem := primes j l r pr
    refine ⟨mem,?_⟩
    by_cases z : j ≤ 2
    · have p : 2 ≤ a j := pr.two_le
      interval_cases j
      · rw [first] at p
        omega
      · rwa [second]
    have small (t : ℕ) (a1 : 1 ≤ t) (a2 : t < j) : a t ≤ 2^L := by
      have eq : (P.erase (a j)).card = P.card-1 := card_erase_of_mem mem
      have w := ih (P.erase (a j)) (erase_ssubset mem)
        (fun p hp => pp p (mem_erase.mp hp).2) a1
        (fun i i1 i2 p => mem_erase.mpr
          ⟨no_repeat i1 (i2.trans_lt a2),primes i i1 (by omega) p⟩)
      rw [eq] at w
      exact w
    obtain ⟨t,e⟩ : ∃ t, j=t+3 := ⟨j-3,by omega⟩
    subst j
    have d := (spec t).2.2.2.1 (Nat.mem_primeFactors.mpr ⟨pr,dvd_refl _,pr.ne_zero⟩)
    have b := small (t+2) (by omega) (by omega)
    have c := small (t+1) (by omega) (by omega)
    have s := (spec t).1
    have k := Nat.le_of_dvd (by omega : 0 < a (t+2)+a (t+1)) (Nat.mem_primeFactors.mp d).2.1
    rw [pow_succ (2:ℕ) L]
    omega

/-- In any prefix of length n with k prime terms, n ≤ 2^(2^(60k²)). -/
theorem count_bound (n : ℕ) :
    n ≤ 2^(2^(60*((Icc 1 n).filter (fun j => (a j).Prime)).card^2)) := by
  let U := (Icc 1 n).filter (fun j => (a j).Prime)
  let P := U.image a
  have pp : ∀ p ∈ P, 0 < p := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hj).2.pos
  have h (i : ℕ) (hi : i ∈ Icc 1 n) : a i ≤ 2^(2^(60*P.card^2)) := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact height pp l (fun j jl jr pr =>
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨jl,jr.trans r⟩,pr⟩,rfl⟩)
  have maps : Set.MapsTo a (↑(Icc 1 n) : Set ℕ) (↑(Icc 1 (2^(2^(60*P.card^2)))) : Set ℕ) :=
    fun i hi => mem_Icc.mpr ⟨positive (mem_Icc.mp hi).1,h i hi⟩
  have inn : Set.InjOn a (↑(Icc 1 n) : Set ℕ) := injective.mono (fun _ hi => (mem_Icc.mp hi).1)
  have z := card_le_card_of_injOn a maps inn
  have e : P.card = U.card :=
    Finset.card_image_of_injOn (inn.mono (fun _ hi => (mem_filter.mp hi).1))
  rw [Nat.card_Icc,Nat.card_Icc,e] at z
  simpa only [Nat.add_sub_cancel] using z

/-- A completely explicit stopping bound when sampling the first t prime entries. -/
theorem prime_deadline (t : ℕ) : ∃ n, n ≤ 2^(2^(60*t^2))+1 ∧
    ((Icc 1 n).filter (fun j => (a j).Prime)).card = t := by
  have ex : ∃ n, t ≤ ((Icc 1 n).filter (fun j => (a j).Prime)).card := by
    let n := 2^(2^(60*t^2))+1
    refine ⟨n,le_of_not_gt fun h => ?_⟩
    have z := count_bound n
    have z' : n ≤ 2^(2^(60*t^2)) := z.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))))
    exact (Nat.not_succ_le_self _) z'
  let n := Nat.find ex
  have hn : t ≤ ((Icc 1 n).filter (fun j => (a j).Prime)).card := Nat.find_spec ex
  refine ⟨n,?_⟩
  by_cases z : n=0
  · rw [z] at hn ⊢
    simp at hn ⊢
    omega
  obtain ⟨j,r⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  have prev : ((Icc 1 j).filter (fun j => (a j).Prime)).card < t :=
    lt_of_not_ge (Nat.find_min ex (show j<n by omega))
  have b := (count_bound j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prev.le _))))
  have sub : (Icc 1 n).filter (fun j => (a j).Prime) ⊆
      insert n ((Icc 1 j).filter (fun j => (a j).Prime)) := by
    intro x hx
    simp only [mem_insert,mem_filter,mem_Icc] at hx ⊢
    by_cases eq : x=n
    · exact .inl eq
    exact .inr ⟨⟨hx.1.1,by omega⟩,hx.2⟩
  have last := (card_le_card sub).trans (card_insert_le _ _)
  omega

theorem split {m : ℕ} (hm : 2 ≤ m) (h : ¬ IsPrimePow m) :
    ∃ u v : ℕ, 2 ≤ u ∧ u < m ∧ 2 ≤ v ∧ v < m ∧ u.Coprime v ∧ m=u*v := by
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have z : m ≠ 0 := by omega
  let u := ordProj[p] m
  let v := ordCompl[p] m
  have e : u*v=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have a : 2 ≤ u := pr.two_le.trans
    (Nat.le_of_dvd (Nat.ordProj_pos _ _) (Nat.dvd_ordProj_of_dvd z pr d))
  have vp : 0 < v := Nat.ordCompl_pos _ z
  have b : 2 ≤ v := by
    by_contra! t
    exact h ((exists_ordCompl_eq_one_iff_isPrimePow (show m ≠ 1 by omega)).mpr
      ⟨p,pr,by change v=1;omega⟩)
  exact ⟨u,v,a,by nlinarith,b,by nlinarith,(Nat.coprime_ordCompl pr z).pow_left _,e.symm⟩

/-- m prime times with the right congruence suffice for an occurrence by n+2. -/
theorem reached {n m : ℕ} (pm : 0 < m)
    (c : m ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧ m ∣ a (j+1)+a j).card) :
    ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ a i=m := by
  by_contra outside
  let U := (Icc 1 n).filter (fun j => (a j).Prime ∧ m ∣ a (j+1)+a j)
  have mp : Set.MapsTo (fun j => a (j+2)) (↑U : Set ℕ) (↑(Ico 1 m) : Set ℕ) := by
    intro j hj
    obtain ⟨r,_,d⟩ := mem_filter.mp hj
    obtain ⟨l,u⟩ := mem_Icc.mp r
    obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
    have t := (spec k).1
    have sub : m.primeFactors ⊆ (a (k+2)+a (k+1)).primeFactors :=
      Nat.primeFactors_mono d (by omega)
    have unused : m ∉ lst k := by
      intro old
      obtain ⟨i,a,b,e⟩ := listed.mp old
      exact outside ⟨i,a,by omega,e⟩
    have z := least pm sub unused
    have ne : a (k+3) ≠ m := fun eq => outside ⟨k+3,by omega,by omega,eq⟩
    exact mem_Ico.mpr ⟨positive (by omega),lt_of_le_of_ne z ne⟩
  have inj : Set.InjOn (fun j => a (j+2)) (↑U : Set ℕ) := by
    intro i _ j _ eq
    exact Nat.add_right_cancel (injective (show 1 ≤ i+2 by omega) (show 1 ≤ j+2 by omega) eq)
  have bound := c.trans (card_le_card_of_injOn (fun j => a (j+2)) mp inj)
  rw [Nat.card_Ico] at bound
  omega

theorem sample_mono {i n m r : ℕ}
    (h : ((Icc 1 i).filter (fun j => (a j).Prime)).card <
      ((Icc 1 n).filter (fun j => (a j).Prime)).card)
    (z : m ≤ ((Icc 1 i).filter fun j => (a j).Prime ∧ m ∣ a (j+1)+r*a j).card) :
    m ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧ m ∣ a (j+1)+r*a j).card := by
  have e : i ≤ n := le_of_not_gt fun lt =>
    h.not_ge (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right lt.le)))
  exact z.trans (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right e)))

end RadicalSequence

namespace OMA.R_oeis_a365642_R1
open RadicalSequence OMA.S_oeis_a365642 Finset Nat

/-- A sampling test at prime-power moduli. Count prime positions j, recording
the residue r for which the next term is congruent to -r times this prime.
The first m³ prime positions should record every class at least m times. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → IsPrimePow m → ∀ n : ℕ,
    ((Icc 1 n).filter (fun j => (a j).Prime)).card = m^3 →
    ∀ r : ℕ, m ≤ ((Icc 1 n).filter fun j =>
      (a j).Prime ∧ m ∣ a (j+1)+r*a j).card

/-- Simultaneous hits for two coprime moduli within the product's sample.
The hypotheses are lower bounds on the two marginal counts. -/
def H2 : Prop :=
  ∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u.Coprime v → ∀ n : ℕ,
    ((Icc 1 n).filter (fun j => (a j).Prime)).card = (u*v)^3 →
    ∀ r s : ℕ,
    u ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧ u ∣ a (j+1)+r*a j).card →
    v ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧ v ∣ a (j+1)+s*a j).card →
    u*v ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧
      u ∣ a (j+1)+r*a j ∧ v ∣ a (j+1)+s*a j).card

theorem samples (power : H1) (joint : H2) (m : ℕ) (l : 2 ≤ m) (n : ℕ)
    (total : ((Icc 1 n).filter (fun j => (a j).Prime)).card = m^3)
    (r : ℕ) : m ≤ ((Icc 1 n).filter fun j =>
      (a j).Prime ∧ m ∣ a (j+1)+r*a j).card := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases p : IsPrimePow m
    · exact power m l p n total r
    obtain ⟨u,v,hu,um,hv,vm,cp,e⟩ := RadicalSequence.split l p
    have marginal (t : ℕ) (ht : 2 ≤ t) (lt : t < m) :
        t ≤ ((Icc 1 n).filter fun j => (a j).Prime ∧ t ∣ a (j+1)+r*a j).card := by
      obtain ⟨i,_,w⟩ := prime_deadline (t^3)
      exact sample_mono (by rw [w,total];exact Nat.pow_lt_pow_left lt (by decide))
        (ih t lt ht i w)
    have good := joint u v hu hv cp n (by rw [← e];exact total) r r
      (marginal u hu um) (marginal v hv vm)
    rw [e]
    apply good.trans
    apply card_le_card
    intro j hs
    obtain ⟨h0,p0,d,g⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h0,p0,cp.mul_dvd_of_dvd_of_dvd d g⟩

theorem deadline (power : H1) (joint : H2) {m : ℕ} (l : 2 ≤ m) :
    ∃ i, 1 ≤ i ∧ i ≤ 2^(2^(60*(m^3)^2))+3 ∧ a i=m := by
  obtain ⟨n,u,t⟩ := prime_deadline (m^3)
  have h := samples power joint m l n t 1
  simp only [one_mul] at h
  obtain ⟨i,b,w,e⟩ := reached (by omega) h
  exact ⟨i,b,by omega,e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365642.main := by
  intro h g
  refine ⟨fun _ hi => positive hi,injective,?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases z : m=1
  · exact ⟨1,(show 1 ≤ (1:ℕ) from le_rfl),first.trans z.symm⟩
  obtain ⟨i,l,_,w⟩ := deadline h g (m:=m) (by omega)
  exact ⟨i,l,w⟩

end OMA.R_oeis_a365642_R1
