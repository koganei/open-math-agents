import Mathlib

/-! # Divisibility constraints in the greedy coprime-orbit sequence A285848

Rémy Sigrist's sequence is defined by lexicographic minimality over injective
positive sequences whose orbits are pairwise coprime. The conjecture a(n) ~ 2n
remains open. GreedyOrbit.capacity_three and GreedyOrbit.frontier_three hold
unconditionally. It suffices to bound only unused odd multiples of three below
the prefix maximum. If the original conjecture holds, the limiting density of
inputs having an ancestor divisible by any fixed integer p>1 is exactly 2/p.
Ancestors include the current input. The companion PR is #200822.

Original sequence https://oeis.org/A285848 .
-/

section

namespace GreedyOrbit

def Admissible (b : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < b n) ∧
  (∀ m n, 0 < m → 0 < n → b m = b n → m = n) ∧
  ∀ n, 0 < n → ∀ i j : ℕ, j < i → Nat.Coprime (b^[i] n) (b^[j] n)

def IsLeast (a : ℕ → ℕ) : Prop :=
  Admissible a ∧ ∀ b, Admissible b → (∃ n, 0 < n ∧ b n ≠ a n) →
  ∃ n, 0 < n ∧ (∀ k, 0 < k → k < n → a k = b k) ∧ a n < b n

/-- A nonempty path, with the allowed inputs given by the predicate S. -/
inductive Path (f : ℕ → ℕ) (S : ℕ → Prop) (x : ℕ) : ℕ → Prop
  | one (hs : S x) : Path f S x (f x)
  | step {y} (prior : Path f S x y) (hs : S y) : Path f S x (f y)

theorem Path.start {f S x y} (h : Path f S x y) : S x := by
  induction h with
  | one hs => exact hs
  | step _ _ ih => exact ih

theorem Path.iterates {f S x y} (h : Path f S x y) : ∃ k, y = f^[k+1] x := by
  induction h with
  | one hs => exact ⟨0, rfl⟩
  | step _ _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1, (Function.iterate_succ_apply' f (k+1) x).symm⟩

def Good (f : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ x, 0 < x → x < N → 0 < f x) ∧
  (∀ x y, 0 < x → x < N → 0 < y → y < N → f x = f y → x = y) ∧
  ∀ x y, Path f (fun k => 0 < k ∧ k < N) x y → Nat.Coprime y x

theorem admissible_good {a} (ha : Admissible a) (N) : Good a N := by
  refine ⟨fun x hx _ => ha.1 x hx, fun x y hx _ hy _ => ha.2.1 x y hx hy, ?_⟩
  intro x y h
  obtain ⟨k,rfl⟩ := h.iterates
  exact ha.2.2 x h.start.1 (k+1) 0 (Nat.zero_lt_succ k)

theorem iter_pos {f : ℕ → ℕ} (hp : ∀ k, 0 < k → 0 < f k)
    {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < f^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact hp _ ih

theorem iter_path {f : ℕ → ℕ} (hp : ∀ k, 0 < k → 0 < f k)
    {x : ℕ} (hx : 0 < x) (j : ℕ) : Path f (fun k => 0 < k) x (f^[j+1] x) := by
  induction j with
  | zero => exact .one hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact .step ih (iter_pos hp hx _)

theorem admissible_of_paths {f : ℕ → ℕ} (hp : ∀ k, 0 < k → 0 < f k)
    (hi : ∀ m n, 0 < m → 0 < n → f m = f n → m = n)
    (hc : ∀ x y, Path f (fun k => 0 < k) x y → Nat.Coprime y x) : Admissible f := by
  refine ⟨hp,hi,?_⟩
  intro x hx i j h
  obtain ⟨k,hk⟩ : ∃ k, i = (k+1)+j := ⟨i-j-1, by omega⟩
  rw [hk,Function.iterate_add_apply]
  exact hc _ _ (iter_path hp (iter_pos hp hx j) k)

/-- A finite prefix extends exactly when its assigned paths are pairwise coprime. -/
theorem good_extends {f : ℕ → ℕ} {N : ℕ} (h : Good f N) :
    ∃ b, Admissible b ∧ ∀ x, x < N → b x = f x := by
  classical
  let M := (Finset.range N).sup f + N + 1
  have hM {x} (hx : x < N) : f x < M := by
    have := Finset.le_sup (f := f) (Finset.mem_range.mpr hx)
    dsimp [M]; omega
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have prime (k) : Nat.Prime (p k) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have above (k) : k < p (M+k) ∧ M ≤ p (M+k) := by
    have := mono.id_le (M+k)
    dsimp [M] at *; omega
  let b := fun x => if x < N then f x else p (M+x)
  have pre {x} (hx : x < N) : b x = f x := if_pos hx
  have post {x} (hx : ¬x < N) : b x = p (M+x) := if_neg hx
  have hp (x) (hx : 0 < x) : 0 < b x := by
    by_cases hl : x < N
    · rw [pre hl]; exact h.1 _ hx hl
    · rw [post hl]; exact (prime _).pos
  refine ⟨b,admissible_of_paths hp ?_ ?_,fun _ => pre⟩
  · intro x y hx hy he
    by_cases h₁ : x < N <;> by_cases h₂ : y < N
    · rw [pre h₁,pre h₂] at he; exact h.2.1 _ _ hx h₁ hy h₂ he
    · rw [pre h₁,post h₂] at he; exact ((hM h₁).not_ge (he ▸ (above y).2)).elim
    · rw [post h₁,pre h₂] at he; exact ((hM h₂).not_ge (he ▸ (above x).2)).elim
    · rw [post h₁,post h₂] at he; have := mono.injective he; omega
  · intro x y path
    have classify : Path f (fun k => 0 < k ∧ k < N) x y ∨
        (Nat.Prime y ∧ x < y ∧ N ≤ y) := by
      induction path with
      | one hx =>
        by_cases hl : x < N
        · rw [pre hl]; exact Or.inl (.one ⟨hx,hl⟩)
        · rw [post hl]; exact Or.inr ⟨prime _, (above x).1, by have := (above x).1; omega⟩
      | @step z prior hz ih =>
        by_cases hl : z < N
        · rw [pre hl]
          exact Or.inl (.step (ih.resolve_right fun t => hl.not_ge t.2.2) ⟨hz,hl⟩)
        · rw [post hl]
          have hlt := (above z).1
          refine Or.inr ⟨prime _,?_, by omega⟩
          rcases ih with hpre | htail
          · have := hpre.start.2; omega
          · exact htail.2.1.trans hlt
    rcases classify with inner | ⟨pr,lt,_⟩
    · exact h.2.2 _ _ inner
    · exact Nat.coprime_of_lt_prime path.start.ne' lt pr

end GreedyOrbit
end

section

namespace GreedyOrbit

/-- A positive candidate beyond the current index can be chosen exactly when it is unused
and coprime to the entire previously assigned ancestor chain of the current index. -/
theorem splice_extends {a : ℕ → ℕ} {n t : ℕ} (ha : Good a n) (hn : 0 < n)
    (ht : n < t) (fresh : ∀ k, 0 < k → k < n → a k ≠ t)
    (hself : Nat.Coprime t n)
    (hanc : ∀ k, Path a (fun x => 0 < x ∧ x < n) k n → Nat.Coprime t k) :
    ∃ b, Admissible b ∧ b n = t ∧ ∀ k, k < n → b k = a k := by
  let f := fun k => if k = n then t else a k
  have before {k} (hk : k < n) : f k = a k := if_neg hk.ne
  have atn : f n = t := if_pos rfl
  have g : Good f (n+1) := by
    refine ⟨?_,?_,?_⟩
    · intro k hk hk'
      by_cases h : k = n
      · subst k; rw [atn]; omega
      · have hlt : k < n := by omega
        rw [before hlt]; exact ha.1 _ hk hlt
    · intro x y hx hx' hy hy' eq
      by_cases h₁ : x = n <;> by_cases h₂ : y = n
      · exact h₁.trans h₂.symm
      · subst x; have hylt : y < n := by omega
        rw [atn,before hylt] at eq; exact (fresh y hy hylt eq.symm).elim
      · subst y; have hxlt : x < n := by omega
        rw [before hxlt,atn] at eq; exact (fresh x hx hxlt eq).elim
      · have hl : x < n := by omega
        have hr : y < n := by omega
        rw [before hl,before hr] at eq
        exact ha.2.1 x y hx hl hy hr eq
    · intro x y path
      have classify : Path a (fun k => 0 < k ∧ k < n) x y ∨
          (y = t ∧ (x = n ∨ Path a (fun k => 0 < k ∧ k < n) x n)) := by
        induction path with
        | one hx =>
          by_cases h : x = n
          · subst x; exact Or.inr ⟨atn,Or.inl rfl⟩
          · have hlt : x < n := by obtain ⟨_,_⟩ := hx; omega
            rw [before hlt]; exact Or.inl (.one ⟨hx.1,hlt⟩)
        | @step z prior hz ih =>
          obtain ⟨hz,hz'⟩ := hz
          have inner := ih.resolve_right (fun h => by have := h.1; omega)
          by_cases he : z = n
          · subst z; exact Or.inr ⟨atn,Or.inr inner⟩
          · have hlt : z < n := by omega
            rw [before hlt]; exact Or.inl (.step inner ⟨hz,hlt⟩)
      rcases classify with inner | ⟨rfl,rfl | inner⟩
      · exact ha.2.2 x y inner
      · exact hself
      · exact hanc x inner
  obtain ⟨b,hb,hagree⟩ := good_extends g
  exact ⟨b,hb,(hagree n (by omega)).trans atn,
    fun k hk => (hagree k (by omega)).trans (before hk)⟩

theorem lex_le_candidate {a b : ℕ → ℕ} (ha : IsLeast a) (hb : Admissible b)
    {n : ℕ} (hn : 0 < n) (heq : ∀ k, 0 < k → k < n → b k = a k) : a n ≤ b n := by
  by_contra! hlt
  obtain ⟨j,hj,agree,lt⟩ := ha.2 b hb ⟨n,hn,hlt.ne⟩
  rcases lt_trichotomy j n with h | rfl | h
  · rw [heq j hj h] at lt; exact (lt_irrefl _ lt)
  · omega
  · have := agree n hn h; omega

theorem le_unused_prime {a} (ha : IsLeast a) {n p} (hn : 0 < n) (hp : Nat.Prime p)
    (hnp : n < p) (fresh : ∀ k, 0 < k → k < n → a k ≠ p) : a n ≤ p := by
  obtain ⟨b,hb,eq,ag⟩ := splice_extends (admissible_good ha.1 n) hn hnp fresh
    (Nat.coprime_of_lt_prime hn.ne' hnp hp) (fun k path =>
      Nat.coprime_of_lt_prime path.start.1.ne' (path.start.2.trans hnp) hp)
  exact eq ▸ lex_le_candidate ha hb hn (fun k _ => ag k)

end GreedyOrbit
end

section

namespace GreedyOrbit

theorem Path.last {f S x y} (h : Path f S x y) : ∃ k, S k ∧ f k = y := by
  cases h with
  | one hs => exact ⟨_,hs,rfl⟩
  | step _ hs => exact ⟨_,hs,rfl⟩

theorem first_one {a} (ha : IsLeast a) : a 1 = 1 := by
  have good : Good (fun _ => 1) 2 := by
    refine ⟨by simp, by intros; omega,?_⟩
    intro x y h
    obtain ⟨_,_,rfl⟩ := h.last
    simp
  obtain ⟨b,hb,agree⟩ := good_extends good
  have le := lex_le_candidate ha hb (n := 1) Nat.one_pos (by intros; omega)
  have := agree 1 (by decide)
  have := ha.1.1 1 Nat.one_pos
  omega

def EvenAncestor (a : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ e j, 0 < e ∧ Even e ∧ a^[j] e = x

theorem even_ancestor_advance {a x} (h : EvenAncestor a x) : EvenAncestor a (a x) := by
  obtain ⟨e,j,he,ev,rfl⟩ := h
  exact ⟨e,j+1,he,ev,Function.iterate_succ_apply' a j e⟩

theorem odd_of_even_ancestor {a} (ha : Admissible a) {x} (h : EvenAncestor a x) :
    Odd (a x) := by
  obtain ⟨e,j,he,ev,rfl⟩ := h
  have cp := ha.2.2 e he (j+1) 0 (Nat.zero_lt_succ _)
  rw [Function.iterate_succ_apply'] at cp
  change Nat.Coprime (a (a^[j] e)) e at cp
  exact (cp.coprime_dvd_right (even_iff_two_dvd.mp ev)).odd_of_right

structure PrefixFacts (a : ℕ → ℕ) (n : ℕ) : Prop where
  odd : ∀ k, 0 < k → k ≤ n → Odd (a k)
  covered : ∀ t, Odd t → t ≤ n+1 → ∃ j, 0 < j ∧ j ≤ n ∧ a j = t
  root : ∀ k, 1 < k → k ≤ n → EvenAncestor a k

theorem prefix_facts {a} (ha : IsLeast a) {n} (hn : 0 < n) : PrefixFacts a n := by
  have a1 := first_one ha
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_,?_,?_⟩
    · intro k hk hle; have : k = 1 := by omega
      simp [this,a1]
    · intro t h ht
      obtain ⟨k,h⟩ := h
      refine ⟨1,by omega,by omega,?_⟩
      omega
    · intros; omega
  | succ m hm ih =>
    let n := m+1
    have hn : 1 < n := by dsimp [n]; omega
    have hroot : EvenAncestor a n := by
      rcases Nat.even_or_odd n with ev | od
      · exact ⟨n,0,by omega,ev,rfl⟩
      · obtain ⟨j,hj,hjm,eq⟩ := ih.covered n od (by rfl)
        have hj' : 1 < j := by
          by_contra! h
          have hj1 : j = 1 := by omega
          rw [hj1,a1] at eq
          omega
        exact eq ▸ even_ancestor_advance (ih.root j hj' hjm)
    have hod : Odd (a n) := odd_of_even_ancestor ha.1 hroot
    change PrefixFacts a n
    refine ⟨?_,?_,?_⟩
    · intro k hk hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact hod
      · exact ih.odd k hk (by dsimp [n] at hlt; omega)
    · intro t ot hle
      by_cases old : t ≤ n
      · obtain ⟨j,hj,hle,he⟩ := ih.covered t ot old
        exact ⟨j,hj,by dsimp [n]; omega,he⟩
      have eq : t = n+1 := by omega
      by_cases found : ∃ j, 0 < j ∧ j < n ∧ a j = t
      · obtain ⟨j,hj,hjn,he⟩ := found
        exact ⟨j,hj,hjn.le,he⟩
      have evenN : Even n := by obtain ⟨k,hk⟩ := ot; exact ⟨k,by omega⟩
      have hno (k) (h : Path a (fun x => 0 < x ∧ x < n) k n) : False := by
        obtain ⟨i,hi,ahi⟩ := h.last
        have hodd := ih.odd i hi.1 (by have := hi.2; dsimp [n] at this; omega)
        exact (Nat.not_odd_iff_even.mpr evenN) (ahi ▸ hodd)
      obtain ⟨b,hb,hbN,agree⟩ := splice_extends (admissible_good ha.1 n) (by omega)
        (show n < t by omega) (fun k hk hkn he => found ⟨k,hk,hkn,he⟩)
        (by rw [eq]; simp [Nat.Coprime]) (fun k h => (hno k h).elim)
      have le := lex_le_candidate ha hb (n := n) (by omega) (fun k _ => agree k)
      have hgt : n < a n := by
        by_contra! small
        obtain ⟨i,hi,him,he⟩ := ih.covered _ hod small
        have same := ha.1.2.1 i n hi (by omega) he
        dsimp [n] at same
        omega
      exact ⟨n,by omega,le_rfl,by omega⟩
    · intro k hk hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact hroot
      · exact ih.root k hk (by dsimp [n] at hlt; omega)

theorem increasing_edges {a} (ha : IsLeast a) {n} (hn : 1 < n) : n < a n := by
  have p := prefix_facts ha (n := n-1) (by omega)
  have od := (prefix_facts ha (n := n) (by omega)).odd n (by omega) le_rfl
  by_contra! small
  obtain ⟨j,hj,hjn,he⟩ := p.covered (a n) od (by omega)
  have := ha.1.2.1 j n hj (by omega) he
  omega

end GreedyOrbit
end

section

namespace GreedyOrbit

theorem even_step_le {a} (ha : IsLeast a) {k n} (hk : 0 < k) (hkn : k < n)
    (ev : Even k) (hc : Nat.Coprime (a n) k) : a k ≤ a n := by
  have ht : k < a n := hkn.trans (increasing_edges ha (by omega))
  have fresh (j) (hj : 0 < j) (hjk : j < k) : a j ≠ a n := fun eq =>
    (Nat.ne_of_lt (hjk.trans hkn)) (ha.1.2.1 j n hj (by omega) eq)
  have nosource (j) (h : Path a (fun x => 0 < x ∧ x < k) j k) : Nat.Coprime (a n) j := by
    obtain ⟨i,hi,he⟩ := h.last
    have odd := (prefix_facts ha (n := k) hk).odd i hi.1 hi.2.le
    exact ((Nat.not_odd_iff_even.mpr ev) (he ▸ odd)).elim
  obtain ⟨b,hb,hval,agree⟩ :=
    splice_extends (admissible_good ha.1 k) hk ht fresh hc nosource
  exact hval ▸ lex_le_candidate ha hb hk (fun i _ => agree i)

def frontier (a : ℕ → ℕ) (m : ℕ) := (Finset.Icc 1 m).sup a

def slots (M : ℕ) := (Finset.range ((M+1)/2)).image (fun i => 2*i+1)

theorem slot_mem {x M : ℕ} (od : Odd x) (le : x ≤ M) : x ∈ slots M := by
  obtain ⟨i,h⟩ := od
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by omega⟩

theorem slot_card (M : ℕ) : (slots M).card = (M+1)/2 := by
  unfold slots
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro i j h; dsimp at h; omega

theorem used_card {a} (ha : Admissible a) (m : ℕ) : ((Finset.Icc 1 m).image a).card = m := by
  rw [Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro x hx y hy he
    exact ha.2.1 _ _ (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1 he

theorem used_sub_slots {a} (ha : IsLeast a) (m : ℕ) :
    (Finset.Icc 1 m).image a ⊆ slots (frontier a m) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ip,im⟩ := Finset.mem_Icc.mp hi
  exact slot_mem ((prefix_facts ha (n := i) ip).odd i ip le_rfl) (Finset.le_sup hi)

theorem lower_frontier {a} (ha : IsLeast a) (m : ℕ) : 2*m ≤ frontier a m+1 := by
  have hc := Finset.card_le_card (used_sub_slots ha m)
  rw [slot_card,used_card ha.1] at hc
  omega

/-- If a small odd output is delayed, every compatible even input since time m must have
selected a distinct hole that was already present below the frontier at time m. -/
theorem count_waiting {a} (ha : IsLeast a) {m n : ℕ} (hmn : m < n) (small : a n < 2*m) :
    2 * (((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))).card) + 2*m
        ≤ frontier a m + 1 := by
  classical
  let s := (Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))
  let f := fun j => a (2*j)
  let used := (Finset.Icc 1 m).image a
  have od := (prefix_facts ha (n := n) (by omega)).odd n (by omega) le_rfl
  have bounds {j} (hj : j ∈ s) : m < 2*j ∧ 2*j < n := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    omega
  have dis : Disjoint (s.image f) used := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hu
    obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
    obtain ⟨l,r⟩ := bounds hj
    have := ha.1.2.1 i (2*j) hil (by omega) eq
    omega
  have sub : (s.image f) ∪ used ⊆ slots (frontier a m) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hi | hu
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨l,r⟩ := bounds hj
      have hk : 0 < 2*j := by omega
      have cp := Nat.Coprime.mul_right od.coprime_two_right (Finset.mem_filter.mp hj).2
      have hle := even_step_le ha hk r ⟨j,by omega⟩ cp
      have hmax := lower_frontier ha m
      exact slot_mem ((prefix_facts ha hk).odd _ hk le_rfl) (by dsimp [f]; omega)
    · exact used_sub_slots ha m hu
  have bound := Finset.card_le_card sub
  have hc : (s.image f).card = s.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    obtain ⟨il,ir⟩ := bounds hi
    obtain ⟨jl,jr⟩ := bounds hj
    have := ha.1.2.1 (2*i) (2*j) (by omega) (by omega) he
    omega
  rw [Finset.card_union_of_disjoint dis,hc,slot_card] at bound
  have ucard : used.card = m := used_card ha.1 _
  change 2*s.card+2*m ≤ _
  omega
end GreedyOrbit
end

section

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
end

section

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
end

section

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
end

section

open Filter Topology
namespace GreedyOrbit

theorem values_escape {a : ℕ → ℕ} (hi : ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j) :
    Tendsto a atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Function.Injective.nat_tendsto_atTop
  intro i j h
  have := hi (i+1) (j+1) (by omega) (by omega) h
  omega

theorem assemble {a : ℕ → ℕ} (ha : Admissible a)
    (waitBound : ∀ m n, m<n → a n<2*m →
      2*(((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime (a n))).card)+2*m ≤ frontier a m+1)
    (supply : ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop, ∀ n y : ℕ,
      m<n → 0<y → y<2*m → (n:ℝ)-m ≤ 2*Sieve.weight m*
        ((((Finset.Ioc (m/2) ((n-1)/2)).filter (Nat.Coprime y)).card):ℝ)+δ*m)
    (upper : ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop,
      Sieve.weight m * ((frontier a m+1-2*m : ℕ):ℝ) ≤ δ*m) :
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
  have leF : a n ≤ frontier a n := Finset.le_sup (f:=a) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have u : (a n:ℝ)-2*n ≤ δ*n := by
    have h : a n ≤ (frontier a n+1-2*n) + 2*n := by omega
    have hr : (a n:ℝ) ≤ ((frontier a n+1-2*n:ℕ):ℝ)+2*n := by exact_mod_cast h
    have w := mul_le_mul_of_nonneg_right (Sieve.weight_ge hn)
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
      have wpos := Sieve.weight_ge (show 0 < m by dsimp [m,idx]; omega)
      have prod := mul_le_mul_of_nonneg_left cntR (show 0 ≤ Sieve.weight m by linarith)
      change (n:ℝ)-m ≤ 2*Sieve.weight m*(C:ℝ)+δ*m at sw
      change Sieve.weight m * _ ≤ δ*m at hU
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
end GreedyOrbit
end

section
open Finset
namespace GreedyOrbit
open Classical

/-- Some positive ancestor of x, including x itself, is a multiple of p. -/
def marked (a : ℕ→ℕ) (p x : ℕ) : Prop := ∃ y k : ℕ, 0<y ∧ p∣y ∧ a^[k] y=x

lemma marked_self {a : ℕ→ℕ} {p x : ℕ} (hx : 0<x) (hp : p∣x) : marked a p x := ⟨x,0,hx,hp,rfl⟩

lemma mark_child {a : ℕ→ℕ} (ha : Admissible a) {p x : ℕ} (hx : 0<x) :
    marked a p (a x) ↔ marked a p x ∨ p∣a x := by
  constructor
  · rintro ⟨y,k,hy,py,he⟩
    cases k with
    | zero => change y=a x at he;exact Or.inr (he ▸ py)
    | succ k =>
      rw [Function.iterate_succ_apply'] at he
      exact Or.inl ⟨y,k,hy,py,ha.2.1 _ _ (iter_pos ha.1 hy k) hx he⟩
  · rintro (⟨y,k,hy,py,he⟩|py)
    · exact ⟨y,k+1,hy,py,by rw [Function.iterate_succ_apply',he]⟩
    · exact marked_self (ha.1 _ hx) py

lemma marked_disjoint {a : ℕ→ℕ} (ha : Admissible a) {p x : ℕ} (hp : 1<p)
    (h : marked a p x) : ¬p∣a x := by
  rintro pd
  obtain ⟨y,k,hy,py,eq⟩ := h
  have cg := ha.2.2 y hy (k+1) 0 (Nat.zero_lt_succ k)
  rw [Function.iterate_succ_apply',eq,Function.iterate_zero_apply] at cg
  have dv := Nat.dvd_gcd pd py
  rw [cg.gcd_eq_one] at dv
  have := Nat.le_of_dvd Nat.one_pos dv
  omega

lemma marked_even {a : ℕ→ℕ} (ha : IsLeast a) {p x : ℕ} (hx : 0<x) (he : Even x) :
    marked a p x ↔ p∣x := by
  refine ⟨?_,marked_self hx⟩
  rintro ⟨y,k,hy,py,eq⟩
  cases k with
  | zero => change y=x at eq;exact eq ▸ py
  | succ k =>
    rw [Function.iterate_succ_apply'] at eq
    have pos := iter_pos ha.1.1 hy k
    have od := (prefix_facts ha pos).odd _ pos le_rfl
    exact ((Nat.not_odd_iff_even.mpr he) (eq ▸ od)).elim

noncomputable def select (s : Finset ℕ) (P : ℕ→Prop) := s.filter P
@[simp] lemma mem_select {x : ℕ} {s : Finset ℕ} {P : ℕ→Prop} : x∈select s P ↔ x∈s ∧ P x := Finset.mem_filter
noncomputable def tally (s : Finset ℕ) (P : ℕ→Prop) := (s.filter P).card
lemma tally_congr {s : Finset ℕ} {P Q : ℕ→Prop} (h : ∀ i∈s,P i↔Q i) : tally s P=tally s Q :=
  congrArg Finset.card (Finset.filter_congr h)
lemma tally_partition (s : Finset ℕ) (P B : ℕ→Prop) :
    tally (select s B) P + tally (select s (fun x => ¬B x)) P=tally s P := by
  unfold tally select
  simpa only [filter_filter,and_comm] using Finset.card_filter_add_card_filter_not (s:=s.filter P) B
lemma tally_disjoint (s : Finset ℕ) (P Q : ℕ→Prop) (h : ∀ i∈s,P i→¬Q i) :
    tally s (fun x => P x ∨ Q x) = tally s P+tally s Q := by
  have dj : Disjoint (s.filter P) (s.filter Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h x (mem_filter.mp hx).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  calc
    _ = (s.filter P ∪ s.filter Q).card := by
      apply congrArg Finset.card
      ext x;simp [and_or_left]
    _ = _ := Finset.card_union_of_disjoint dj

def inputs (n : ℕ) := Icc 1 n
noncomputable def outputs (a : ℕ→ℕ) (n : ℕ) := (inputs n).image a
noncomputable def crossing (a : ℕ→ℕ) (n : ℕ) := select (outputs a n) (n<·)

lemma output_tally {a : ℕ→ℕ} (ha : Admissible a) (n : ℕ) (P : ℕ→Prop) :
    tally (outputs a n) P=tally (inputs n) (fun x => P (a x)) := by
  unfold tally outputs
  rw [filter_image,card_image_of_injOn]
  intro x hx y hy e
  exact ha.2.1 x y (mem_Icc.mp (mem_filter.mp hx).1).1 (mem_Icc.mp (mem_filter.mp hy).1).1 e

lemma past_outputs {a : ℕ→ℕ} (ha : IsLeast a) (n : ℕ) :
    select (outputs a n) (fun x => ¬n<x) = select (inputs n) Odd := by
  ext x
  simp only [select,mem_filter,outputs,mem_image,inputs,mem_Icc,not_lt]
  constructor
  · rintro ⟨⟨i,⟨hi,hin⟩,rfl⟩,hx⟩
    exact ⟨⟨ha.1.1 i hi,hx⟩,(prefix_facts ha hi).odd i hi le_rfl⟩
  · rintro ⟨⟨xpos,xn⟩,xo⟩
    obtain ⟨i,hi,hin,e⟩ := (prefix_facts ha (show 0<n by omega)).covered x xo (by omega)
    exact ⟨⟨i,⟨hi,hin⟩,e⟩,xn⟩

lemma cross_capacity {a : ℕ→ℕ} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (n : ℕ) :
    tally (crossing a n) (marked a p) =
      tally (select (inputs n) Even) (p∣·) + tally (inputs n) (fun i => p∣a i) := by
  have child : tally (outputs a n) (marked a p)=tally (inputs n) (marked a p)+tally (inputs n) (fun i => p∣a i) := by
    rw [output_tally ha.1,←tally_disjoint _ _ _ (fun i _ => marked_disjoint ha.1 hp)]
    exact tally_congr fun i hi => mark_child ha.1 (mem_Icc.mp hi).1
  have cut := tally_partition (outputs a n) (marked a p) (n<·)
  rw [past_outputs ha n] at cut
  have split := tally_partition (inputs n) (marked a p) Odd
  simp only [Nat.not_odd_iff_even] at split
  have evenEq : tally (select (inputs n) Even) (marked a p) = tally (select (inputs n) Even) (p∣·) :=
    tally_congr fun x hx => marked_even ha (mem_Icc.mp (mem_select.mp hx).1).1 (mem_select.mp hx).2
  rw [evenEq] at split
  unfold crossing
  omega

end GreedyOrbit
end

section
open Finset
namespace GreedyOrbit
open Classical

lemma select_card (s : Finset ℕ) (P : ℕ→Prop) : (select s P).card=tally s P := rfl
lemma select_part_card (s : Finset ℕ) (P : ℕ→Prop) :
    (select s P).card+(select s (fun x => ¬P x)).card=s.card := by
  unfold select
  exact @Finset.card_filter_add_card_filter_not _ s P (fun x=>Classical.propDecidable _) (fun x=>Classical.propDecidable _)
lemma tally_true (s : Finset ℕ) : tally s (fun _=>True)=s.card := by simp [tally]
lemma tally_split (s : Finset ℕ) (P : ℕ→Prop) : tally s P+tally s (fun x => ¬P x)=s.card := select_part_card s P

lemma tally_multiples (n d : ℕ) : tally (inputs n) (d∣·)=n/d := by
  calc
    _ = ((Ioc 0 n).filter (d∣·)).card := by apply congrArg Finset.card;ext x;simp [inputs];omega
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div ..

lemma count_even (n : ℕ) : (select (inputs n) Even).card=n/2 := by
  rw [select_card,←tally_multiples]
  exact tally_congr fun _ _ => even_iff_two_dvd
lemma count_odd (n : ℕ) : (select (inputs n) Odd).card=(n+1)/2 := by
  have h := select_part_card (inputs n) Odd
  simp only [Nat.not_odd_iff_even] at h
  rw [count_even] at h
  have e : (inputs n).card=n := by simp [inputs,Nat.card_Icc]
  omega

lemma even_multiples (n p : ℕ) : tally (select (inputs n) Even) (p∣·)=n/(Nat.lcm 2 p) := by
  rw [←tally_multiples]
  apply congrArg Finset.card
  ext x
  simp [select,tally,even_iff_two_dvd,Nat.lcm_dvd_iff,and_assoc]

lemma crossing_card {a} (ha : IsLeast a) (n : ℕ) : (crossing a n).card=n/2 := by
  have h := select_part_card (outputs a n) (n<·)
  rw [past_outputs ha n,count_odd] at h
  have c : (outputs a n).card=n := used_card ha.1 _
  unfold crossing
  omega

lemma capacity_balance {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (n : ℕ) :
    tally (inputs n) (fun i => p∣a i) + n/(Nat.lcm 2 p) +
      tally (crossing a n) (fun x => ¬marked a p x) = n/2 := by
  have s := tally_split (crossing a n) (marked a p)
  rw [cross_capacity ha hp,even_multiples,crossing_card ha] at s
  omega

noncomputable def holes (a : ℕ→ℕ) (n : ℕ) := slots (frontier a n) \ outputs a n
noncomputable def holes3 (a : ℕ→ℕ) (n : ℕ) := tally (holes a n) (3∣·)
noncomputable def pending3 (a : ℕ→ℕ) (n : ℕ) := tally (crossing a n) (fun x => ¬marked a 3 x)

lemma slots_as_odds (M : ℕ) : slots M=select (inputs M) Odd := by
  ext x;constructor
  · rintro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have h := mem_range.mp hi
    exact mem_select.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨i,by omega⟩⟩
  · intro hx
    exact slot_mem (mem_select.mp hx).2 (mem_Icc.mp (mem_select.mp hx).1).2

lemma slots_three (M : ℕ) : tally (slots M) (3∣·)=M/3-M/6 := by
  rw [slots_as_odds]
  have h := tally_partition (inputs M) (3∣·) Odd
  simp only [Nat.not_odd_iff_even] at h
  rw [even_multiples,tally_multiples] at h
  norm_num at h
  omega

lemma hole_tally {a} (ha : IsLeast a) (n : ℕ) (P : ℕ→Prop) :
    tally (holes a n) P + tally (outputs a n) P=tally (slots (frontier a n)) P := by
  have sub : outputs a n ⊆ slots (frontier a n) := used_sub_slots ha n
  have disj : Disjoint ((holes a n).filter P) ((outputs a n).filter P) :=
    Finset.disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp hy).1)
  unfold tally
  rw [←card_union_of_disjoint disj]
  apply congrArg Finset.card
  ext x
  by_cases h : x∈outputs a n
  · simp [holes,h,sub h]
  · simp [holes,h]

lemma capacity_three {a} (ha : IsLeast a) (n : ℕ) :
    tally (inputs n) (fun i => 3∣a i)+n/6+pending3 a n=n/2 := by
  simpa [pending3,show Nat.lcm 2 3=6 by decide] using capacity_balance ha (p:=3) (by decide) n

lemma critical_holes {a} (ha : IsLeast a) (n : ℕ) :
    let F:=frontier a n
    holes3 a n+n/2 = (F/3-F/6)+n/6+pending3 a n := by
  have h := hole_tally ha n (3∣·)
  rw [output_tally ha.1,slots_three] at h
  have cap := capacity_three ha n
  dsimp only [holes3];omega

/-- The full frontier error is bounded on both sides by counting only the missing
odd multiples of three. This holds at every prefix, with absolute additive error. -/
theorem frontier_three {a} (ha : IsLeast a) (n : ℕ) :
    2*holes3 a n ≤ frontier a n+1-2*n ∧ frontier a n+1-2*n ≤ 6*holes3 a n+7 := by
  have s := hole_tally ha n (fun _ => True)
  simp only [tally_true,slot_card] at s
  have out : (outputs a n).card=n := used_card ha.1 n
  have le : holes3 a n ≤ (holes a n).card := Finset.card_le_card (show select (holes a n) (3∣·) ⊆ holes a n from fun _ hx => (mem_select.mp hx).1)
  have eq := critical_holes ha n
  dsimp only at eq
  omega

end GreedyOrbit
end

section
open Finset
namespace GreedyOrbit
open Classical

def inherited (a : ℕ→ℕ) (p x : ℕ) := marked a p x ∧ ¬p∣x
noncomputable def markedCount (a : ℕ→ℕ) (p n : ℕ) := tally (inputs n) (marked a p)

lemma tally_le (s : Finset ℕ) (P : ℕ→Prop) : tally s P ≤ s.card :=
  Finset.card_le_card (show select s P ⊆ s from fun _ hx => (mem_select.mp hx).1)

lemma child_inherited {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (n : ℕ) :
    tally (outputs a n) (inherited a p)=markedCount a p n := by
  rw [output_tally ha.1]
  apply tally_congr;intro i hi
  unfold inherited
  rw [mark_child ha.1 (mem_Icc.mp hi).1]
  constructor
  · rintro ⟨h,g⟩;exact h.resolve_right g
  · intro h;exact ⟨Or.inl h,marked_disjoint ha.1 hp h⟩

lemma inherited_odd {a} (ha : IsLeast a) (p n : ℕ) :
    tally (slots n) (inherited a p)+n/p=markedCount a p n := by
  have source := tally_partition (inputs n) (inherited a p) Odd
  simp only [Nat.not_odd_iff_even] at source
  have z : tally (select (inputs n) Even) (inherited a p)=0 := by
    have empty : select (select (inputs n) Even) (inherited a p)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h0,hinh⟩ := mem_select.mp hx
      obtain ⟨hin,hev⟩ := mem_select.mp h0
      exact hinh.2 ((marked_even ha (mem_Icc.mp hin).1 hev).mp hinh.1)
    exact (congrArg Finset.card empty).trans Finset.card_empty
  rw [z,add_zero,←slots_as_odds] at source
  unfold markedCount
  rw [source,←tally_multiples,←tally_disjoint _ _ _ (fun i _ h => h.2)]
  apply tally_congr
  intro x hx
  by_cases h : p∣x
  · simp [h,marked_self (a:=a) (mem_Icc.mp hx).1 h]
  · simp [inherited,h]

lemma tally_complement (s t : Finset ℕ) (h : t⊆s) (P : ℕ→Prop) :
    tally (s\t) P+tally t P=tally s P := by
  have dj : Disjoint (select (s\t) P) (select t P) :=
    Finset.disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_select.mp hx).1).2 (mem_select.mp hy).1
  change (select (s\t) P).card+(select t P).card=(select s P).card
  rw [←card_union_of_disjoint dj]
  apply congrArg Finset.card
  ext x
  by_cases e : x∈t
  · simp [e,h e]
  · simp [e]

lemma image_compare {a} (ha : IsLeast a) (m : ℕ) (P : ℕ→Prop) :
    tally (slots (2*m)) P ≤ tally (outputs a m) P+(holes a m).card ∧
    tally (outputs a m) P ≤ tally (slots (2*m)) P+(holes a m).card := by
  let S:=slots (frontier a m)
  let O:=slots (2*m)
  have sub : O⊆S := by
    intro x hx
    have h := lower_frontier ha m
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    exact slot_mem ⟨i,by omega⟩ (by omega)
  have e := tally_complement S O sub P
  have e' := hole_tally ha m P
  have cardH : (holes a m).card=(S\O).card := by
    have one := hole_tally ha m (fun _=>True)
    have two := tally_complement S O sub (fun _=>True)
    simp only [tally_true] at one two
    have oc : O.card=m := by dsimp [O];rw [slot_card];omega
    have uc : (outputs a m).card=m := used_card ha.1 m
    dsimp only [S] at *
    omega
  have v1 := tally_le (S\O) P
  have v2 := tally_le (holes a m) P
  dsimp only [S,O] at *
  omega

/-- A prime or composite divisor p>1 propagates down the greedy orbits. The error
in its two-scale counting law is no greater than the number of unused odd slots. -/
theorem marked_doubling {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (m : ℕ) :
    markedCount a p (2*m) ≤ markedCount a p m+(2*m)/p+(holes a m).card ∧
    markedCount a p m+(2*m)/p ≤ markedCount a p (2*m)+(holes a m).card := by
  have compare := image_compare ha m (inherited a p)
  have o := inherited_odd ha p (2*m)
  rw [child_inherited ha hp] at compare
  omega

end GreedyOrbit
end

section
open Finset Filter Topology
namespace GreedyOrbit
open Classical

noncomputable def discrepancy (a : ℕ→ℕ) (p n : ℕ) : ℝ := |(markedCount a p n:ℝ)-2*n/p|

lemma tally_inputs_step (P : ℕ→Prop) (n : ℕ) :
    tally (inputs n) P ≤ tally (inputs (n+1)) P ∧ tally (inputs (n+1)) P ≤ tally (inputs n) P+1 := by
  let S := select (inputs n) P
  let T := select (inputs (n+1)) P
  have sub : S⊆T := by
    intro i hi;obtain ⟨h,e⟩ := mem_select.mp hi
    exact mem_select.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.le_succ _)⟩,e⟩
  have sub' : T⊆insert (n+1) S := by
    intro i hi;obtain ⟨h,e⟩ := mem_select.mp hi
    by_cases eq : i=n+1
    · simp [eq]
    · exact mem_insert_of_mem (mem_select.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,by have := (mem_Icc.mp h).2;omega⟩,e⟩)
  exact ⟨card_le_card sub,(card_le_card sub').trans (Finset.card_insert_le ..)⟩

lemma discrepancy_bounded (a : ℕ→ℕ) {p : ℕ} (hp : 1<p) (n : ℕ) : discrepancy a p n ≤ n := by
  have cnt : markedCount a p n ≤ n := (tally_le (inputs n) _).trans_eq (by simp [inputs,Nat.card_Icc])
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  have pp : (2:ℝ)≤p := by exact_mod_cast hp
  have r : 2*(n:ℝ)/p ≤ n := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right pp nn])
  have lower : 0≤2*(n:ℝ)/p := by positivity
  apply abs_le.mpr
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (markedCount a p n)],by exact_mod_cast (show (markedCount a p n:ℝ)-2*n/p≤n by linarith [show (markedCount a p n:ℝ)≤n by exact_mod_cast cnt])⟩

lemma discrepancy_succ (a : ℕ→ℕ) {p : ℕ} (hp : 1<p) (n : ℕ) :
    discrepancy a p (n+1)≤discrepancy a p n+1 := by
  have inc := tally_inputs_step (marked a p) n
  have e1 : (markedCount a p n:ℝ) ≤ markedCount a p (n+1) := by exact_mod_cast inc.1
  have e2 : (markedCount a p (n+1):ℝ) ≤ markedCount a p n+1 := by exact_mod_cast inc.2
  have frac : 2/(p:ℝ)≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp)
  have frac0 : (0:ℝ)≤2/p := by positivity
  have err := abs_le.mp (le_refl (discrepancy a p n))
  apply abs_le.mpr
  rw [Nat.cast_add,Nat.cast_one,mul_add,add_div,mul_one]
  constructor <;> linarith [err.1,err.2]

lemma discrepancy_double {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (m : ℕ) :
    discrepancy a p (2*m) ≤ discrepancy a p m+(holes a m).card+1 := by
  have e := marked_doubling ha hp m
  have lo : (markedCount a p m:ℝ)+((2*m/p:ℕ):ℝ) ≤ markedCount a p (2*m)+(holes a m).card := by exact_mod_cast e.2
  have hi : (markedCount a p (2*m):ℝ) ≤ markedCount a p m+((2*m/p:ℕ):ℝ)+(holes a m).card := by exact_mod_cast e.1
  have fl := Sieve.div_round (2*m) (show 0<p by omega)
  push_cast at fl
  have err := abs_le.mp (le_refl (discrepancy a p m))
  apply abs_le.mpr
  push_cast
  rw [show 2*(2*(m:ℝ))/p=2*(2*(m:ℝ)/p) by ring]
  constructor <;> linarith [fl.1,fl.2,err.1,err.2]

lemma discrepancy_half {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p) (n : ℕ) :
    discrepancy a p n ≤ discrepancy a p (n/2)+(holes a (n/2)).card+2 := by
  have d := discrepancy_double ha hp (n/2)
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with e|e
  · calc _ = discrepancy a p (2*(n/2)) := congrArg _ e
         _ ≤ _ := by linarith
  · calc _ = discrepancy a p (2*(n/2)+1) := congrArg _ e
         _ ≤ _ := (discrepancy_succ a hp _).trans (by linarith)

def sublinear (h : ℕ→ℕ) : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (h n:ℝ) ≤ ε*n

lemma marked_density {a} (ha : IsLeast a) {p : ℕ} (hp : 1<p)
    (h : sublinear fun n => (holes a n).card) :
    Tendsto (fun n : ℕ => (markedCount a p n:ℝ)/n) atTop (𝓝 (2/(p:ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/8
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h δ hd)
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/δ)
  let K := max (max N J) 1
  have kn : N ≤ K := (Nat.le_max_left ..).trans (Nat.le_max_left ..)
  have kj : J ≤ K := (Nat.le_max_right ..).trans (Nat.le_max_left ..)
  have k1 : 1 ≤ K := Nat.le_max_right ..
  have bound (n : ℕ) : discrepancy a p n ≤ 2*K+2*δ*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n/2<K
      · have lt : n<2*K := by omega
        have cmp : (n:ℝ)≤2*(K:ℝ) := by exact_mod_cast lt.le
        linarith [discrepancy_bounded a hp n,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]
      · have km : K≤n/2 := le_of_not_gt small
        have hh := hN (n/2) (kn.trans km)
        have mpos : (2:ℝ) ≤ δ*((n/2:ℕ):ℝ) := by
          have jj : (J:ℝ)≤(n/2:ℕ) := by exact_mod_cast kj.trans km
          linarith [(div_lt_iff₀ hd).mp hJ,mul_le_mul_of_nonneg_left jj hd.le]
        have two : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
        have prev := ih (n/2) (by omega)
        have step := discrepancy_half ha hp n
        linarith [mul_le_mul_of_nonneg_left two hd.le]
  have large := (Filter.Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*(K:ℝ))
  filter_upwards [large,eventually_ge_atTop 1] with n hn nn
  have np : (0:ℝ)<n := by exact_mod_cast nn
  have b := bound n
  rw [Real.dist_eq,show (markedCount a p n:ℝ)/n-2/p=((markedCount a p n:ℝ)-2*n/p)/n by field_simp,abs_div,abs_of_pos np]
  apply (div_lt_iff₀ np).mpr
  change discrepancy a p n < _
  dsimp only [δ] at *
  nlinarith [mul_pos he np]

end GreedyOrbit
end

section
open Finset Filter Topology
namespace GreedyOrbit

def logSmall (f : ℕ→ℕ) := ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, Sieve.weight n*(f n:ℝ) ≤ ε*n

lemma weight_absorb (ε : ℝ) (he : 0<ε) : ∀ᶠ n : ℕ in atTop, 7*Sieve.weight n ≤ ε*n := by
  have bound := Sieve.remainder_limit.eventually (gt_mem_nhds he)
  filter_upwards [bound,eventually_ge_atTop 1] with n b hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have root : 1≤Real.sqrt (2*(n:ℝ)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num;linarith [show (1:ℝ)≤n by exact_mod_cast hn]
  have ww := Sieve.weight_ge (show 0<n by omega)
  have div := (div_lt_iff₀ np).mp b
  nlinarith [mul_le_mul_of_nonneg_left root (show 0≤Sieve.weight n by linarith)]

theorem log_frontier_iff {a} (ha : IsLeast a) :
    logSmall (fun n => frontier a n+1-2*n) ↔ logSmall (holes3 a) := by
  constructor
  · intro h ε he
    filter_upwards [h ε he,eventually_ge_atTop 1] with n b hn
    have low := (frontier_three ha n).1
    have le : (holes3 a n:ℝ) ≤ ((frontier a n+1-2*n:ℕ):ℝ) := by exact_mod_cast (show holes3 a n ≤ frontier a n+1-2*n by omega)
    exact (mul_le_mul_of_nonneg_left le ((zero_le_one.trans (Sieve.weight_ge (m:=n) (by omega))))).trans b
  · intro h ε he
    filter_upwards [h (ε/12) (by positivity),weight_absorb (ε/2) (by positivity),eventually_ge_atTop 1] with n b rem hn
    have high : ((frontier a n+1-2*n:ℕ):ℝ) ≤ 6*(holes3 a n:ℝ)+7 := by exact_mod_cast (frontier_three ha n).2
    have prod := mul_le_mul_of_nonneg_left high (zero_le_one.trans (Sieve.weight_ge (m:=n) (by omega)))
    linarith

theorem three_suffices {a} (ha : IsLeast a) (h : logSmall (holes3 a)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => 2*(n:ℝ)) :=
  assemble ha.1 (fun _ _ => count_waiting ha) Sieve.even_supply ((log_frontier_iff ha).mpr h)

lemma sublinear_of_original {a} (ha : IsLeast a)
    (conj : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => 2*(n:ℝ))) :
    sublinear (fun n => (holes a n).card) := by
  intro ε he
  have small := conj.isLittleO.bound (show 0<ε/4 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp small
  have grow := (Filter.Tendsto.const_mul_atTop he tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (max (frontier a K) 1),grow] with n hn en
  have nn : 1≤n := (Nat.le_max_right ..).trans hn
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (Icc 1 n) ⟨1,mem_Icc.mpr ⟨le_rfl,nn⟩⟩ a
  have hfront : (frontier a n:ℝ) ≤ 2*(n:ℝ)+ε/2*n := by
    change (((Icc 1 n).sup a:ℕ):ℝ) ≤ _
    rw [eq]
    by_cases k : K ≤ i
    · have b := hK i k
      change ‖(a i:ℝ)-2*(i:ℝ)‖ ≤ ε/4*‖2*(i:ℝ)‖ at b
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤2*i)] at b
      have cmp : (i:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hi).2
      nlinarith [le_abs_self ((a i:ℝ)-2*i),mul_le_mul_of_nonneg_left cmp he.le]
    · have b := Finset.le_sup (f:=a) (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(by omega : i ≤ K)⟩)
      have c : (a i:ℝ) ≤ n := by exact_mod_cast b.trans ((Nat.le_max_left ..).trans hn)
      linarith [Nat.cast_nonneg (α:=ℝ) n,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)]
  have h := hole_tally ha n (fun _=>True)
  simp only [tally_true,slot_card] at h
  have o : (outputs a n).card=n := used_card ha.1 _
  have ineq : 2*((holes a n).card:ℝ)+2*n ≤ (frontier a n:ℝ)+1 := by exact_mod_cast (show 2*(holes a n).card+2*n≤frontier a n+1 by omega)
  change ((holes a n).card:ℝ) ≤ ε*n
  linarith

theorem conjectural_ancestor_density {a} (ha : IsLeast a)
    (conj : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => 2*(n:ℝ)))
    {p : ℕ} (hp : 1<p) :
    Tendsto (fun n : ℕ => (markedCount a p n:ℝ)/n) atTop (𝓝 (2/(p:ℝ))) :=
  marked_density ha hp (sublinear_of_original ha conj)

end GreedyOrbit
end

#print axioms GreedyOrbit.frontier_three
#print axioms GreedyOrbit.three_suffices
#print axioms GreedyOrbit.conjectural_ancestor_density
