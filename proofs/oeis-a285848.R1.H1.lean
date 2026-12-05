import OMAReductions.R_oeis_a285848_R1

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

theorem OMA.solution : OMA.R_oeis_a285848_R1.H1 :=
  fun a ha _ _ hmn small => GreedyOrbit.count_waiting (a := a) ha hmn small
