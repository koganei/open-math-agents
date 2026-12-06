import OMAReductions.R_oeis_a109812_R2_H1_R1

/-!
# A three-halves upper bound for the bit-disjoint greedy permutation

The source sequence is the exact registered A109812 statement by Dugongue.
Prefix indexing and the missing-power lemma are taken from JohannesDav's
PR 166502. Sloane and Quet proved the permutation property. Hasler recorded
that no larger number precedes a missing dyadic record. The additive
criterion, relative high-visit count, and application of Harris–Kleitman
to the record index give the unconditional quantitative result here.
-/
namespace GreedyBits
open Finset OMA.S_oeis_a109812
/-- Prefix indexing follows JohannesDav, PR 166502. -/
def admissible (L : List ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}

noncomputable def pick (L : List ℕ) := sInf (admissible L)

theorem step (n : ℕ) : terms (n + 1) = terms n ++ [pick (terms n)] := rfl

@[simp] theorem length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [step, ih]

theorem indexed_step (n : ℕ) : a (n + 2) = pick (terms n) := by
  simp only [a, Nat.add_succ_sub_one, step, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem indexed_last (n : ℕ) : (terms n).getLast! = a (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => rw [indexed_step, step, List.getLast!_eq_getLast?_getD, List.getLast?_concat]; rfl

theorem last_mem_terms (n : ℕ) : (terms n).getLast! ∈ terms n := by
  cases n with
  | zero => simp [terms]
  | succ n => simp [step]

theorem pick_spec (L : List ℕ) : pick L ∈ admissible L := by
  let F := insert L.getLast! L.toFinset
  let b := F.sup id
  have huge : b<2^b := Nat.lt_two_pow_self
  have bound (z : ℕ) (hz : z∈F) : z≤b := Finset.le_sup (f:=id) hz
  apply Nat.sInf_mem
  refine ⟨2^b,Nat.one_le_two_pow,?_,?_⟩
  · intro h
    have := bound _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
    omega
  · rw [Nat.two_pow_and,Nat.testBit_eq_false_of_lt ((bound _ (Finset.mem_insert_self ..)).trans_lt huge)]
    rfl

theorem greedy_used {z : ℕ} (L : List ℕ) (hpos : 0<z) (small : z<pick L)
    (free : z &&& L.getLast! = 0) : z ∈ L := by
  by_contra h
  exact (Nat.not_le_of_lt small) (Nat.sInf_le (s:=admissible L) ⟨hpos,h,free⟩)

noncomputable def visited (n : ℕ) : Finset ℕ := insert 0 (terms n).toFinset

lemma step_visited (n : ℕ) : visited (n+1)=insert (pick (terms n)) (visited n) := by
  ext z
  simp [visited,step,or_left_comm,or_assoc,or_comm]

lemma disjoint_submask {z x w : ℕ} (hz : z &&& x=z) (hx : x &&& w=0) : z &&& w=0 := by
  calc z &&& w = (z &&& x) &&& w := congrArg (· &&& w) hz.symm
       _ = 0 := by rw [Nat.and_assoc,hx,Nat.and_zero]

theorem downward (n : ℕ) {x z : ℕ} (hx : x∈visited n) (hz : z &&& x=z) : z∈visited n := by
  have le : z≤x := hz ▸ Nat.and_le_right (n:=z) (m:=x)
  induction n with
  | zero =>
    have : x=0 ∨ x=1 := by simpa [visited,terms] using hx
    have : z=0 ∨ z=1 := by omega
    simpa [visited,terms] using this
  | succ n ih =>
    rw [step_visited] at hx ⊢
    rcases Finset.mem_insert.mp hx with he|old
    · subst x
      rcases eq_or_lt_of_le le with he|hs
      · exact Finset.mem_insert.mpr (Or.inl he)
      by_cases hpos : z=0
      · exact Finset.mem_insert_of_mem (by simp [visited,hpos])
      · have free := disjoint_submask hz (pick_spec (terms n)).2.2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (greedy_used _ (Nat.pos_of_ne_zero hpos) hs free)))
    · exact Finset.mem_insert_of_mem (ih old)

theorem nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb he
    have same := List.mem_singleton.mp hb
    exact (pick_spec (terms n)).2.1 ((he.trans same) ▸ ha)

lemma positive (n : ℕ) {z : ℕ} (hz : z∈terms n) : 0<z := by
  induction n with
  | zero => simp [terms] at hz;omega
  | succ n ih =>
    rw [step,List.mem_append] at hz
    rcases hz with h|h
    · exact ih h
    · simp only [List.mem_singleton] at h
      exact h ▸ (pick_spec (terms n)).1

lemma card_visited (n : ℕ) : (visited n).card=n+2 := by
  have h : 0∉(terms n).toFinset := fun e => (Nat.lt_irrefl 0) (positive n (List.mem_toFinset.mp e))
  rw [visited,Finset.card_insert_of_notMem h,List.toFinset_card_of_nodup (nodup n),length_terms]

lemma split_join (z x : ℕ) : (z &&& x) ||| Nat.ldiff z x = z := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_ldiff]
  cases z.testBit i <;> cases x.testBit i <;> rfl

lemma diff_le (z x : ℕ) : Nat.ldiff z x ≤ z :=
  Nat.le_of_testBit (fun i h => by simpa [Nat.testBit_ldiff] using (Bool.and_eq_true_iff.mp (Nat.testBit_ldiff z x i ▸ h)).1)

lemma diff_disjoint (z x : ℕ) : Nat.ldiff z x &&& x=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_ldiff,Nat.zero_testBit]
  cases z.testBit i <;> cases x.testBit i <;> rfl

def complement (k x : ℕ) := 2^k-(x+1)

lemma comp_lt (k x : ℕ) : complement k x<2^k := by
  have := Nat.two_pow_pos k
  unfold complement;omega

lemma comp_free {k x : ℕ} (hx : x<2^k) : complement k x &&& x=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [complement,Nat.testBit_and,Nat.testBit_two_pow_sub_succ hx,Nat.zero_testBit]
  cases x.testBit i <;> simp

lemma comp_contains {k x z : ℕ} (hx : x<2^k) (hz : z<2^k) (hd : z &&& x=0) :
    z &&& complement k x=z := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bits := congrArg (fun t => Nat.testBit t i) hd
  simp only [Nat.testBit_and,Nat.zero_testBit] at bits
  rw [Nat.testBit_and,complement,Nat.testBit_two_pow_sub_succ hx]
  by_cases hi : i<k
  · cases az : z.testBit i <;> cases ax : x.testBit i <;> simp_all
  · have low := Nat.testBit_eq_false_of_lt (hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    simp [low]

theorem crossing_iff (n k : ℕ) (hx : (terms n).getLast! <2^k) :
    2^k≤pick (terms n) ↔ complement k (terms n).getLast! ∈ visited n := by
  constructor
  · intro h
    by_cases zero : complement k (terms n).getLast! =0
    · exact mem_insert.mpr (Or.inl zero)
    · exact mem_insert_of_mem (List.mem_toFinset.mpr (greedy_used _ (Nat.pos_of_ne_zero zero)
        ((comp_lt ..).trans_le h) (comp_free hx)))
  · intro present
    by_contra! small
    have h := downward n present (comp_contains hx small (pick_spec _).2.2)
    rcases mem_insert.mp h with zero|used
    · have := (pick_spec (terms n)).1;omega
    · exact (pick_spec _).2.1 (List.mem_toFinset.mp used)

/-- Dyadic-first lemma, JohannesDav, existing PR 166502. -/
theorem below_missing_power {k : ℕ} (hk : 0 < k) (n : ℕ)
    (missing : 2 ^ k ∉ terms n) : ∀ x ∈ terms n, x < 2 ^ k := by
  induction n with
  | zero =>
    intro x hx
    simp [terms] at hx
    subst x
    exact one_lt_pow₀ (by decide) (by omega)
  | succ n ih =>
    rw [step] at missing ⊢
    simp only [List.mem_append, List.mem_singleton, not_or] at missing
    have prev := ih missing.1
    have disj : 2 ^ k &&& (terms n).getLast! = 0 := by
      rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (prev _ (last_mem_terms n))]
      simp
    have le : pick (terms n) ≤ 2 ^ k :=
      Nat.sInf_le (s := admissible (terms n)) ⟨Nat.one_le_two_pow, missing.1, disj⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prev _ hx
    · simp only [List.mem_singleton] at hx
      omega



lemma next_in (n : ℕ) : pick (terms n) ∈ terms (n+1) := by simp [step]

lemma old_missing (n z : ℕ) (h : z ∉ terms (n+1)) : z∉terms n := by
  intro u;exact h (by rw [step];exact List.mem_append_left _ u)

lemma last_forbidden (n k : ℕ) (hk : 0<k) (missing : 2^k ∉ terms (n+1)) :
    ∀ z∈visited n, (terms n).getLast!+z+1≠2^k := by
  intro z hz eq
  have small := below_missing_power hk (n+1) missing _ (next_in n)
  have low := below_missing_power hk n (old_missing n _ missing) _ (last_mem_terms n)
  have h : complement k (terms n).getLast! = z := by unfold complement;omega
  exact Nat.not_le_of_lt small ((crossing_iff n k low).mpr (h ▸ hz))

/-- Until the step before the first dyadic record, the visited set
(including zero) contains no complementary pair in that binary cube. -/
theorem no_pair (n k : ℕ) (hk : 0<k) (missing : 2^k ∉ terms (n+1)) :
    ∀ u∈visited n, ∀ v∈visited n, u+v+1≠2^k := by
  induction n with
  | zero =>
    intro u hu v hv h
    have last := last_forbidden 0 k hk missing
    have hl : (terms 0).getLast! =1 := rfl
    rw [hl] at last
    have hu' : u=0 ∨ u=1 := by simpa [visited,terms] using hu
    have hv' : v=0 ∨ v=1 := by simpa [visited,terms] using hv
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
    · have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k≠0);omega
    · exact last _ hu (by omega)
    · exact last _ hv h
    · exact last _ hv h
  | succ n ih =>
    intro u hu v hv eq
    have last := last_forbidden (n+1) k hk missing
    have hl : (terms (n+1)).getLast! = pick (terms n) := by rw [indexed_last,indexed_step]
    rw [hl] at last
    have hu' := step_visited n ▸ hu
    have hv' := step_visited n ▸ hv
    rcases mem_insert.mp hu' with h|old
    · exact last _ hv (by omega)
    rcases mem_insert.mp hv' with h|old'
    · exact last _ hu (by omega)
    exact ih (old_missing _ _ missing) u old v old' eq

lemma half_capacity (n k : ℕ) (hk : 0<k) (missing : 2^k∉terms (n+1)) :
    2*(n+2)≤2^k := by
  let V := visited n
  let W := V.image (complement k)
  have low (x : ℕ) (hx : x∈V) : x<2^k := by
    rcases mem_insert.mp hx with rfl|hh
    · exact Nat.two_pow_pos _
    · exact below_missing_power hk _ (old_missing _ _ missing) _ (List.mem_toFinset.mp hh)
  have disj : Disjoint V W := Finset.disjoint_left.mpr (by
    intro v hv hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact no_pair n k hk missing u hu _ hv (by have := low u hu;unfold complement;omega))
  have inside : V∪W ⊆ range (2^k) := by
    intro x h
    rcases mem_union.mp h with hx|hx
    · exact mem_range.mpr (low x hx)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (comp_lt ..)
  have co : W.card=V.card := Finset.card_image_of_injOn (by
    intro u hu v hv eq
    have h1 := low u hu;have h2 := low v hv
    unfold complement at eq;omega)
  have h := card_le_card inside
  rw [card_union_of_disjoint disj,co,card_range] at h
  dsimp [V] at h
  rw [card_visited] at h
  omega

/-- The power 2^(k+1) is reached by index 2^k+1 (one-based). -/
theorem dyadic_deadline (k : ℕ) : 2^(k+1) ∈ terms (2^k) := by
  by_contra h
  have p := Nat.two_pow_pos k
  have eq : 2^k-1+1=2^k := by omega
  have hc := half_capacity (2^k-1) (k+1) (by omega) (eq ▸ h)
  rw [pow_succ] at hc
  omega

def weight (x : ℕ) := x.bitIndices.length

def mass (w h : ℕ) (P : ℕ→Bool) := ∑ x ∈ range (2^h), if P x then w^(weight x) else 0

lemma even_odd_sum (f : ℕ→ℕ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = (∑ j ∈ range n, f (2*j))+(∑ j ∈ range n, f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ (f:=fun j => f (2*j)),Finset.sum_range_succ (f:=fun j => f (2*j+1))]
    omega

lemma mass_succ (w h : ℕ) (P : ℕ→Bool) :
    mass w (h+1) P = mass w h (fun z => P (2*z)) + w*mass w h (fun z => P (2*z+1)) := by
  unfold mass
  rw [pow_succ',even_odd_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · simp [weight]
  · cases hP : P (2*i+1) <;> simp [hP,weight,pow_succ']

def Down (P : ℕ→Bool) := ∀ x z, P x=true → z &&& x=z → P z=true

lemma family_slice (P : ℕ→Bool) (hP : Down P) (b : Bool) : Down (fun z => P (Nat.bit b z)) := by
  intro x z hx hz
  exact hP _ _ hx (by simp [Nat.land_bit,hz])

lemma mass_mono (w h : ℕ) {P Q : ℕ→Bool} (le : ∀z, P z=true → Q z=true) :
    mass w h P ≤ mass w h Q := by
  apply Finset.sum_le_sum
  intro i _
  cases p : P i <;> simp [p,le]

lemma visited_down (n : ℕ) : Down (fun x => decide (x∈visited n)) := by
  intro x z hx hz
  exact decide_eq_true (downward n (of_decide_eq_true hx) hz)

lemma mass_one (h : ℕ) (V : Finset ℕ) :
    mass 1 h (fun x => decide (x∈V)) = ((range (2^h)).filter (·∈V)).card := by
  simp [mass,Finset.card_filter]

def highSet (V : Finset ℕ) (h : ℕ) := V.filter (fun x => 2^h≤x)
def paired (V : Finset ℕ) (h : ℕ) := (range (2^h)).filter fun z => z∈V ∧ complement h z∈V

/-- The upper half of a completed pair supplies enough different high
visits to encode a lower-half word together with one visited mask. -/
lemma many_high (n h x : ℕ) (hx : 2^h≤x) (lim : x<2^(h+1))
    (mem : x∈visited n) (other : complement (h+1) x∈visited n) :
    2^h ≤ (highSet (visited n) h).card*(n+2) := by
  let D := 2^h
  have top : D &&& x=D := by
    have t := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx lim
    simp [D,Nat.two_pow_and,t]
  let send := fun z : ℕ => ((z &&& x)+D,Nat.ldiff z x)
  have incl (z : ℕ) (hz : z<D) : send z ∈ highSet (visited n) h ×ˢ (visited n) := by
    have low := (Nat.and_le_left (n:=z) (m:=x)).trans_lt hz
    have sub : ((z &&& x)+D) &&& x = (z &&& x)+D := by
      rw [←Nat.or_two_pow_eq_add_of_lt low,Nat.and_or_distrib_right,top,Nat.and_assoc,Nat.and_self]
    have free := diff_disjoint z x
    have ld := (diff_le z x).trans_lt hz
    have ld' : Nat.ldiff z x<2^(h+1) := by dsimp [D] at ld;rw [pow_succ];omega
    exact mem_product.mpr ⟨mem_filter.mpr ⟨downward n mem sub,by change D≤(z &&& x)+D;omega⟩,
      downward n other (comp_contains lim ld' free)⟩
  have inj : Set.InjOn send (↑(range D)) := by
    intro u _ v _ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change (u &&& x)+D=(v &&& x)+D at h1
    change Nat.ldiff u x=Nat.ldiff v x at h2
    exact (split_join u x).symm.trans ((congrArg₂ (· ||| ·) (Nat.add_right_cancel h1) h2).trans (split_join v x))
  have c := card_le_card_of_injOn send (s:=range D) (t:=_) (fun z hz => incl z (mem_range.mp hz)) inj
  simpa only [card_range,card_product,card_visited] using c

lemma too_high_share {h x y : ℕ} (hx : 2^h≤x) (hX : x<2^(h+1)) (hy : 2^h≤y)
    (hY : y<2^(h+1)) (free : x &&& y=0) : False := by
  have eq := congrArg (fun a => Nat.testBit a h) free
  simp only [Nat.testBit_and,Nat.zero_testBit,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx hX,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hy hY] at eq
  contradiction

lemma prefix_index (n z : ℕ) : z∈terms n ↔ ∃ i≤n, a (i+1)=z := by
  induction n with
  | zero => simp [terms,show a 1=1 from rfl,eq_comm]
  | succ n ih =>
    rw [step,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,hi,rfl⟩|rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n+1,le_rfl,indexed_step n⟩
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.lt_or_eq_of_le hi with h|rfl
      · exact Or.inl ⟨i,by omega,rfl⟩
      · exact Or.inr (indexed_step n)

lemma prefix_injective : Function.Injective (fun i => a (i+1)) := by
  have diff {i j : ℕ} (lt : i<j) : a (i+1)≠a (j+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    intro eq
    rw [indexed_step] at eq
    exact (pick_spec _).2.1 ((prefix_index k _).mpr ⟨i,by omega,eq⟩)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (diff h eq).elim
  · exact h
  · exact (diff h eq.symm).elim

lemma visited_mono {i j : ℕ} (le : i≤j) : visited i⊆visited j := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mem_insert_self ..
  · obtain ⟨k,hk,rfl⟩ := (prefix_index i _).mp (List.mem_toFinset.mp hz)
    exact mem_insert_of_mem (List.mem_toFinset.mpr ((prefix_index j _).mpr ⟨k,by omega,rfl⟩))

/-- Every high visit has a distinct low predecessor. Since it was
followed by a high visit, its low-word complement had already occurred. -/
theorem high_to_paired (n h : ℕ) (hh : 0<h) (lim : ∀z∈visited n,z<2^(h+1)) :
    (highSet (visited n) h).card ≤ (paired (visited n) h).card := by
  let I := (range n).filter (fun j => 2^h≤a (j+2))
  have src : highSet (visited n) h ⊆ I.image (fun j => a (j+2)) := by
    intro z hz
    obtain ⟨zv,high⟩ := mem_filter.mp hz
    have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hh.ne'
    have zm := (mem_insert.mp zv).resolve_left (by omega)
    obtain ⟨i,hi,hv⟩ := (prefix_index n _).mp (List.mem_toFinset.mp zm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=i) (by
      intro eq;subst i;have : a 1=1 := rfl;rw [this] at hv;omega)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hv ▸ high⟩,hv⟩
  have tgt (j : ℕ) (hj : j∈I) : a (j+1) ∈ paired (visited n) h := by
    obtain ⟨jl,high⟩ := mem_filter.mp hj
    have jlt := mem_range.mp jl
    have mono := visited_mono (by omega : j≤n)
    have prev : a (j+1)∈visited j := (indexed_last j) ▸ mem_insert_of_mem (List.mem_toFinset.mpr (last_mem_terms j))
    have nxt : a (j+2)∈visited n := mem_insert_of_mem (List.mem_toFinset.mpr ((prefix_index n _).mpr ⟨j+1,by omega,rfl⟩))
    have free : a (j+2) &&& a (j+1)=0 := by rw [indexed_step,←indexed_last];exact (pick_spec _).2.2
    have low : a (j+1)<2^h := by
      by_contra! h
      exact too_high_share high (lim _ nxt) h (lim _ (mono prev)) free
    have co := (crossing_iff j h ((indexed_last j).symm ▸ low)).mp ((indexed_step j) ▸ high)
    rw [indexed_last] at co
    exact mem_filter.mpr ⟨mem_range.mpr low,mono prev,mono co⟩
  exact (card_le_card src).trans (card_image_le.trans
    (card_le_card_of_injOn (fun j => a (j+1)) (s:=I) (t:=_) (fun j hj => tgt j hj) prefix_injective.injOn))

/-- Number of masks accepted by P whose h-bit complements are accepted by Q. -/
def opposite (h : ℕ) (P Q : ℕ → Bool) :=
  mass 1 h (fun x => P x && Q (complement h x))

lemma mass_congr (h : ℕ) (P Q : ℕ → Bool) (same : ∀ z < 2^h, P z = Q z) :
    mass 1 h P = mass 1 h Q := by
  unfold mass
  apply sum_congr rfl
  intro i hi
  rw [same i (mem_range.mp hi)]

lemma opposite_succ (h : ℕ) (P Q : ℕ → Bool) :
    opposite (h+1) P Q =
      opposite h (fun x => P (2*x)) (fun x => Q (2*x+1)) +
      opposite h (fun x => P (2*x+1)) (fun x => Q (2*x)) := by
  unfold opposite
  rw [mass_succ,one_mul]
  congr 1 <;> apply mass_congr <;> intro z hz <;> dsimp only
  · rw [show complement (h+1) (2*z) = 2*complement h z+1 by unfold complement;rw [pow_succ];omega]
  · rw [show complement (h+1) (2*z+1) = 2*complement h z by unfold complement;rw [pow_succ];omega]

lemma mass_slices (h : ℕ) (P : ℕ → Bool) (down : Down P) :
    mass 1 h (fun z => P (2*z+1)) ≤ mass 1 h (fun z => P (2*z)) := by
  apply mass_mono
  intro z hz
  exact down _ _ hz (by change Nat.bit false z &&& Nat.bit true z=Nat.bit false z; rw [Nat.land_bit,Nat.and_self];rfl)

/-- Harris–Kleitman anticorrelation for two downward-closed families,
one of which is reflected across the h-bit cube. The two opposite
slices have swapped bit values, so the correction has negative sign. -/
theorem opposite_bound (h : ℕ) (P Q : ℕ → Bool) (dp : Down P) (dq : Down Q) :
    2^h * opposite h P Q ≤ mass 1 h P * mass 1 h Q := by
  induction h generalizing P Q with
  | zero =>
    simp only [opposite,mass,pow_zero,sum_range_one,complement]
    cases P 0 <;> cases Q 0 <;> simp
  | succ h ih =>
    have de (F : ℕ → Bool) (df : Down F) : Down (fun z => F (2*z)) := by
      simpa [Nat.bit_false] using family_slice F df false
    have do' (F : ℕ → Bool) (df : Down F) : Down (fun z => F (2*z+1)) := by
      simpa [Nat.bit_true] using family_slice F df true
    have i₀ := ih _ _ (de P dp) (do' Q dq)
    have i₁ := ih _ _ (do' P dp) (de Q dq)
    have pl := mass_slices h P dp
    have ql := mass_slices h Q dq
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le pl
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ql
    rw [opposite_succ,pow_succ,mass_succ,mass_succ,one_mul,one_mul]
    rw [ha] at i₀
    rw [hb] at i₁
    rw [ha,hb]
    nlinarith only [i₀,i₁,Nat.zero_le (a*b)]

lemma paired_correlation (n h : ℕ) : 2^h * (paired (visited n) h).card ≤ (n+2)^2 := by
  let V := visited n
  let P := fun z => decide (z ∈ V)
  have eq : opposite h P P = (paired V h).card := by
    unfold opposite mass paired
    rw [Finset.card_filter]
    apply sum_congr rfl
    intro z hz
    simp [P]
  have up : mass 1 h P ≤ n+2 := by
    rw [show mass 1 h P=((range (2^h)).filter (·∈V)).card from mass_one _ _, ←card_visited n]
    exact card_le_card (fun z hz => (mem_filter.mp hz).2)
  rw [←eq,pow_two]
  exact (opposite_bound h P P (visited_down n) (visited_down n)).trans (Nat.mul_le_mul up up)

/-- Square of the half-cube size is at most the cube of the record index. -/
theorem record_correlation {h n : ℕ} (hh : 0<h) (record : pick (terms n)=2^(h+1)) :
    (2^h)^2 ≤ (n+2)^3 := by
  have missing : 2^(h+1)∉terms n := record ▸ (pick_spec (terms n)).2.1
  have lim (z : ℕ) (hz : z∈visited n) : z<2^(h+1) := by
    rcases mem_insert.mp hz with rfl|hm
    · exact Nat.two_pow_pos _
    · exact below_missing_power (by omega) n missing z (List.mem_toFinset.mp hm)
  let x := (terms n).getLast!
  let c := complement (h+1) x
  have xv : x∈visited n := mem_insert_of_mem (List.mem_toFinset.mpr (last_mem_terms n))
  have xl := lim x xv
  have cv : c∈visited n := (crossing_iff n (h+1) xl).mp record.ge
  have sum : x+c+1=2^(h+1) := by dsimp [c,complement];omega
  have high : 2^h ≤ (highSet (visited n) h).card*(n+2) := by
    by_cases hx : 2^h≤x
    · exact many_high n h x hx xl xv cv
    · have ch : 2^h≤c := by rw [pow_succ] at sum;omega
      have inv : complement (h+1) c=x := by unfold complement;omega
      exact many_high n h c ch (lim c cv) cv (inv ▸ xv)
  have pair := high_to_paired n h hh lim
  have bound := paired_correlation n h
  calc (2^h)^2 = 2^h * 2^h := pow_two _
       _ ≤ 2^h * ((highSet (visited n) h).card*(n+2)) := Nat.mul_le_mul_left _ high
       _ ≤ (2^h * (paired (visited n) h).card)*(n+2) := by
         rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pair)
       _ ≤ (n+2)^2*(n+2) := Nat.mul_le_mul_right _ bound
       _ = (n+2)^3 := (pow_succ _ _).symm

/-- The greedy bit-disjoint permutation has a(n) ≤ 4 n^(3/2). -/
theorem three_halves (n : ℕ) (hn : 0<n) : (a n)^2 ≤ 16*n^3 := by
  let y := a n
  have hnp := Nat.one_le_pow 3 n hn
  by_cases small : y<4
  · have le : y^2≤3^2 := Nat.pow_le_pow_left (by omega) 2
    change y^2≤_;omega
  let k := y.log2
  have above : 2^k≤y := Nat.log2_self_le (by omega : y≠0)
  have below : y<2^(k+1) := Nat.lt_log2_self
  have hk : 2≤k := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤2)
    omega
  let h := k-1
  have hsucc : k=h+1 := by dsimp [h];omega
  have ymem : y ∈ terms (n-1) := (prefix_index _ _).mpr ⟨n-1,le_rfl,by dsimp [y];rw [Nat.sub_add_cancel hn]⟩
  have power_mem : 2^k ∈ terms (n-1) := by
    by_contra miss
    exact Nat.not_le_of_lt (below_missing_power (by omega) _ miss _ ymem) above
  obtain ⟨i,hi,atpower⟩ := (prefix_index _ _).mp power_mem
  have ineq : i≠0 := by
    intro hi;subst i
    change 1 = 2^k at atpower
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k≠0)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ineq
  rw [indexed_step,hsucc] at atpower
  have bound := record_correlation (h:=h) (n:=t) (by dsimp [h];omega) atpower
  have close : y≤4*2^h := by rw [hsucc,pow_succ,pow_succ] at below;omega
  have budget : t+2≤n := by omega
  change y^2≤16*n^3
  calc y^2 ≤ (4*2^h)^2 := Nat.pow_le_pow_left close 2
       _ = 16*(2^h)^2 := by ring
       _ ≤ 16*(t+2)^3 := Nat.mul_le_mul_left 16 bound
       _ ≤ 16*n^3 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left budget 3)

/-- The first pair adding to 2^k−1 occurs exactly one step before the
first visit to 2^k. Zero is considered present from the start. -/
theorem pair_time (k n : ℕ) (hk : 0<k) : 2^k ∈ terms (n+1) ↔
    ∃ u ∈ visited n, ∃ v ∈ visited n, u+v+1=2^k := by
  constructor
  · induction n with
    | zero =>
      intro found
      have first : terms 1=[1,2] := by
        rw [show 1=0+1 by rfl,step]
        have two : pick (terms 0)=2 := by
          have p := pick_spec (terms 0)
          have le := Nat.sInf_le (s:=admissible (terms 0)) (m:=2) (by simp [admissible, terms])
          change pick (terms 0)≤2 at le
          have neq : pick (terms 0)≠1 := fun h => p.2.1 (h ▸ (by simp [terms] : 1 ∈ terms 0))
          have pos := p.1
          omega
        rw [two];rfl
      rw [first] at found
      have high := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      exact ⟨0,mem_insert_self ..,1,mem_insert_of_mem (by simp [terms]),by omega⟩
    | succ n ih =>
      intro found
      by_cases old : 2^k ∈ terms (n+1)
      · obtain ⟨u,hu,v,hv,eq⟩ := ih old
        exact ⟨u,visited_mono (Nat.le_succ _) hu,v,visited_mono (Nat.le_succ _) hv,eq⟩
      rw [step,List.mem_append,List.mem_singleton] at found
      have hrec :=  (found.resolve_left old).symm
      let x := (terms (n+1)).getLast!
      have xv : x ∈ visited (n+1) := mem_insert_of_mem (List.mem_toFinset.mpr (last_mem_terms _))
      have low := below_missing_power hk _ old x (last_mem_terms _)
      have cv := (crossing_iff (n+1) k low).mp hrec.ge
      exact ⟨x,xv,complement k x,cv,by unfold complement;omega⟩
  · rintro ⟨u,hu,v,hv,eq⟩
    by_contra miss
    exact no_pair n k hk miss u hu v hv eq

lemma list_visited {n x : ℕ} : x ∈ visited n ↔ x ∈ (0 :: terms n) := by simp [visited]

end GreedyBits

open GreedyBits OMA.S_oeis_a109812 in
theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R1.H1 := by
    intro k n hk
    constructor
    · intro seen
      obtain ⟨u,hu,v,hv,sum⟩ := (pair_time k n hk).mp seen
      obtain ⟨i,hi,eq⟩ := (prefix_index (n+1) _).mp seen
      have cap := three_halves (i+1) (by omega)
      rw [eq] at cap
      refine ⟨u,list_visited.mp hu,v,list_visited.mp hv,sum,?_⟩
      rw [sum]
      exact cap.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : i+1≤n+2) 3))
    · rintro ⟨u,hu,v,hv,sum,_cap⟩
      exact (pair_time k n hk).mpr ⟨u,list_visited.mpr hu,v,list_visited.mpr hv,sum⟩
