import OMAReductions.R_oeis_a109812_R2_H1_R1

-- Credit: @koganei
-- Source: https://oeis.org/A109812

/-!
# Almost-linear growth of the bit-disjoint greedy permutation

The dyadic record at index N obeys (2^k)^(s+1) ≤ 2^(s+choose(s+1,2)) N^(s+2)
at every integer s ≥ 0. The result for all terms and an explicit eventual
bound are all_growth, eventual_power and almost_linear below. Thus for any
positive ε, eventually a(n) ≤ n^(1+ε). A uniform linear bound remains open.

The prefix indexing and missing-power arguments follow JohannesDav's R2.
Quet and Sloane gave the permutation property. Sigrist recorded the submask
order. This extends the one-bit argument in desk note 1594578 to every
dyadic block, including arbitrary occupied higher bits of the predecessor.
The two paths followed here are complementary, so one incurs the smaller
right-child bound at each depth.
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
  simp [visited,step,or_left_comm]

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

noncomputable def slice (n h b : ℕ) :=
  (visited n).filter fun z => z / 2^h = b

noncomputable def face (n h b : ℕ) (z : ℕ) : Bool :=
  decide (z < 2^h ∧ 2^h*b+z ∈ visited n)

lemma block_div {h z : ℕ} (b : ℕ) (lo : z < 2^h) : (2^h*b+z) / 2^h = b := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt lo, zero_add]

lemma block_mod {h z : ℕ} (b : ℕ) (lo : z < 2^h) : (2^h*b+z) % 2^h = z := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo]

lemma at_block {x b h : ℕ} (hb : x / 2^h = b) : 2^h*b + x % 2^h = x := by
  rw [← hb, Nat.div_add_mod]

lemma lower_digits {x z h : ℕ} (b : ℕ) (lo : x < 2^h) (sub : z &&& x = z) :
    (2^h*b+z) &&& (2^h*b+x) = 2^h*b+z := by
  have low := lt_of_le_of_lt (Nat.and_le_right (n:=z) (m:=x)) lo
  rw [sub] at low
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ low, Nat.testBit_two_pow_mul_add _ lo]
  split
  · exact (Nat.testBit_and z x i).symm.trans (congrArg (fun t : ℕ => t.testBit i) sub)
  · simp

lemma face_down (n h b : ℕ) : Down (face n h b) := by
  intro x z present sub
  obtain ⟨lo,mem⟩ := of_decide_eq_true present
  have low := lt_of_le_of_lt (Nat.and_le_right (n:=z) (m:=x)) lo
  rw [sub] at low
  exact decide_eq_true ⟨low,downward n mem (lower_digits b lo sub)⟩

lemma mass_face (n h b : ℕ) : mass 1 h (face n h b) = (slice n h b).card := by
  have eq : mass 1 h (face n h b) = ((range (2^h)).filter fun z => 2^h*b+z ∈ visited n).card := by
    rw [mass,card_filter]
    apply sum_congr rfl
    intro z hz
    simp [face,mem_range.mp hz]
  rw [eq]
  apply card_bij (fun z _ => 2^h*b+z)
  · intro z hz
    obtain ⟨lo,mem⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,block_div b (mem_range.mp lo)⟩
  · intro a _ d _ he
    exact Nat.add_left_cancel he
  · intro x hx
    obtain ⟨mem,idx⟩ := mem_filter.mp hx
    have eq := at_block idx
    exact ⟨x % 2^h,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos h)),by rw [eq]; exact mem⟩,eq⟩

noncomputable def hits (n h b : ℕ) :=
  (visited n).filter fun y => 2^h*b + complement h (y % 2^h) ∈ visited n

lemma hits_slice (n h b q : ℕ) :
    2^h * ((hits n h b).filter fun y => y / 2^h = q).card ≤
    (slice n h q).card * (slice n h b).card := by
  have hh := opposite_bound h _ _ (face_down n h q) (face_down n h b)
  rw [mass_face, mass_face] at hh
  apply le_trans _ hh
  apply Nat.mul_le_mul_left
  let F := (range (2^h)).filter fun z => face n h q z && face n h b (complement h z)
  have eq : opposite h (face n h q) (face n h b) = F.card := by
    simp only [F,opposite,mass,one_pow,card_filter]
  rw [eq]
  apply card_le_card_of_injOn (fun y => y % 2^h)
  · intro y hy
    obtain ⟨mem,idx⟩ := mem_filter.mp hy
    obtain ⟨yv,forced⟩ := mem_filter.mp mem
    have lo := Nat.mod_lt y (Nat.two_pow_pos h)
    refine mem_filter.mpr ⟨mem_range.mpr lo,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact decide_eq_true ⟨lo,by rw [at_block idx]; exact yv⟩
    · exact decide_eq_true ⟨comp_lt ..,forced⟩
  · intro y hy z hz same
    have a := at_block (mem_filter.mp hy).2
    have d := at_block (mem_filter.mp hz).2
    exact a.symm.trans ((congrArg (2^h*q + ·) same).trans d)

lemma hits_count (n h b : ℕ) :
    2^h * (hits n h b).card ≤ (n+2) * (slice n h b).card := by
  let f := fun z : ℕ => z / 2^h
  let T := (visited n).image f
  have allV : Set.MapsTo f (visited n) T := fun z hz => mem_image_of_mem _ hz
  have allH : Set.MapsTo f (hits n h b) T := fun z hz => allV (mem_filter.mp hz).1
  rw [card_eq_sum_card_fiberwise allH, ←card_visited n, card_eq_sum_card_fiberwise allV,
    Finset.mul_sum, Finset.sum_mul]
  exact sum_le_sum (fun q _ => hits_slice n h b q)

lemma odd_part {a y : ℕ} (d : (2*a+1) &&& y = 0) : 2*a &&& y = 0 := by
  apply disjoint_submask _ d
  change Nat.bit false a &&& Nat.bit true a = Nat.bit false a
  rw [Nat.land_bit,Nat.and_self]
  rfl

lemma block_free {h x y b : ℕ} (idx : x / 2^h = 2*b+1) (d : x &&& y = 0) :
    (2^h*(2*b)+complement h (y % 2^h)) &&& y = 0 := by
  have free : (2*b+1) &&& (y / 2^h) = 0 := by rw [←idx, ←Nat.and_div_two_pow,d,Nat.zero_div]
  have lo := comp_lt h (y % 2^h)
  let z := (2^h*(2*b)+complement h (y % 2^h)) &&& y
  have a : z / 2^h = 0 := by
    unfold z
    rw [Nat.and_div_two_pow,block_div _ lo]
    exact odd_part free
  have c : z % 2^h = 0 := by
    unfold z
    rw [Nat.and_mod_two_pow,block_mod _ lo]
    exact comp_free (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact (Nat.div_add_mod z (2^h)).symm.trans (by rw [a,c];simp)

lemma forced_left {j h b : ℕ} (idx : a (j+2) / 2^h = 2*b+1) :
    2^h*(2*b)+complement h (a (j+1) % 2^h) ∈ visited j := by
  rw [indexed_step] at idx
  rw [←indexed_last]
  let z := 2^h*(2*b)+complement h ((terms j).getLast! % 2^h)
  have small : z < pick (terms j) := by
    have h1 := at_block idx
    have h2 := comp_lt h ((terms j).getLast! % 2^h)
    rw [Nat.mul_add,mul_one] at h1
    unfold z
    omega
  by_cases hz : z = 0
  · exact mem_insert.mpr (Or.inl hz)
  · exact mem_insert_of_mem (List.mem_toFinset.mpr
      (greedy_used _ (Nat.pos_of_ne_zero hz) small (block_free idx (pick_spec _).2.2)))

lemma right_to_hits (n h b : ℕ) (hh : 0<h) :
    (slice n h (2*b+1)).card ≤ (hits n h (2*b)).card := by
  let I := (range n).filter fun j => a (j+2) / 2^h = 2*b+1
  have src : slice n h (2*b+1) ⊆ I.image (fun j => a (j+2)) := by
    intro z hz
    obtain ⟨zv,high⟩ := mem_filter.mp hz
    have large : 1 < z := by
      have p := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hh.ne'
      by_contra! small
      rw [Nat.div_eq_of_lt (small.trans_lt p)] at high
      omega
    have zm := (mem_insert.mp zv).resolve_left (by omega)
    obtain ⟨i,hi,hv⟩ := (prefix_index n _).mp (List.mem_toFinset.mp zm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=i) (by
      intro eq;subst i;have : a 1=1 := rfl;rw [this] at hv;omega)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hv ▸ high⟩,hv⟩
  have tgt (j : ℕ) (hj : j∈I) : a (j+1) ∈ hits n h (2*b) := by
    obtain ⟨jl,high⟩ := mem_filter.mp hj
    have mono := visited_mono (Nat.le_of_lt (mem_range.mp jl))
    have prev : a (j+1)∈visited j := (indexed_last j) ▸ mem_insert_of_mem (List.mem_toFinset.mpr (last_mem_terms j))
    exact mem_filter.mpr ⟨mono prev,mono (forced_left high)⟩
  exact (card_le_card src).trans (card_image_le.trans
    (card_le_card_of_injOn (fun j => a (j+1)) (s:=I) (t:=_) (fun j hj => tgt j hj) prefix_injective.injOn))

theorem right_bound (n h b : ℕ) (hh : 0<h) :
    2^h * (slice n h (2*b+1)).card ≤ (n+2)*(slice n h (2*b)).card :=
  (Nat.mul_le_mul_left _ (right_to_hits n h b hh)).trans (hits_count n h (2*b))

/-- Number of visited words sharing the bits at h and above with x. -/
noncomputable def population (n h x : ℕ) := (slice n h (x / 2^h)).card

lemma pop_le (n h x : ℕ) : population n h x ≤ n+2 :=
  (card_le_card (filter_subset _ _)).trans (card_visited n).le

lemma pop_mono (n h x : ℕ) : population n h x ≤ population n (h+1) x := by
  apply card_le_card
  intro z hz
  obtain ⟨hz,hq⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  rw [pow_succ, ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,hq]

lemma pop_right (n h x : ℕ) (hh : 0<h) (bit : x.testBit h = true) :
    (2^h+(n+2))*population n h x ≤ (n+2)*population n (h+1) x := by
  let b := x / 2^(h+1)
  have idx : x / 2^h = 2*b+1 := by
    have hx : (x / 2^h) % 2 = 1 := by
      have a : (x / 2^h).testBit 0 = true := by rw [Nat.testBit_div_two_pow,zero_add]; exact bit
      simpa only [Nat.testBit_zero,decide_eq_true_eq] using a
    unfold b
    rw [pow_succ, ←Nat.div_div_eq_div_mul]
    omega
  have incl : slice n h (2*b) ∪ slice n h (2*b+1) ⊆ slice n (h+1) b := by
    intro z hz
    rcases mem_union.mp hz with h1|h1 <;> obtain ⟨mem,div⟩ := mem_filter.mp h1 <;>
      refine mem_filter.mpr ⟨mem,?_⟩ <;> rw [pow_succ, ←Nat.div_div_eq_div_mul,div] <;> omega
  have d : Disjoint (slice n h (2*b)) (slice n h (2*b+1)) := by
    apply disjoint_left.mpr
    intro z l r
    have a := (mem_filter.mp l).2
    have c := (mem_filter.mp r).2
    omega
  have c := card_le_card incl
  rw [card_union_of_disjoint d] at c
  change (2^h+(n+2))*(slice n h (x / 2^h)).card ≤ (n+2)*(slice n (h+1) b).card
  rw [idx,add_mul]
  apply le_trans _ (Nat.mul_le_mul_left _ c)
  rw [mul_add]
  exact Nat.add_le_add_right (right_bound n h b hh) _

lemma pair_step (n h k u v : ℕ) (hk : h<k) (hh : 0<h) (pair : u+v+1=2^k) :
    (2^h+(n+2))*(population n h u * population n h v) ≤
      (n+2)*(population n (h+1) u * population n (h+1) v) := by
  have hu : u < 2^k := by omega
  have hi : v = 2^k-(u+1) := by omega
  have swap : v.testBit h = !u.testBit h := by
    rw [hi,Nat.testBit_two_pow_sub_succ hu];simp [hk]
  cases a : u.testBit h with
  | true =>
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul (pop_right n h u hh a) (pop_mono n h v)
  | false =>
    have t : v.testBit h = true := by rw [swap,a];rfl
    rw [mul_comm (population n h u),mul_comm (population n (h+1) u),←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul (pop_right n h v hh t) (pop_mono n h u)

/-- Freeze the high prefix of x and keep just the low bits selected by z. -/
def retain (h x z : ℕ) := 2^h*(x / 2^h) + (z &&& x)

lemma retain_mem {n h x z : ℕ} (vx : x∈visited n) (lo : z < 2^h) :
    retain h x z ∈ slice n h (x / 2^h) := by
  have small := lt_of_le_of_lt (Nat.and_le_left (n:=z) (m:=x)) lo
  refine mem_filter.mpr ⟨downward n vx ?_,block_div _ small⟩
  have sub : (z &&& x) &&& (x % 2^h) = z &&& x := by
    have aux := Nat.and_mod_two_pow (a:=z &&& x) (b:=x) (n:=h)
    rw [Nat.mod_eq_of_lt small,Nat.and_assoc,Nat.and_self,Nat.mod_eq_of_lt small] at aux
    exact aux.symm
  have p := lower_digits (x / 2^h) (Nat.mod_lt x (Nat.two_pow_pos h)) sub
  rw [Nat.div_add_mod] at p
  exact p

theorem pair_floor {n h k u v : ℕ} (hk : h≤k)
    (vu : u∈visited n) (vv : v∈visited n) (pair : u+v+1=2^k) :
    2^h ≤ population n h u * population n h v := by
  let send := fun z => (retain h u z,retain h v z)
  have src (z : ℕ) (hz : z∈range (2^h)) :
      send z ∈ slice n h (u / 2^h) ×ˢ slice n h (v / 2^h) :=
    mem_product.mpr ⟨retain_mem vu (mem_range.mp hz),retain_mem vv (mem_range.mp hz)⟩
  have recover (z : ℕ) (hz : z∈range (2^h)) : (z &&& u) ||| (z &&& v) = z := by
    have hu : u < 2^k := by omega
    have hi : v = 2^k-(u+1) := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hi,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_succ hu]
    by_cases small : i<k
    · simp only [decide_eq_true small,Bool.true_and]
      cases z.testBit i <;> cases u.testBit i <;> rfl
    · have low := Nat.testBit_eq_false_of_lt ((mem_range.mp hz).trans_le
          (Nat.pow_le_pow_right (by decide) (le_trans hk (Nat.le_of_not_gt small))))
      simp [low]
  have inj : Set.InjOn send (↑(range (2^h))) := by
    intro a ha b hb eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    change 2^h*(u/2^h)+(a &&& u) = 2^h*(u/2^h)+(b &&& u) at l
    change 2^h*(v/2^h)+(a &&& v) = 2^h*(v/2^h)+(b &&& v) at r
    exact (recover a ha).symm.trans ((congrArg₂ (· ||| ·) (Nat.add_left_cancel l)
      (Nat.add_left_cancel r)).trans (recover b hb))
  have bound := card_le_card_of_injOn send (s:=range (2^h)) (t:=_) (fun z hz => src z hz) inj
  simpa only [card_range, card_product, population] using bound

/-- Unfold the tree along the two complementary paths. At depth t it
costs only a factor 2^t to put the current block back at the root scale.
The depth may exceed k, in which case the counts stay at singleton level. -/
theorem path_bound {n k u v : ℕ} (pair : u+v+1=2^k) (s : ℕ) :
    (2^k)^s * (population n (k-s) u * population n (k-s) v) ≤
      2^(Nat.choose (s+1) 2) * (n+2)^(s+2) := by
  induction s with
  | zero =>
    simpa [pow_two] using Nat.mul_le_mul (pop_le n k u) (pop_le n k v)
  | succ s ih =>
    let P := fun h => population n h u * population n h v
    have one : 2^k * P (k-(s+1)) ≤ 2^(s+1)*((n+2)*P (k-s)) := by
      by_cases low : k ≤ s+1
      · have le : P (k-(s+1)) ≤ P (k-s) := by
          rcases lt_or_eq_of_le low with a|a
          · rw [show k-(s+1)=k-s by omega]
          · rw [a,show s+1-(s+1)=0 by omega, show s+1-s=1 by omega]
            exact Nat.mul_le_mul (pop_mono n 0 u) (pop_mono n 0 v)
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) low)
          (le.trans (Nat.le_mul_of_pos_left _ (by omega)))
      · let h := k-(s+1)
        have st := pair_step n h k u v (by unfold h;omega) (by unfold h;omega) pair
        have step : 2^h * P h ≤ (n+2)*P (h+1) :=
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans st
        have eq : (2:ℕ)^k=2^(s+1)*2^h := by rw [←pow_add,show s+1+h=k by unfold h;omega]
        rw [eq,mul_assoc,show k-s=h+1 by unfold h;omega]
        exact Nat.mul_le_mul_left _ step
    change (2^k)^s * P (k-s) ≤ _ at ih
    change (2^k)^(s+1) * P (k-(s+1)) ≤ _
    rw [pow_succ,mul_assoc]
    calc
      _ ≤ (2^k)^s * (2^(s+1)*((n+2)*P (k-s))) := Nat.mul_le_mul_left _ one
      _ = (2^(s+1)*(n+2)) * ((2^k)^s * P (k-s)) := by ring
      _ ≤ (2^(s+1)*(n+2)) * (2^(Nat.choose (s+1) 2) * (n+2)^(s+2)) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by
        rw [Nat.choose_succ_succ (s+1) 1,Nat.choose_one_right,pow_add]
        ring

theorem pair_growth {n k u v : ℕ} (vu : u∈visited n) (vv : v∈visited n)
    (pair : u+v+1=2^k) (s : ℕ) :
    (2^k)^(s+1) ≤ 2^(s + Nat.choose (s+1) 2) * (n+2)^(s+2) := by
  have f := pair_floor (h:=k-s) (by omega) vu vv pair
  have aux : 2^k ≤ 2^s * (population n (k-s) u * population n (k-s) v) := by
    apply le_trans _ (Nat.mul_le_mul_left _ f)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,pow_add,mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ aux)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (path_bound pair s)

/-- Every dyadic record meets the whole family of moment bounds. -/
theorem record_growth {n k : ℕ} (seen : 2^k ∈ terms n) (s : ℕ) :
    (2^k)^(s+1) ≤ 2^(s + Nat.choose (s+1) 2) * (n+1)^(s+2) := by
  by_cases hk : k=0
  · rw [hk,pow_zero,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  cases n with
  | zero =>
    have eq : 2^k=1 := by simpa [terms] using seen
    rw [eq,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ n =>
    obtain ⟨u,vu,v,vv,pair⟩ := (pair_time k n (by omega)).mp seen
    exact pair_growth vu vv pair s

theorem all_growth {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (a n)^(s+1) ≤ 2^(s+1+s+Nat.choose (s+1) 2) * n^(s+2) := by
  by_cases zero : a n = 0
  · simp [zero]
  let k := Nat.log 2 (a n)
  have lo : 2^k ≤ a n := Nat.pow_log_le_self 2 zero
  have hi : a n ≤ 2*2^k := by
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have seen : 2^k ∈ terms t := by
    by_cases hk : k=0
    · rw [hk,pow_zero]
      exact (prefix_index t _).mpr ⟨0,by omega,rfl⟩
    by_contra miss
    have mem : a (t+1) ∈ terms t := (prefix_index t _).mpr ⟨t,le_rfl,rfl⟩
    exact Nat.not_le_of_lt (below_missing_power (by omega) _ miss _ mem) lo
  apply le_trans (Nat.pow_le_pow_left hi (s+1))
  rw [mul_pow, Nat.add_assoc (s+1) s, pow_add (2:ℕ) (s+1) (s+Nat.choose (s+1) 2),mul_assoc]
  exact Nat.mul_le_mul_left _ (record_growth seen s)

open Filter

/-- After an explicit cutoff, each rational exponent 1+1/d holds
with leading constant one. -/
theorem eventual_power {n d : ℕ} (hd : 1 ≤ d)
    (hn : 2^(4*d-1+Nat.choose (2*d) 2) ≤ n) : (a n)^d ≤ n^(d+1) := by
  have np : 1 ≤ n := (Nat.one_le_two_pow).trans hn
  have h := all_growth np (2*d-1)
  rw [show 2*d-1+1=2*d by omega, show 2*d+(2*d-1)=4*d-1 by omega,
      show 2*d-1+2=2*d+1 by omega] at h
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul,←pow_mul,Nat.mul_comm d 2,show (d+1)*2=2*d+1+1 by omega,pow_succ' n]
  exact h.trans (Nat.mul_le_mul_right _ hn)

/-- A109812 grows more slowly than every strictly superlinear power. -/
theorem almost_linear (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (n : ℝ)^(1+ε) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hw : 1 < (d:ℝ)*ε := (div_lt_iff₀ he).mp hd
  have dp : 1 ≤ d := by
    by_contra! hz
    rw [show d=0 by omega,Nat.cast_zero,zero_mul] at hw
    norm_num at hw
  filter_upwards [eventually_ge_atTop (2^(4*d-1+Nat.choose (2*d) 2) : ℕ)] with n hn
  have np : 1 ≤ n := Nat.one_le_two_pow.trans hn
  apply le_of_pow_le_pow_left₀ (by omega : d≠0) (by positivity)
  rw [←Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ (n:ℝ)^(d+1 : ℕ) := by exact_mod_cast eventual_power dp hn
    _ = (n:ℝ)^((d:ℝ)+1) := by rw [←Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    _ ≤ (n:ℝ)^((1+ε)*(d:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np) (by nlinarith)

end GreedyBits

theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R1.H1 := by
  intro k n seen s
  exact GreedyBits.record_growth seen s
