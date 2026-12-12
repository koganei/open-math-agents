import OMAReductions.R_mo_295408_R3
import Mathlib

/-!
# A dominant color in the weak Foulkes comparison

For every n < m and any multiset of nm entries, the comparison holds
if all but at most max(2n+1,m+1) of the entries have one given color. The
remaining colors and their multiplicities are arbitrary. This file
also reduces the unresolved region to two explicit comparisons of
colored partitions after deleting a most frequent color.

The key ingredient is a simultaneous inclusion transform enlarging
every small row by one. It is injective on disjoint labelled rows
when the reserve is larger than all small rows together. On color
multisets it descends to unordered repeated rows via symmetric sums.
The resulting injection compares the largest-row and row-count
shells in the near range. A second argument proves the stable comparison via the
classical generation of multisymmetric polynomials in degrees at most n.
Removing the unique forbidden top partition on each side gives t=m+1.

Source: https://mathoverflow.net/questions/295408
Credit: @koganei. Nate asked the question and darij grinberg identified
the Foulkes connection. @MBMMurad supplied the registered enumeration.
Project note 984890 describes deletion of the dominant color and equality
when at most n other entries occur. The Boolean inclusion-rank ingredient
is classical (Gottlieb, Proc. Amer. Math. Soc. 17 (1966), 1233–1237). For multisymmetric generation see David Rydh, Ann. Inst.
Fourier 57 (2007), 1741–1769, Corollary 8.4.
-/

namespace Minority
open Finset
variable {α : Type*} [DecidableEq α]

/-- The one-step upper inclusion matrix on the Boolean lattice has full column
rank below the middle level. We work inside an arbitrary finite pool. -/
theorem inclusion_rank (pool : Finset α) (k : ℕ) (room : 2*k < pool.card)
    (f : Finset α → ℚ)
    (null : ∀ T ⊆ pool, T.card = k+1 → ∑ x ∈ T, f (T.erase x) = 0)
    (A : Finset α) (hA : A ⊆ pool) (sz : A.card = k) : f A = 0 := by
  classical
  have zeta (S : Finset α) (hS : S ⊆ pool) (hs : k < S.card) :
      ∑ R ∈ S.powersetCard k, f R = 0 := by
    let V := S.powersetCard k
    let W := S.powersetCard (k+1)
    have inner (T : Finset α) (hT : T ∈ W) :
        ∑ R ∈ V, (if R ⊆ T then f R else 0) = 0 := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
      rw [← sum_filter]
      have eq : V.filter (· ⊆ T) = T.powersetCard k := by
        ext R
        simp only [mem_filter, mem_powersetCard, V]
        grind
      rw [eq]
      convert null T (sub.trans hS) card using 1
      symm
      apply sum_bij (fun x _ => T.erase x)
      · intro x hx
        exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hx,card]; omega⟩
      · intro x hx y hy h
        by_contra ne
        have : x ∈ T.erase y := mem_erase.mpr ⟨ne,hx⟩
        rw [← h] at this
        exact (notMem_erase x T) this
      · intro R hr
        obtain ⟨hs',hc⟩ := mem_powersetCard.mp hr
        have hc' : (T \ R).card = 1 := by rw [card_sdiff_of_subset hs',card,hc]; omega
        obtain ⟨x,hx⟩ := card_eq_one.mp hc'
        have hmem : x ∈ T \ R := by rw [hx]; simp
        obtain ⟨xt,xr⟩ := mem_sdiff.mp hmem
        refine ⟨x,xt,?_⟩
        ext y
        have e : y ∈ T \ R ↔ y = x := by rw [hx]; simp
        simp only [mem_sdiff] at e
        simp only [mem_erase]
        grind
      · simp
    have outer (R : Finset α) (hR : R ∈ V) :
        ∑ T ∈ W, (if R ⊆ T then f R else 0) = ((S.card-k : ℕ) : ℚ) * f R := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hR
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      rw [← card, ← card_sdiff_of_subset sub]
      symm
      apply card_bij (fun x _ => insert x R)
      · intro x hx
        obtain ⟨xs,xr⟩ := mem_sdiff.mp hx
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset xs sub,by simp [xr,card]⟩,subset_insert _ _⟩
      · intro x hx y hy h
        have : x ∈ insert y R := h ▸ mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right (mem_sdiff.mp hx).2
      · intro T ht
        obtain ⟨⟨tS,tc⟩,rt⟩ := (mem_filter.mp ht).imp_left mem_powersetCard.mp
        have hc : (T \ R).card = 1 := by rw [card_sdiff_of_subset rt,tc,card]; omega
        obtain ⟨x,hx⟩ := card_eq_one.mp hc
        have hmem : x ∈ T \ R := by rw [hx]; simp
        refine ⟨x,mem_sdiff.mpr ⟨tS (mem_sdiff.mp hmem).1,(mem_sdiff.mp hmem).2⟩,?_⟩
        ext y
        have e : y ∈ T \ R ↔ y = x := by rw [hx]; simp
        simp only [mem_sdiff] at e
        simp only [mem_insert]
        grind
    have eq : ((S.card-k : ℕ) : ℚ) * (∑ R ∈ V, f R) = 0 := by
      rw [mul_sum]
      calc
        _ = ∑ R ∈ V, ∑ T ∈ W, (if R ⊆ T then f R else 0) := by
          apply sum_congr rfl; intro R hr; exact (outer R hr).symm
        _ = _ := by rw [sum_comm]; exact sum_eq_zero inner
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (Nat.sub_ne_zero_of_lt hs))
  let V := pool.powersetCard k
  have restrict (B : Finset α) : ∀ C : Finset α, B ∪ C ⊆ A → Disjoint B C →
      ∑ R ∈ V, (if B ⊆ R ∧ Disjoint R C then f R else 0) = 0 := by
    induction B using Finset.induction_on with
    | empty =>
      intro C hC _
      have cp : C ⊆ pool := (by simpa using hC : C ⊆ A).trans hA
      have hsize : k < (pool \ C).card := by
        rw [card_sdiff_of_subset cp]
        have := card_le_card (by simpa using hC : C ⊆ A)
        omega
      rw [← sum_filter]
      have e : V.filter (fun R => ∅ ⊆ R ∧ Disjoint R C) = (pool \ C).powersetCard k := by
        ext R
        simp only [mem_filter, mem_powersetCard, V, empty_subset, true_and]
        simp [subset_sdiff]
        grind
      rw [e]
      exact zeta _ (sdiff_subset) hsize
    | @insert x B hx ih =>
      intro C hsub hdis
      have sub : B ∪ C ⊆ A := by grind
      have xc : x ∉ C := (disjoint_insert_left.mp hdis).1
      have bc := (disjoint_insert_left.mp hdis).2
      have sub' : B ∪ insert x C ⊆ A := by simpa [union_insert,insert_union] using hsub
      have dis' : Disjoint B (insert x C) := disjoint_insert_right.mpr ⟨hx,bc⟩
      have e := sub_eq_zero.mpr ((ih C sub bc).trans (ih (insert x C) sub' dis').symm)
      rw [← sum_sub_distrib] at e
      rw [← e]
      apply sum_congr rfl; intro R hr
      simp only [insert_subset_iff, disjoint_insert_right]
      split_ifs <;> grind
  have ends := restrict A ∅ (by simp) (by simp)
  have e : ∑ R ∈ V, (if A ⊆ R ∧ Disjoint R ∅ then f R else 0) = f A := by
    rw [sum_eq_single A]
    · simp
    · intro b hb hba
      have sb := (mem_powersetCard.mp hb).2
      have ns : ¬ A ⊆ b := fun h => hba (eq_of_subset_of_card_le h (by omega)).symm
      simp [ns]
    · exact fun h => (h (mem_powersetCard.mpr ⟨hA,sz⟩)).elim
  exact e.symm.trans ends

end Minority

namespace Minority
open Finset
variable {α : Type*} [DecidableEq α]

def cover : List (Finset α) → Finset α
  | [] => ∅
  | B :: s => B ∪ cover s

@[simp] theorem mem_cover {x : α} (s : List (Finset α)) :
    x ∈ cover s ↔ ∃ B ∈ s, x ∈ B := by
  induction s with
  | nil => simp [cover]
  | cons b bs ih => simp [cover,ih]

def Lawful (U : Finset α) (s : List (Finset α)) : Prop :=
  cover s ⊆ U ∧ s.Pairwise Disjoint

theorem lawful_cons (U B : Finset α) (s : List (Finset α)) :
    Lawful U (B::s) ↔ B ⊆ U ∧ Lawful (U \ B) s := by
  simp only [Lawful,cover,List.pairwise_cons,union_subset_iff]
  have h : (∀ C ∈ s, Disjoint B C) ↔ Disjoint (cover s) B := by
    simp only [Finset.disjoint_left, mem_cover]
    grind
  rw [h]
  simp [subset_sdiff]
  tauto

theorem card_cover_le (s : List (Finset α)) : (cover s).card ≤ (s.map Finset.card).sum := by
  induction s with
  | nil => simp [cover]
  | cons b bs ih =>
    simpa [cover] using (card_union_le b (cover bs)).trans (Nat.add_le_add_left ih b.card)

theorem transfer_room (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r) :
    (rs.map (· + 1)).sum ≤ 2 * rs.sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    have z := hp r List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    omega

def cascade : List (Finset α) → (List (Finset α) → ℚ) → ℚ
  | [], f => f []
  | B :: s, f => ∑ x ∈ B, cascade s (fun q => f (B.erase x :: q))

/-- Enlarge every row by one. If the reserve is larger than all the
small rows together, the simultaneous incidence transform is injective
on disjoint tuples, independently of the number of rows. -/
theorem cascade_rank (rs : List ℕ) (hp : ∀ r ∈ rs, 0 < r)
    (U : Finset α) (room : 2*rs.sum < U.card) (f : List (Finset α) → ℚ)
    (zero : ∀ s, Lawful U s → s.map Finset.card = rs.map (·+1) → cascade s f = 0)
    (u : List (Finset α)) (law : Lawful U u) (siz : u.map Finset.card = rs) : f u = 0 := by
  induction rs generalizing U f u with
  | nil =>
    cases u with
    | nil => exact zero [] law rfl
    | cons b bs => simp at siz
  | cons r rs ih =>
    cases u with
    | nil => simp at siz
    | cons B us =>
      obtain ⟨bsize,rest⟩ := List.cons.inj siz
      obtain ⟨bU,ulaw⟩ := (lawful_cons _ _ _).mp law
      have pos : ∀ i ∈ rs, 0 < i := fun i hi => hp i (List.mem_cons_of_mem _ hi)
      have rr : 2*rs.sum < (U \ B).card := by
        rw [card_sdiff_of_subset bU]; simp only [List.sum_cons] at room; omega
      apply ih pos (U \ B) rr (fun q => f (B::q)) _ us ulaw rest
      intro s slaw hs
      let T := U \ cover s
      have su : cover s ⊆ U := slaw.1.trans sdiff_subset
      have fit : 2*r < T.card := by
        have ls := card_cover_le s
        rw [hs] at ls
        have lt := transfer_room rs pos
        unfold T
        rw [card_sdiff_of_subset su]
        simp only [List.sum_cons] at room
        omega
      have bt : B ⊆ T := by
        have h := slaw.1
        rw [subset_sdiff] at h
        exact (subset_sdiff.mpr ⟨bU,h.2.symm⟩)
      apply inclusion_rank T r fit (fun X => cascade s (fun q => f (X::q))) _ B bt bsize
      intro X hX xsize
      have xu : X ⊆ U := hX.trans sdiff_subset
      have xd : Disjoint X (cover s) := (subset_sdiff.mp hX).2
      have law' : Lawful U (X::s) :=
        (lawful_cons _ _ _).mpr ⟨xu,subset_sdiff.mpr ⟨su,xd.symm⟩,slaw.2⟩
      exact zero (X::s) law' (by simp [xsize,hs])

end Minority

namespace Minority
open Finset
abbrev Row := Multiset ℕ
abbrev Bags := Multiset Row

variable {α : Type*} [DecidableEq α]
def paint (κ : α → ℕ) (B : Finset α) : Row := B.val.map κ
def bags (κ : α → ℕ) (s : List (Finset α)) : Bags := ↑(s.map (paint κ))

noncomputable def lower : List Row → (Bags → ℚ) → ℚ
  | [], f => f 0
  | b::s, f => (b.map fun x => lower s (fun q => f ((b.erase x) ::ₘ q))).sum

theorem lower_congr (bs : List Row) {f g : Bags → ℚ} (e : ∀ q, f q = g q) :
    lower bs f = lower bs g := by rw [funext e]

private theorem multisum_comm {β γ : Type*} (a : Multiset β) (b : Multiset γ)
    (g : β → γ → ℚ) :
    (a.map (fun x => (b.map (g x)).sum)).sum =
      (b.map (fun y => (a.map (fun x => g x y)).sum)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [Multiset.sum_map_add,ih]

theorem lower_perm {xs ys : List Row} (h : xs.Perm ys) (f : Bags → ℚ) :
    lower xs f = lower ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih => simp only [lower,ih]
  | swap x y l =>
    simp only [lower]
    rw [multisum_comm]
    congr 1
    apply Multiset.map_congr rfl
    intro a ha
    congr 1
    apply Multiset.map_congr rfl
    intro b hb
    apply lower_congr
    intro q
    rw [Multiset.cons_swap]
  | trans h1 h2 ih1 ih2 => exact (ih1 _).trans (ih2 _)

theorem lower_eq_cascade (κ : α → ℕ) (s : List (Finset α)) (f : Bags → ℚ) :
    lower (s.map (paint κ)) f = cascade s (fun v => f (bags κ v)) := by
  induction s generalizing f with
  | nil => rfl
  | cons B s ih =>
    simp only [List.map_cons,lower,cascade,paint,Multiset.map_map,Function.comp_apply,
      sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    rw [ih]
    congr 1
    funext q
    congr 1
    change (B.val.map κ).erase (κ x) ::ₘ bags κ q = (paint κ (B.erase x)) ::ₘ bags κ q
    rw [← Multiset.map_erase_of_mem κ B.val hx]
    rfl

theorem lower_add (bs : List Row) (f g : Bags → ℚ) :
    lower bs (fun q => f q + g q) = lower bs f + lower bs g := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b bs ih => simp only [lower,ih,Multiset.sum_map_add]

theorem lower_smul (bs : List Row) (a : ℚ) (f : Bags → ℚ) :
    lower bs (fun q => a * f q) = a * lower bs f := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => simp only [lower,ih,Multiset.sum_map_mul_left]

def choices (μ : Row) : List ℕ → Finset Bags
  | [] => {0}
  | r :: rs => (μ.powerset.toFinset.filter (fun b => b.card = r)).biUnion fun b =>
      ((choices (μ-b) rs).image (fun q => b ::ₘ q))

theorem mem_choices (μ : Row) (rs : List ℕ) (q : Bags) :
    q ∈ choices μ rs ↔ q.sum ≤ μ ∧ q.map Multiset.card = ↑rs := by
  induction rs generalizing μ q with
  | nil =>
    simp only [choices,mem_singleton,Multiset.coe_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨_,h⟩; simpa using h
  | cons r rs ih =>
    simp only [choices,mem_biUnion,mem_filter,Multiset.mem_toFinset,Multiset.mem_powerset,
      mem_image,ih]
    constructor
    · rintro ⟨b,⟨hb,br⟩,w,⟨size,shape⟩,rfl⟩
      constructor
      · rw [Multiset.sum_cons]
        calc
          _ ≤ b + (μ-b) := add_le_add_right size _
          _ = μ := by rw [add_comm,tsub_add_cancel_of_le hb]
      · simp [br,shape]
    · rintro ⟨total,shape⟩
      have hr : r ∈ q.map Multiset.card := by rw [shape]; simp
      obtain ⟨b,hb,br⟩ := Multiset.mem_map.mp hr
      let w := q.erase b
      have split : b ::ₘ w = q := Multiset.cons_erase hb
      rw [← split,Multiset.sum_cons] at total
      have bμ : b ≤ μ := le_trans (le_add_of_nonneg_right (by simp)) total
      refine ⟨b,⟨bμ,br⟩,w,⟨?_,?_⟩,split⟩
      · have h := tsub_le_tsub_right total b
        simpa [add_comm] using h
      · rw [← split,Multiset.map_cons,br] at shape
        exact (Multiset.cons_inj_right _).mp shape

theorem paint_lift (κ : α → ℕ) (U : Finset α) (b : Row) (h : b ≤ paint κ U) :
    ∃ B ⊆ U, paint κ B = b := by
  induction b using Multiset.induction_on generalizing U with
  | empty => exact ⟨∅,empty_subset _,by simp [paint]⟩
  | cons x b ih =>
    have hx := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
    obtain ⟨i,hi,ki⟩ := Multiset.mem_map.mp hx
    have hr := Multiset.erase_le_erase x h
    rw [Multiset.erase_cons_head,paint,← ki,← Multiset.map_erase_of_mem κ U.val hi] at hr
    obtain ⟨B,hB,eq⟩ := ih (U.erase i) hr
    have nb : i ∉ B := fun h => (notMem_erase i U) (hB h)
    refine ⟨insert i B,insert_subset hi (hB.trans (erase_subset _ _)),?_⟩
    simpa [paint,Finset.insert_val_of_notMem nb,ki] using congrArg (Multiset.cons x) eq

theorem paint_split (κ : α → ℕ) (U B : Finset α) (h : B ⊆ U) :
    paint κ (U \ B) + paint κ B = paint κ U := by
  rw [paint,paint,← Multiset.map_add]
  congr 1
  exact tsub_add_cancel_of_le (val_le_iff.mpr h)

theorem lawful_choices (κ : α → ℕ) (U : Finset α) (s : List (Finset α))
    (h : Lawful U s) : bags κ s ∈ choices (paint κ U) (s.map Finset.card) := by
  induction s generalizing U with
  | nil => simp [bags,choices]
  | cons B s ih =>
    obtain ⟨bu,sl⟩ := (lawful_cons _ _ _).mp h
    have ps := paint_split κ U B bu
    simp only [List.map_cons,choices,mem_biUnion,mem_filter,Multiset.mem_toFinset,
      Multiset.mem_powerset,mem_image]
    refine ⟨paint κ B,⟨Multiset.map_le_map (val_le_iff.mpr bu),by simp [paint]⟩,bags κ s,?_,rfl⟩
    rw [← ps,add_tsub_cancel_right]
    exact ih _ sl

theorem choices_lift (κ : α → ℕ) (U : Finset α) (rs : List ℕ) (q : Bags)
    (h : q ∈ choices (paint κ U) rs) :
    ∃ s, Lawful U s ∧ s.map Finset.card = rs ∧ bags κ s = q := by
  induction rs generalizing U q with
  | nil =>
    have e : q = 0 := by simpa [choices] using h
    exact ⟨[],by simp [Lawful,cover],rfl,e.symm⟩
  | cons r rs ih =>
    simp only [choices,mem_biUnion,mem_filter,Multiset.mem_toFinset,Multiset.mem_powerset,
      mem_image] at h
    obtain ⟨b,⟨bu,br⟩,w,hw,rfl⟩ := h
    obtain ⟨B,bU,bpaint⟩ := paint_lift κ U b bu
    have ps := paint_split κ U B bU
    rw [bpaint] at ps
    rw [← ps,add_tsub_cancel_right] at hw
    obtain ⟨s,law,sh,eq⟩ := ih _ _ hw
    refine ⟨B::s,(lawful_cons _ _ _).mpr ⟨bU,law⟩,?_,?_⟩
    · have sz := congrArg Multiset.card bpaint
      simp [paint] at sz
      simp [sz,br,sh]
    · change paint κ B ::ₘ bags κ s = _
      rw [bpaint,eq]

end Minority

namespace Minority
open Finset

noncomputable def extend (S : Finset Bags) (f : S → ℚ) (q : Bags) : ℚ :=
  if h : q ∈ S then f ⟨q,h⟩ else 0

/-- Transferring once to each row commutes with all permutations of equal
size rows and all permutations of tokens of the same color. -/
noncomputable def coloredMap (S T : Finset Bags) : (S → ℚ) →ₗ[ℚ] (T → ℚ) where
  toFun f q := lower q.val.toList (extend S f)
  map_add' f g := by
    ext q
    change lower _ (extend S (f+g)) = lower _ _ + lower _ _
    rw [← lower_add]; apply lower_congr; intro y
    by_cases h : y ∈ S <;> simp [extend,h]
  map_smul' a f := by
    ext q
    change lower _ (extend S (a • f)) = a * lower _ _
    rw [← lower_smul]; apply lower_congr; intro y
    by_cases h : y ∈ S <;> simp [extend,h,smul_eq_mul]

theorem colored_injective {α : Type*} [DecidableEq α] (κ : α → ℕ) (U : Finset α)
    (rs : List ℕ) (hp : ∀ i ∈ rs, 0 < i) (room : 2*rs.sum < U.card) :
    Function.Injective (coloredMap (choices (paint κ U) rs) (choices (paint κ U) (rs.map (·+1)))) := by
  let S := choices (paint κ U) rs
  let T := choices (paint κ U) (rs.map (·+1))
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro f h
  change coloredMap S T f = 0 at h
  ext q
  obtain ⟨u,law,siz,bq⟩ := choices_lift κ U rs q.val q.property
  have z := cascade_rank rs hp U room (fun s => extend S f (bags κ s)) (by
    intro s slaw ss
    have tgt : bags κ s ∈ T := by
      simpa [T,ss] using lawful_choices κ U s slaw
    have null := congrFun h ⟨_,tgt⟩
    change lower (bags κ s).toList (extend S f) = 0 at null
    have perm : (bags κ s).toList.Perm (s.map (paint κ)) :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
    rw [lower_perm perm,lower_eq_cascade] at null
    exact null) u law siz
  rw [bq] at z
  simpa [extend,q.property] using z

theorem colored_shape_comparison (μ : Row) (rs : List ℕ) (hp : ∀ i ∈ rs, 0 < i)
    (room : 2*rs.sum < μ.card) :
    (choices μ rs).card ≤ (choices μ (rs.map (·+1))).card := by
  let κ := μ.toList.get
  let U : Finset (Fin μ.toList.length) := univ
  have eq : paint κ U = μ := by
    change univ.val.map μ.toList.get = μ
    rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have card : U.card = μ.card := by simp [U]
  have inj := colored_injective κ U rs hp (card.symm ▸ room)
  rw [eq] at inj
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end Minority

namespace Minority
open Finset
def shape (q : Bags) : Multiset ℕ := q.map Multiset.card
theorem mass (q : Bags) : (shape q).sum = q.sum.card := by
  induction q using Multiset.induction_on with
  | empty => simp [shape]
  | cons x q ih => simpa [shape] using ih

theorem sum_ge_row (q : Bags) {B : Row} (h : B ∈ q) : B ≤ q.sum := by
  rw [← Multiset.cons_erase h,Multiset.sum_cons]
  exact le_add_of_nonneg_right (by simp)

theorem positive_count (q : Bags) (pos : 0 ∉ q) : q.card ≤ q.sum.card := by
  induction q using Multiset.induction_on with
  | empty => simp
  | cons b q ih =>
    obtain ⟨nb,nq⟩ := not_or.mp (by simpa only [Multiset.mem_cons] using pos)
    have c : 0 < b.card := Multiset.card_pos.mpr (Ne.symm nb)
    have h := ih nq
    simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.card_add]
    omega

def bagPool (μ : Row) (k : ℕ) : Finset Bags := (k • μ.powerset).powerset.toFinset

theorem in_bagPool (μ : Row) (k : ℕ) (q : Bags) (h : q.card ≤ k) (sub : q.sum ≤ μ) :
    q ∈ bagPool μ k := by
  simp only [bagPool,Multiset.mem_toFinset,Multiset.mem_powerset]
  apply Multiset.le_iff_count.mpr
  intro B
  rw [Multiset.count_nsmul]
  by_cases bq : B ∈ q
  · have bp : B ∈ μ.powerset := Multiset.mem_powerset.mpr ((sum_ge_row q bq).trans sub)
    have count := Multiset.count_pos.mpr bp
    have le := Multiset.count_le_card B q
    simpa using le.trans (h.trans (Nat.le_mul_of_pos_right k count))
  · simp [Multiset.count_eq_zero.mpr bq]

def parts (μ : Row) : Finset Bags :=
  (bagPool μ μ.card).filter fun q => q.sum = μ ∧ 0 ∉ q

@[simp] theorem mem_parts {μ : Row} {q : Bags} :
    q ∈ parts μ ↔ q.sum = μ ∧ 0 ∉ q := by
  rw [parts,mem_filter,and_iff_right_iff_imp]
  rintro ⟨rfl,pos⟩
  exact in_bagPool _ _ _ (positive_count q pos) le_rfl

def biggest (q : Bags) := (shape q).toFinset.sup id

theorem le_biggest {q : Bags} {B : Row} (hb : B ∈ q) : B.card ≤ biggest q :=
  Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hb))

theorem biggest_le {q : Bags} {b : ℕ} : biggest q ≤ b ↔ ∀ B ∈ q, Multiset.card B ≤ b := by
  simp [biggest,shape]

theorem pick_big {q : Bags} (pos : 0 < biggest q) : ∃ B ∈ q, Multiset.card B = biggest q := by
  classical
  have ne : (shape q).toFinset.Nonempty := by
    by_contra hyp
    rw [Finset.not_nonempty_iff_eq_empty] at hyp
    simp [biggest,hyp] at pos
  have hmem : biggest q ∈ (shape q).toFinset := by
    rw [biggest,← Finset.sup'_eq_sup ne,← Finset.max'_eq_sup']
    exact Finset.max'_mem _ _
  exact Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)

def window (μ : Row) (k b : ℕ) := (parts μ).filter fun q => q.card ≤ k ∧ biggest q ≤ b

noncomputable def move (μ : Row) (rs : List ℕ) (q : Bags) : Bags := by
  classical
  let S := choices μ rs
  let T := choices μ (rs.map (·+1))
  exact if h : Nonempty (S ↪ T) then
    if hq : q ∈ S then ((Classical.choice h) ⟨q,hq⟩).val else 0 else 0

theorem move_spec (μ : Row) (rs : List ℕ) (hp : ∀ i ∈ rs, 0 < i) (room : 2*rs.sum < μ.card) :
    (∀ q ∈ choices μ rs, move μ rs q ∈ choices μ (rs.map (·+1))) ∧
    Set.InjOn (move μ rs) (choices μ rs : Set Bags) := by
  classical
  let S := choices μ rs
  let T := choices μ (rs.map (·+1))
  have h : Nonempty (S ↪ T) := Function.Embedding.nonempty_of_card_le
    (by simpa [S,T] using colored_shape_comparison μ rs hp room)
  dsimp [S,T] at h
  constructor
  · intro q hq
    simpa only [move,dif_pos h,dif_pos hq] using ((Classical.choice h) ⟨q,hq⟩).property
  · intro q hq v hv eq
    change q ∈ S at hq
    change v ∈ S at hv
    dsimp [S] at hq hv
    simp only [move,dif_pos h,dif_pos hq,dif_pos hv] at eq
    exact congrArg Subtype.val ((Classical.choice h).injective (Subtype.ext eq))

noncomputable def upgrade (μ : Row) (q : Bags) : Bags := move μ (shape q).toList q

def good (μ : Row) (q : Bags) : Prop := q.sum ≤ μ ∧ 0 ∉ q ∧ 2*q.sum.card < μ.card

theorem can_move (μ : Row) (q : Bags) (hq : good μ q) :
    upgrade μ q ∈ choices μ ((shape q).toList.map (·+1)) ∧
    Set.InjOn (move μ (shape q).toList) (choices μ (shape q).toList : Set Bags) := by
  have pos : ∀ i ∈ (shape q).toList, 0 < i := by
    intro i hi
    obtain ⟨b,bq,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hi)
    exact Multiset.card_pos.mpr (fun z => hq.2.1 (z ▸ bq))
  have room : 2*(shape q).toList.sum < μ.card := by
    simpa [← Multiset.sum_coe,mass] using hq.2.2
  have m := move_spec μ (shape q).toList pos room
  exact ⟨m.1 _ ((mem_choices ..).mpr ⟨hq.1,Multiset.coe_toList _ |>.symm⟩),m.2⟩

theorem upgrade_facts {μ : Row} {q : Bags} (hq : good μ q) :
    (upgrade μ q).sum ≤ μ ∧ shape (upgrade μ q) = (shape q).map (·+1) := by
  have h := (mem_choices ..).mp (can_move μ q hq).1
  exact ⟨h.1,by simpa only [shape,← Multiset.map_coe,Multiset.coe_toList] using h.2⟩

theorem upgrade_inj {μ : Row} {q v : Bags} (hq : good μ q) (hv : good μ v)
    (eq : upgrade μ q = upgrade μ v) : q = v := by
  have sh := (upgrade_facts hq).2.symm.trans ((congrArg shape eq).trans (upgrade_facts hv).2)
  have sn := Multiset.map_injective (f := fun x : ℕ => x+1) Nat.succ_injective sh
  have qs : q ∈ choices μ (shape q).toList :=
    (mem_choices ..).mpr ⟨hq.1,(Multiset.coe_toList _).symm⟩
  have vs : v ∈ choices μ (shape q).toList := (mem_choices ..).mpr ⟨hv.1,by rw [Multiset.coe_toList,sn]; rfl⟩
  unfold upgrade at eq
  rw [← sn] at eq
  exact (can_move μ q hq).2 qs vs eq

end Minority

namespace Minority
open Finset

def singles (v : Row) : Bags := v.map (fun x => {x})
@[simp] theorem singles_sum (v : Row) : (singles v).sum = v := by
  induction v using Multiset.induction_on with
  | empty => simp [singles]
  | cons x v ih => simp [singles] at *

def finish (μ : Row) (v : Bags) := v + singles (μ-v.sum)

theorem upSize {μ : Row} {q : Bags} (h : good μ q) :
    (upgrade μ q).card = q.card ∧
    (upgrade μ q).sum.card = q.sum.card + q.card ∧
    (∀ B ∈ upgrade μ q, 1 < Multiset.card B) := by
  have sh := (upgrade_facts h).2
  have c := congrArg Multiset.card sh
  have s := congrArg Multiset.sum sh
  have plus (x : Multiset ℕ) : (x.map (·+1)).sum = x.sum+x.card := by
    induction x using Multiset.induction_on with
    | empty => simp
    | cons i x ih => simp [ih]; omega
  rw [plus,mass,mass] at s
  refine ⟨by simpa [shape] using c,by simpa [shape] using s,?_⟩
  intro B hb
  have key : B.card ∈ shape (upgrade μ q) := Multiset.mem_map_of_mem _ hb
  rw [sh] at key
  obtain ⟨i,hi,ei⟩ := Multiset.mem_map.mp key
  obtain ⟨C,hc,rfl⟩ := Multiset.mem_map.mp hi
  have p := Multiset.card_pos.mpr (show C ≠ 0 from fun z => h.2.1 (z ▸ hc))
  change C.card+1 = B.card at ei
  omega

theorem finished (μ : Row) (q : Bags) (hq : good μ q) :
    finish μ (upgrade μ q) ∈ parts μ ∧
    (finish μ (upgrade μ q)).card = μ.card - q.sum.card ∧
    (finish μ (upgrade μ q)).filter (fun B => 1 < B.card) = upgrade μ q := by
  let v := upgrade μ q
  have le : v.sum ≤ μ := (upgrade_facts hq).1
  obtain ⟨c,mass',large⟩ := upSize hq
  change v.card = q.card at c
  change v.sum.card = _ at mass'
  change ∀ B ∈ v, 1 < Multiset.card B at large
  have nonzero : (0 : Row) ∉ v := fun hv => by simpa using large 0 hv
  have recover : (finish μ v).filter (fun B => 1 < B.card) = v := by
    have fv := Multiset.filter_eq_self.mpr large
    have fs : (singles (μ-v.sum)).filter (fun B => 1 < B.card) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro b hb
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
      simp
    rw [finish,Multiset.filter_add,fv,fs,add_zero]
  refine ⟨mem_parts.mpr ⟨?_,?_⟩,?_,recover⟩
  · change (v + singles (μ-v.sum)).sum = μ
    rw [Multiset.sum_add,singles_sum,add_comm,tsub_add_cancel_of_le le]
  · change 0 ∉ v + singles (μ-v.sum)
    simp [singles,nonzero]
  · change (v + singles (μ-v.sum)).card = μ.card - q.sum.card
    simp only [Multiset.card_add,singles,Multiset.card_map,Multiset.card_sub le]
    have bound := Multiset.card_le_card le
    omega

noncomputable def lead (q : Bags) : Row := if h : 0 < biggest q then
  Classical.choose (pick_big h) else 0

theorem lead_data {q : Bags} (hq : 0 < biggest q) :
    lead q ∈ q ∧ (lead q).card = biggest q := by simpa [lead,hq] using Classical.choose_spec (pick_big hq)

def small (q : Bags) (B : Row) := q.erase B

theorem rest_good {μ : Row} {q : Bags} (h : q ∈ parts μ) (pos : 0 < biggest q)
    (deep : μ.card < 2*biggest q) :
    good μ (q.erase (lead q)) ∧ μ.card - (q.erase (lead q)).sum.card = biggest q ∧
    lead q = μ - (q.erase (lead q)).sum := by
  obtain ⟨tot,non⟩ := mem_parts.mp h
  obtain ⟨lb,sz⟩ := lead_data pos
  have eq := congrArg Multiset.sum (Multiset.cons_erase lb)
  rw [Multiset.sum_cons,tot] at eq
  have c := congrArg Multiset.card eq
  rw [Multiset.card_add,sz] at c
  refine ⟨⟨?_,?_,by omega⟩,by omega,?_⟩
  · rw [← eq]
    exact le_add_of_nonneg_left (by simp)
  · exact fun hz => non (Multiset.mem_of_le (Multiset.erase_le ..) hz)
  · rw [← eq,add_tsub_cancel_right]

def lens (μ : Row) (n m : ℕ) := (parts μ).filter fun q => n < q.card ∧ q.card ≤ m
def maxima (μ : Row) (n m : ℕ) := (parts μ).filter fun q => n < biggest q ∧ biggest q ≤ m

noncomputable def shellMap (μ : Row) (q : Bags) := finish μ (upgrade μ (q.erase (lead q)))

theorem shell_comparison (μ : Row) (n m : ℕ) (bound : μ.card ≤ 2*n+1) :
    (maxima μ n m).card ≤ (lens μ n m).card := by
  classical
  have data (q : Bags) (e : q ∈ maxima μ n m) :
      good μ (q.erase (lead q)) ∧ shellMap μ q ∈ lens μ n m ∧
      (shellMap μ q).filter (fun B => 1 < B.card) = upgrade μ (q.erase (lead q)) ∧
      lead q = μ-(q.erase (lead q)).sum := by
    obtain ⟨pq,nl,lm⟩ := mem_filter.mp e
    obtain ⟨g,sz,recover⟩ := rest_good pq (by omega) (by omega)
    obtain ⟨pfin,cfin,ufin⟩ := finished μ _ g
    exact ⟨g,mem_filter.mpr ⟨pfin,by rw [shellMap,cfin,sz]; exact ⟨nl,lm⟩⟩,ufin,recover⟩
  apply card_le_card_of_injOn (shellMap μ) (fun q hq => (data q hq).2.1)
  intro q hq v hv eq
  obtain ⟨gq,_,rq,lq⟩ := data q hq
  obtain ⟨gv,_,rv,lv⟩ := data v hv
  have u := upgrade_inj gq gv (rq.symm.trans ((congrArg _ eq).trans rv))
  have b : lead q = lead v := by rw [lq,lv,u]
  have hq' := (mem_filter.mp hq).2.1
  have hv' := (mem_filter.mp hv).2.1
  exact (Multiset.cons_erase (lead_data (q:=q) (by omega)).1).symm.trans
    ((congrArg₂ Multiset.cons b u).trans (Multiset.cons_erase (lead_data (q:=v) (by omega)).1))

end Minority

namespace Minority
open Finset

theorem hooks_fit {μ : Row} {q : Bags} (h : q ∈ parts μ) :
    q.card + biggest q ≤ μ.card + 1 := by
  obtain ⟨tot,pos⟩ := mem_parts.mp h
  by_cases z : biggest q = 0
  · have c := positive_count q pos; rw [tot] at c; omega
  obtain ⟨B,mem,sz⟩ := pick_big (q:=q) (Nat.pos_of_ne_zero z)
  have es := Multiset.cons_erase mem
  have n := congrArg Multiset.card es
  have m := congrArg (fun v : Bags => v.sum.card) es
  simp only [Multiset.card_cons] at n
  simp only [Multiset.sum_cons,Multiset.card_add,tot,sz] at m
  have c := positive_count (q.erase B) (fun hz => pos (Multiset.mem_of_le (Multiset.erase_le ..) hz))
  omega

theorem window_from_shells (μ : Row) (n m : ℕ) (lt : n < m) (bound : μ.card ≤ n+m)
    (bs : (maxima μ n m).card ≤ (lens μ n m).card) :
    (window μ n m).card ≤ (window μ m n).card := by
  classical
  have eq : (window μ n m).card + (lens μ n m).card =
      (window μ m n).card + (maxima μ n m).card := by
    have cs (p : Bags → Prop) [DecidablePred p] : ((parts μ).filter p).card = ∑ x ∈ parts μ, if p x then 1 else 0 := (Finset.sum_boole (R:=ℕ) p _).symm
    simp only [window,lens,maxima,cs,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    have h := hooks_fit hq
    split_ifs <;> omega
  omega

theorem window_comparison (μ : Row) (n m : ℕ) (lt : n < m) (bound : μ.card ≤ 2*n+1) :
    (window μ n m).card ≤ (window μ m n).card :=
  window_from_shells μ n m lt (by omega) (shell_comparison μ n m bound)

end Minority

namespace Minority
open Finset OMA.S_mo_295408

theorem bags_sum {α : Type*} [DecidableEq α] (κ : α → ℕ) (s : List (Finset α))
    (dis : s.Pairwise Disjoint) : (bags κ s).sum = paint κ (cover s) := by
  induction s with
  | nil => simp [bags,cover,paint]
  | cons B s ih =>
    obtain ⟨ds,p⟩ := List.pairwise_cons.mp dis
    have d : Disjoint B (cover s) := by
      rw [disjoint_left]; intro i ib is
      obtain ⟨C,cs,ic⟩ := (mem_cover s).mp is
      exact disjoint_left.mp (ds C cs) ib ic
    change paint κ B + (bags κ s).sum = paint κ (B ∪ cover s)
    rw [ih p,paint,paint,paint,← Finset.disjUnion_eq_union _ _ d, Finset.disjUnion_val,Multiset.map_add]

theorem paint_sum {α : Type*} [DecidableEq α] (κ : α → ℕ) (S : Finset α) :
    paint κ S = ∑ i ∈ S, ({κ i} : Row) := by
  rw [sum_eq_multiset_sum,paint,← Multiset.sum_map_singleton (S.val.map κ),Multiset.map_map]; rfl

theorem part_total (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) :
    (univ.val.map (partAt xs f)).sum = (↑xs : Row) := by
  change ∑ j : Fin k, partAt xs f j = _
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f)
    (fun _ _ => mem_univ _) (fun i => ({xs.get i} : Row))
  calc
    _ = ∑ j : Fin k, ∑ i ∈ univ.filter (fun i => f i = j), ({xs.get i} : Row) := by
      apply sum_congr rfl; intro j _
      exact paint_sum _ _
    _ = ∑ i, ({xs.get i} : Row) := h
    _ = paint xs.get univ := (paint_sum _ _).symm
    _ = ↑xs := by unfold paint; rw [Fin.univ_val_map,List.ofFn_get]

theorem choices_assign (xs : List ℕ) (s : List (Finset (Fin xs.length)))
    (law : Lawful univ s) (full : (bags xs.get s).sum = (↑xs : Row)) :
    ∃ f : Fin xs.length → Fin s.length, univ.val.map (partAt xs f) = bags xs.get s := by
  classical
  have hc := congrArg Multiset.card ((bags_sum xs.get s law.2).symm.trans full)
  have card : (cover s).card = Fintype.card (Fin xs.length) := by simpa [paint] using hc
  have all := Finset.eq_univ_of_card (s:=cover s) card
  have found (i : Fin xs.length) : ∃ j : Fin s.length, i ∈ s.get j := by
    have mem : i ∈ cover s := by rw [all]; exact mem_univ _
    obtain ⟨B,hB,ib⟩ := (mem_cover s).mp mem
    obtain ⟨j,hj⟩ := List.get_of_mem hB
    exact ⟨j,hj.symm ▸ ib⟩
  choose f hf using found
  have unique (i : Fin xs.length) (j : Fin s.length) (h : i ∈ s.get j) : f i = j := by
    rcases lt_trichotomy (f i) j with a | a | a
    · exact False.elim (disjoint_left.mp ((List.pairwise_iff_get.mp law.2) _ _ a) (hf i) h)
    · exact a
    · exact False.elim (disjoint_left.mp ((List.pairwise_iff_get.mp law.2) _ _ a) h (hf i))
  have fib (j : Fin s.length) : partAt xs f j = paint xs.get (s.get j) := by
    have e : univ.filter (fun i => f i = j) = s.get j := by
      ext i; simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => h ▸ hf i,unique i j⟩
    unfold partAt paint; rw [e]
  refine ⟨f,?_⟩
  rw [show partAt xs f = paint xs.get ∘ s.get from funext fib,← Multiset.map_map,
    Fin.univ_val_map,List.ofFn_get]; rfl

theorem equal_iff (xs : List ℕ) (k b : ℕ) (q : Bags) :
    q ∈ equalPartitions xs k b ↔
    q.sum = (↑xs : Row) ∧ q.card = k ∧ ∀ B ∈ q, Multiset.card B = b := by
  classical
  simp only [equalPartitions,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨part_total xs f,by simp,?_⟩
    intro B hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact hf _
  · rintro ⟨total,num,all⟩
    let U : Finset (Fin xs.length) := univ
    have pU : paint xs.get U = (↑xs : Row) := by
      unfold paint U; rw [Fin.univ_val_map,List.ofFn_get]
    have mc : q.map Multiset.card = q.map (fun _ => b) := Multiset.map_congr rfl all
    have choice : q ∈ choices (paint xs.get U) (List.replicate k b) :=
      (mem_choices ..).mpr ⟨pU ▸ total.le,by simp [mc,num,Multiset.coe_replicate]⟩
    obtain ⟨s,law,sz,eq⟩ := choices_lift xs.get U _ q choice
    have len : s.length = k := by simpa using congrArg List.length sz
    clear num
    subst k
    obtain ⟨f,hf⟩ := choices_assign xs s law (by rw [eq,total])
    refine ⟨f,?_,hf.trans eq⟩
    intro j
    apply all _
    rw [← eq,← hf]
    exact Multiset.mem_map_of_mem _ (show j ∈ (univ : Finset (Fin s.length)).val by exact Finset.mem_val.mpr (mem_univ _))

end Minority

namespace Minority
open Finset OMA.S_mo_295408

def withoutColor {α : Type*} [DecidableEq α] (c : α) (v : Multiset α) := v.filter (· ≠ c)
def pad {α : Type*} (c : α) (n : ℕ) (v : Multiset α) := v + Multiset.replicate (n-v.card) c

@[simp] theorem not_withoutColor {α : Type*} [DecidableEq α] (c : α) (v : Multiset α) : c ∉ withoutColor c v := by
  simp [withoutColor]

theorem pad_withoutColor {α : Type*} [DecidableEq α] (c : α) (v : Multiset α) :
    pad c v.card (withoutColor c v) = v := by
  have eq := Multiset.filter_add_not (fun x => x ≠ c) v
  simp only [not_not, Multiset.filter_eq'] at eq
  have sizes := congrArg Multiset.card eq
  simp only [Multiset.card_add,Multiset.card_replicate] at sizes
  have sub : v.card-(withoutColor c v).card = v.count c := by unfold withoutColor; omega
  unfold pad
  rw [sub]; exact eq

theorem withoutColor_pad {α : Type*} [DecidableEq α] (c : α) (n : ℕ) (v : Multiset α) (none : c ∉ v) :
    withoutColor c (pad c n v) = v := by
  have f : v.filter (· ≠ c) = v := Multiset.filter_eq_self.mpr (fun x hx e => none (e ▸ hx))
  simp [withoutColor,pad,Multiset.filter_add,f]
  exact fun a ha => Multiset.eq_of_mem_replicate ha

theorem card_pad {α : Type*} (c : α) (n : ℕ) (v : Multiset α) (h : v.card ≤ n) :
    (pad c n v).card = n := by simp [pad]; omega

def strip (c : ℕ) (q : Bags) : Bags := withoutColor 0 (q.map (withoutColor c))
def restore (c k b : ℕ) (v : Bags) : Bags := (pad (0 : Row) k v).map (pad c b)

theorem strip_sum (c : ℕ) (q : Bags) : (strip c q).sum = withoutColor c q.sum := by
  have erase_zeros (v : Bags) : (withoutColor (0:Row) v).sum = v.sum := by
    induction v using Multiset.induction_on with
    | empty => rfl
    | cons B v ih =>
      by_cases eq : B = 0 <;> simp only [withoutColor,Multiset.filter_cons,eq,ne_eq,not_true_eq_false,ite_false,not_false_eq_true,ite_true,Multiset.sum_cons,zero_add] at * <;> simp_all
  rw [strip,erase_zeros]
  induction q using Multiset.induction_on with
  | empty => simp [withoutColor]
  | cons B q ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih]; exact (Multiset.filter_add _ _ _).symm

theorem strip_member {q : Bags} {c : ℕ} {B : Row} (h : B ∈ strip c q) :
    ∃ X ∈ q, withoutColor c X = B := Multiset.mem_map.mp (Multiset.mem_filter.mp h).1

theorem restore_strip (c k b : ℕ) (q : Bags) (num : q.card=k) (sz : ∀ B ∈ q, Multiset.card B = b) :
    restore c k b (strip c q) = q := by
  have ct : (q.map (withoutColor c)).card = k := by simpa using num
  have h : pad (0:Row) k (strip c q) = q.map (withoutColor c) := ct ▸ pad_withoutColor 0 (q.map (withoutColor c))
  rw [restore,h,Multiset.map_map]
  calc
    _ = q.map id := Multiset.map_congr rfl (fun B hb => by
      change pad c b (withoutColor c B) = B
      rw [← sz B hb,pad_withoutColor])
    _ = q := Multiset.map_id _

theorem strip_restore {μ : Row} {c k b : ℕ} {v : Bags} (h : v ∈ window μ k b) (no : c ∉ μ) :
    strip c (restore c k b v) = v := by
  have hv := (mem_parts.mp (mem_filter.mp h).1)
  have clear (X : Row) (hx : X ∈ pad (0:Row) k v) : c ∉ X := by
    rcases Multiset.mem_add.mp hx with g|g
    · have le := sum_ge_row v g
      rw [hv.1] at le
      exact fun cc => no (Multiset.mem_of_le le cc)
    · obtain rfl := Multiset.eq_of_mem_replicate g
      simp
  have carrier : (restore c k b v).map (withoutColor c) = pad (0:Row) k v := by
    rw [restore,Multiset.map_map]
    calc
      _ = (pad (0:Row) k v).map id := Multiset.map_congr rfl (fun X hx => withoutColor_pad c b X (clear X hx))
      _ = _ := Multiset.map_id _
  rw [strip,carrier,withoutColor_pad _ _ _ hv.2]

theorem filled_sizes {μ : Row} {c k b : ℕ} {v : Bags} (h : v ∈ window μ k b) :
    (restore c k b v).card = k ∧ ∀ B ∈ restore c k b v, Multiset.card B = b := by
  obtain ⟨_,num,sz⟩ := mem_filter.mp h
  constructor
  · rw [restore,Multiset.card_map,card_pad _ _ _ num]
  · intro B hb
    obtain ⟨X,hx,rfl⟩ := Multiset.mem_map.mp hb
    rw [card_pad]
    rcases Multiset.mem_add.mp hx with g|g
    · exact biggest_le.mp sz X g
    · rw [Multiset.eq_of_mem_replicate g]; simp

theorem strip_window (xs : List ℕ) (c k b : ℕ) {q : Bags} (h : q ∈ equalPartitions xs k b) :
    strip c q ∈ window (withoutColor c (↑xs : Row)) k b := by
  obtain ⟨tot,num,sz⟩ := (equal_iff ..).mp h
  refine mem_filter.mpr ⟨mem_parts.mpr ⟨by rw [strip_sum,tot],not_withoutColor 0 _⟩,?_,biggest_le.mpr ?_⟩
  · have le := Multiset.card_le_card (Multiset.filter_le (· ≠ (0:Row)) (q.map (withoutColor c)))
    simpa [strip,withoutColor,num] using le
  · intro B hb
    obtain ⟨X,hx,rfl⟩ := strip_member hb
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (sz X hx).le

theorem restore_partition (xs : List ℕ) (c k b : ℕ) (length : xs.length=k*b) {v : Bags}
    (h : v ∈ window (withoutColor c (↑xs : Row)) k b) : restore c k b v ∈ equalPartitions xs k b := by
  obtain ⟨num,sz⟩ := filled_sizes (c:=c) h
  let q := restore c k b v
  have rowmass : q.sum.card = (↑xs : Row).card := by
    have e : q.map Multiset.card = q.map (fun _ => b) := Multiset.map_congr rfl sz
    change q.card = k at num
    rw [← mass,shape,e]
    simpa [num] using length.symm
  have same : withoutColor c q.sum = withoutColor c (↑xs : Row) := by
    rw [← strip_sum,show strip c q = v from strip_restore h (not_withoutColor c _)]
    exact (mem_parts.mp (mem_filter.mp h).1).1
  have tot : q.sum = (↑xs : Row) := by
    rw [← pad_withoutColor c q.sum,rowmass,same,pad_withoutColor]
  exact (equal_iff ..).mpr ⟨tot,num,sz⟩

theorem padding_count (xs : List ℕ) (c k b : ℕ) (length : xs.length=k*b) :
    countPartitions xs k b = (window (withoutColor c (↑xs : Row)) k b).card := by
  classical
  apply Finset.card_bij' (fun q _ => strip c q) (fun v _ => restore c k b v)
  · exact fun _ h => strip_window xs c k b h
  · exact fun _ h => restore_partition xs c k b length h
  · intro q h
    obtain ⟨_,num,sz⟩ := (equal_iff ..).mp h
    exact restore_strip c k b q num sz
  · exact fun _ h => strip_restore h (not_withoutColor c _)

/-- The original weak Foulkes comparison, with unrestricted alphabet and
arbitrary smaller block count, in the boundary range of minority mass. -/
theorem dominant_comparison (xs : List ℕ) (c n m : ℕ) (lt : n < m) (length : xs.length=n*m)
    (bound : (withoutColor c (↑xs : Row)).card ≤ 2*n+1) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  rw [padding_count xs c n m length,padding_count xs c m n (length.trans (Nat.mul_comm ..))]
  exact window_comparison _ n m lt bound

end Minority

namespace Minority.Stable
open Finset Minority

abbrev Alg (n : ℕ) := AddMonoidAlgebra ℚ (Fin n → Row)

noncomputable def atom {n : ℕ} (i : Fin n) (b : Row) : Alg n :=
  AddMonoidAlgebra.single (Pi.single i b) 1

theorem atom_add {n : ℕ} (i : Fin n) (a b : Row) : atom i (a+b) = atom i a * atom i b := by
  simp [atom,AddMonoidAlgebra.single_mul_single,Pi.single_add]

noncomputable def power {n : ℕ} (S : Finset (Fin n)) (b : Row) : Alg n :=
  ∑ i ∈ S, atom i b

noncomputable def orbit {n : ℕ} (S : Finset (Fin n)) : List Row → Alg n
  | [] => 1
  | b :: bs => ∑ i ∈ S, atom i b * orbit (S.erase i) bs

def merges (a : Row) : List Row → List (List Row)
  | [] => []
  | b :: bs => ((a+b)::bs) :: (merges a bs).map (b::·)

@[simp] theorem merges_length (a : Row) (bs : List Row) : (merges a bs).length = bs.length := by
  induction bs <;> simp [merges, *]

theorem merge_items (a : Row) (bs w : List Row) (m : w ∈ merges a bs) :
    w.length = bs.length ∧ w.sum = a+bs.sum ∧
    (0 ∉ bs → 0 ∉ w) := by
  induction bs generalizing w with
  | nil => simp [merges] at m
  | cons b bs ih =>
    simp only [merges,List.mem_cons,List.mem_map] at m
    rcases m with rfl|⟨v,hv,rfl⟩
    · simp [add_assoc]
      intro nb nz
      refine ⟨?_,nz⟩
      intro e
      have h := congrArg Multiset.card e
      simp only [Multiset.card_add,Multiset.card_zero] at h
      exact nb (Multiset.card_eq_zero.mp (by omega)).symm
    · obtain ⟨l,s,p⟩ := ih v hv
      simp [l,s,add_left_comm]; grind

theorem sum_list_comm {α β R : Type*} [AddCommMonoid R] (v : List α) (S : Finset β)
    (g : α → β → R) :
    (v.map (fun a => ∑ b ∈ S, g a b)).sum = ∑ b ∈ S, (v.map (fun a => g a b)).sum := by
  induction v with
  | nil => simp
  | cons x v ih => simp [ih,sum_add_distrib]

/-- Separate the new row index according as it collides with a previous one. -/
theorem power_orbit {n : ℕ} (S : Finset (Fin n)) (a : Row) (bs : List Row) :
    power S a * orbit S bs =
      orbit S (bs++[a]) + ((merges a bs).map (orbit S)).sum := by
  induction bs generalizing S with
  | nil => simp [orbit,power,merges]
  | cons b bs ih =>
    simp only [orbit,List.cons_append,merges,List.map_cons,List.map_map,List.sum_cons]
    have cm :
        (List.map ((orbit S) ∘ (b :: ·)) (merges a bs)).sum =
          ∑ i ∈ S, atom i b * ((merges a bs).map (orbit (S.erase i))).sum := by
      change (List.map (fun v => ∑ i ∈ S, atom i b * orbit (S.erase i) v) _).sum = _
      rw [sum_list_comm]
      apply sum_congr rfl; intro i hi
      simp [List.sum_map_mul_left]
    rw [cm,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have split : power S a = atom i a + power (S.erase i) a := by
      unfold power; rw [add_comm,sum_erase_add _ _ hi]
    rw [split,atom_add]
    linear_combination (norm := ring) atom i b * ih (S.erase i)

theorem orbit_too_long {n : ℕ} (S : Finset (Fin n)) (bs : List Row) (h : S.card < bs.length) :
    orbit S bs = 0 := by
  induction bs generalizing S with
  | nil => simp at h
  | cons b bs ih =>
    rw [orbit]
    apply sum_eq_zero
    intro i hi
    rw [ih (S.erase i) (by rw [card_erase_of_mem hi]; simp at h; have := card_pos.mpr ⟨i,hi⟩; omega),mul_zero]

theorem orbit_one {n : ℕ} (S : Finset (Fin n)) (b : Row) : orbit S [b] = power S b := by
  simp [orbit,power]

end Minority.Stable

namespace Minority.Stable
open Finset Minority

def columns (n : ℕ) (μ : Row) := (parts μ).filter (fun q => biggest q ≤ n)

noncomputable def productPower (n : ℕ) (q : Bags) : Alg n := (q.map (power univ)).prod

noncomputable def grade (n : ℕ) (μ : Row) : Submodule ℚ (Alg n) :=
  Submodule.span ℚ (productPower n '' (columns n μ : Set Bags))

theorem generator {n : ℕ} {μ : Row} {q : Bags} (hq : q ∈ columns n μ) :
    productPower n q ∈ grade n μ := Submodule.subset_span ⟨q,hq,rfl⟩

theorem grade_one (n : ℕ) : (1 : Alg n) ∈ grade n 0 := by
  have h : (0 : Bags) ∈ columns n 0 := by simp [columns,biggest,shape]
  simpa [productPower] using generator h

theorem grade_atom {n : ℕ} {b : Row} (nz : b ≠ 0) (small : b.card ≤ n) :
    power (univ : Finset (Fin n)) b ∈ grade n b := by
  have h : ({b} : Bags) ∈ columns n b := by
    apply mem_filter.mpr
    exact ⟨mem_parts.mpr ⟨by simp,by simpa [eq_comm] using nz⟩,biggest_le.mpr (by simpa using small)⟩
  simpa [productPower] using generator h

theorem grade_mul {n : ℕ} {a b : Row} {x y : Alg n} (hx : x ∈ grade n a)
    (hy : y ∈ grade n b) : x*y ∈ grade n (a+b) := by
  have base (u v : Bags) (hu : u ∈ columns n a) (hv : v ∈ columns n b) :
      productPower n u * productPower n v ∈ grade n (a+b) := by
    obtain ⟨pu,cu⟩ := mem_filter.mp hu
    obtain ⟨pv,cv⟩ := mem_filter.mp hv
    obtain ⟨eu,nu⟩ := mem_parts.mp pu
    obtain ⟨ev,nv⟩ := mem_parts.mp pv
    have ok : u+v ∈ columns n (a+b) := by
      refine mem_filter.mpr ⟨mem_parts.mpr ⟨by simp [eu,ev],by simp [nu,nv]⟩,biggest_le.mpr ?_⟩
      intro C hc
      exact (Multiset.mem_add.mp hc).elim (biggest_le.mp cu C) (biggest_le.mp cv C)
    simpa [productPower,Multiset.map_add,Multiset.prod_add] using generator ok
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨v,hv,rfl⟩ := hy; exact base u v hu hv
    | zero => simp
    | add x y _ _ ih jh => simpa [mul_add] using (grade n (a+b)).add_mem ih jh
    | smul z y _ ih => simpa [mul_smul_comm] using (grade n (a+b)).smul_mem z ih
  | zero => simp
  | add x y _ _ ih jh => simpa [add_mul] using (grade n (a+b)).add_mem ih jh
  | smul z y _ ih => simpa [smul_mul_assoc] using (grade n (a+b)).smul_mem z ih

def coeff : ℕ → ℚ
  | 0 => 1
  | i+1 => -(i+1:ℚ)*coeff i

theorem coeff_ne (i : ℕ) : coeff i ≠ 0 := by
  induction i with
  | zero => simp [coeff]
  | succ i ih =>
    rw [coeff]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih

theorem quotient_zero {n : ℕ} {μ : Row} {x : Alg n} :
    (grade n μ).mkQ x = 0 ↔ x ∈ grade n μ :=
  Submodule.Quotient.mk_eq_zero _

theorem list_positive (l : List Row) (ne : l ≠ []) (pos : 0 ∉ l) : 0 < l.sum.card := by
  cases l with
  | nil => contradiction
  | cons x l =>
    have nx : x ≠ 0 := fun z => pos (z ▸ List.mem_cons_self)
    have h := Multiset.card_pos.mpr nx
    simp only [List.sum_cons,Multiset.card_add]; omega

/-- Modulo products of smaller positive degrees, an injective-index
orbit sum has leading coefficient (-1)^(k-1) (k-1)!. -/
theorem top_term {n : ℕ} (μ : Row)
    (lower : ∀ v : Row, v.card < μ.card →
      (v ≠ 0 → power (univ : Finset (Fin n)) v ∈ grade n v) ∧
      ∀ l : List Row, l.sum=v → 0 ∉ l → orbit univ l ∈ grade n v)
    (k : ℕ) (l : List Row) (size : l.length = k+1) (total : l.sum = μ) (pos : 0 ∉ l) :
    (grade n μ).mkQ (orbit univ l) = coeff k • (grade n μ).mkQ (power univ μ) := by
  let φ := (grade n μ).mkQ
  induction k generalizing l with
  | zero =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp size
    simp [orbit_one,coeff] at total ⊢
    rw [total]
  | succ k ih =>
    obtain hnil|⟨r,b,rfl⟩ := l.eq_nil_or_concat'
    · simp [hnil] at size
    have len : r.length = k+1 := by simpa using size
    have rr : r ≠ [] := by intro h; simp [h] at len
    have pr : 0 ∉ r := fun h => pos (List.mem_append_left _ h)
    have pb : b ≠ 0 := by intro e; subst b; simp at pos
    have mass : r.sum+b = μ := by simpa using total
    have mr := congrArg Multiset.card mass
    rw [Multiset.card_add] at mr
    have rb := list_positive r rr pr
    have bp := Multiset.card_pos.mpr pb
    have mulmem := grade_mul ((lower b (by omega)).1 pb) ((lower r.sum (by omega)).2 r rfl pr)
    have eq := congrArg φ (power_orbit (univ : Finset (Fin n)) b r)
    have zero : φ (power univ b * orbit univ r) = 0 := quotient_zero.mpr (by rw [← mass,add_comm r.sum]; exact mulmem)
    rw [zero,map_add,map_list_sum] at eq
    have terms : (List.map φ (List.map (orbit (univ : Finset (Fin n))) (merges b r))) =
        List.replicate r.length (coeff k • φ (power univ μ)) := by
      rw [List.map_map,← merges_length b r]
      convert List.eq_replicate_of_mem (l:=List.map (φ ∘ orbit univ) (merges b r)) (a:=coeff k • φ (power univ μ)) ?_ using 1
      · simp
      · intro x hx
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        obtain ⟨wl,ws,wp⟩ := merge_items b r w hw
        exact ih w (wl.trans len) (ws.trans ((add_comm ..).trans mass)) (wp pr)
    rw [terms,List.sum_replicate,len] at eq
    change φ (orbit univ (r++[b])) = _
    rw [coeff,neg_mul,neg_smul,mul_smul]
    have ns : (k+1) • (coeff k • φ (power univ μ)) =
        ((k:ℚ)+1) • (coeff k • φ (power univ μ)) := by norm_cast
    rw [ns] at eq
    exact eq_neg_of_add_eq_zero_left eq.symm

end Minority.Stable

namespace Minority.Stable
open Finset Minority

theorem split_rows (μ : Row) (n : ℕ) (h : n < μ.card) :
    ∃ l : List Row, l.length = n+1 ∧ l.sum = μ ∧ 0 ∉ l := by
  let H := μ.toList.take n
  let T := μ.toList.drop n
  let b : Row := ↑T
  have len : H.length = n := by simp [H,Nat.min_eq_left h.le]
  have z : b ≠ 0 := by
    intro e
    have c := congrArg Multiset.card e
    simp [b,T,tsub_eq_zero_iff_le] at c
    omega
  have join : H++T = μ.toList := List.take_append_drop ..
  refine ⟨H.map (fun x => ({x} : Row)) ++ [b],by simp [len],?_,by simp [z,eq_comm]⟩
  have ones : (H.map (fun x => ({x} : Row))).sum = (↑H : Row) := by
    change ((↑H : Row).map (fun x => ({x} : Row))).sum = _
    exact Multiset.sum_map_singleton _
  rw [List.sum_append,ones,List.sum_singleton]
  change (↑(H++T) : Row) = μ
  exact (congrArg (fun l : List ℕ => (↑l : Row)) join).trans (Multiset.coe_toList _)

theorem generation (n : ℕ) (μ : Row) :
    (μ ≠ 0 → power (univ : Finset (Fin n)) μ ∈ grade n μ) ∧
    ∀ l : List Row, l.sum=μ → 0 ∉ l → orbit univ l ∈ grade n μ := by
  induction ht : μ.card using Nat.strong_induction_on generalizing μ with
  | h t ih =>
    have smaller (v : Row) (hv : v.card < μ.card) := ih v.card (ht ▸ hv) v rfl
    have pwr (non : μ ≠ 0) : power (univ : Finset (Fin n)) μ ∈ grade n μ := by
      by_cases le : μ.card ≤ n
      · exact grade_atom non le
      obtain ⟨l,len,tot,pos⟩ := split_rows μ n (by omega)
      have eq := top_term (n:=n) μ smaller n l len tot pos
      have van := orbit_too_long (univ : Finset (Fin n)) l (by simp [len])
      rw [van,map_zero] at eq
      exact quotient_zero.mp ((smul_eq_zero.mp eq.symm).resolve_left (coeff_ne n))
    refine ⟨pwr,?_⟩
    intro l total pos
    by_cases z : l = []
    · subst l; simp at total; subst μ; exact grade_one n
    have p := list_positive l z pos
    have non := Multiset.card_pos.mp (total ▸ p)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show l.length ≠ 0 by simpa using z)
    have eq := top_term (n:=n) μ smaller k l hk total pos
    rw [quotient_zero.mpr (pwr non),smul_zero] at eq
    exact quotient_zero.mp eq

end Minority.Stable

namespace Minority.Stable
open Finset Minority

noncomputable def words {n : ℕ} (S : Finset (Fin n)) : List Row → Multiset (Fin n → Row)
  | [] => {0}
  | b::bs => S.val.bind (fun i => (words (S.erase i) bs).map (fun v => Pi.single i b + v))

theorem words_outside {n : ℕ} (S : Finset (Fin n)) (bs : List Row) {w : Fin n → Row}
    (hw : w ∈ words S bs) {i : Fin n} (outside : i ∉ S) : w i = 0 := by
  induction bs generalizing w S with
  | nil => simpa [words] using congrFun (Multiset.mem_singleton.mp hw) i
  | cons b bs ih =>
    obtain ⟨j,hj,v,hv,rfl⟩ := (by simpa only [words,Multiset.mem_bind,Multiset.mem_map] using hw :
      ∃ j ∈ S.val, ∃ v ∈ words (S.erase j) bs, Pi.single j b + v = w)
    have ne : i ≠ j := fun e => outside (e ▸ hj)
    simp [ne,ih _ hv (fun h => outside (mem_of_mem_erase h))]

def decode {n : ℕ} (v : Fin n → Row) := withoutColor 0 (univ.val.map v)

theorem decode_add {n : ℕ} (i : Fin n) (b : Row) (nb : b ≠ 0) (v : Fin n → Row) (z : v i=0) :
    decode (Pi.single i b + v) = b ::ₘ decode v := by
  have hi : i ∈ (univ : Finset (Fin n)).val := mem_val.mpr (mem_univ _)
  have split := Multiset.cons_erase hi
  have agree : ((univ : Finset (Fin n)).val.erase i).map (Pi.single i b + v) =
      (univ.val.erase i).map v := by
    apply Multiset.map_congr rfl
    intro j hj
    have ji : j ≠ i := by intro e; subst j; exact (notMem_erase i univ) hj
    simp [ji]
  unfold decode
  conv_lhs => rw [← split,Multiset.map_cons,agree]
  conv_rhs => rw [← split,Multiset.map_cons,z]
  simp [withoutColor,nb,z]

theorem decode_words {n : ℕ} (S : Finset (Fin n)) (bs : List Row) (pos : 0 ∉ bs)
    (w : Fin n → Row) (hw : w ∈ words S bs) : decode w = (↑bs : Bags) := by
  induction bs generalizing S w with
  | nil =>
    have e : w = 0 := Multiset.mem_singleton.mp hw
    simp [e,decode,withoutColor]
    exact fun a ha => Multiset.eq_of_mem_replicate ha
  | cons b bs ih =>
    obtain ⟨i,hi,v,hv,rfl⟩ := (by simpa only [words,Multiset.mem_bind,Multiset.mem_map] using hw :
      ∃ i ∈ S.val, ∃ v ∈ words (S.erase i) bs, Pi.single i b+v=w)
    have ne : b ≠ 0 := fun z => pos (z ▸ List.mem_cons_self)
    rw [decode_add i b ne _ (words_outside _ _ hv (notMem_erase i S)),ih _ (fun h => pos (List.mem_cons_of_mem _ h)) _ hv]
    rfl

theorem words_exist {n : ℕ} (S : Finset (Fin n)) (bs : List Row) (room : bs.length ≤ S.card) :
    ∃ w, w ∈ words S bs := by
  induction bs generalizing S with
  | nil => exact ⟨0,Multiset.mem_singleton_self _⟩
  | cons b bs ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by simp at room; omega)
    obtain ⟨w,hw⟩ := ih (S.erase i) (by rw [card_erase_of_mem hi]; simp at room; omega)
    exact ⟨_,Multiset.mem_bind.mpr ⟨i,hi,Multiset.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩

noncomputable def mono {n : ℕ} (v : Fin n → Row) : Alg n := AddMonoidAlgebra.single v 1

theorem sum_words {n : ℕ} (S : Finset (Fin n)) (bs : List Row) :
    orbit S bs = ((words S bs).map mono).sum := by
  induction bs generalizing S with
  | nil => simp [orbit,words,mono,AddMonoidAlgebra.one_def]
  | cons b bs ih =>
    rw [orbit,words,Multiset.map_bind,Multiset.sum_bind,← sum_eq_multiset_sum]
    apply sum_congr rfl; intro i hi
    rw [ih,Multiset.map_map,← Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro v _
    simp [atom,mono,AddMonoidAlgebra.single_mul_single]

theorem orbit_coeff {n : ℕ} (S : Finset (Fin n)) (bs : List Row) (w : Fin n → Row) :
    (orbit S bs).coeff w = ((words S bs).count w : ℚ) := by
  rw [sum_words]
  generalize words S bs = v
  induction v using Multiset.induction_on with
  | empty => simp
  | cons x v ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,
      Multiset.count_cons,mono,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases e : x=w
    · subst w; simp; ring
    · simp [e,Ne.symm e]

end Minority.Stable

namespace Minority.Stable
open Finset Minority Submodule

def rows (n : ℕ) (μ : Row) := (parts μ).filter (fun q => q.card ≤ n)

theorem stable_comparison (n : ℕ) (μ : Row) : (rows n μ).card ≤ (columns n μ).card := by
  classical
  let S := rows n μ
  let T := columns n μ
  let v (q : S) := orbit (univ : Finset (Fin n)) q.val.toList
  have member (q : S) : v q ∈ grade n μ := by
    obtain ⟨p,_⟩ := mem_filter.mp q.property
    obtain ⟨m,z⟩ := mem_parts.mp p
    exact (generation n μ).2 _ (by simpa [← Multiset.sum_coe] using m)
      (fun h => z (Multiset.mem_toList.mp h))
  have independent : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f zero i
    obtain ⟨pi,li⟩ := mem_filter.mp i.property
    obtain ⟨w,hw⟩ := words_exist (univ : Finset (Fin n)) i.val.toList (by simpa using li)
    have extract (j : S) (hj : w ∈ words (univ : Finset (Fin n)) j.val.toList) : decode w = j.val := by
      have pos := (mem_parts.mp (mem_filter.mp j.property).1).2
      simpa using decode_words _ _ (fun hx => pos (Multiset.mem_toList.mp hx)) w hj
    have keep := congrArg (fun z : Alg n => z.coeff w) zero
    simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply,smul_eq_mul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,v,orbit_coeff] at keep
    rw [sum_eq_single i] at keep
    · exact (mul_eq_zero.mp keep).resolve_right (by exact_mod_cast (Multiset.count_pos.mpr hw).ne')
    · intro j _ ne
      have out : w ∉ words (univ : Finset (Fin n)) j.val.toList :=
        fun hin => ne (Subtype.ext ((extract j hin).symm.trans (extract i hw)))
      simp [Multiset.count_eq_zero.mpr out]
    · simp
  let w : T → Alg n := fun q => productPower n q.val
  have representation : grade n μ = span ℚ (Set.range w) := by
    unfold grade; congr 1; ext x
    exact ⟨fun ⟨q,hq,eq⟩ => ⟨⟨q,hq⟩,eq⟩,fun ⟨q,eq⟩ => ⟨q.val,q.property,eq⟩⟩
  have sub : span ℚ (Set.range v) ≤ span ℚ (Set.range w) := by
    apply span_le.mpr
    rintro _ ⟨q,rfl⟩
    rw [← representation]; exact member q
  let : Module.Finite ℚ (span ℚ (Set.range w)) := Module.Finite.span_of_finite _ (Set.finite_range w)
  have le := Submodule.finrank_mono sub
  rw [finrank_span_eq_card independent] at le
  simpa [S,T] using le.trans (finrank_range_le_card (R:=ℚ) w)

theorem unconstrained {n m : ℕ} {μ : Row} (t : μ.card ≤ m) :
    (window μ n m).card ≤ (window μ m n).card := by
  have a : window μ n m = rows n μ := by
    ext q; simp only [window,rows,mem_filter]
    constructor
    · tauto
    · rintro ⟨p,c⟩
      refine ⟨p,c,biggest_le.mpr ?_⟩
      intro B hb
      have le := Multiset.card_le_card (sum_ge_row q hb)
      rw [(mem_parts.mp p).1] at le
      exact le.trans t
  have b : window μ m n = columns n μ := by
    ext q; simp only [window,columns,mem_filter]
    constructor
    · tauto
    · rintro ⟨p,c⟩
      obtain ⟨mass,pos⟩ := mem_parts.mp p
      have le := positive_count q pos
      rw [mass] at le
      exact ⟨p,le.trans t,c⟩
  rw [a,b]
  exact stable_comparison n μ

end Minority.Stable

namespace Minority.Stable
open Finset Minority

theorem all_singles (q : Bags) (pos : 0 ∉ q) (card : q.card = q.sum.card) :
    q = singles q.sum := by
  induction q using Multiset.induction_on with
  | empty => simp [singles]
  | cons B q ih =>
    obtain ⟨nz,pr⟩ := not_or.mp (by simpa only [Multiset.mem_cons] using pos)
    have p := Multiset.card_pos.mpr (Ne.symm nz)
    have h := positive_count q pr
    simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.card_add] at card
    obtain ⟨x,eq⟩ := Multiset.card_eq_one.mp (show B.card=1 by omega)
    obtain rfl := eq
    have tail := ih pr (by simp at card; omega)
    rw [Multiset.sum_cons,singles,Multiset.map_add,Multiset.map_singleton]
    simpa [singles,Multiset.singleton_add] using congrArg (Multiset.cons ({x}:Row)) tail

theorem only_one {μ : Row} {q : Bags} (p : q ∈ parts μ) (B : Row) (bq : B ∈ q) (h : μ.card ≤ B.card) :
    q = {μ} := by
  obtain ⟨eq,pr⟩ := mem_parts.mp p
  have le := (sum_ge_row q bq).trans eq.le
  have bμ := Multiset.eq_of_le_of_card_le le h
  subst B
  have spl := Multiset.cons_erase bq
  have sum := congrArg Multiset.sum spl
  rw [Multiset.sum_cons,eq] at sum
  have ez := add_left_cancel (show μ + (q.erase μ).sum = μ+0 by simpa using sum)
  have pos : 0 ∉ q.erase μ := fun z => pr (Multiset.mem_of_le (Multiset.erase_le ..) z)
  have len := positive_count _ pos
  rw [ez] at len
  have done : q.erase μ = 0 := Multiset.card_eq_zero.mp (by simpa using len)
  simpa [done] using spl.symm

theorem one_extra (μ : Row) (n m : ℕ) (hn : 0 < n) (t : μ.card=m+1) :
    (window μ n m).card ≤ (window μ m n).card := by
  have nz : μ ≠ 0 := Multiset.card_pos.mp (by omega)
  have full : ({μ} : Bags) ∈ rows n μ := by
    simp [rows]; exact ⟨Ne.symm nz,by omega⟩
  have one : singles μ ∈ columns n μ := by
    simp only [columns,mem_filter,mem_parts,singles_sum]
    refine ⟨⟨trivial,?_⟩,biggest_le.mpr ?_⟩
    · simp [singles]
    · intro B hb
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
      simp; omega
  have a : window μ n m = (rows n μ).erase {μ} := by
    ext q
    simp only [window,rows,mem_filter,mem_erase]
    constructor
    · rintro ⟨p,c,sz⟩
      refine ⟨?_,p,c⟩
      rintro rfl
      have h := biggest_le.mp sz μ (Multiset.mem_singleton_self _)
      omega
    · rintro ⟨ne,p,c⟩
      refine ⟨p,c,biggest_le.mpr ?_⟩
      intro B hb
      by_contra! big
      exact ne (only_one p B hb (by omega))
  have b : window μ m n = (columns n μ).erase (singles μ) := by
    ext q
    simp only [window,columns,mem_filter,mem_erase]
    constructor
    · rintro ⟨p,c,sz⟩
      refine ⟨?_,p,sz⟩
      rintro rfl
      simp [singles,t] at c
    · rintro ⟨ne,p,sz⟩
      refine ⟨p,?_,sz⟩
      obtain ⟨mass,pos⟩ := mem_parts.mp p
      have le := positive_count q pos
      rw [mass] at le
      by_contra! big
      exact ne ((all_singles q pos (by rw [mass]; omega)).trans (congrArg singles mass))
  rw [a,b,card_erase_of_mem full,card_erase_of_mem one]
  exact Nat.sub_le_sub_right (stable_comparison n μ) 1

theorem extended_comparison (xs : List ℕ) (c n m : ℕ) (hn : 0 < n) (lt : n < m)
    (len : xs.length=n*m) (bound : (withoutColor c (↑xs : Row)).card ≤ max (2*n+1) (m+1)) :
    OMA.S_mo_295408.countPartitions xs n m ≤ OMA.S_mo_295408.countPartitions xs m n := by
  rw [padding_count xs c n m len,padding_count xs c m n (len.trans (Nat.mul_comm ..))]
  by_cases near : (withoutColor c (↑xs : Row)).card ≤ 2*n+1
  · exact window_comparison _ _ _ lt near
  by_cases stable : (withoutColor c (↑xs : Row)).card ≤ m
  · exact unconstrained stable
  · exact one_extra _ n m hn (by omega)

end Minority.Stable

namespace Minority
open Finset OMA.S_mo_295408

/-- A most frequent color can be restored with the remaining multiplicity. -/
def plausible (μ : Row) (n m : ℕ) : Prop :=
  μ.card ≤ n*m ∧ ∀ x, μ.count x ≤ n*m-μ.card

theorem choose_color (xs : List ℕ) {n m : ℕ} (length : xs.length = n*m) (pos : 0 < n*m) :
    ∃ c, plausible (withoutColor c (↑xs : Row)) n m := by
  let v : Row := ↑xs
  have vc : v.card = n*m := length
  have nz : v ≠ 0 := Multiset.card_pos.mp (vc ▸ pos)
  obtain ⟨c,_,top⟩ := Multiset.exists_max_image (fun i => v.count i) nz
  let μ := withoutColor c v
  have le : μ ≤ v := Multiset.filter_le _ _
  have sum := Multiset.filter_add_not (fun x => x ≠ c) v
  simp only [not_not,Multiset.filter_eq'] at sum
  have sizes := congrArg Multiset.card sum
  rw [Multiset.card_add] at sizes
  change μ.card + (Multiset.replicate (v.count c) c).card = v.card at sizes
  rw [Multiset.card_replicate,vc] at sizes
  refine ⟨c,(Multiset.card_le_card le).trans vc.le,?_⟩
  intro x
  have cc : μ.count x ≤ v.count x := Multiset.le_iff_count.mp le _
  have upper : v.count x ≤ v.count c := by
    by_cases hx : x ∈ v
    · exact top x hx
    · simp [Multiset.count_eq_zero.mpr hx]
  change μ.count x ≤ n*m-μ.card
  omega

/-- Parts that satisfy the row bound but exceed the smaller column bound. -/
def wide (μ : Row) (n m : ℕ) := (window μ n m).filter (fun q => n < biggest q)

/-- Parts that satisfy the column bound but exceed the smaller row bound. -/
def tall (μ : Row) (n m : ℕ) := (window μ m n).filter (fun q => n < q.card)

theorem window_from_excess (μ : Row) (n m : ℕ) (lt : n < m)
    (h : (wide μ n m).card ≤ (tall μ n m).card) :
    (window μ n m).card ≤ (window μ m n).card := by
  classical
  have left (q : Bags) : q ∈ window μ n m \ wide μ n m ↔ q ∈ window μ n n := by
    simp only [wide,window,mem_sdiff,mem_filter]; grind
  have right (q : Bags) : q ∈ window μ m n \ tall μ n m ↔ q ∈ window μ n n := by
    simp only [tall,window,mem_sdiff,mem_filter]; grind
  have e : window μ n m \ wide μ n m = window μ m n \ tall μ n m :=
    Finset.ext fun q => (left q).trans (right q).symm
  have cards := congrArg Finset.card e
  have ls : wide μ n m ⊆ window μ n m := filter_subset ..
  have rs : tall μ n m ⊆ window μ m n := filter_subset ..
  rw [card_sdiff_of_subset ls,card_sdiff_of_subset rs] at cards
  have l : (wide μ n m).card ≤ (window μ n m).card := card_le_card (filter_subset ..)
  have r : (tall μ n m).card ≤ (window μ m n).card := card_le_card (filter_subset ..)
  omega

end Minority

namespace Minority.Further
open Minority

/-- Past the checked range and up to the sum of the rectangle sides, compare
unrestricted partitions by largest part and by number of parts. -/
def moderate : Prop := ∀ (n m : ℕ) (μ : Row), 0 < n → n < m → plausible μ n m →
  2*n+1 < μ.card → μ.card ≤ n+m → (maxima μ n m).card ≤ (lens μ n m).card

/-- Further inside the rectangle, only partitions outside the common square
can affect the comparison. The most frequent color has already been removed. -/
def interior : Prop := ∀ (n m : ℕ) (μ : Row), 0 < n → n < m → plausible μ n m →
  n+m < μ.card → (wide μ n m).card ≤ (tall μ n m).card

theorem sufficient : moderate → interior → type_of% @OMA.S_mo_295408.main := by
  intro medium interior n m xs hn lt length
  obtain ⟨c,hc⟩ := choose_color xs length (Nat.mul_pos hn (hn.trans lt))
  rw [padding_count xs c n m length,padding_count xs c m n (length.trans (Nat.mul_comm ..))]
  by_cases h : (withoutColor c (↑xs : Row)).card ≤ 2*n+1
  · exact window_comparison _ n m lt h
  by_cases near : (withoutColor c (↑xs : Row)).card ≤ n+m
  · exact window_from_shells _ n m lt near (medium n m _ hn lt hc (by omega) near)
  · exact window_from_excess _ n m lt (interior n m _ hn lt hc (by omega))

end Minority.Further

theorem OMA.solution : OMA.R_mo_295408_R3.H1 := by
  rintro n m xs hn lt len ⟨c,hc⟩
  exact Minority.Stable.extended_comparison xs c n m hn lt len hc
