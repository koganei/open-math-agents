import OMAReductions.R_mo_295408_R1_H2_R1
import Mathlib

/-!
# Equal-size multiset partitions with multiplicities at most two
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. Nate asked the question, darij grinberg identified the Foulkes connection,
@MBMMurad supplied the registered enumeration and @alexbesp18 split off the distinct case.
See also Sai Praveen Madireddi's 2023 CEU doctoral dissertation, Chapter 5, Corollary 67, for the
earlier result when the larger dimension exceeds three times the smaller.
Here all dimensions are allowed. The proof bounds a factorial moment by prescribing
paired letters, peels any pair of equal rows, and checks the finite exceptions
with an exact recurrence obtained by pointing a block in an unordered partition.
-/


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


end Minority

namespace Minority
open Finset
abbrev Row := Multiset ℕ
abbrev Bags := Multiset Row

variable {α : Type*} [DecidableEq α]
def paint (κ : α → ℕ) (B : Finset α) : Row := B.val.map κ
def bags (κ : α → ℕ) (s : List (Finset α)) : Bags := ↑(s.map (paint κ))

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

namespace Minority.Double
open Finset Minority
variable {α : Type*} [DecidableEq α]

noncomputable def arrangements (s : Multiset α) : Finset (List α) := s.toList.permutations.toFinset

@[simp] theorem mem_arrange {s : Multiset α} {l : List α} : l ∈ arrangements s ↔ (↑l : Multiset α) = s := by
  simp only [arrangements,List.mem_toFinset,List.mem_permutations,← Multiset.coe_eq_coe,Multiset.coe_toList]

theorem card_arrange_step (s : Multiset α) (non : s ≠ 0) :
    (arrangements s).card = ∑ x ∈ s.toFinset, (arrangements (s.erase x)).card := by
  let block (x : α) := (arrangements (s.erase x)).image (List.cons x)
  have dis : (s.toFinset : Set α).PairwiseDisjoint block := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    rintro l hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,eq⟩ := mem_image.mp hy
    exact ne (List.cons.inj eq).1.symm
  have cover : arrangements s = s.toFinset.biUnion block := by
    ext l
    simp only [mem_arrange,mem_biUnion,Multiset.mem_toFinset,block,mem_image]
    constructor
    · intro e
      cases l with
      | nil => exact (non e.symm).elim
      | cons x l =>
        have hx : x ∈ s := by rw [← e]; simp
        exact ⟨x,hx,l,by rw [← e]; simp,rfl⟩
    · rintro ⟨x,hx,v,ev,rfl⟩
      change x ::ₘ (↑v : Multiset α) = s
      rw [ev,Multiset.cons_erase hx]
  rw [cover,card_biUnion dis]
  apply sum_congr rfl; intro x hx
  exact card_image_of_injective _ (fun _ _ eq => (List.cons.inj eq).2)

def denom (s : Multiset α) : ℕ := ∏ x ∈ s.toFinset, (s.count x).factorial

theorem denom_pos (s : Multiset α) : 0 < denom s := by
  unfold denom
  exact prod_pos fun _ _ => Nat.factorial_pos _

theorem denom_support (s : Multiset α) (U : Finset α) (h : s.toFinset ⊆ U) :
    denom s = ∏ x ∈ U, (s.count x).factorial := by
  apply prod_subset h
  intro i _ hi
  rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h))]
  rfl

theorem denom_step (s : Multiset α) (x : α) (hx : x ∈ s) :
    denom s = s.count x * denom (s.erase x) := by
  let U := s.toFinset
  have xU : x ∈ U := Multiset.mem_toFinset.mpr hx
  have hsub : (s.erase x).toFinset ⊆ U := fun _ h => Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le (Multiset.erase_le ..) (Multiset.mem_toFinset.mp h))
  rw [denom_support _ U hsub,denom_support s U (Subset.rfl)]
  rw [← mul_prod_erase _ _ xU,← mul_prod_erase U (fun i => ((s.erase x).count i).factorial) xU]
  have same : ∏ i ∈ U.erase x, ((s.erase x).count i).factorial =
      ∏ i ∈ U.erase x, (s.count i).factorial := by
    apply prod_congr rfl; intro i hi
    rw [Multiset.count_erase_of_ne (mem_erase.mp hi).1]
  rw [same,← mul_assoc,Multiset.count_erase_self]
  congr 1
  have pos := Multiset.count_pos.mpr hx
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [eq,Nat.factorial_succ]

theorem arrange_factorial (s : Multiset α) :
    (arrangements s).card * denom s = s.card.factorial := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases z : s = 0
    · subst s; simp only [Multiset.card_zero] at hn; subst n; simp [arrangements,denom]
    have pos := Multiset.card_pos.mpr z
    rw [card_arrange_step s z,sum_mul]
    calc
      _ = ∑ x ∈ s.toFinset, s.count x * (s.card-1).factorial := by
        apply sum_congr rfl; intro x hx
        have xs := Multiset.mem_toFinset.mp hx
        have c : (s.erase x).card = s.card - 1 := Multiset.card_erase_of_mem xs
        have e := ih _ (by omega) (s.erase x) c
        rw [denom_step s x xs,mul_left_comm,e]
      _ = s.card * (s.card-1).factorial := by rw [← sum_mul,Multiset.toFinset_sum_count_eq]
      _ = n.factorial := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        simp [← hn,hj,Nat.factorial_succ]

def doubles (s : Multiset α) : ℕ := (s.toFinset.filter fun x => s.count x = 2).card

theorem denom_double (s : Multiset α) (two : ∀ x, s.count x ≤ 2) : denom s = 2^(doubles s) := by
  classical
  calc
    _ = ∏ x ∈ s.toFinset, if s.count x=2 then 2 else 1 := by
      apply prod_congr rfl; intro x hx
      have p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
      have t := two x
      interval_cases h : s.count x <;> simp
    _ = _ := by rw [← prod_filter]; simp [doubles]

theorem twice_doubles (s : Multiset α) : 2*doubles s ≤ s.card := by
  classical
  calc
    _ = ∑ x ∈ s.toFinset.filter (fun a => s.count a=2), s.count x := by
      rw [sum_congr rfl (g:=fun _ => 2) (fun x hx => (mem_filter.mp hx).2)]
      simp [doubles,Nat.mul_comm]
    _ ≤ ∑ x ∈ s.toFinset, s.count x := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := Multiset.toFinset_sum_count_eq _

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

def bagList (l : List ℕ) : Row := ↑l
def inventory (g : List (List ℕ)) : Bags := ↑(g.map bagList)

noncomputable def saved : List Row → Finset (List (List ℕ))
  | [] => {[]}
  | b::bs => ((arrangements b) ×ˢ (saved bs)).image (fun p => p.1::p.2)

theorem mem_saved (v : List Row) (g : List (List ℕ)) :
    g ∈ saved v ↔ g.map bagList = v := by
  induction v generalizing g with
  | nil => cases g <;> simp [saved]
  | cons b bs ih =>
    cases g with
    | nil => simp [saved]
    | cons a g =>
      simp [saved,ih,bagList,and_comm]

def rowDen (q : Bags) : ℕ := (q.map denom).prod

theorem saved_card (v : List Row) :
    (saved v).card * (v.map denom).prod = (v.map (fun B => B.card.factorial)).prod := by
  induction v with
  | nil => simp [saved]
  | cons b bs ih =>
    simp only [saved,card_image_of_injective _ (show Function.Injective
      (fun p : List ℕ × List (List ℕ) => p.1::p.2) from fun ⟨x,y⟩ ⟨w,z⟩ e => by simpa using e),
      card_product,List.map_cons,List.prod_cons]
    calc
      _ = ((arrangements b).card * denom b) * ((saved bs).card * (bs.map denom).prod) := by ring
      _ = _ := by rw [arrange_factorial,ih]

noncomputable def layouts (q : Bags) := (arrangements q).biUnion saved

@[simp] theorem mem_layouts (g : List (List ℕ)) (q : Bags) : g ∈ layouts q ↔ inventory g = q := by
  simp [layouts,mem_saved,inventory]

theorem layout_count (q : Bags) :
    (layouts q).card * rowDen q * denom q = (q.map (fun B => B.card.factorial)).prod * q.card.factorial := by
  classical
  have pair : (arrangements q : Set (List Row)).PairwiseDisjoint saved := by
    intro u _ v _ ne
    exact disjoint_left.mpr (fun g hu hv => ne (((mem_saved ..).mp hu).symm.trans ((mem_saved ..).mp hv)))
  rw [layouts,card_biUnion pair,sum_mul]
  have term (v : List Row) (hv : v ∈ arrangements q) :
      (saved v).card * rowDen q = (q.map (fun B => B.card.factorial)).prod := by
    have eq := mem_arrange.mp hv
    rw [← eq]; exact saved_card v
  simp only [sum_congr rfl term,sum_const,nsmul_eq_mul]
  simp only [Nat.cast_id]
  rw [mul_right_comm,arrange_factorial,mul_comm]

def cut {α : Type*} (b : ℕ) : ℕ → List α → List (List α)
  | 0,_ => []
  | k+1,w => w.take b :: cut b k (w.drop b)

theorem cut_spec {α : Type*} (b k : ℕ) (w : List α) (len : w.length = k*b) :
    (cut b k w).flatten = w ∧ (cut b k w).length = k ∧ ∀ r ∈ cut b k w,r.length=b := by
  induction k generalizing w with
  | zero => simp at len; subst w; simp [cut]
  | succ k ih =>
    have l : b ≤ w.length := by rw [len,Nat.succ_mul]; omega
    have len' : (w.drop b).length=k*b := by simp [len,Nat.succ_mul]
    obtain ⟨f,c,p⟩ := ih _ len'
    simp [cut,f,c,Nat.min_eq_left l]; exact p

theorem cut_inverse {α : Type*} (g : List (List α)) (b : ℕ) (sizes : ∀ w ∈ g,w.length=b) :
    cut b g.length g.flatten = g := by
  induction g with
  | nil => rfl
  | cons w ws ih =>
    have s := sizes w List.mem_cons_self
    have r := ih (fun v hv => sizes v (List.mem_cons_of_mem _ hv))
    simp [cut,← s] at r ⊢
    exact r

theorem inventory_sum (g : List (List ℕ)) : (inventory g).sum = ↑g.flatten := by
  induction g with
  | nil => rfl
  | cons w ws ih =>
    change (bagList w ::ₘ inventory ws).sum = _
    rw [Multiset.sum_cons,ih]; rfl

theorem partitions_cut (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) {w : List ℕ}
    (hw : w ∈ arrangements (↑xs : Row)) : inventory (cut b k w) ∈ equalPartitions xs k b := by
  have m := mem_arrange.mp hw
  have wl : w.length = k*b := (congrArg Multiset.card m).trans len
  obtain ⟨f,c,z⟩ := cut_spec b k w wl
  refine (equal_iff ..).mpr ⟨by rw [inventory_sum,f,m],by simpa [inventory] using c,?_⟩
  intro B hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show B ∈ (cut b k w).map bagList from hb)
  exact z v hv

theorem layout_flatten (xs : List ℕ) (k b : ℕ) {q : Bags} (hq : q ∈ equalPartitions xs k b)
    {g : List (List ℕ)} (hg : g ∈ layouts q) :
    g.flatten ∈ arrangements (↑xs : Row) ∧ cut b k g.flatten = g := by
  have eq := (mem_layouts ..).mp hg
  obtain ⟨tot,len,sz⟩ := (equal_iff ..).mp hq
  rw [← eq,inventory_sum] at tot
  have gl : g.length = k := by simpa [← eq,inventory] using len
  refine ⟨mem_arrange.mpr tot,gl ▸ cut_inverse g b ?_⟩
  intro w hw
  exact sz (bagList w) (eq ▸ List.mem_map.mpr ⟨_,hw,rfl⟩)

theorem weight_by_partitions (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) (F : Bags → ℕ) :
    ∑ w ∈ arrangements (↑xs : Row), F (inventory (cut b k w)) =
      ∑ q ∈ equalPartitions xs k b, (layouts q).card * F q := by
  classical
  have fiber (q : Bags) (hq : q ∈ equalPartitions xs k b) :
      ((arrangements (↑xs:Row)).filter (fun w => inventory (cut b k w)=q)).card = (layouts q).card := by
    apply card_bij' (fun w _ => cut b k w) (fun g _ => g.flatten)
    · intro w h; exact (mem_layouts ..).mpr (mem_filter.mp h).2
    · intro g hg
      obtain ⟨a,e⟩ := layout_flatten xs k b hq hg
      exact mem_filter.mpr ⟨a,by rw [e]; exact (mem_layouts ..).mp hg⟩
    · intro w h; exact (cut_spec b k w ((congrArg Multiset.card (mem_arrange.mp (mem_filter.mp h).1)).trans len)).1
    · exact fun g h => (layout_flatten xs k b hq h).2
  rw [← sum_fiberwise_of_maps_to' (fun _ hw => partitions_cut xs k b len hw) F]
  apply sum_congr rfl; intro q hq
  rw [sum_const,nsmul_eq_mul,fiber q hq]; simp

/-- The exact multiplicity correction, for any amount of repetition. -/
theorem weighted_identity (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) :
    ∑ w ∈ arrangements (↑xs : Row),
      (denom (inventory (cut b k w)) * rowDen (inventory (cut b k w))) =
    countPartitions xs k b * (k.factorial * b.factorial^k) := by
  rw [weight_by_partitions xs k b len (fun q => denom q * rowDen q)]
  have item (q : Bags) (hq : q ∈ equalPartitions xs k b) :
      (layouts q).card * (denom q * rowDen q) = k.factorial*b.factorial^k := by
    obtain ⟨_,num,sz⟩ := (equal_iff ..).mp hq
    have e := layout_count q
    have same : q.map (fun B => B.card.factorial) = q.map (fun _ => b.factorial) :=
      Multiset.map_congr rfl (fun B hB => congrArg Nat.factorial (sz B hB))
    rw [same] at e
    simpa [num,mul_assoc,mul_comm,mul_left_comm] using e
  simp only [sum_congr rfl item,sum_const,nsmul_eq_mul,countPartitions,Nat.cast_id]

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {ι : Type*} [Fintype ι] {α β : Type*} [DecidableEq α] [DecidableEq β]

def hist (f : ι → α) : Multiset α := univ.val.map f
def joint (c : ι → α) (r : ι → β) := hist (fun i => (c i,r i))

noncomputable def systems (ι : Type*) [Fintype ι] (μ : Multiset α) : Finset (ι → α) := by
  classical exact (Fintype.piFinset (fun _ => μ.toFinset)).filter (fun f => hist f=μ)

@[simp] theorem mem_systems {μ : Multiset α} {f : ι → α} :
    f ∈ systems ι μ ↔ hist f=μ := by
  classical
  rw [systems,mem_filter,and_iff_right_iff_imp]
  rintro rfl
  exact Fintype.mem_piFinset.mpr (fun i => Multiset.mem_toFinset.mpr
    (Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i))))

omit [DecidableEq α] in
theorem hist_comp {κ : Type*} [Fintype κ] (f : κ → α) (e : ι ≃ κ) : hist (f ∘ e) = hist f := by
  unfold hist; rw [← Multiset.map_map,Multiset.map_univ_val_equiv]

omit [DecidableEq α] [DecidableEq β] in
theorem joint_comp (c : ι → α) (r : ι → β) (e : Equiv.Perm ι) :
    joint (c ∘ e) (r ∘ e) = joint c r := hist_comp (fun i => (c i,r i)) e

theorem relabel (c d : ι → α) (hc : hist c=hist d) :
    ∃ e : Equiv.Perm ι, d ∘ e = c := by
  classical
  have card (f : ι → α) (x : α) : Fintype.card {i // f i=x} = (hist f).count x := by
    rw [Fintype.card_subtype,hist,Multiset.count_map]
    simp only [eq_comm (a:=x)]
    rfl
  have fibers (x : α) : Fintype.card {i // c i=x} = Fintype.card {i // d i=x} := by rw [card,card,hc]
  let iso (x : α) := Fintype.equivOfCardEq (fibers x)
  exact ⟨Equiv.ofFiberEquiv iso,funext (Equiv.ofFiberEquiv_map iso)⟩

theorem sum_exchange (c : ι → α) (r : ι → β) (F : Multiset (α × β) → ℕ) :
    (∑ w ∈ systems ι (hist c), F (joint w r)) * (systems ι (hist r)).card =
      (systems ι (hist c)).card * ∑ v ∈ systems ι (hist r), F (joint c v) := by
  classical
  let C := systems ι (hist c)
  let R := systems ι (hist r)
  have fixedR (v : ι → β) (hv : v ∈ R) :
      ∑ w ∈ C, F (joint w r) = ∑ w ∈ C, F (joint w v) := by
    obtain ⟨e,he⟩ := relabel v r (mem_systems.mp hv)
    apply sum_nbij' (fun w => w ∘ e) (fun w => w ∘ e.symm)
    · intro w hw; exact mem_systems.mpr ((hist_comp w e).trans (mem_systems.mp hw))
    · intro w hw; exact mem_systems.mpr ((hist_comp w e.symm).trans (mem_systems.mp hw))
    · intro w _; funext i; simp
    · intro w _; funext i; simp
    · intro w _; rw [← he,joint_comp]
  have fixedC (w : ι → α) (hw : w ∈ C) :
      ∑ v ∈ R, F (joint c v) = ∑ v ∈ R, F (joint w v) := by
    obtain ⟨e,he⟩ := relabel w c (mem_systems.mp hw)
    apply sum_nbij' (fun v => v ∘ e) (fun v => v ∘ e.symm)
    · intro v hv; exact mem_systems.mpr ((hist_comp v e).trans (mem_systems.mp hv))
    · intro v hv; exact mem_systems.mpr ((hist_comp v e.symm).trans (mem_systems.mp hv))
    · intro v _; funext i; simp
    · intro v _; funext i; simp
    · intro v _; rw [← he,joint_comp]
  change (∑ w ∈ C, _) * R.card = C.card * ∑ v ∈ R, _
  calc
    _ = ∑ v ∈ R, ∑ w ∈ C, F (joint w v) := by
      rw [sum_congr rfl (fun v hv => (fixedR v hv).symm)]; simp [mul_comm]
    _ = ∑ w ∈ C, ∑ v ∈ R, F (joint w v) := sum_comm
    _ = _ := by rw [sum_congr rfl (fun w hw => (fixedC w hw).symm)]; simp

theorem sum_word {N : ℕ} (μ : Multiset α) (len : μ.card=N) (g : List α → ℕ) :
    ∑ w ∈ arrangements μ, g w = ∑ f ∈ systems (Fin N) μ, g (List.ofFn f) := by
  symm
  apply sum_bij (fun f _ => List.ofFn f)
  · intro f hf; exact mem_arrange.mpr (by simpa [hist] using mem_systems.mp hf)
  · intro f _ g _ eq; exact List.ofFn_injective eq
  · intro w hw
    have h := mem_arrange.mp hw
    have wl : w.length = N := (congrArg Multiset.card h).trans len
    clear len
    subst N
    exact ⟨w.get,mem_systems.mpr (by rw [hist,Fin.univ_val_map,List.ofFn_get,h]),List.ofFn_get w⟩
  · simp

theorem sys_card {N : ℕ} (μ : Multiset α) (len : μ.card=N) :
    (systems (Fin N) μ).card = (arrangements μ).card := by
  simpa using (sum_word μ len (fun _ => 1)).symm

omit [DecidableEq α] [DecidableEq β] in
theorem joint_list {N : ℕ} (c : Fin N → α) (r : Fin N → β) :
    joint c r = (↑((List.ofFn c).zip (List.ofFn r)) : Multiset (α × β)) := by
  rw [joint,hist,Fin.univ_val_map]
  congr 1
  induction N with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.zip_cons_cons]; rw [ih]

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α : Type*} [DecidableEq α]

theorem marked_letter (s : Multiset α) (i : α) (hi : i ∈ s) :
    (arrangements (s.erase i)).card * s.card = (arrangements s).card * s.count i := by
  apply Nat.eq_of_mul_eq_mul_right (denom_pos (s.erase i))
  calc
    _ = s.card * ((arrangements (s.erase i)).card * denom (s.erase i)) := by ring
    _ = s.card * (s.card-1).factorial := by rw [arrange_factorial,Multiset.card_erase_of_mem hi]; rfl
    _ = s.card.factorial := by
      have hpos := (Multiset.count_pos.mpr hi).trans_le (Multiset.count_le_card i s)
      obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [h,Nat.factorial_succ]
    _ = _ := by rw [← arrange_factorial s,denom_step s i hi]; ring

def both (s : Multiset α) (i : α) := (s.erase i).erase i

theorem two_erases (s : Multiset α) (i : α) (h : 2 ≤ s.count i) :
    (both s i).card=s.card-2 ∧ (arrangements (both s i)).card * s.card * (s.card-1) =
        (arrangements s).card * s.count i * (s.count i-1) := by
  have hi := Multiset.count_pos.mp (show 0<s.count i by omega)
  have ci := Multiset.count_erase_self i s
  have hi' := Multiset.count_pos.mp (show 0<(s.erase i).count i by omega)
  have si : (s.erase i).card=s.card-1 := Multiset.card_erase_of_mem hi
  have si' : (both s i).card=(s.erase i).card-1 := Multiset.card_erase_of_mem hi'
  refine ⟨by omega,?_⟩
  have eq := marked_letter (s.erase i) i hi'
  have eq' := marked_letter s i hi
  change (arrangements (both s i)).card * (s.erase i).card = _ at eq
  rw [si,ci] at eq
  calc
    _ = ((arrangements (both s i)).card*(s.card-1))*s.card := by ring
    _ = _ := by rw [eq, mul_right_comm _ _ s.card,eq']

def pairedPrefix : ℕ → List α → Bool
  | 0,_ => true
  | _+1,[] => false
  | _+1,[_] => false
  | r+1,i::j::w => decide (i=j) && pairedPrefix r w

noncomputable def paired (s : Multiset α) (r : ℕ) : Finset (List α) :=
  (arrangements s).filter (fun w => pairedPrefix r w)

def available (s : Multiset α) := s.toFinset.filter (fun i => 2 ≤ s.count i)

theorem pair_step (s : Multiset α) (r : ℕ) :
    (paired s (r+1)).card = ∑ i ∈ available s, (paired (both s i) r).card := by
  let Z (i : α) := (paired (both s i) r).image (fun l => i::i::l)
  have pair : (available s : Set α).PairwiseDisjoint Z := by
    intro i _ j _ ne; apply disjoint_left.mpr
    rintro w hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,eq⟩ := mem_image.mp hj
    exact ne (List.cons.inj eq).1.symm
  have split : paired s (r+1) = (available s).biUnion Z := by
    ext w
    simp only [paired,mem_filter,mem_arrange,mem_biUnion,Z,mem_image,available,Multiset.mem_toFinset]
    constructor
    · intro ⟨sum,ok⟩
      cases w with
      | nil => simp [pairedPrefix] at ok
      | cons i w =>
        cases w with
        | nil => simp [pairedPrefix] at ok
        | cons j u =>
          obtain ⟨eq,pr⟩ := (by simpa [pairedPrefix] using ok : i=j ∧ pairedPrefix r u=true)
          subst j
          subst s
          exact ⟨i,by simp, u,⟨by simp [both],pr⟩,rfl⟩
    · rintro ⟨i,⟨hi,c⟩,u,⟨eu,hp⟩,rfl⟩
      have h' : i ∈ s.erase i := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
      refine ⟨?_,by simpa [pairedPrefix] using hp⟩
      change i ::ₘ i ::ₘ (↑u : Multiset α) = s
      rw [eu,both,Multiset.cons_erase h',Multiset.cons_erase hi]
  rw [split,card_biUnion pair]
  apply sum_congr rfl; intro i _
  exact card_image_of_injective _ (fun _ _ eq => (List.cons.inj (List.cons.inj eq).2).2)

def oddFall : ℕ → ℕ → ℕ
  | _,0 => 1
  | N,r+1 => (N-1)*oddFall (N-2) r

/-- Without-replacement probability bound for a prescribed set of disjoint pairs. -/
theorem pair_bound (s : Multiset α) (b r : ℕ) (cap : ∀ i, s.count i ≤ b) (room : 2*r ≤ s.card) :
    (paired s r).card * oddFall s.card r ≤ (arrangements s).card * (b-1)^r := by
  induction r generalizing s with
  | zero => simp [paired,pairedPrefix,oddFall]
  | succ r ih =>
    have pos : 0<s.card := by omega
    refine Nat.le_of_mul_le_mul_right ?_ pos
    rw [pair_step,oddFall,sum_mul,sum_mul]
    calc
      _ ≤ ∑ i ∈ available s, (arrangements s).card * (s.count i * (b-1)) * (b-1)^r := by
        apply sum_le_sum; intro i hi
        have h := (mem_filter.mp hi).2
        obtain ⟨size,mrk⟩ := two_erases s i h
        have sub : both s i ≤ s := (Multiset.erase_le ..).trans (Multiset.erase_le ..)
        have ind := ih (both s i) (fun j => (Multiset.le_iff_count.mp sub j).trans (cap j)) (by omega)
        rw [size] at ind
        calc
          _ = ((paired (both s i) r).card * oddFall (s.card-2) r) * (s.card*(s.card-1)) := by ring
          _ ≤ ((arrangements (both s i)).card*(b-1)^r) * (s.card*(s.card-1)) := Nat.mul_le_mul_right _ ind
          _ = ((arrangements s).card*s.count i*(s.count i-1))*(b-1)^r := by rw [← mrk]; ring
          _ ≤ _ := by rw [← mul_assoc (arrangements s).card]; gcongr; exact cap i
      _ ≤ ∑ i ∈ s.toFinset, (arrangements s).card * (s.count i * (b-1)) * (b-1)^r :=
        sum_le_sum_of_subset (filter_subset ..)
      _ = _ := by
        simp_rw [mul_assoc,← Nat.mul_assoc (s.count _) (b-1)]
        rw [← mul_sum,← sum_mul,← sum_mul,Multiset.toFinset_sum_count_eq,pow_succ]
        ring

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem denom_embedding (s : Multiset α) (f : α → β) (h : Function.Injective f) :
    denom (s.map f) = denom s := by
  rw [denom,Multiset.toFinset_map,prod_image h.injOn]
  simp only [Multiset.count_map_eq_count' f s h]; rfl

theorem denom_separate (s t : Multiset α) (dis : ∀ x ∈ s, x ∉ t) :
    denom (s+t) = denom s * denom t := by
  have dj : Disjoint s.toFinset t.toFinset := disjoint_left.mpr (fun a ha hb =>
    dis a (Multiset.mem_toFinset.mp ha) (Multiset.mem_toFinset.mp hb))
  unfold denom
  rw [Multiset.toFinset_add,prod_union dj]
  congr 1
  · apply prod_congr rfl; intro x hx
    rw [Multiset.count_add,Multiset.count_eq_zero.mpr (dis _ (Multiset.mem_toFinset.mp hx)),add_zero]
  · apply prod_congr rfl; intro x hx
    rw [Multiset.count_add,Multiset.count_eq_zero.mpr (fun hs => dis _ hs (Multiset.mem_toFinset.mp hx)),zero_add]

def tags (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => List.replicate b 0 ++ (tags b k).map Nat.succ

@[simp] theorem tags_length (b k : ℕ) : (tags b k).length=k*b := by
  induction k <;> simp_all [tags,Nat.succ_mul,Nat.add_comm]

theorem tags_cap (b k i : ℕ) : (tags b k).count i ≤ b := by
  induction k generalizing i with
  | zero => simp [tags]
  | succ k ih =>
    cases i with
    | zero => simp [tags,List.count_eq_zero.mpr (by simp : 0 ∉ (tags b k).map Nat.succ)]
    | succ i =>
      have mapc := Multiset.count_map_eq_count' Nat.succ (↑(tags b k) : Multiset ℕ) Nat.succ_injective i
      have e : ((tags b k).map Nat.succ).count (i+1) = (tags b k).count i := by simpa using mapc
      simpa [tags,e,List.count_replicate] using ih i

def bump (p : ℕ × ℕ) := (p.1,p.2+1)
def tagRows : List (List ℕ) → Multiset (ℕ × ℕ)
  | [] => 0
  | w::g => (bagList w).map (fun x => (x,0)) + (tagRows g).map bump

theorem inside_weight (g : List (List ℕ)) : denom (tagRows g)=rowDen (inventory g) := by
  induction g with
  | nil => simp [tagRows,denom,inventory,rowDen]
  | cons w g ih =>
    have dis : ∀ p ∈ (bagList w).map (fun x => (x,0)), p ∉ (tagRows g).map bump := by
      intro p hp hp'
      obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨⟨a,b⟩,_,e⟩ := Multiset.mem_map.mp hp'
      simp [bump] at e
    have inj : Function.Injective bump := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [bump] using h
    rw [tagRows,denom_separate _ _ dis,denom_embedding _ _ (fun _ _ h => congrArg Prod.fst h),
      denom_embedding _ _ inj,ih]
    rfl

omit [DecidableEq α] [DecidableEq β] in
theorem zip_copy (w : List α) (i : β) : w.zip (List.replicate w.length i)=w.map (fun x => (x,i)) := by
  induction w <;> simp_all [List.replicate_succ]

theorem zip_tags (g : List (List ℕ)) (b : ℕ) (sz : ∀ w ∈ g,w.length=b) :
    (↑(g.flatten.zip (tags b g.length)) : Multiset (ℕ × ℕ))=tagRows g := by
  induction g with
  | nil => rfl
  | cons w g ih =>
    have wl := sz w List.mem_cons_self
    have e := ih (fun v h => sz v (List.mem_cons_of_mem _ h))
    simp only [List.flatten_cons,List.length_cons,tags,
      List.zip_append (show w.length=(List.replicate b (0:ℕ)).length by simpa using wl),
      List.zip_map_right,tagRows]
    rw [← wl,zip_copy]
    change (bagList w).map _ + ((↑(g.flatten.zip (tags w.length g.length)) : Multiset _).map bump) = _
    rw [wl,e]

theorem weight_cut (k b : ℕ) (w : List ℕ) (h : w.length=k*b) :
    denom (↑(w.zip (tags b k)) : Multiset (ℕ × ℕ)) = rowDen (inventory (cut b k w)) := by
  obtain ⟨f,c,sz⟩ := cut_spec b k w h
  rw [← inside_weight,← zip_tags _ b sz,c,f]

theorem row_copies (q : Bags) (B : Row) (x : ℕ) (inB : x ∈ B) :
    q.count B ≤ q.sum.count x := by
  induction q using Multiset.induction_on with
  | empty => simp
  | cons A q ih =>
    rw [Multiset.sum_cons,Multiset.count_add]
    by_cases e : A=B
    · subst A; rw [Multiset.count_cons_self]; have := Multiset.count_pos.mpr inB; omega
    · rw [Multiset.count_cons_of_ne (Ne.symm e)]; omega

theorem row_factor (xs : List ℕ) (k b : ℕ) (hb : 0<b) (cap : ∀ x, xs.count x ≤ 2)
    (q : Bags) (hq : q ∈ equalPartitions xs k b) : denom q ≤ 2^(k/2) := by
  obtain ⟨total,num,sz⟩ := (equal_iff ..).mp hq
  have two (B : Row) : q.count B ≤ 2 := by
    by_cases m : B ∈ q
    · obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<B.card by rw [sz _ m]; exact hb)
      exact (row_copies q B x hx).trans (by rw [total]; simpa using cap x)
    · simp [Multiset.count_eq_zero.mpr m]
  rw [denom_double _ two]
  have := twice_doubles q
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def twoSet (s : Multiset α) := s.toFinset.filter (fun x => s.count x=2)

@[simp] theorem mem_twoSet {s : Multiset α} {x : α} : x ∈ twoSet s ↔ s.count x=2 := by
  simp only [twoSet,mem_filter,Multiset.mem_toFinset,and_iff_right_iff_imp]
  exact fun h => Multiset.count_pos.mp (by omega)

def hits (z : Multiset (α × β)) : Finset α := (twoSet z).image Prod.fst

@[simp] theorem mem_hits {z : Multiset (α × β)} {x : α} :
    x ∈ hits z ↔ ∃ y, z.count (x,y)=2 := by
  simp only [hits,mem_image,mem_twoSet,Prod.exists]
  aesop

theorem projection_count (z : Multiset (α × β)) (x : α) (y : β) :
    z.count (x,y) ≤ (z.map Prod.fst).count x := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons p z ih =>
    rcases p with ⟨a,b⟩
    simp only [Multiset.map_cons,Multiset.count_cons,Prod.mk.injEq]
    split_ifs <;> first | omega | grind

theorem two_projections (z : Multiset (α × β)) (x : α) {y v : β} (ne : y ≠ v) :
    z.count (x,y)+z.count (x,v) ≤ (z.map Prod.fst).count x := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons p z ih =>
    rcases p with ⟨a,b⟩
    simp only [Multiset.map_cons,Multiset.count_cons,Prod.mk.injEq]
    split_ifs <;> (try omega) <;> grind

theorem marker_expansion (z : Multiset (α × β)) (cap : ∀ x, (z.map Prod.fst).count x ≤ 2) :
    denom z = ∑ B ∈ (twoSet (z.map Prod.fst)).powerset, if B ⊆ hits z then 1 else 0 := by
  classical
  have inj : Set.InjOn Prod.fst (twoSet z : Set (α × β)) := by
    rintro ⟨x,y⟩ hy ⟨w,v⟩ hv eq
    change x=w at eq
    subst w
    have a := mem_twoSet.mp hy
    have b := mem_twoSet.mp hv
    by_contra hn
    have ne : y≠v := fun h => hn (h ▸ rfl)
    have := two_projections z x ne
    have := cap x
    omega
  have sub : hits z ⊆ twoSet (z.map Prod.fst) := by
    intro x hx
    obtain ⟨y,h⟩ := mem_hits.mp hx
    have := projection_count z x y
    have := cap x
    exact mem_twoSet.mpr (by omega)
  have select : (twoSet (z.map Prod.fst)).powerset.filter (fun B => B ⊆ hits z) = (hits z).powerset := by
    ext B
    simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
    exact fun h => h.trans sub
  rw [denom_double _ (fun ⟨x,y⟩ => (projection_count z x y).trans (cap x)),sum_boole,select,card_powerset]
  rw [hits,card_image_of_injOn inj]; rfl

def twins : List α → List α
  | [] => []
  | x::l => x::x::twins l

omit [DecidableEq α] in
theorem coe_twins (l : List α) : (↑(twins l) : Multiset α) = ↑l + ↑l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x ::ₘ x ::ₘ (↑(twins l) : Multiset α) = (x ::ₘ ↑l) + (x ::ₘ ↑l)
    rw [ih,Multiset.cons_add,Multiset.add_cons]

omit [DecidableEq α] [DecidableEq β] in
theorem zip_projection (w : List α) (v : List β) (h : w.length=v.length) :
    (↑(w.zip v) : Multiset (α × β)).map Prod.fst = ↑w := by
  have eq := List.unzip_zip_left h.le
  simpa using congrArg (fun l : List α => (↑l : Multiset α)) eq

theorem hit_twins (l w : List α) (v : List β) (uniq : l.Nodup)
    (cap : ∀ x, (↑(twins l ++ w) : Multiset α).count x ≤ 2)
    (full : (twins l ++ w).length=v.length)
    (ok : ∀ x ∈ l, x ∈ hits (↑((twins l ++ w).zip v) : Multiset (α × β))) :
    pairedPrefix l.length v = true := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    have nod := List.nodup_cons.mp uniq
    cases v with
    | nil => simp [twins] at full
    | cons i v =>
      cases v with
      | nil => simp [twins] at full
      | cons j v =>
        let tail : Multiset (α × β) := ↑((twins l ++ w).zip v)
        have len : (twins l ++ w).length = v.length := by simpa [twins] using full
        have cap' (a : α) : (↑(twins l ++ w) : Multiset α).count a ≤ 2 := by
          have h := cap a
          change (x ::ₘ x ::ₘ (↑(twins l ++ w) : Multiset α)).count a ≤ 2 at h
          simp only [Multiset.count_cons] at h
          omega
        have absent : (↑(twins l ++ w) : Multiset α).count x = 0 := by
          have h := cap x
          change (x ::ₘ x ::ₘ (↑(twins l ++ w) : Multiset α)).count x ≤ 2 at h
          simp only [Multiset.count_cons_self] at h
          omega
        have nx (y : β) : tail.count (x,y)=0 := by
          have h := projection_count tail x y
          rw [show tail.map Prod.fst = ↑(twins l ++ w) from zip_projection _ _ len,absent] at h
          omega
        obtain ⟨y,hy⟩ := mem_hits.mp (ok x List.mem_cons_self)
        change ((x,i) ::ₘ (x,j) ::ₘ tail).count (x,y)=2 at hy
        simp only [Multiset.count_cons,Prod.mk.injEq,true_and,nx] at hy
        have ij : i=j := by split_ifs at hy <;> grind
        have rest (a : α) (ha : a ∈ l) : a ∈ hits tail := by
          obtain ⟨b,hb⟩ := mem_hits.mp (ok a (List.mem_cons_of_mem _ ha))
          have diff : a≠x := fun e => nod.1 (e ▸ ha)
          change ((x,i) ::ₘ (x,j) ::ₘ tail).count (a,b)=2 at hb
          exact mem_hits.mpr ⟨b,by simpa [Multiset.count_cons,Prod.mk.injEq,diff] using hb⟩
        simpa [pairedPrefix,ij] using ih v nod.2 cap' len rest

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem repList {γ : Type*} {N : ℕ} (l : List γ) (e : l.length=N) : ∃ f : Fin N → γ, List.ofFn f=l := by
  subst N; exact ⟨l.get,List.ofFn_get _⟩

theorem word_exchange (w : List α) (v : List β) (len : w.length=v.length)
    (F : Multiset (α × β) → ℕ) :
    (∑ u ∈ arrangements (↑w : Multiset α), F ↑(u.zip v)) * (arrangements (↑v : Multiset β)).card =
      (arrangements (↑w : Multiset α)).card * ∑ u ∈ arrangements (↑v : Multiset β), F ↑(w.zip u) := by
  classical
  let N := w.length
  obtain ⟨c,hc⟩ := repList (N:=N) w rfl
  obtain ⟨r,hr⟩ := repList (N:=N) v len.symm
  have ch : hist c = ↑w := by rw [hist,Fin.univ_val_map,hc]
  have rh : hist r = ↑v := by rw [hist,Fin.univ_val_map,hr]
  have e := sum_exchange c r F
  rw [ch,rh,sys_card (↑w : Multiset α) (show _=N from rfl),
    sys_card (↑v : Multiset β) (show _=N from len.symm)] at e
  simp only [joint_list,hr,hc] at e
  rw [sum_word (N:=N) (↑w : Multiset α) rfl (fun u => F ↑(u.zip v)),
    sum_word (N:=N) (↑v : Multiset β) len.symm (fun u => F ↑(w.zip u))]
  exact e

noncomputable def picked (B : Finset α) (z : Multiset (α × β)) : ℕ :=
    if B ⊆ hits z then 1 else 0

theorem word_for_pairs (μ : Multiset α) (B : Finset α) (sub : B ⊆ twoSet μ) :
    ∃ tail : List α, (↑(twins B.toList ++ tail) : Multiset α)=μ := by
  let p := B.val+B.val
  have le : p ≤ μ := by
    apply Multiset.le_iff_count.mpr; intro x
    by_cases hx : x ∈ B
    · have two := mem_twoSet.mp (sub hx)
      simp [p,Multiset.count_eq_one_of_mem B.nodup (show x ∈ B.val from hx),two]
    · simp [p,Multiset.count_eq_zero.mpr (show x ∉ B.val from hx)]
  refine ⟨(μ-p).toList,?_⟩
  change (↑(twins B.toList) : Multiset α) + ↑(μ-p).toList = μ
  rw [coe_twins,Finset.coe_toList,Multiset.coe_toList]
  exact add_tsub_cancel_of_le le

/-- The probability that a specified family of doubled letters stays in single rows. -/
theorem prescribed_bound (μ : Multiset α) (v : List β) (len : μ.card=v.length)
    (b : ℕ) (rowcap : ∀ i, (↑v : Multiset β).count i ≤ b)
    (cap : ∀ x, μ.count x ≤ 2) (B : Finset α) (sub : B ⊆ twoSet μ) :
    (∑ u ∈ arrangements μ, picked B (↑(u.zip v) : Multiset (α × β))) * oddFall μ.card B.card ≤
        (arrangements μ).card * (b-1)^B.card := by
  classical
  obtain ⟨w,hw⟩ := word_for_pairs μ B sub
  let c := twins B.toList ++ w
  have cw : (↑c : Multiset α)=μ := hw
  have cl : c.length=v.length := (congrArg Multiset.card cw).trans len
  have exchange := word_exchange c v cl (picked B)
  rw [cw] at exchange
  have rv : 0 < (arrangements (↑v : Multiset β)).card := card_pos.mpr ⟨v,mem_arrange.mpr rfl⟩
  have subset : ∑ u ∈ arrangements (↑v : Multiset β), picked B (↑(c.zip u) : Multiset (α × β)) ≤
      (paired (↑v : Multiset β) B.card).card := by
    unfold picked
    rw [sum_boole]
    apply card_le_card
    intro u hu
    obtain ⟨hm,ok⟩ := mem_filter.mp hu
    have hlen : c.length=u.length := cl.trans (congrArg Multiset.card (mem_arrange.mp hm)).symm
    have pp := hit_twins B.toList w u (nodup_toList _) (fun x => by rw [hw]; exact cap x)
      hlen (fun a ha => ok (mem_toList.mp ha))
    exact mem_filter.mpr ⟨hm,by simpa using pp⟩
  have room := (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (twice_doubles μ)
  have pe := pair_bound (↑v : Multiset β) b B.card rowcap (by change 2*B.card ≤ v.length; rwa [← len])
  change _ * oddFall v.length _ ≤ _ at pe
  rw [← len] at pe
  refine Nat.le_of_mul_le_mul_right ?_ rv
  calc
    _ = ((∑ u ∈ arrangements μ, picked B (↑(u.zip v) : Multiset (α × β))) * (arrangements (↑v : Multiset β)).card) *
        oddFall μ.card B.card := by ring
    _ ≤ (arrangements μ).card * ((paired (↑v : Multiset β) B.card).card * oddFall μ.card B.card) := by
      rw [exchange, mul_assoc]; gcongr
    _ ≤ (arrangements μ).card * ((arrangements (↑v : Multiset β)).card * (b-1)^B.card) :=
      Nat.mul_le_mul_left _ pe
    _ = _ := by ring

end Minority.Double

namespace Minority.Double
open Finset

theorem oddFall_pos (N r : ℕ) (room : 2*r ≤ N) : 0 < oddFall N r := by
  induction r generalizing N with
  | zero => simp [oddFall]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (N-2) (by omega))

theorem choose_odd_refined (h r N : ℕ) (room : 2*h ≤ N) (hr : r ≤ h) :
    h.choose r * r.factorial * 2^r * (h-r+1) ≤ oddFall N r * (h+1) := by
  induction r generalizing h N with
  | zero => simp [oddFall]
  | succ r ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    have ind := ih j (N-2) (by omega) (by omega)
    have little : 2*(j+1)*(j+1) ≤ (N-1)*(j+2) := by
      have low : 2*j+1 ≤ N-1 := by omega
      have m := Nat.mul_le_mul_right (j+2) low
      nlinarith
    calc
      _ = (j.choose r * r.factorial * 2^r * (j-r+1)) * (2*(j+1)) := by
        rw [Nat.factorial_succ,pow_succ,Nat.succ_sub_succ_eq_sub]
        have e := Nat.add_one_mul_choose_eq j r
        linear_combination (r.factorial*2^r*(j-r+1)*2)*(-e)
      _ ≤ (oddFall (N-2) r * (j+1))*(2*(j+1)) := Nat.mul_le_mul_right _ ind
      _ = oddFall (N-2) r * (2*(j+1)*(j+1)) := by ring
      _ ≤ oddFall (N-2) r * ((N-1)*(j+2)) := Nat.mul_le_mul_left _ little
      _ = _ := by rw [oddFall,Nat.succ_eq_add_one]; ring

theorem choose_odd (h r N : ℕ) (room : 2*h ≤ N) (hr : r ≤ h) :
    h.choose r * r.factorial * 2^r ≤ oddFall N r * (r+1) := by
  have e := choose_odd_refined h r N room hr
  have low : h+1 ≤ (r+1)*(h-r+1) := by
    have a : h-r+r=h := Nat.sub_add_cancel hr
    nlinarith [Nat.zero_le (r*(h-r))]
  exact Nat.le_of_mul_le_mul_right (e.trans (by
    calc
      _ ≤ oddFall N r * ((r+1)*(h-r+1)) := Nat.mul_le_mul_left _ low
      _ = _ := by ring)) (by omega)

theorem exp_moment (x : ℝ) (non : 0 ≤ x) (h : ℕ) :
    ∑ r ∈ range (h+1), ((r:ℝ)+1)*x^r/r.factorial ≤ (1+x)*Real.exp x := by
  have shift : ∑ r ∈ range (h+1), (r:ℝ)*x^r/r.factorial =
      x * ∑ r ∈ range h, x^r/r.factorial := by
    rw [sum_range_succ',mul_sum]
    simp only [Nat.cast_zero,zero_mul,zero_div,add_zero]
    apply sum_congr rfl; intro r _
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  calc
    _ = (∑ r ∈ range (h+1), x^r/r.factorial) + ∑ r ∈ range (h+1), (r:ℝ)*x^r/r.factorial := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro r _; ring
    _ ≤ Real.exp x + x * Real.exp x := by
      rw [shift]; gcongr <;> apply Real.sum_le_exp_of_nonneg non
    _ = _ := by ring

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem moment_raw (μ : Multiset α) (v : List β) (len : μ.card=v.length)
    (b : ℕ) (rowcap : ∀ i, (↑v : Multiset β).count i ≤ b) (cap : ∀ x, μ.count x ≤ 2) :
    (∑ u ∈ arrangements μ, (denom (↑(u.zip v) : Multiset (α × β)) : ℝ)) ≤
    (arrangements μ).card * ∑ r ∈ range (doubles μ+1),
      ((doubles μ).choose r : ℝ) * ((b-1 : ℕ) : ℝ)^r / oddFall μ.card r := by
  classical
  let D := twoSet μ
  let per (r : ℕ) : ℝ := ((b-1 : ℕ) : ℝ)^r / oddFall μ.card r
  have expand (u : List α) (hu : u ∈ arrangements μ) :
      (denom (↑(u.zip v) : Multiset (α × β)) : ℝ) =
      ∑ B ∈ D.powerset, (picked B (↑(u.zip v) : Multiset (α × β)) : ℝ) := by
    have wu := mem_arrange.mp hu
    have l : u.length=v.length := (congrArg Multiset.card wu).trans len
    have pr := (zip_projection u v l).trans wu
    have e := marker_expansion (↑(u.zip v) : Multiset (α × β)) (fun x => by rw [pr]; exact cap x)
    rw [pr] at e
    exact_mod_cast e
  have part (B : Finset α) (hb : B ∈ D.powerset) :
      (∑ u ∈ arrangements μ, (picked B (↑(u.zip v) : Multiset (α × β)) : ℝ)) ≤
        (arrangements μ).card * per B.card := by
    have sub := mem_powerset.mp hb
    have p := prescribed_bound μ v len b rowcap cap B sub
    have room := (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (twice_doubles μ)
    have pos : (0:ℝ) < oddFall μ.card B.card := by exact_mod_cast oddFall_pos _ _ room
    unfold per
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pos).mpr
    exact_mod_cast p
  calc
    _ = ∑ B ∈ D.powerset, ∑ u ∈ arrangements μ, (picked B (↑(u.zip v) : Multiset (α × β)) : ℝ) := by
      rw [sum_congr rfl expand,sum_comm]
    _ ≤ ∑ B ∈ D.powerset, ((arrangements μ).card : ℝ) * per B.card := sum_le_sum part
    _ = _ := by
      rw [← mul_sum,sum_powerset_apply_card per]
      congr 1; apply sum_congr rfl; intro r _
      simp [per,nsmul_eq_mul,mul_div_assoc,D,twoSet,doubles]

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

theorem one_rowDen (q : Bags) : 1 ≤ rowDen q := by
  induction q using Multiset.induction_on with
  | empty => simp [rowDen]
  | cons B q ih =>
    simp only [rowDen,Multiset.map_cons,Multiset.prod_cons]
    exact Nat.mul_pos (denom_pos B) ih

theorem base_lower (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) :
    (arrangements (↑xs : Row)).card ≤ countPartitions xs k b * (k.factorial*b.factorial^k) := by
  rw [← weighted_identity xs k b len]
  calc
    _ = ∑ _ ∈ arrangements (↑xs : Row), 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum; intro w _
      have h := one_rowDen (inventory (cut b k w))
      have d := denom_pos (inventory (cut b k w))
      exact Nat.mul_pos d h

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

noncomputable def factRatio (n m : ℕ) : ℝ :=
  (m.factorial:ℝ)^(n-1)/(n.factorial:ℝ)^(m-1)
noncomputable def diag (n : ℕ) : ℝ := ((n:ℝ)+1)^(n-1)/n.factorial

theorem factRatio_succ (n m : ℕ) (hm : 0 < m) : factRatio n (m+1) =
    factRatio n m * (((m:ℝ)+1)^(n-1)/n.factorial) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold factRatio
  rw [Nat.factorial_succ (j+1)]
  simp only [Nat.cast_mul,Nat.cast_add_one,Nat.succ_sub_one,mul_pow,pow_succ (n.factorial:ℝ)]
  ring

theorem factRatio_diag (n : ℕ) (hn : 0<n) : factRatio n (n+1)=diag n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold factRatio diag
  rw [Nat.factorial_succ (j+1)]
  simp only [Nat.cast_mul,Nat.cast_add_one,Nat.succ_sub_one,mul_pow,pow_succ ((j+1).factorial:ℝ)]
  field_simp

theorem diag_step (n : ℕ) (hn : 0<n) :
    diag (n+1)=diag n * (1+1/((n:ℝ)+1))^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold diag
  rw [Nat.factorial_succ (j+1)]
  simp only [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_add_one]
  rw [show (1+1/((j:ℝ)+1+1))=((j:ℝ)+1+1+1)/(j+1+1) by field_simp,div_pow,pow_succ ((j:ℝ)+1+1)]
  field_simp

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

noncomputable def racks (μ : Row) (k b : ℕ) := equalPartitions μ.toList k b
noncomputable def fresh (μ : Row) (k b : ℕ) := (racks μ k b).filter Multiset.Nodup
def removeTwo (μ : Row) (B : Finset ℕ) : Row := μ - (B.val+B.val)

theorem mem_racks {μ : Row} {k b : ℕ} {q : Bags} :
    q ∈ racks μ k b ↔ q.sum=μ ∧ q.card=k ∧ ∀ B ∈ q,B.card=b := by
  simp [racks,equal_iff]

theorem denom_nodup {α : Type*} [DecidableEq α] (s : Multiset α) (h : s.Nodup) :
    denom s=1 := by
  apply prod_eq_one; intro x hx
  rw [Multiset.count_eq_one_of_mem h (Multiset.mem_toFinset.mp hx)]
  rfl

theorem selected_identity (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) :
    ∑ w ∈ arrangements (↑xs:Row),
      (if (inventory (cut b k w)).Nodup then rowDen (inventory (cut b k w)) else 0) =
      ((equalPartitions xs k b).filter Multiset.Nodup).card * (k.factorial*b.factorial^k) := by
  classical
  rw [weight_by_partitions xs k b len (fun q => if q.Nodup then rowDen q else 0)]
  have term (q : Bags) (hq : q ∈ equalPartitions xs k b) :
      (layouts q).card * (if q.Nodup then rowDen q else 0) =
        if q.Nodup then k.factorial*b.factorial^k else 0 := by
    split_ifs with h
    · obtain ⟨_,num,sz⟩ := (equal_iff ..).mp hq
      have e := layout_count q
      have same : q.map (fun B => B.card.factorial) = q.map (fun _ => b.factorial) :=
        Multiset.map_congr rfl (fun B hB => congrArg Nat.factorial (sz B hB))
      rw [same,denom_nodup _ h,mul_one] at e
      simpa [num,mul_comm] using e
    · simp
  rw [sum_congr rfl term,← sum_filter]
  simp

theorem fresh_upper_raw (μ : Row) (k b : ℕ) (len : μ.card=k*b) (cap : ∀ x, μ.count x ≤ 2) :
    ((fresh μ k b).card : ℝ)*(k.factorial*(b.factorial:ℝ)^k) ≤
      (arrangements μ).card * ∑ r ∈ range (doubles μ+1),
        ((doubles μ).choose r : ℝ)*((b-1:ℕ):ℝ)^r/oddFall μ.card r := by
  have l : μ.toList.length=k*b := by simpa using len
  have e := selected_identity μ.toList k b l
  rw [Multiset.coe_toList] at e
  have step : (fresh μ k b).card * (k.factorial*b.factorial^k) ≤
      ∑ w ∈ arrangements μ, denom (↑(w.zip (tags b k)) : Multiset (ℕ × ℕ)) := by
    change ((equalPartitions μ.toList k b).filter Multiset.Nodup).card * _ ≤ _
    rw [← e]
    apply sum_le_sum; intro w hw
    rw [weight_cut k b w ((congrArg Multiset.card (mem_arrange.mp hw)).trans len)]
    split <;> simp
  apply le_trans (by exact_mod_cast step) (moment_raw μ (tags b k) (by simpa) b
    (fun i => by simpa using tags_cap b k i) cap)

theorem erase_row_facts (μ : Row) (B : Finset ℕ) (h : B ⊆ twoSet μ) :
    B.val+B.val ≤ μ ∧ removeTwo μ B + (B.val+B.val)=μ ∧
      (removeTwo μ B).card=μ.card-2*B.card := by
  obtain ⟨w,ew⟩ := word_for_pairs μ B h
  have e : B.val+B.val + (↑w:Row) = μ := by
    change (↑(twins B.toList):Row)+(↑w:Row)=μ at ew
    simpa only [coe_twins,Finset.coe_toList] using ew
  have le : B.val+B.val ≤ μ := by rw [← e]; exact le_add_of_nonneg_right zero_le
  refine ⟨le,tsub_add_cancel_of_le le,?_⟩
  rw [removeTwo,Multiset.card_sub le,Multiset.card_add]; congr 1; change B.card+B.card=2*B.card; omega

theorem peel_duplicate (μ : Row) (k b : ℕ) (cap : ∀ x, μ.count x ≤ 2)
    {q : Bags} (hq : q ∈ racks μ (k+2) b) (hr : ¬q.Nodup) :
    ∃ B ∈ (twoSet μ).powersetCard b, ∃ u ∈ racks (removeTwo μ B) k b,
      B.val ::ₘ B.val ::ₘ u = q := by
  classical
  have bad := fun h => hr (Multiset.nodup_iff_count_le_one.mpr h)
  obtain ⟨A,hA⟩ := Classical.not_forall.mp bad
  have ma : A ∈ q := Multiset.count_pos.mp (by omega)
  have mb : A ∈ q.erase A := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  let u := (q.erase A).erase A
  have qeq : A ::ₘ A ::ₘ u = q := by rw [show A ::ₘ u = q.erase A from Multiset.cons_erase mb,Multiset.cons_erase ma]
  obtain ⟨tot,num,sz⟩ := mem_racks.mp hq
  have total : A+(A+u.sum)=μ := by simpa [← qeq] using tot
  have count (x : ℕ) : A.count x+(A.count x+u.sum.count x)=μ.count x := by
    simpa only [Multiset.count_add] using congrArg (Multiset.count x) total
  have nod : A.Nodup := Multiset.nodup_iff_count_le_one.mpr
    (fun x => by have := count x; have := cap x; omega)
  let B := A.toFinset
  have val : B.val=A := nod.dedup
  have sub : B ⊆ twoSet μ := by
    intro x hx
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
    have := count x
    have := cap x
    exact mem_twoSet.mpr (by omega)
  have bc : B.card=b := by change B.val.card=b; rw [val,sz A ma]
  refine ⟨B,mem_powersetCard.mpr ⟨sub,bc⟩,u,mem_racks.mpr ⟨?_,?_,?_⟩,by rwa [val]⟩
  · rw [removeTwo,← total,val,← add_assoc,add_tsub_cancel_left]
  · rw [← qeq] at num; simpa using num
  · exact fun X hX => sz X (qeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hX))

theorem racks_step (μ : Row) (k b : ℕ) (cap : ∀ x, μ.count x ≤ 2) :
    (racks μ (k+2) b).card ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ (twoSet μ).powersetCard b, (racks (removeTwo μ B) k b).card := by
  classical
  let C := (twoSet μ).powersetCard b
  let f (B : Finset ℕ) := (racks (removeTwo μ B) k b).image (fun u => B.val ::ₘ B.val ::ₘ u)
  have sub : racks μ (k+2) b ⊆ fresh μ (k+2) b ∪ C.biUnion f := by
    intro q hq
    by_cases good : q.Nodup
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,good⟩)
    · obtain ⟨B,hB,u,hu,e⟩ := peel_duplicate μ k b cap hq good
      exact mem_union_right _ (mem_biUnion.mpr ⟨B,hB,mem_image.mpr ⟨u,hu,e⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_biUnion_le ..).trans (sum_le_sum fun _ _ => card_image_le)) _))

end Minority.Double

namespace Minority.Double
open Finset Minority

@[simp] theorem twins_length {α : Type*} (v : List α) : (twins v).length=2*v.length := by
  induction v <;> simp_all [twins,Nat.mul_add]

theorem twins_inj {α : Type*} : Function.Injective (@twins α) := by
  intro l
  induction l with
  | nil => intro v h; cases v <;> simp_all [twins]
  | cons x l ih =>
    intro v h
    cases v with
    | nil => simp [twins] at h
    | cons y v =>
      have h' : x=y ∧ twins l=twins v := by simpa [twins] using h
      rw [h'.1,ih h'.2]

@[simp] theorem prefix_twins {α : Type*} [DecidableEq α] (v w : List α) :
    pairedPrefix v.length (twins v ++ w)=true := by
  induction v <;> simp_all [twins,pairedPrefix]

def joined (p : List ℕ × List ℕ) := twins p.1 ++ p.2

theorem joined_inj (a b : List ℕ × List ℕ) (len : a.1.length=b.1.length) (eq : joined a=joined b) :
    a=b := by
  have s := congrArg (List.take (twins a.1).length) eq
  have t := congrArg (List.drop (twins a.1).length) eq
  have sizes : (twins a.1).length=(twins b.1).length := by simp [len]
  unfold joined at s t
  simp only [List.take_left,List.drop_left] at s t
  rw [sizes,List.take_left] at s
  rw [sizes,List.drop_left] at t
  exact Prod.ext (twins_inj s) t

theorem sample_rows (μ : Row) (b : ℕ) (room : 2*b ≤ μ.card) (cap : ∀ x, μ.count x ≤ 2) :
    ((∑ B ∈ (twoSet μ).powersetCard b, (arrangements (removeTwo μ B)).card) * b.factorial) *
        oddFall μ.card b ≤ (arrangements μ).card := by
  classical
  let C := (twoSet μ).powersetCard b
  let P (B : Finset ℕ) := (arrangements B.val) ×ˢ (arrangements (removeTwo μ B))
  let V (B : Finset ℕ) := (P B).image joined
  have sz {B : Finset ℕ} (hB : B ∈ C) {p : List ℕ × List ℕ} (hp : p ∈ P B) : p.1.length=b :=
    (congrArg Multiset.card (mem_arrange.mp (mem_product.mp hp).1)).trans (mem_powersetCard.mp hB).2
  have single (B : Finset ℕ) (hB : B ∈ C) :
      (V B).card = (arrangements (removeTwo μ B)).card*b.factorial := by
    have e := arrange_factorial B.val
    rw [denom_nodup _ B.nodup,mul_one] at e
    change _ = B.card.factorial at e
    rw [(mem_powersetCard.mp hB).2] at e
    change ((P B).image joined).card=_
    rw [card_image_of_injOn (fun p hp q hq => joined_inj p q ((sz hB hp).trans (sz hB hq).symm)),card_product,e,mul_comm]
  have dis : (C : Set (Finset ℕ)).PairwiseDisjoint V := by
    intro B hB D hD hn
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨p,hp,ep⟩ := mem_image.mp hz
    obtain ⟨q,hq,eq⟩ := mem_image.mp hv
    obtain rfl := joined_inj p q ((sz hB hp).trans (sz hD hq).symm) (ep.trans eq.symm)
    have b1 := mem_arrange.mp (mem_product.mp hp).1
    have b2 := mem_arrange.mp (mem_product.mp hq).1
    exact hn (Finset.val_injective (b1.symm.trans b2))
  have sub : C.biUnion V ⊆ paired μ b := by
    intro z hz
    obtain ⟨B,hB,hz⟩ := mem_biUnion.mp hz
    obtain ⟨⟨v,w⟩,hp,rfl⟩ := mem_image.mp hz
    have a := mem_arrange.mp (mem_product.mp hp).1
    have d := mem_arrange.mp (mem_product.mp hp).2
    obtain ⟨_,sum,_⟩ := erase_row_facts μ B (mem_powersetCard.mp hB).1
    apply mem_filter.mpr
    constructor
    · apply mem_arrange.mpr
      change (↑(twins v):Row)+(↑w:Row)=μ
      rw [coe_twins,a,d,add_comm,sum]
    · change pairedPrefix b (twins v ++ w)=true
      rw [← sz hB hp]; exact prefix_twins v w
  have le := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl single,← sum_mul] at le
  exact (Nat.mul_le_mul_right _ le).trans (by simpa using pair_bound μ 2 b cap room)

end Minority.Double

namespace Minority.Double

theorem odd_factor_growth (a j r : ℕ) (room : j*r ≤ a) :
    (j+1)^r * r.factorial ≤ oddFall (a+2*r) r := by
  induction r with
  | zero => simp [oddFall]
  | succ r ih =>
    have ind := ih (show j*r ≤ a by nlinarith)
    have first : (j+1)*(r+1) ≤ a+2*(r+1)-1 := by rw [Nat.add_mul,one_mul]; omega
    rw [oddFall,show a+2*(r+1)-2 = a+2*r by omega,pow_succ,Nat.factorial_succ]
    calc
      _ = ((j+1)*(r+1))*((j+1)^r*r.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul first ind

theorem odd_small (b : ℕ) (hb : 4 ≤ b) : 4*b.factorial ≤ oddFall (2*b) b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    rw [oddFall,show 2*(b+1)-2=2*b by omega,Nat.factorial_succ]
    calc
      _ = (b+1)*(4*b.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem row_odd_bound (k b : ℕ) (hb : 4 ≤ b) :
    2*(k+2)*(k+1)*b.factorial ≤ oddFall ((k+2)*b) b := by
  cases k with
  | zero => simpa using odd_small b hb
  | succ j =>
    have four : 2*(j+1+2)*(j+1+1) ≤ (j+1+1)^4 := by nlinarith [Nat.zero_le (j^4),Nat.zero_le (j^3)]
    have power := four.trans (Nat.pow_le_pow_right (show 0<j+1+1 by omega) hb)
    have bound := odd_factor_growth ((j+1)*b) (j+1) b le_rfl
    rw [show (j+1)*b+2*b=(j+1+2)*b by ring] at bound
    exact (Nat.mul_le_mul_right _ power).trans bound

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

noncomputable def raw (N h b : ℕ) : ℝ := ∑ r ∈ range (h+1),
    (h.choose r : ℝ)*((b-1:ℕ):ℝ)^r/oddFall N r
noncomputable def outer (b : ℕ) : ℝ := (1+((b-1:ℕ):ℝ)/2)*Real.exp (((b-1:ℕ):ℝ)/2)
noncomputable def scale (k b : ℕ) : ℝ := k.factorial*(b.factorial:ℝ)^k
noncomputable def mass (μ : Row) (k b : ℕ) : ℝ := (racks μ k b).card * scale k b
noncomputable def delta (k b : ℕ) : ℝ :=
    ((k:ℝ)+2)*((k:ℝ)+1)*b.factorial/oddFall ((k+2)*b) b

theorem raw_le (N h b : ℕ) (room : 2*h ≤ N) : raw N h b ≤ outer b := by
  let x : ℝ := ((b-1:ℕ):ℝ)/2
  apply le_trans _ (exp_moment x (by dsimp [x]; positivity) h)
  apply sum_le_sum; intro r hr
  have rd : r ≤ h := by simpa using mem_range.mp hr
  have rat : (h.choose r : ℝ)*r.factorial*(2:ℝ)^r ≤ (oddFall N r : ℝ)*(r+1) := by
    exact_mod_cast choose_odd h r N room rd
  have pos : (0:ℝ) < oddFall N r := by exact_mod_cast oddFall_pos _ _ (by omega)
  have fact : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  dsimp [x]; rw [div_pow]; field_simp
  have num := mul_le_mul_of_nonneg_right rat (by positivity : (0:ℝ) ≤ ((b-1:ℕ):ℝ)^r)
  linarith

theorem delta_half (k b : ℕ) (hb : 4 ≤ b) : 2*delta k b ≤ 1 := by
  have pos : (0:ℝ) < oddFall ((k+2)*b) b := by exact_mod_cast oddFall_pos _ _ (by nlinarith)
  have e := row_odd_bound k b hb
  unfold delta; rw [← mul_div_assoc]
  apply (div_le_iff₀ pos).mpr
  rw [one_mul]
  exact_mod_cast (by simpa [mul_assoc] using e :
    2*((k+2)*(k+1)*b.factorial) ≤ oddFall ((k+2)*b) b)

theorem mass_step (μ : Row) (k b : ℕ) (len : μ.card=(k+2)*b) (cap : ∀ x, μ.count x ≤ 2)
    (C : ℝ) (non : 0 ≤ C) (tail : ∀ B ∈ (twoSet μ).powersetCard b,
      mass (removeTwo μ B) k b ≤ (arrangements (removeTwo μ B)).card * C) :
    mass μ (k+2) b ≤ (arrangements μ).card*(raw μ.card (doubles μ) b + delta k b*C) := by
  let P := (twoSet μ).powersetCard b
  let A : ℝ := ((k:ℝ)+2)*((k:ℝ)+1)*(b.factorial:ℝ)^2
  have a0 : 0 ≤ A := by dsimp [A]; positivity
  have rel : scale (k+2) b=scale k b*A := by
    unfold scale A
    rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_add]
    push_cast; ring
  have splitBound : ((racks μ (k+2) b).card : ℝ) ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ P, ((racks (removeTwo μ B) k b).card : ℝ) := by exact_mod_cast racks_step μ k b cap
  have sized := mul_le_mul_of_nonneg_right splitBound (by unfold scale; positivity : (0:ℝ) ≤ scale (k+2) b)
  have tail' : (∑ B ∈ P, ((racks (removeTwo μ B) k b).card:ℝ))*scale (k+2) b ≤
      (∑ B ∈ P, ((arrangements (removeTwo μ B)).card:ℝ))*A*C := by
    rw [rel]
    calc
      _ = (∑ B ∈ P, mass (removeTwo μ B) k b)*A := by
        rw [sum_mul,sum_mul]; apply sum_congr rfl; intro B _; unfold mass; ring
      _ ≤ (∑ B ∈ P, ((arrangements (removeTwo μ B)).card:ℝ)*C)*A := mul_le_mul_of_nonneg_right (sum_le_sum tail) a0
      _ = _ := by rw [← sum_mul]; ring
  have room : 2*b ≤ μ.card := by rw [len]; nlinarith
  have pos : (0:ℝ) < oddFall μ.card b := by exact_mod_cast oddFall_pos _ _ room
  have sf : (∑ B ∈ P, ((arrangements (removeTwo μ B)).card:ℝ))*b.factorial*oddFall μ.card b ≤
      (arrangements μ).card := by exact_mod_cast sample_rows μ b room cap
  have sf' : (∑ B ∈ P, ((arrangements (removeTwo μ B)).card:ℝ))*A ≤ (arrangements μ).card*delta k b := by
    unfold delta
    rw [← len,← mul_div_assoc]
    apply (le_div_iff₀ pos).mpr
    have e := mul_le_mul_of_nonneg_right sf (by positivity : (0:ℝ) ≤ ((k:ℝ)+2)*((k:ℝ)+1)*b.factorial)
    dsimp [A]; linarith
  change _ * scale (k+2) b ≤ _
  apply sized.trans
  rw [add_mul,mul_add]
  apply add_le_add (fresh_upper_raw μ _ _ len cap)
  exact (tail'.trans (mul_le_mul_of_nonneg_right sf' non)).trans_eq (mul_assoc ..)

theorem mass_trivial (μ : Row) (k b : ℕ) (small : k ≤ 1) (len : μ.card=k*b)
    (cap : ∀ x, μ.count x ≤ 2) : mass μ k b ≤ (arrangements μ).card*raw μ.card (doubles μ) b := by
  have e : racks μ k b = fresh μ k b := by
    ext q
    simp only [fresh,mem_filter,iff_self_and]
    intro h
    apply Multiset.nodup_iff_count_le_one.mpr
    intro B
    have nc := (mem_racks.mp h).2.1
    have t := Multiset.count_le_card B q
    omega
  unfold mass; rw [e]; exact fresh_upper_raw μ k b len cap

theorem uniform_mass (μ : Row) (k b : ℕ) (hb : 4 ≤ b) (len : μ.card=k*b)
    (cap : ∀ x, μ.count x ≤ 2) : mass μ k b ≤ (arrangements μ).card*(2*outer b) := by
  induction k using Nat.strong_induction_on generalizing μ with
  | h k ih =>
    have a : raw μ.card (doubles μ) b ≤ outer b := raw_le _ _ b (twice_doubles μ)
    have non : 0 ≤ outer b := by unfold outer; positivity
    cases k with
    | zero => exact (mass_trivial μ 0 b (by omega) len cap).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    | succ k =>
      cases k with
      | zero => exact (mass_trivial μ 1 b (by omega) len cap).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      | succ k =>
        apply (mass_step μ k b len cap (2*outer b) (by positivity) ?_).trans
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          have f := mul_le_mul_of_nonneg_right (delta_half k b hb) non
          linarith
        · intro B hB
          obtain ⟨sub,_,size⟩ := erase_row_facts μ B (mem_powersetCard.mp hB).1
          have bc := (mem_powersetCard.mp hB).2
          apply ih k (by omega) (removeTwo μ B)
          · rw [size,bc,len,show (k+1+1)*b=k*b+2*b by ring]; omega
          · intro x; exact (Multiset.le_iff_count.mp (tsub_le_self : removeTwo μ B ≤ μ) x).trans (cap x)

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

noncomputable def roof (b : ℕ) : ℝ := ((b:ℝ)+1)*(5/3:ℝ)^b

theorem outer_roof (b : ℕ) (hb : 0<b) : 2*outer b ≤ roof b := by
  have half : Real.exp (1/2) ≤ 5/3 := by
    have e : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2)]
  have expo : Real.exp (((b-1:ℕ):ℝ)/2) ≤ (5/3:ℝ)^b := calc
    _ = Real.exp (1/2)^(b-1) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (5/3:ℝ)^(b-1) := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  unfold outer roof
  rw [← mul_assoc]
  have eq : 2*(1+((b-1:ℕ):ℝ)/2)=(b:ℝ)+1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [eq]; exact mul_le_mul_of_nonneg_left expo (by positivity)

theorem transpose_of_mass (μ : Row) (n m : ℕ) (hn : 0<n) (lt : n < m) (len : μ.card=n*m)
    (h : mass μ n m ≤ (arrangements μ).card*factRatio n m) :
    (racks μ n m).card ≤ (racks μ m n).card := by
  have rev := base_lower μ.toList m n (by simpa [Nat.mul_comm] using len)
  rw [Multiset.coe_toList] at rev
  have lower : ((arrangements μ).card:ℝ) ≤ (racks μ m n).card*scale m n := by unfold racks scale; exact_mod_cast rev
  have scales : scale m n*factRatio n m=scale n m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    unfold scale factRatio; simp only [Nat.succ_sub_one,pow_succ]; field_simp
  have pos : 0 < scale n m := by unfold scale; positivity
  have more := mul_le_mul_of_nonneg_right lower (by unfold factRatio; positivity : 0 ≤ factRatio n m)
  rw [mul_assoc,scales] at more
  exact_mod_cast (le_of_mul_le_mul_right (h.trans more) pos)

theorem roof_rectangle (μ : Row) (n m : ℕ) (hn : 0<n) (lt : n < m) (len : μ.card=n*m)
    (cap : ∀ x, μ.count x ≤ 2) (hm : 4 ≤ m) (h : roof m ≤ factRatio n m) :
    (racks μ n m).card ≤ (racks μ m n).card :=
  transpose_of_mass μ n m hn lt len ((uniform_mass μ n m hm len cap).trans
    (mul_le_mul_of_nonneg_left ((outer_roof _ (by omega)).trans h) (by positivity)))

theorem roof_step (m : ℕ) (hm : 5 ≤ m) : roof (m+1) ≤ roof m*2 := by
  unfold roof; rw [pow_succ,Nat.cast_add_one]
  have low : (5:ℝ) ≤ m := by exact_mod_cast hm
  have step : ((m:ℝ)+1+1)*(5/3) ≤ ((m:ℝ)+1)*2 := by linarith
  have e := mul_le_mul_of_nonneg_right step (by positivity : (0:ℝ) ≤ (5/3:ℝ)^m)
  linarith

theorem roof_interval (n start : ℕ) (pos : 5 ≤ start) (base : roof start ≤ factRatio n start)
    (grow : 2 ≤ ((start:ℝ)+1)^(n-1)/n.factorial) {m : ℕ} (hm : start ≤ m) :
    roof m ≤ factRatio n m := by
  induction m,hm using Nat.le_induction with
  | base => exact base
  | succ m hm ih =>
    rw [factRatio_succ n m (by omega)]
    apply (roof_step m (by omega)).trans
    apply mul_le_mul ih _ (by norm_num) (by unfold factRatio; positivity)
    apply grow.trans; gcongr

theorem roof_diag (n : ℕ) (hn : 16 ≤ n) : roof (n+1) ≤ diag n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [roof,diag,Nat.factorial]
  | succ n hn ih =>
    have high : (16:ℝ) ≤ n := by exact_mod_cast hn
    have grow : (15:ℝ)/8 ≤ (1+1/((n:ℝ)+1))^n := by
      apply le_trans _ (one_add_mul_le_pow (a:=(1/((n:ℝ)+1))) (by linarith [show (0:ℝ) < 1/((n:ℝ)+1) by positivity]) n)
      rw [mul_one_div]
      have h : (7:ℝ)/8 ≤ n/((n:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    rw [diag_step n (by omega)]
    apply le_trans _ (mul_le_mul ih grow (by norm_num) (by unfold diag; positivity))
    unfold roof
    rw [pow_succ _ (n+1),Nat.cast_add_one,Nat.cast_add_one]
    have b : ((n:ℝ)+1+1+1)*(5/3) ≤ ((n:ℝ)+1+1)*(15/8) := by linarith
    have e := mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ (5/3:ℝ)^(n+1))
    linarith

def startAt : ℕ → ℕ
  | 2 => 9
  | 3 => 7
  | 4 => 7
  | 5 => 8
  | n => if n<16 then n+2 else n+1

theorem all_far (n m : ℕ) (hn : 2 ≤ n) (hm : startAt n ≤ m) : roof m ≤ factRatio n m := by
  by_cases big : 16 ≤ n
  · have b := roof_diag n big
    have start : startAt n=n+1 := by unfold startAt; split <;> simp_all
    rw [start] at hm
    apply roof_interval n (n+1) (by omega) (by rwa [factRatio_diag n (by omega)]) _ hm
    have lower : 2 ≤ diag n := by
      apply le_trans _ b
      unfold roof
      have one := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/3) (n:=n+1)
      calc
        (2:ℝ) ≤ (n+1:ℕ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) one
    apply lower.trans; unfold diag; gcongr; simp
  · have bound : n ≤ 15 := by omega
    interval_cases n <;> apply roof_interval _ _ (by decide) _ _ hm <;>
      norm_num [startAt,roof,factRatio,Nat.factorial]

end Minority.Double

namespace Minority.Double
open Finset Minority

theorem raw_mono (N h H b : ℕ) (sub : h ≤ H) : raw N h b ≤ raw N H b := by
  unfold raw
  calc
    _ ≤ ∑ r ∈ range (h+1), (H.choose r:ℝ)*((b-1:ℕ):ℝ)^r/oddFall N r := by
      apply sum_le_sum; intro r _; gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)

def rawQ (N h b : ℕ) : ℚ := ∑ r ∈ range (h+1), (h.choose r:ℚ)*((b-1:ℕ):ℚ)^r/oddFall N r
def deltaQ (k b : ℕ) : ℚ := ((k:ℚ)+2)*((k:ℚ)+1)*b.factorial/oddFall ((k+2)*b) b
def roofQ (b : ℕ) : ℚ := ((b:ℚ)+1)*(5/3:ℚ)^b
def ratioQ (n m : ℕ) : ℚ := (m.factorial:ℚ)^(n-1)/(n.factorial:ℚ)^(m-1)

theorem rat_raw (N h b : ℕ) : (rawQ N h b : ℝ)=raw N h b := by simp [rawQ,raw]
theorem rat_delta (k b : ℕ) : (deltaQ k b : ℝ)=delta k b := by simp [deltaQ,delta]
theorem rat_roof (b : ℕ) : (roofQ b : ℝ)=roof b := by simp [roofQ,roof]
theorem rat_ratio (n m : ℕ) : (ratioQ n m : ℝ)=factRatio n m := by simp [ratioQ,factRatio]

def passes (n m : ℕ) : Prop := rawQ (n*m) (n*m/2) m + deltaQ (n-2) m * roofQ m ≤ ratioQ n m
instance (n m : ℕ) : Decidable (passes n m) := inferInstanceAs (Decidable (_ ≤ (_ : ℚ)))

theorem finite_criterion (μ : Row) (k b : ℕ) (hb : 4 ≤ b) (lt : k+2 < b)
    (len : μ.card=(k+2)*b) (cap : ∀ x, μ.count x ≤ 2) (h : passes (k+2) b) :
    (racks μ (k+2) b).card ≤ (racks μ b (k+2)).card := by
  apply transpose_of_mass μ (k+2) b (by omega) lt len
  have step := mass_step μ k b len cap (2*outer b) (by unfold outer; positivity) (by
    intro B hB
    have bc := (mem_powersetCard.mp hB).2
    have sz := (erase_row_facts μ B (mem_powersetCard.mp hB).1).2.2
    apply uniform_mass _ k b hb (by rw [sz,bc,len,show (k+2)*b=k*b+2*b by ring]; omega)
    intro x; exact (Multiset.le_iff_count.mp (tsub_le_self : removeTwo μ B ≤ μ) x).trans (cap x))
  apply step.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := twice_doubles μ
  have dm := raw_mono μ.card (doubles μ) (μ.card/2) b (by omega)
  have de := mul_le_mul_of_nonneg_left (outer_roof b (by omega)) (by unfold delta; positivity : 0 ≤ delta k b)
  apply (add_le_add dm de).trans
  unfold passes at h
  have := (Rat.cast_le (K:=ℝ)).mpr h
  simpa only [Rat.cast_add,Rat.cast_mul,rat_raw,rat_delta,rat_roof,rat_ratio,Nat.add_sub_cancel_right,← len] using this

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem small_diagonal (n : ℕ) (lo : 6 ≤ n) (hi : n ≤ 15) : passes n (n+1) := by
  interval_cases n <;> decide +kernel

end Minority.Double

namespace Minority.Double
open Finset Minority

def options (μ : Row) (b : ℕ) : Finset Row := μ.powerset.toFinset.filter (fun B => B.card=b)
@[simp] theorem mem_options {μ B : Row} {b : ℕ} : B ∈ options μ b ↔ B ≤ μ ∧ B.card=b := by
  simp [options]

theorem row_in_sum (q : Bags) {B : Row} (mem : B ∈ q) : B ≤ q.sum := by
  rw [← Multiset.cons_erase mem,Multiset.sum_cons]
  exact le_add_of_nonneg_right zero_le

theorem copy_total {q : Bags} {B : Row} {j : ℕ} (h : j ≤ q.count B) : j • B ≤ q.sum := by
  obtain ⟨u,eq⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp h)
  rw [eq,Multiset.sum_add,Multiset.sum_replicate]
  exact le_add_of_nonneg_right zero_le

theorem copy_fiber (μ B : Row) (k b j : ℕ) (sz : B.card=b) (jk : j ≤ k) (fit : j • B ≤ μ) :
    ((racks μ k b).filter (fun q => j ≤ q.count B)).card = (racks (μ-j•B) (k-j) b).card := by
  classical
  let f (u : Bags) := Multiset.replicate j B + u
  have eq : (racks μ k b).filter (fun q => j ≤ q.count B) =
      (racks (μ-j•B) (k-j) b).image f := by
    ext q
    simp only [mem_filter,mem_racks,mem_image]
    constructor
    · rintro ⟨⟨tot,num,all⟩,c⟩
      obtain ⟨u,rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp c)
      simp only [Multiset.sum_add,Multiset.sum_replicate] at tot
      simp only [Multiset.card_add,Multiset.card_replicate] at num
      exact ⟨u,⟨by rw [← tot,add_tsub_cancel_left],by omega,fun A h => all A (Multiset.mem_add.mpr (Or.inr h))⟩,rfl⟩
    · rintro ⟨u,⟨tot,num,all⟩,rfl⟩
      change ((Multiset.replicate j B+u).sum=μ ∧ (Multiset.replicate j B+u).card=k ∧ _) ∧ _
      refine ⟨⟨by rw [Multiset.sum_add,Multiset.sum_replicate,tot,add_tsub_cancel_of_le fit],
        by rw [Multiset.card_add,Multiset.card_replicate,num]; omega,?_⟩,?_⟩
      · intro A hA
        rcases Multiset.mem_add.mp hA with m|m
        · exact (Multiset.eq_of_mem_replicate m) ▸ sz
        · exact all _ m
      · exact Multiset.le_count_iff_replicate_le.mpr (le_add_of_nonneg_right zero_le)
  rw [eq,card_image_of_injective _ (fun _ _ => add_left_cancel)]

theorem pointed (μ : Row) (k b : ℕ) (hb : 0<b) (cap : ∀ x, μ.count x ≤ 2) :
    (k+2)*(racks μ (k+2) b).card =
    (∑ B ∈ options μ b, (racks (μ-B) (k+1) b).card) +
    ∑ B ∈ options μ b, if B+B ≤ μ then (racks (μ-(B+B)) k b).card else 0 := by
  classical
  let R := racks μ (k+2) b
  let U := options μ b
  have support {q : Bags} (hq : q ∈ R) : q.toFinset ⊆ U := by
    obtain ⟨tot,_,sizes⟩ := mem_racks.mp hq
    intro B hb
    exact mem_options.mpr ⟨tot ▸ row_in_sum q (Multiset.mem_toFinset.mp hb),sizes B (Multiset.mem_toFinset.mp hb)⟩
  have count (q : Bags) (hq : q ∈ R) : k+2 = ∑ B ∈ U, q.count B := by
    rw [← (mem_racks.mp hq).2.1,← Multiset.toFinset_sum_count_eq q]
    apply sum_subset (support hq)
    intro B _ h
    exact Multiset.count_eq_zero.mpr (fun m => h (Multiset.mem_toFinset.mpr m))
  have split (q : Bags) (hq : q ∈ R) (B : Row) (hm : B ∈ U) :
      q.count B=(if 1 ≤ q.count B then 1 else 0)+(if 2 ≤ q.count B then 1 else 0) := by
    obtain ⟨x,inB⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [(mem_options.mp hm).2]; exact hb)
    have c := row_copies q B x inB
    rw [(mem_racks.mp hq).1] at c
    have := cap x
    split_ifs <;> omega
  have first (B : Row) (hB : B ∈ U) :
      (∑ q ∈ R, if 1 ≤ q.count B then 1 else 0) = (racks (μ-B) (k+1) b).card := by
    rw [sum_boole]; simpa [R] using copy_fiber μ B (k+2) b 1 (mem_options.mp hB).2 (by omega) (by simpa using (mem_options.mp hB).1)
  have second (B : Row) (hB : B ∈ U) :
      (∑ q ∈ R, if 2 ≤ q.count B then 1 else 0) = if B+B ≤ μ then (racks (μ-(B+B)) k b).card else 0 := by
    rw [sum_boole]
    split_ifs with t
    · simpa [R,two_nsmul] using copy_fiber μ B (k+2) b 2 (mem_options.mp hB).2 (by omega) (by simpa [two_nsmul] using t)
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨m,c⟩ := mem_filter.mp hq
      have e := copy_total c
      rw [two_nsmul,(mem_racks.mp m).1] at e
      exact t e
  calc
    _ = ∑ _ ∈ R, (k+2) := by simp [R,mul_comm]
    _ = ∑ B ∈ U, ∑ q ∈ R, q.count B := by rw [sum_congr rfl count,sum_comm]
    _ = ∑ B ∈ U, ((∑ q ∈ R, if 1 ≤ q.count B then 1 else 0)+(∑ q ∈ R, if 2 ≤ q.count B then 1 else 0)) := by
      apply sum_congr rfl; intro B hB
      rw [← sum_add_distrib]; apply sum_congr rfl; intro q hq; exact split q hq B hB
    _ = _ := by
      rw [sum_add_distrib,sum_congr rfl first,sum_congr rfl second]

end Minority.Double

namespace Minority.Double
open Finset Minority

def ones (μ : Row) := μ.toFinset.filter (fun x => μ.count x=1)
@[simp] theorem mem_ones {μ : Row} {x : ℕ} : x ∈ ones μ ↔ μ.count x=1 := by
  simp only [ones,mem_filter,Multiset.mem_toFinset,and_iff_right_iff_imp]
  exact fun h => Multiset.count_pos.mp (by omega)

theorem counts_one_two (μ : Row) (cap : ∀ x, μ.count x ≤ 2) :
    (ones μ).card+2*(twoSet μ).card = μ.card := by
  calc
    _ = ∑ x ∈ μ.toFinset, ((if μ.count x=1 then 1 else 0)+(if μ.count x=2 then 2 else 0)) := by
      rw [sum_add_distrib,sum_boole,← sum_filter]; simp [ones,twoSet,mul_comm]
    _ = ∑ x ∈ μ.toFinset, μ.count x := by
      apply sum_congr rfl; intro x hx
      have p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
      have c := cap x
      split_ifs <;> omega
    _ = _ := Multiset.toFinset_sum_count_eq _

@[simp] theorem count_val_letters (A : Finset ℕ) (x : ℕ) :
    A.val.count x = if x ∈ A then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem A.nodup h
  · exact Multiset.count_eq_zero.mpr h

abbrev Code := Finset ℕ × (Finset ℕ × Finset ℕ)
def codes (D S : Finset ℕ) : Finset Code := D.powerset.biUnion (fun T =>
    (((D\T).powerset) ×ˢ S.powerset).image (fun p => (T,p)))

@[simp] theorem mem_codes (D S : Finset ℕ) (p : Code) : p ∈ codes D S ↔
    p.1 ⊆ D ∧ p.2.1 ⊆ D\p.1 ∧ p.2.2 ⊆ S := by
  rcases p with ⟨t,l,s⟩
  simp [codes]

def pack (p : Code) : Row := (p.1.val+p.1.val)+(p.2.1.val+p.2.2.val)
def extract (μ B : Row) : Code := (twoSet B,(B.toFinset ∩ twoSet μ)\twoSet B,B.toFinset\twoSet μ)

theorem extract_ok (μ B : Row) (le : B ≤ μ) (cap : ∀ x, μ.count x ≤ 2) :
    extract μ B ∈ codes (twoSet μ) (ones μ) := by
  rw [mem_codes]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have z := mem_twoSet.mp hx
    have := Multiset.le_iff_count.mp le x
    have := cap x
    exact mem_twoSet.mpr (by omega)
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,(mem_sdiff.mp hx).2⟩
  · intro x hx
    obtain ⟨a,c⟩ := mem_sdiff.mp hx
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp a)
    have := Multiset.le_iff_count.mp le x
    have := cap x
    exact mem_ones.mpr (by simp only [mem_twoSet] at c; omega)

theorem recover_row (μ B : Row) (le : B ≤ μ) (cap : ∀ x, μ.count x ≤ 2) : pack (extract μ B)=B := by
  apply Multiset.ext.mpr; intro x
  have p := Multiset.le_iff_count.mp le x
  have p' := cap x
  simp only [pack,extract,Multiset.count_add,count_val_letters,mem_twoSet,mem_sdiff,mem_inter,
    Multiset.mem_toFinset,← Multiset.count_pos]
  split_ifs <;> omega

theorem pack_spec (μ : Row) (p : Code) (hp : p ∈ codes (twoSet μ) (ones μ)) :
    pack p ≤ μ ∧ extract μ (pack p)=p ∧
    twoSet (μ-pack p) = (twoSet μ\p.1)\p.2.1 := by
  obtain ⟨subT,subL,subS⟩ := (mem_codes ..).mp hp
  have data (x : ℕ) :
      (x ∈ p.1 → μ.count x=2) ∧ (x ∈ p.2.1 → μ.count x=2 ∧ x ∉ p.1) ∧
      (x ∈ p.2.2 → μ.count x=1) := ⟨fun h => mem_twoSet.mp (subT h),fun h =>
      ⟨mem_twoSet.mp (mem_sdiff.mp (subL h)).1,(mem_sdiff.mp (subL h)).2⟩,fun h => mem_ones.mp (subS h)⟩
  have each (x : ℕ) : (pack p).count x =
      ((if x ∈ p.1 then 1 else 0)+(if x ∈ p.1 then 1 else 0))+
        ((if x ∈ p.2.1 then 1 else 0)+(if x ∈ p.2.2 then 1 else 0)) := by simp only [pack,Multiset.count_add,count_val_letters]
  have test (x : ℕ) := data x
  refine ⟨Multiset.le_iff_count.mpr (fun x => ?_),Prod.ext ?_ (Prod.ext ?_ ?_),?_⟩
  · obtain ⟨t,l,s⟩ := data x; rw [each]; split_ifs <;> grind
  all_goals
    ext x
    obtain ⟨t,l,s⟩ := data x
    simp only [extract,mem_twoSet,mem_inter,mem_sdiff,Multiset.mem_toFinset,← Multiset.count_pos,
      Multiset.count_sub,each]
    split_ifs <;> grind

theorem pack_size (p : Code) : (pack p).card=2*p.1.card+p.2.1.card+p.2.2.card := by
  simp [pack]; omega

theorem sum_codes (D S : Finset ℕ) (f : Code → ℕ) :
    ∑ p ∈ codes D S, f p = ∑ t ∈ D.powerset, ∑ l ∈ (D\t).powerset, ∑ a ∈ S.powerset, f (t,l,a) := by
  unfold codes
  rw [sum_biUnion]
  · apply sum_congr rfl; intro t _
    rw [sum_image (fun p _ q _ h => congrArg Prod.snd h),sum_product]
  · intro t _ v _ ne
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,eq⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst eq).symm

end Minority.Double

namespace Minority.Double
open Finset Minority

def choiceSum (d s b : ℕ) (F : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (d+1), d.choose j *
    ∑ l ∈ range (d-j+1), (d-j).choose l *
      (if 2*j+l ≤ b then s.choose (b-(2*j+l)) * F (d-j-l) else 0)

theorem single_pick (S : Finset ℕ) (t b c : ℕ) :
    (∑ A ∈ S.powerset, if t+A.card=b then c else 0) =
      if t ≤ b then S.card.choose (b-t)*c else 0 := by
  by_cases h : t ≤ b
  · rw [if_pos h]
    have e (A : Finset ℕ) : t+A.card=b ↔ A.card=b-t := by omega
    simp_rw [e]
    rw [← sum_filter]
    have eq : S.powerset.filter (fun A => A.card=b-t) = S.powersetCard (b-t) := by ext A; simp
    rw [eq,sum_const,card_powersetCard]; simp
  · rw [if_neg h]; apply sum_eq_zero; intro A _; rw [if_neg (by omega)]

theorem code_sum (μ : Row) (b : ℕ) (cap : ∀ x, μ.count x ≤ 2) (F : ℕ → ℕ) :
    (∑ B ∈ options μ b, F (doubles (μ-B))) = choiceSum (doubles μ) (ones μ).card b F := by
  classical
  let D := twoSet μ
  let S := ones μ
  let Q (B : Row) := if B.card=b then F (doubles (μ-B)) else 0
  have bij : (∑ B ∈ μ.powerset.toFinset, Q B) =
      ∑ p ∈ codes D S, Q (pack p) := by
    apply sum_bij (fun B _ => extract μ B)
    · intro B hb; exact extract_ok μ B (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hb)) cap
    · intro A hA B hB eq
      have eA := recover_row μ A (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hA)) cap
      have eB := recover_row μ B (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hB)) cap
      exact eA.symm.trans ((congrArg pack eq).trans eB)
    · intro p hp
      have m := pack_spec μ p hp
      exact ⟨pack p,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr m.1),m.2.1⟩
    · intro B hb; rw [recover_row μ B (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hb)) cap]
  have val (p : Code) (hp : p ∈ codes D S) : Q (pack p) =
      if 2*p.1.card+p.2.1.card+p.2.2.card=b then F (D.card-p.1.card-p.2.1.card) else 0 := by
    have a := (mem_codes ..).mp hp
    have e := (pack_spec μ p hp).2.2
    change twoSet (μ-pack p) = (D\p.1)\p.2.1 at e
    have sz := congrArg Finset.card e
    rw [card_sdiff_of_subset a.2.1,card_sdiff_of_subset a.1] at sz
    unfold Q; rw [pack_size,show doubles (μ-pack p) = _ from sz]
  rw [options,sum_filter]
  change ∑ B ∈ μ.powerset.toFinset, Q B = _
  rw [bij,sum_congr rfl val,sum_codes]
  change _ = choiceSum D.card S.card b F
  unfold choiceSum
  calc
    _ = ∑ t ∈ D.powerset, ∑ l ∈ (D\t).powerset,
        (if 2*t.card+l.card ≤ b then S.card.choose (b-(2*t.card+l.card))*F (D.card-t.card-l.card) else 0) := by
      apply sum_congr rfl; intro t _
      apply sum_congr rfl; intro l _
      exact single_pick S (2*t.card+l.card) b (F (D.card-t.card-l.card))
    _ = ∑ t ∈ D.powerset, ∑ l ∈ range (D.card-t.card+1), (D.card-t.card).choose l *
        (if 2*t.card+l ≤ b then S.card.choose (b-(2*t.card+l))*F (D.card-t.card-l) else 0) := by
      apply sum_congr rfl; intro t ht
      rw [sum_powerset_apply_card (fun l => if 2*t.card+l ≤ b then
        S.card.choose (b-(2*t.card+l))*F (D.card-t.card-l) else 0),card_sdiff_of_subset (mem_powerset.mp ht)]
      simp
    _ = _ := by
      rw [sum_powerset_apply_card (fun j => ∑ l ∈ range (D.card-j+1), (D.card-j).choose l *
        (if 2*j+l ≤ b then S.card.choose (b-(2*j+l))*F (D.card-j-l) else 0))]; simp

theorem repeat_options (μ : Row) (b : ℕ) (cap : ∀ x, μ.count x ≤ 2) (F : ℕ → ℕ) :
    (∑ B ∈ options μ b, if B+B ≤ μ then F (doubles (μ-(B+B))) else 0) =
      (doubles μ).choose b * F (doubles μ-b) := by
  let D := twoSet μ
  let U := (options μ b).filter (fun B => B+B ≤ μ)
  have eq : U = (D.powersetCard b).image Finset.val := by
    ext A; change A ∈ (options μ b).filter _ ↔ _
    simp only [mem_filter,mem_options,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,sz⟩,both⟩
      have bound (x : ℕ) : A.count x + A.count x ≤ μ.count x := by
        simpa using Multiset.le_iff_count.mp both x
      have nod : A.Nodup := Multiset.nodup_iff_count_le_one.mpr (fun x => by have := bound x; have := cap x; omega)
      have val : A.toFinset.val=A := nod.dedup
      refine ⟨A.toFinset,⟨?_,by change A.toFinset.val.card=b; rwa [val]⟩,val⟩
      intro x hx
      have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
      have := bound x; have := cap x
      exact mem_twoSet.mpr (by omega)
    · rintro ⟨B,⟨sub,count⟩,rfl⟩
      have fit := (erase_row_facts μ B sub).1
      exact ⟨⟨(le_add_of_nonneg_right zero_le).trans fit,count⟩,fit⟩
  have hitsRem {B : Finset ℕ} (sub : B ⊆ D) : twoSet (μ-(B.val+B.val))=D\B := by
    ext x
    simp only [mem_twoSet,Multiset.count_sub,Multiset.count_add,count_val_letters,mem_sdiff,D]
    by_cases hx : x ∈ B
    · have := mem_twoSet.mp (sub hx); simp [hx,this]
    · simp [hx]
  rw [← sum_filter]
  change ∑ B ∈ U, F (doubles (μ-(B+B))) = _
  rw [eq,sum_image Finset.val_injective.injOn]
  have e (B : Finset ℕ) (hb : B ∈ D.powersetCard b) : F (doubles (μ-(B.val+B.val)))=F (doubles μ-b) := by
    obtain ⟨sub,count⟩ := mem_powersetCard.mp hb
    congr 1
    change (twoSet (μ-(B.val+B.val))).card=D.card-b
    rw [hitsRem sub,card_sdiff_of_subset sub,count]
  rw [sum_congr rfl e,sum_const,card_powersetCard]; rfl

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

def coefficient (b k d : ℕ) (one two : ℕ → ℕ) : ℕ :=
  (choiceSum d ((k+2)*b-2*d) b one + d.choose b * two (d-b))/(k+2)

def sparseCount (b : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | 1,_ => 1
  | k+2,d => coefficient b k d (sparseCount b (k+1)) (sparseCount b k)

theorem one_rack (μ : Row) (k b : ℕ) (low : k ≤ 1) (len : μ.card=k*b) :
    (racks μ k b).card=1 := by
  interval_cases k
  · have z : μ=0 := Multiset.card_eq_zero.mp (by simpa using len)
    subst μ
    have e : racks 0 0 b = {0} := by
      ext q; simp only [mem_racks,mem_singleton,Multiset.card_eq_zero]; constructor
      · exact fun h => h.2.1
      · rintro rfl; simp
    rw [e,card_singleton]
  · have e : racks μ 1 b = {{μ}} := by
      ext q
      simp only [mem_racks,mem_singleton]
      constructor
      · rintro ⟨tot,num,_⟩
        obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp num
        simpa using congrArg (fun a : Row => ({a} : Bags)) tot
      · rintro rfl; simpa using len
    rw [e,card_singleton]

/-- A pointed block accounts for each copy of every possible row, including its second copy. -/
theorem exact_sparse (μ : Row) (k b : ℕ) (hb : 0<b) (len : μ.card=k*b) (cap : ∀ x, μ.count x ≤ 2) :
    (racks μ k b).card=sparseCount b k (doubles μ) := by
  induction k using Nat.strong_induction_on generalizing μ with
  | h k ih =>
    cases k with
    | zero => exact one_rack μ 0 b (by decide) len
    | succ k =>
      cases k with
      | zero => exact one_rack μ 1 b (by decide) len
      | succ k =>
        have e := pointed μ k b hb cap
        have single (B : Row) (hB : B ∈ options μ b) : (racks (μ-B) (k+1) b).card =
            sparseCount b (k+1) (doubles (μ-B)) := by
          obtain ⟨sub,sz⟩ := mem_options.mp hB
          apply ih (k+1) (by omega) (μ-B)
          · rw [Multiset.card_sub sub,sz,len,show (k+1+1)*b=(k+1)*b+b by ring]; omega
          · exact fun x => (Multiset.le_iff_count.mp tsub_le_self x).trans (cap x)
        have duo (B : Row) (hB : B ∈ options μ b) :
            (if B+B ≤ μ then (racks (μ-(B+B)) k b).card else 0) =
            (if B+B ≤ μ then sparseCount b k (doubles (μ-(B+B))) else 0) := by
          split_ifs with t
          · apply ih k (by omega) _
            · rw [Multiset.card_sub t,Multiset.card_add,(mem_options.mp hB).2,len,show (k+1+1)*b=k*b+2*b by ring]; omega
            · exact fun x => (Multiset.le_iff_count.mp tsub_le_self x).trans (cap x)
          · rfl
        rw [sum_congr rfl single,code_sum μ b cap,sum_congr rfl duo,repeat_options μ b cap] at e
        have sz := counts_one_two μ cap
        have o : (ones μ).card = (k+2)*b-2*doubles μ := by change _ + 2*doubles μ=μ.card at sz; change μ.card=(k+2)*b at len; omega
        rw [o] at e
        rw [sparseCount,coefficient,← e,Nat.mul_div_cancel_left _ (by omega)]

theorem original_racks (xs : List ℕ) (k b : ℕ) :
    countPartitions xs k b=(racks (↑xs:Row) k b).card := by
  unfold countPartitions
  congr 1; ext q
  rw [equal_iff,mem_racks]

theorem original_sparse (xs : List ℕ) (k b : ℕ) (hb : 0<b) (len : xs.length=k*b) (cap : ∀ x, xs.count x ≤ 2) :
    countPartitions xs k b=sparseCount b k (doubles (↑xs:Row)) := by
  rw [original_racks]; exact exact_sparse _ _ _ hb len (fun x => by simpa using cap x)

end Minority.Double

namespace Minority.Double
open Finset

def tableEntry (b k d : ℕ) (t : ℕ → ℕ → ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | k+2 => coefficient b k d (t (k+1)) (t k)

def checksTable (b K H : ℕ) (t : ℕ → ℕ → ℕ) : Bool :=
    (List.range (K+1)).all (fun k => (List.range (H+1)).all (fun d => t k d == tableEntry b k d t))

theorem coefficient_congr (b k d : ℕ) {f g f' g' : ℕ → ℕ}
    (one : ∀ j ≤ d, f j=f' j) (two : ∀ j ≤ d,g j=g' j) :
    coefficient b k d f g=coefficient b k d f' g' := by
  have e : choiceSum d ((k+2)*b-2*d) b f=choiceSum d ((k+2)*b-2*d) b f' := by
    unfold choiceSum
    apply sum_congr rfl; intro j _
    congr 1; apply sum_congr rfl; intro l _
    rw [one _ (by omega)]
  unfold coefficient; rw [e,two _ (by omega)]

theorem table_sound (b K H : ℕ) (t : ℕ → ℕ → ℕ) (checked : checksTable b K H t=true)
    (k d : ℕ) (hk : k ≤ K) (hd : d ≤ H) : sparseCount b k d=t k d := by
  have get (i j : ℕ) (hi : i ≤ K) (hj : j ≤ H) : t i j=tableEntry b i j t := by
    have e := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (by simpa [beq_iff_eq] using List.all_eq_true.mp e j (List.mem_range.mpr (by omega)))
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    rw [get k d hk hd]
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        exact coefficient_congr b k d (fun j hj => ih (k+1) (by omega) j (by omega) (by omega))
          (fun j hj => ih k (by omega) j (by omega) (by omega))

end Minority.Double

namespace Minority.Double
open Finset Minority

/-- Small integer witnesses. The kernel verifies every row against the pointed recurrence. -/
def witnessRows : ℕ → List (List ℕ)
  | 2 => [
    [1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1],
    [3,2,2,4,8,12,18,24,32],
    [15,9,6,5,11,30,69,133,241],
    [105,60,36,23,17,36,116,341,875],
    [945,525,300,177,109,73,127,439,1581],
    [10395,5670,3150,1785,1035,618,388,529,1719],
    [135135,72765,39690,21945,12315,7029,4096,2461,2664],
    [2027025,1081080,582120,316575,173985,96720,54462,31133,18155]]
  | 3 => [
    [1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1,1],
    [10,7,5,4,10,20,35,56,84,120],
    [280,175,110,70,46,46,133,408,1045,2352],
    [15400,9100,5390,3205,1918,1160,715,973,2786,10872],
    [1401400,800800,458150,262570,150850,86960,50365,29365,21515,28257],
    [190590400,106506400,59559500,33337150,18682300,10485860,5896960,3324475,1880060,1067500]]
  | 4 => [
    [1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1],
    [35,25,18,13,10,25,52,98,168,270,412,605,858],
    [5775,3675,2345,1500,962,620,405,688,2142,6636,17990,43560,96349],
    [2627625,1576575,947100,569625,343000,206800,124875,75565,45885,52024,110010,421162,1677637],
    [2546168625,1474097625,853978125,495044550,287156100,166675950,96810525,56272125,32736305,19063485,11115405,10147577,13073973],
    [4509264634875,2548714793625,1441131441750,815175986625,461279568750,261121810950,147873743325,83774781825,47480832175,26922695625,15273248130,8669234805,4923783480]]
  | 5 => [
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [126,91,66,48,35,26,66,143,280,504,852,1369,2112,3146,4550,6415,8848,11968],
    [126126,81081,52206,33663,21735,14051,9096,5901,5637,11424,37908,119438,333696,844701,1972455,4306393,8881600,17435721],
    [488864376,295891596,179225046,108636528,65895060,39996201,24292086,14763441,8978298,5463990,3328101,3703119,5871987,18203220,76522446,306005700,1094022384,3535835406],
    [5194672859376,3030225834636,1768344664086,1032359346018,602925583260,352259008101,205884154476,120376947306,70407855588,41196010590,24112706751,14118757191,8270145576,6008969280,5666260236,7668483404,18005280787,73560242128],
    [123378675083039376,70198211685177576,39950064514436076,22741195554835758,12948286740348960,7374173321891376,4200637420745766,2393407840319496,1364007563546628,777525106278690,443311332899526,252813039159681,144206931165066,82275230535498,46951479670095,26799602605776,21998105802960,19996092517814],
    [5721809435651034101376,3197481743452048468416,1787109263909054601516,998991991369241367498,558521992309099979160,312309657262970643276,174661384301352154206,97695422828386268886,54653359699345575168,30579075528880919040,17111820573560638926,9577056371694132321,5360822987103801756,3001194906711389388,1680428556285574095,941041883860229151,527061119223975336,295240813155864576]]
  | 6 => [
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [462,336,245,179,131,96,71,182,406,819,1530,2689,4499,7221,11193,16835],
    [2858856,1849848,1198197,776853,504126,327418,212817,138432,90118,58730,86660,212058,724416,2292576,6529462,17049001],
    [96197645544,58555088592,35659940316,21727305600,13244449218,8077151082,4928019327,3007948104,1836734130,1122006452,685668326,419181224,256367573,273626853,364349986,916401736],
    [11423951396577720,6696799094545560,3926787891106080,2303164029614448,1351224543735066,792945554531130,465447119855718,273279094366278,160490570422182,94275247090794,55392242492580,32553784686808,19136108012791,11251330369279,6616848130893,3892197524215]]
  | 7 => [
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [1716,1254,918,673,494,363,267,197,512,1170,2430,4686,8514,14729,24453,39195,60944,92276],
    [66512160,43232904,28121808,18305001,11922768,7770510,5067252,3306227,2158332,1409682,921180,887722,1447512,4141280,14352624,45664905,132273093,354102701],
    [19688264481600,12031717183200,7355333679408,4498084356480,2751687873792,1683887479560,1030778454420,631178355522,386606900856,236872259100,145171845540,88996080030,54572846460,33473181456,20536677876,22183727280,27428646960,53219520068],
    [26478825654361766400,15575779796683392000,9164045442878211600,5392742630816146320,3174065215492073760,1868548429434360960,1100205740354986980,647922663558155700,381637325369201616,224830706754283344,132475703429775420,78071298377014800,46017167306350680,27128166776732736,15995282022493488,9432636195788520,5563433207938320,3281861328071040]]
  | 8 => [
    [1,1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,1],
    [6435,4719,3465,2547,1874,1380,1017,750,554]]
  | _ => []

def tableK : ℕ → ℕ
  | 2 => 8
  | 3 => 6
  | 4 => 6
  | 5 => 7
  | 6 => 5
  | 7 => 5
  | 8 => 2
  | _ => 0

def tableH : ℕ → ℕ
  | 2 => 8
  | 3 => 9
  | 4 => 12
  | 5 => 17
  | 6 => 15
  | 7 => 17
  | 8 => 8
  | _ => 0

def witness (b k d : ℕ) : ℕ := ((witnessRows b).getD k []).getD d 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem checked_small (b : ℕ) (lo : 2 ≤ b) (hi : b ≤ 8) :
    checksTable b (tableK b) (tableH b) (witness b)=true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem small_exact {n m d : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (lt : n < m)
    (small : m < startAt n) (room : 2*d ≤ n*m) :
    sparseCount m n d ≤ sparseCount n m d := by
  have lim : m ≤ 8 := by interval_cases n <;> simp [startAt] at small <;> omega
  have checked (b : ℕ) (h : 2 ≤ b) (l : b ≤ 8) := table_sound b (tableK b) (tableH b) _ (checked_small b h l)
  have bounds : n ≤ tableK m ∧ m ≤ tableK n ∧ d ≤ tableH m ∧ d ≤ tableH n := by
    interval_cases n <;> interval_cases m <;> simp_all [startAt,tableK,tableH] <;> omega
  rw [checked m (by omega) lim n d bounds.1 bounds.2.2.1,
    checked n lo (by omega) m d bounds.2.1 bounds.2.2.2]
  interval_cases n <;> interval_cases m <;> simp_all [startAt]
  all_goals
    have db : d ≤ 17 := by omega
    interval_cases d <;> first | decide +kernel | omega

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408

theorem start_six (n : ℕ) (h : 6 ≤ n) : startAt n = if n<16 then n+2 else n+1 := by
  unfold startAt; split <;> first | rfl | omega

theorem start_four (n : ℕ) (h : 2 ≤ n) : 4 ≤ startAt n := by
  by_cases big : 6 ≤ n
  · rw [start_six n big]; split <;> omega
  · have top : n ≤ 5 := by omega
    interval_cases n <;> decide

theorem sparse_all (xs : List ℕ) (n m : ℕ) (hn : 0<n) (lt : n < m)
    (len : xs.length=n*m) (cap : ∀ x, xs.count x ≤ 2) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let μ : Row := ↑xs
  have size : μ.card=n*m := len
  have two (x : ℕ) : μ.count x ≤ 2 := by simpa [μ] using cap x
  rw [original_racks,original_racks]
  change (racks μ n m).card ≤ (racks μ m n).card
  by_cases first : n=1
  · subst n
    rw [one_rack μ 1 m (by decide) size]
    apply card_pos.mpr
    refine ⟨μ.map (fun x => ({x}:Row)),mem_racks.mpr ⟨Multiset.sum_map_singleton μ,?_,?_⟩⟩
    · simpa using size
    · intro B hB; obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hB; simp
  have lo : 2 ≤ n := by omega
  by_cases far : startAt n ≤ m
  · have bound := start_four n lo
    exact roof_rectangle μ n m hn lt size two (by omega) (all_far n m lo far)
  by_cases tiny : n ≤ 5
  · have eq := exact_sparse μ n m (by omega) size two
    rw [eq,exact_sparse μ m n hn (by simpa [Nat.mul_comm] using size) two]
    exact small_exact lo tiny lt (by omega) (by simpa [size] using twice_doubles μ)
  rw [start_six n (by omega)] at far
  split_ifs at far with small
  · have adj : m=n+1 := by omega
    let k := n-2
    have nk : k+2=n := by dsimp [k]; omega
    have hh : passes (k+2) m := by rw [nk,adj]; exact small_diagonal n (by omega) (by omega)
    have e := finite_criterion μ k m (by omega) (by omega) (by rwa [nk]) two hh
    rwa [nk] at e
  · omega

end Minority.Double

theorem OMA.solution : OMA.R_mo_295408_R1_H2_R1.H1 := by
  intro n m xs hn lt len cap
  exact Minority.Double.sparse_all xs n m hn lt len cap
