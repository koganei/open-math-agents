import OMAReductions.R_mo_295408_R1_H2_R2
import Mathlib

/-! Equal-block partitions with bounded color frequencies.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei; original question by Nate, Foulkes connection by darij grinberg, statement by
@MBMMurad and first reduction by @alexbesp18. Greenhill--McKay 1.3 gives an alternative asymptotic
route for labeled matrices. Here an elementary sampling proof provides the matrix estimate.
Removing duplicate rows then transfers it to the registered unordered partition count. -/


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
open Finset Minority OMA.S_mo_295408
theorem row_copies (q : Bags) (B : Row) (x : ℕ) (inB : x ∈ B) :
    q.count B ≤ q.sum.count x := by
  induction q using Multiset.induction_on with
  | empty => simp
  | cons A q ih =>
    rw [Multiset.sum_cons,Multiset.count_add]
    by_cases e : A=B
    · subst A; rw [Multiset.count_cons_self]; have := Multiset.count_pos.mpr inB; omega
    · rw [Multiset.count_cons_of_ne (Ne.symm e)]; omega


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

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408
theorem factRatio_succ (n m : ℕ) (hm : 0 < m) : factRatio n (m+1) =
    factRatio n m * (((m:ℝ)+1)^(n-1)/n.factorial) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold factRatio
  rw [Nat.factorial_succ (j+1)]
  simp only [Nat.cast_mul,Nat.cast_add_one,Nat.succ_sub_one,mul_pow,pow_succ (n.factorial:ℝ)]
  ring


end Minority.Double

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

theorem denom_add {α : Type*} [DecidableEq α] (s t : Multiset α) :
    denom (s+t) = denom s * denom t *
      ∏ x ∈ (s+t).toFinset, (s.count x+t.count x).choose (s.count x) := by
  let U := (s+t).toFinset
  have ss : s.toFinset ⊆ U := by intro x hx; exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl (Multiset.mem_toFinset.mp hx)))
  have tt : t.toFinset ⊆ U := by intro x hx; exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr (Multiset.mem_toFinset.mp hx)))
  rw [denom_support s U ss,denom_support t U tt]
  change ∏ x ∈ U, ((s+t).count x).factorial = _ * ∏ x ∈ U, _
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl; intro x _
  rw [Multiset.count_add]
  rw [Nat.choose_symm_add]
  exact (Nat.add_choose_mul_factorial_mul_factorial (s.count x) (t.count x)).symm.trans (by ring)

theorem factor_gain (s t : Row) (x : ℕ) (hx : x ∈ t) :
    (s.count x+1)*(denom s*denom t) ≤ denom (s+t) := by
  rw [denom_add,mul_comm (s.count x+1)]
  apply Nat.mul_le_mul_left
  have m : x ∈ (s+t).toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr hx))
  have p := Multiset.count_pos.mpr hx
  have bound : s.count x+1 ≤ (s.count x+t.count x).choose (s.count x) := calc
    _ = (s.count x+1).choose (s.count x) := (Nat.choose_succ_self_right _).symm
    _ ≤ _ := Nat.choose_le_choose _ (by omega)
  apply bound.trans
  rw [← mul_prod_erase _ (fun z => (s.count z+t.count z).choose (s.count z)) m]
  apply Nat.le_mul_of_pos_right
  exact prod_pos (fun _ _ => Nat.choose_pos (by omega))

theorem stabilizer_le (q : Bags) (positive : ∀ B ∈ q,0 < B.card) :
    denom q*rowDen q ≤ denom q.sum := by
  induction q using Multiset.induction_on with
  | empty => simp [denom,rowDen]
  | cons B q ih =>
    obtain ⟨x,inB⟩ := Multiset.card_pos_iff_exists_mem.mp (positive B (Multiset.mem_cons_self ..))
    have ind := ih (fun A h => positive A (Multiset.mem_cons_of_mem h))
    have step := denom_step (B ::ₘ q) B (Multiset.mem_cons_self ..)
    rw [Multiset.count_cons_self,Multiset.erase_cons_head] at step
    rw [step,Multiset.sum_cons]
    have ins : rowDen (B ::ₘ q)=denom B*rowDen q := by simp [rowDen]
    calc
      _ = (q.count B+1)*(denom q*rowDen q)*denom B := by rw [ins]; ring
      _ ≤ (q.sum.count x+1)*(denom q.sum*denom B) := by
        rw [← mul_assoc (q.sum.count x+1)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ (row_copies q B x inB)) ind)
      _ ≤ _ := by rw [add_comm B]; exact factor_gain q.sum B x inB

/-- A profile-dependent sandwich by labeled partitions; the full color factorial is sufficient. -/
theorem profile_upper (xs : List ℕ) (k b : ℕ) (len : xs.length=k*b) (hb : 0<b) :
    countPartitions xs k b * (k.factorial*b.factorial^k) ≤ xs.length.factorial := by
  rw [← weighted_identity xs k b len]
  have total : ∀ w ∈ arrangements (↑xs : Row), denom (inventory (cut b k w))*rowDen (inventory (cut b k w)) ≤ denom (↑xs:Row) := by
    intro w hw
    obtain ⟨s,_,sz⟩ := (equal_iff ..).mp (partitions_cut xs k b len hw)
    have h := stabilizer_le (inventory (cut b k w)) (fun B hB => by rw [sz B hB]; exact hb)
    rwa [s] at h
  apply (sum_le_sum total).trans_eq
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact arrange_factorial (↑xs : Row)

theorem profile_criterion (xs : List ℕ) (n m : ℕ) (len : xs.length=n*m) (hm : 0 < m)
    (h : denom (↑xs : Row) * (m.factorial*n.factorial^m) ≤ n.factorial*m.factorial^n) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  have up := profile_upper xs n m len hm
  have lo := base_lower xs m n (by simpa [Nat.mul_comm] using len)
  have a := arrange_factorial (↑xs : Row)
  change _ = xs.length.factorial at a
  apply Nat.le_of_mul_le_mul_right _ (show 0<n.factorial*m.factorial^n by positivity)
  calc
    _ ≤ xs.length.factorial := up
    _ = (arrangements (↑xs : Row)).card * denom (↑xs : Row) := a.symm
    _ ≤ (countPartitions xs m n * (m.factorial*n.factorial^m))*denom (↑xs : Row) :=
      Nat.mul_le_mul_right _ lo
    _ = countPartitions xs m n * (denom (↑xs : Row)*(m.factorial*n.factorial^m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem denom_cap {α : Type*} [DecidableEq α] (μ : Multiset α) (d : ℕ) (cap : ∀ x, μ.count x ≤ d) :
    denom μ ≤ d^μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp [denom]
  | cons x μ ih =>
    have step := denom_step (x ::ₘ μ) x (Multiset.mem_cons_self ..)
    rw [Multiset.erase_cons_head] at step
    rw [step,Multiset.card_cons,pow_succ,mul_comm (d^μ.card)]
    exact Nat.mul_le_mul (cap x) (ih (fun a => (Multiset.le_iff_count.mp (Multiset.le_cons_self μ x) a).trans (cap a)))

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

theorem factorial_pred (n M : ℕ) (hn : 0 < n) (le : n ≤ M) : n.factorial ≤ M^(n-1) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction v generalizing M with
  | zero => simp
  | succ v ih =>
    rw [Nat.factorial_succ,Nat.succ_sub_one,pow_succ]
    exact (Nat.mul_le_mul le (ih M (by omega) (by omega))).trans_eq (Nat.mul_comm ..)

theorem ratio_increment (n j a : ℕ) (hn : 0 < n) (room : a*n ≤ j+1) :
    (a:ℝ)^(n-1) ≤ ((j:ℝ)+1)^(n-1)/n.factorial := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (show a^(n-1)*n.factorial ≤ (j+1)^(n-1) from calc
    _ ≤ a^(n-1)*n^(n-1) := Nat.mul_le_mul_left _ (factorial_pred n n hn le_rfl)
    _ = (a*n)^(n-1) := (Nat.mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left room _)

theorem ratio_power (n l m a : ℕ) (hn : 0 < n) (hl : 0 < l) (lm : l≤ m)
    (room : a*n ≤ l+1) (base : 1 ≤ factRatio n l) :
    (a:ℝ)^((n-1)*(m-l)) ≤ factRatio n m := by
  induction m, lm using Nat.le_induction with
  | base => simpa using base
  | succ m hm ih =>
    rw [factRatio_succ n m (by omega),show m+1-l=(m-l)+1 by omega,Nat.mul_add,mul_one,pow_add]
    exact mul_le_mul ih (ratio_increment n m a hn (by omega)) (by positivity) (by unfold factRatio; positivity)

theorem ratio_one (n m : ℕ) (hn : 0 < n) (le : n≤ m) : 1 ≤ factRatio n m := by
  have base : 1 ≤ factRatio n n := by unfold factRatio; rw [div_self (by positivity)]
  simpa using ratio_power n n m 1 hn hn le (by simp) base

theorem far_ratio (n m d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (far : 2*d^4*n ≤ m) :
    (d:ℝ)^(n*m) ≤ factRatio n m := by
  have power : 1 ≤ d^4 := Nat.one_le_pow _ _ hd
  have fit : d^4*n ≤ m/2 := by rw [mul_assoc] at far; omega
  have nfit : n ≤ m/2 := by nlinarith [Nat.mul_le_mul_right n power]
  have tail := ratio_power n (m/2) m (d^4) (by omega) (by omega) (by omega) (by omega)
    (ratio_one n (m/2) (by omega) nfit)
  push_cast at tail
  rw [← pow_mul] at tail
  apply le_trans _ tail
  apply pow_le_pow_right₀ (by exact_mod_cast hd)
  have p : n ≤ 2*(n-1) := by omega
  have q : m ≤ 2*(m-m/2) := by omega
  have e := Nat.mul_le_mul p q
  nlinarith

theorem profile_real (xs : List ℕ) (n m : ℕ) (hn : 0 < n) (lt : n< m)
    (len : xs.length=n*m) (test : (denom (↑xs:Row):ℝ) ≤ factRatio n m) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  apply profile_criterion xs n m len (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  unfold factRatio at test; simp only [Nat.succ_sub_one] at test
  rw [le_div_iff₀ (by positivity)] at test
  have base : denom (↑xs:Row)*((k+1).factorial)^b ≤ ((b+1).factorial)^k := by exact_mod_cast test
  rw [pow_succ,pow_succ]
  have e := Nat.mul_le_mul_right ((k+1).factorial*(b+1).factorial) base
  nlinarith

theorem bounded_far (xs : List ℕ) (n m d : ℕ) (hn : 2 ≤ n) (lt : n < m) (hd : 1 ≤ d)
    (len : xs.length=n*m) (cap : ∀ x, xs.count x ≤ d) (far : 2*d^4*n ≤ m) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  apply profile_real xs n m (by omega) lt len
  apply le_trans _ (far_ratio n m d hn hd far)
  have e := denom_cap (↑xs:Row) d (fun x => by simpa using cap x)
  change _ ≤ d^xs.length at e
  rw [len] at e
  exact_mod_cast e

end Minority.General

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

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α : Type*} [DecidableEq α]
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

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408
noncomputable def scale (k b : ℕ) : ℝ := k.factorial*(b.factorial:ℝ)^k
noncomputable def mass (μ : Row) (k b : ℕ) : ℝ := (racks μ k b).card * scale k b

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

end Minority.Double

namespace Minority.Double
open Finset Minority OMA.S_mo_295408
theorem repList {γ : Type*} {N : ℕ} (l : List γ) (e : l.length=N) : ∃ f : Fin N → γ, List.ofFn f=l := by
  subst N; exact ⟨l.get,List.ofFn_get _⟩


end Minority.Double

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

noncomputable def ordered (μ : Row) (k b : ℕ) : Finset (List Row) :=
  (racks μ k b).biUnion arrangements

theorem mem_ordered (μ : Row) (k b : ℕ) (v : List Row) :
    v ∈ ordered μ k b ↔ (↑v : Bags).sum=μ ∧ v.length=k ∧ ∀ B ∈ v,B.card=b := by
  simp [ordered,mem_racks]

theorem ordered_count (μ : Row) (k b : ℕ) :
    (ordered μ k b).card=∑ q ∈ racks μ k b, (arrangements q).card := by
  apply card_biUnion
  intro q _ u _ ne; apply disjoint_left.mpr; intro v h g
  exact ne ((mem_arrange.mp h).symm.trans (mem_arrange.mp g))

theorem ordered_weight (μ : Row) (k b : ℕ) (len : μ.card=k*b) :
    (∑ w ∈ arrangements μ,rowDen (inventory (cut b k w))) =
      (ordered μ k b).card * b.factorial^k := by
  have e := weight_by_partitions μ.toList k b (by simpa using len) rowDen
  rw [Multiset.coe_toList] at e
  rw [e,ordered_count,sum_mul]
  apply sum_congr rfl; intro q hq
  obtain ⟨_,num,sz⟩ := mem_racks.mp hq
  have calc1 := layout_count q
  have same : q.map (fun B => B.card.factorial) = q.map (fun _ => b.factorial) :=
    Multiset.map_congr rfl (fun B hB => congrArg Nat.factorial (sz B hB))
  rw [same] at calc1
  have n := arrange_factorial q
  apply Nat.eq_of_mul_eq_mul_right (denom_pos q)
  calc
    _ = b.factorial^k * q.card.factorial := by simpa [num] using calc1
    _ = _ := by rw [← n]; ring

theorem arr_pos (μ : Row) : 0 < (arrangements μ).card :=
  card_pos.mpr ⟨μ.toList,mem_arrange.mpr (Multiset.coe_toList μ)⟩

/-- Ratio of the labeled-row count to the multinomial baseline. -/
noncomputable def matrixWeight (μ : Row) (k b : ℕ) : ℝ :=
  (ordered μ k b).card*(b.factorial:ℝ)^k/(arrangements μ).card

theorem weight_normalization (μ : Row) (k b : ℕ) (len : μ.card=k*b) :
    (∑ w ∈ arrangements μ,(rowDen (inventory (cut b k w)) : ℝ)) =
        (arrangements μ).card*matrixWeight μ k b := by
  unfold matrixWeight
  have pos : (0:ℝ) < (arrangements μ).card := by exact_mod_cast arr_pos μ
  have eq : (∑ w ∈ arrangements μ,(rowDen (inventory (cut b k w)) : ℝ)) =
      (ordered μ k b).card*(b.factorial:ℝ)^k := by exact_mod_cast ordered_weight μ k b len
  rw [eq]; field_simp

theorem weight_at_least_one (μ : Row) (k b : ℕ) (len : μ.card=k*b) : 1 ≤ matrixWeight μ k b := by
  have base : (arrangements μ).card ≤ ∑ w ∈ arrangements μ,rowDen (inventory (cut b k w)) := calc
    _ = ∑ _ ∈ arrangements μ, 1 := by simp
    _ ≤ _ := sum_le_sum (fun w _ => one_rowDen _)
  rw [ordered_weight μ k b len] at base
  unfold matrixWeight
  apply (le_div_iff₀ (by exact_mod_cast arr_pos μ)).mpr
  rw [one_mul]; exact_mod_cast base

theorem fresh_matrix (μ : Row) (k b : ℕ) (len : μ.card=k*b) :
    ((fresh μ k b).card:ℝ)*scale k b ≤ (arrangements μ).card*matrixWeight μ k b := by
  have l : μ.toList.length=k*b := by simpa using len
  have sel := selected_identity μ.toList k b l
  rw [Multiset.coe_toList] at sel
  have h : (fresh μ k b).card*(k.factorial*b.factorial^k) ≤
      ∑ w ∈ arrangements μ,rowDen (inventory (cut b k w)) := by
    change ((equalPartitions μ.toList k b).filter Multiset.Nodup).card * _ ≤ _
    rw [← sel]; apply sum_le_sum; intro w _; split <;> simp
  rw [← weight_normalization μ k b len]; unfold scale; exact_mod_cast h

theorem mass_bounds (μ : Row) (k b d : ℕ) (len : μ.card=k*b) (hb : 0<b) (cap : ∀ x, μ.count x ≤ d) :
    (arrangements μ).card*matrixWeight μ k b ≤ Double.mass μ k b ∧
    Double.mass μ k b ≤ (arrangements μ).card*matrixWeight μ k b*(d:ℝ)^k := by
  have l : μ.toList.length=k*b := by simpa using len
  have e := weighted_identity μ.toList k b l
  rw [Multiset.coe_toList] at e
  have re : Double.mass μ k b = ∑ w ∈ arrangements μ,
      ((denom (inventory (cut b k w))*rowDen (inventory (cut b k w)):ℕ):ℝ) := by
    unfold Double.mass scale racks; exact_mod_cast e.symm
  rw [re,← weight_normalization μ k b len,sum_mul]
  constructor
  · apply sum_le_sum; intro w _
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast denom_pos (inventory (cut b k w)))
  · apply sum_le_sum; intro w hw
    have pp := partitions_cut μ.toList k b l (by simpa using hw)
    obtain ⟨total,num,sz⟩ := (equal_iff ..).mp pp
    rw [Multiset.coe_toList] at total
    let q := inventory (cut b k w)
    have fit (B : Row) : q.count B ≤ d := by
      by_cases hB : B ∈ q
      · obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [sz B hB]; exact hb)
        exact (row_copies q B x hx).trans (by rw [total]; exact cap x)
      · simp [Multiset.count_eq_zero.mpr hB]
    have z := denom_cap q d fit
    rw [num] at z
    exact_mod_cast (by simpa [mul_comm] using Nat.mul_le_mul_right (rowDen q) z :
      denom q*rowDen q ≤ rowDen q*d^k)

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

def repeatable (μ : Row) (b : ℕ) := (options μ b).filter (fun B => B+B ≤ μ)
def leftover (μ B : Row) := μ-(B+B)

theorem repeated_step (μ : Row) (k b : ℕ) :
    (racks μ (k+2) b).card ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ repeatable μ b, (racks (leftover μ B) k b).card := by
  let C := repeatable μ b
  let T (B : Row) := (racks μ (k+2) b).filter (fun q => 2 ≤ q.count B)
  have sub : racks μ (k+2) b ⊆ fresh μ (k+2) b ∪ C.biUnion T := by
    intro q hq
    by_cases good : q.Nodup
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,good⟩)
    · obtain ⟨B,bad⟩ := Classical.not_forall.mp (fun h => good (Multiset.nodup_iff_count_le_one.mpr h))
      have two : 2 ≤ q.count B := by omega
      have mem := Multiset.count_pos.mp (show 0 < q.count B by omega)
      obtain ⟨tot,_,sz⟩ := mem_racks.mp hq
      have fit := copy_total two
      rw [two_nsmul,tot] at fit
      exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr
        ⟨mem_options.mpr ⟨tot ▸ row_in_sum q mem,sz B mem⟩,fit⟩,mem_filter.mpr ⟨hq,two⟩⟩)
  have term (B : Row) (hB : B ∈ C) : (T B).card=(racks (leftover μ B) k b).card := by
    obtain ⟨opt,fit⟩ := mem_filter.mp hB
    simpa [T,leftover,two_nsmul] using copy_fiber μ B (k+2) b 2 (mem_options.mp opt).2 (by omega) (by simpa [two_nsmul] using fit)
  apply (card_le_card sub).trans
  exact (card_union_le ..).trans (Nat.add_le_add_left ((card_biUnion_le ..).trans_eq (sum_congr rfl term)) _)

theorem repeat_sample (μ : Row) (b d : ℕ) (room : 2*b ≤ μ.card) (cap : ∀ x, μ.count x ≤ d) :
    (∑ B ∈ repeatable μ b, (arrangements (leftover μ B)).card)*b.factorial*oddFall μ.card b ≤
      (arrangements μ).card*((d-1)*d)^b := by
  let C := repeatable μ b
  let P (B : Row) := (arrangements B) ×ˢ (arrangements (leftover μ B))
  let V (B : Row) := (P B).image joined
  have opt {B : Row} (hB : B ∈ C) := mem_options.mp (mem_filter.mp hB).1
  have sz {B : Row} (hB : B ∈ C) {p : List ℕ × List ℕ} (hp : p ∈ P B) : p.1.length=b :=
    (congrArg Multiset.card (mem_arrange.mp (mem_product.mp hp).1)).trans (opt hB).2
  have single (B : Row) (hB : B ∈ C) : (arrangements (leftover μ B)).card*b.factorial ≤ (V B).card*d^b := by
    have e := arrange_factorial B
    rw [(opt hB).2] at e
    have h := denom_cap B d (fun x => (Multiset.le_iff_count.mp (opt hB).1 x).trans (cap x))
    rw [(opt hB).2] at h
    change _ ≤ ((P B).image joined).card*d^b
    rw [card_image_of_injOn (fun p hp q hq => joined_inj p q ((sz hB hp).trans (sz hB hq).symm)),card_product,← e]
    calc
      _ = ((arrangements B).card*(arrangements (leftover μ B)).card)*denom B := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have dis : (C : Set Row).PairwiseDisjoint V := by
    intro B hB D hD ne
    apply disjoint_left.mpr; intro z hz hu
    obtain ⟨p,hp,eq⟩ := mem_image.mp hz
    obtain ⟨q,hq,eq'⟩ := mem_image.mp hu
    obtain rfl := joined_inj p q ((sz hB hp).trans (sz hD hq).symm) (eq.trans eq'.symm)
    exact ne ((mem_arrange.mp (mem_product.mp hp).1).symm.trans (mem_arrange.mp (mem_product.mp hq).1))
  have sub : C.biUnion V ⊆ paired μ b := by
    intro z hz
    obtain ⟨B,hB,hz⟩ := mem_biUnion.mp hz
    obtain ⟨⟨v,w⟩,hp,rfl⟩ := mem_image.mp hz
    have a := mem_arrange.mp (mem_product.mp hp).1
    have r := mem_arrange.mp (mem_product.mp hp).2
    apply mem_filter.mpr
    constructor
    · apply mem_arrange.mpr
      change (↑(twins v):Row)+(↑w:Row)=μ
      rw [coe_twins,a,r,leftover,add_tsub_cancel_of_le (mem_filter.mp hB).2]
    · change pairedPrefix b (twins v ++ w)=true
      rw [← sz hB hp]; exact prefix_twins v w
  have sum := sum_le_sum single
  rw [← sum_mul,← sum_mul,← card_biUnion dis] at sum
  have l := sum.trans (Nat.mul_le_mul_right (d^b) (card_le_card sub))
  calc
    _ ≤ ((paired μ b).card*d^b)*oddFall μ.card b := Nat.mul_le_mul_right _ l
    _ = ((paired μ b).card*oddFall μ.card b)*d^b := by ring
    _ ≤ ((arrangements μ).card*(d-1)^b)*d^b := Nat.mul_le_mul_right _ (pair_bound μ d b cap room)
    _ = _ := by rw [mul_pow,mul_assoc]

private theorem absorb_sample (S F O A u t x : ℝ) (b : ℕ)
    (hs : 0 ≤ S) (hf : 0 ≤ F) (ht : 0 < t) (hx : 0 ≤ x)
    (odds : F*t^b ≤ O) (sample : S*F*O ≤ A*u^b) :
    S*(x*t*F^2) ≤ A*x*t*(u/t)^b := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ht _)]
  have v := (mul_le_mul_of_nonneg_left odds (mul_nonneg hs hf)).trans sample
  calc
    _ = (S*F*(F*t^b))*(x*t) := by ring
    _ ≤ (A*u^b)*(x*t) := mul_le_mul_of_nonneg_right v (mul_nonneg hx ht.le)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Ordered-to-unordered bound in the original scale, including possible repeated rows. -/
theorem repeat_mass (μ : Row) (k b d : ℕ) (len : μ.card=(k+2)*b) (hb : 0<b)
    (cap : ∀ x, μ.count x ≤ d) (C : ℝ) (non : 0 ≤ C)
    (rem : ∀ B ∈ repeatable μ b, matrixWeight (leftover μ B) k b ≤ C) :
    Double.mass μ (k+2) b ≤ (arrangements μ).card *
      (matrixWeight μ (k+2) b + (((k:ℝ)+2)*((k:ℝ)+1)*(d:ℝ)^k*C)*
        ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b) := by
  let P := repeatable μ b
  let J : ℝ := ((k:ℝ)+2)*((k:ℝ)+1)*(b.factorial:ℝ)^2
  have j0 : 0 ≤ J := by unfold J; positivity
  have link : scale (k+2) b = scale k b*J := by
    unfold scale J; rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_add]; push_cast; ring
  have sum : ((racks μ (k+2) b).card : ℝ) ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ) := by exact_mod_cast repeated_step μ k b
  have leftover_mass (B : Row) (hB : B ∈ P) :
      Double.mass (leftover μ B) k b ≤ (arrangements (leftover μ B)).card*((d:ℝ)^k*C) := by
    obtain ⟨o,f⟩ := mem_filter.mp hB
    have size : (leftover μ B).card = k*b := by
      rw [leftover,Multiset.card_sub f,Multiset.card_add,(mem_options.mp o).2,len,Nat.add_mul]; omega
    apply (mass_bounds _ k b d size hb (fun x => (Multiset.le_iff_count.mp (tsub_le_self : leftover μ B ≤ μ) x).trans (cap x))).2.trans
    calc
      _ ≤ ((arrangements (leftover μ B)).card*C)*(d:ℝ)^k := by gcongr; exact rem B hB
      _ = _ := by ring
  have lowsum : (∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ))*scale (k+2) b ≤
      (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ))*J*((d:ℝ)^k*C) := by
    rw [link]
    calc
      _ = (∑ B ∈ P, Double.mass (leftover μ B) k b)*J := by
        rw [sum_mul,sum_mul]; apply sum_congr rfl; intro B _; unfold Double.mass; ring
      _ ≤ (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ)*((d:ℝ)^k*C))*J :=
        mul_le_mul_of_nonneg_right (sum_le_sum leftover_mass) j0
      _ = _ := by rw [← sum_mul]; ring
  have room : 2*b ≤ μ.card := by rw [len]; nlinarith
  have sp : (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ))*b.factorial*oddFall μ.card b ≤
      (arrangements μ).card*((((d-1:ℕ):ℝ)*d)^b) := by exact_mod_cast repeat_sample μ b d room cap
  have odds : (b.factorial:ℝ)*((k:ℝ)+1)^b ≤ oddFall μ.card b := by
    have h := odd_factor_growth (k*b) k b le_rfl
    rw [show k*b+2*b=μ.card by rw [len]; ring,mul_comm] at h; exact_mod_cast h
  have bound : (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ))*J ≤
      (arrangements μ).card*((k:ℝ)+2)*((k:ℝ)+1)*((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b := by
    exact absorb_sample _ _ _ _ _ _ _ b (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) (by positivity) odds sp
  apply (mul_le_mul_of_nonneg_right sum (by unfold scale; positivity : (0:ℝ) ≤ scale (k+2) b)).trans
  rw [add_mul,mul_add]
  apply add_le_add (fresh_matrix μ _ b len)
  apply lowsum.trans
  apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (d:ℝ)^k*C)).trans_eq
  ring

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
abbrev Hue (μ : Row) := {x : ℕ // x ∈ μ.toFinset}
abbrev Grid (μ : Row) (k : ℕ) := Fin k × Hue μ → ℕ

noncomputable def matrices (μ : Row) (k b : ℕ) : Finset (Grid μ k) := by
  classical
  exact (Fintype.piFinset (fun _ => range (b+1))).filter (fun A : Grid μ k =>
    (∀ i, ∑ x : Hue μ, A (i,x)=b) ∧ ∀ x : Hue μ, ∑ i : Fin k, A (i,x)=μ.count x.val)

theorem mem_matrices (μ : Row) (k b : ℕ) (A : Grid μ k) :
    A ∈ matrices μ k b ↔ (∀ i, ∑ x : Hue μ, A (i,x)=b) ∧ ∀ x : Hue μ, ∑ i : Fin k, A (i,x)=μ.count x.val := by
  classical
  rw [matrices,mem_filter,and_iff_right_iff_imp]
  intro g; apply Fintype.mem_piFinset.mpr
  intro ⟨i,x⟩
  have h : A (i,x) ≤ ∑ y : Hue μ,A (i,y) := single_le_sum (f:=fun y : Hue μ => A (i,y)) (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [g.1 i] at h
  exact mem_range.mpr (by omega)

noncomputable def makeRow (μ : Row) (f : Hue μ → ℕ) : Row :=
  ∑ x : Hue μ, Multiset.replicate (f x) x.val

theorem count_makeRow (μ : Row) (f : Hue μ → ℕ) (a : ℕ) :
    (makeRow μ f).count a = if h : a ∈ μ.toFinset then f ⟨a,h⟩ else 0 := by
  classical
  have sum (U : Finset (Hue μ)) : (∑ x ∈ U, Multiset.replicate (f x) x.val).count a =
      ∑ x ∈ U, if x.val=a then f x else 0 := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert x U hx ih => simp [sum_insert hx,Multiset.count_add,Multiset.count_replicate,eq_comm,ih]
  rw [makeRow,sum]
  by_cases h : a ∈ μ.toFinset
  · rw [dif_pos h,sum_eq_single (⟨a,h⟩ : Hue μ)]
    · simp
    · intro x _ ne
      exact if_neg (fun eq => ne (Subtype.ext eq))
    · simp
  · rw [dif_neg h]; apply sum_eq_zero
    intro x _; have ne : x.val≠a := fun eq => h (eq ▸ x.property); simp [ne]

theorem makeRow_card (μ : Row) (f : Hue μ → ℕ) : (makeRow μ f).card=∑ x : Hue μ, f x := by
  unfold makeRow
  rw [Multiset.card_sum]
  simp

theorem count_rows {k : ℕ} (g : Fin k → Row) (x : ℕ) :
    (↑(List.ofFn g) : Bags).sum.count x=∑ i : Fin k, (g i).count x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change (g 0 ::ₘ (↑(List.ofFn (fun i => g i.succ)) : Bags)).sum.count x=_
    rw [Multiset.sum_cons,Multiset.count_add,ih]

noncomputable def asRows {μ : Row} {k : ℕ} (A : Grid μ k) := List.ofFn (fun i => makeRow μ (fun x => A (i,x)))

theorem matrices_count (μ : Row) (k b : ℕ) : (matrices μ k b).card=(ordered μ k b).card := by
  classical
  apply card_bij (fun A _ => asRows A)
  · intro A hA
    obtain ⟨row,col⟩ := (mem_matrices ..).mp hA
    apply (mem_ordered ..).mpr
    refine ⟨?_,by simp [asRows],?_⟩
    · apply Multiset.ext.mpr; intro x
      rw [asRows,count_rows]
      by_cases hx : x ∈ μ.toFinset
      · simpa only [count_makeRow,dif_pos hx] using col ⟨x,hx⟩
      · simp [count_makeRow,hx,Multiset.count_eq_zero.mpr (fun m => hx (Multiset.mem_toFinset.mpr m))]
    · intro B hB
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
      exact (makeRow_card ..).trans (row i)
  · intro A _ B _ eq
    have e := List.ofFn_injective eq
    funext ⟨i,x⟩
    have c := congrArg (Multiset.count x.val) (congrFun e i)
    simpa [count_makeRow,x.property] using c
  · intro v hv
    obtain ⟨tot,len,sz⟩ := (mem_ordered ..).mp hv
    obtain ⟨g,rfl⟩ := repList v len
    let A : Grid μ k := fun p => (g p.1).count p.2.val
    have sup (i : Fin k) {x : ℕ} (hx : x ∈ g i) : x ∈ μ.toFinset := by
      have h : g i ∈ (↑(List.ofFn g) : Bags) := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mpr (tot ▸ Multiset.mem_of_le (row_in_sum _ h) hx)
    have eq (i : Fin k) : makeRow μ (fun x => A (i,x))=g i := by
      apply Multiset.ext.mpr; intro x
      rw [count_makeRow]; split_ifs with hx
      · rfl
      · exact (Multiset.count_eq_zero.mpr (fun h => hx (sup i h))).symm
    refine ⟨A,(mem_matrices ..).mpr ⟨?_,?_⟩,congrArg List.ofFn (funext eq)⟩
    · intro i
      rw [← makeRow_card,eq]
      exact sz _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro x
      change ∑ i : Fin k, (g i).count x.val=_
      rw [← count_rows,tot]

theorem matrix_baseline (μ : Row) (k b : ℕ) :
    matrixWeight μ k b =
      (matrices μ k b).card*(b.factorial:ℝ)^k*denom μ/μ.card.factorial := by
  have f : ((arrangements μ).card:ℝ)*(denom μ:ℝ)=μ.card.factorial := by exact_mod_cast arrange_factorial μ
  have p : (0:ℝ) < (arrangements μ).card := by exact_mod_cast arr_pos μ
  have q : (0:ℝ) < denom μ := by exact_mod_cast denom_pos μ
  rw [matrixWeight,matrices_count,← f]; field_simp

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double Filter
open scoped Topology

noncomputable def density (μ : Row) : ℝ :=
  (∑ x ∈ μ.toFinset, ((μ.count x:ℝ)*((μ.count x-1:ℕ):ℝ)))/(2*μ.card)

theorem density_nonneg (μ : Row) : 0 ≤ density μ := by unfold density; positivity

theorem density_bound (μ : Row) (d : ℕ) (cap : ∀ x, μ.count x ≤ d) : density μ ≤ d := by
  by_cases z : μ.card=0
  · simp [density,z]
  unfold density
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ x ∈ μ.toFinset, ((μ.count x:ℝ)*(d:ℝ)) := by
      apply sum_le_sum; intro x _; gcongr; exact (Nat.sub_le _ _).trans (cap x)
    _ = μ.card*(d:ℝ) := by rw [← sum_mul,← Nat.cast_sum,Multiset.toFinset_sum_count_eq]
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) μ.card) (Nat.cast_nonneg (α:=ℝ) d)]

theorem factorial_two (n M : ℕ) (hn : 2 ≤ n) (le : n ≤ M) : n.factorial ≤ 2*M^(n-2) := by
  induction n,hn using Nat.le_induction generalizing M with
  | base => simp [Nat.factorial]
  | succ v hv ih =>
    rw [Nat.factorial_succ,show v+1-2=(v-2)+1 by omega,pow_succ]
    have ind := ih M (by omega)
    calc
      _ ≤ M * (2*M^(v-2)) := Nat.mul_le_mul le ind
      _ = _ := by ring

theorem ratio_slope (n m : ℕ) (hn : 2 ≤ n) (nm : n ≤ m) :
    (((n:ℝ)+1)/2)^(m-n) ≤ factRatio n m := by
  induction m,nm using Nat.le_induction with
  | base => simp only [Nat.sub_self,pow_zero]; exact ratio_one _ _ (by omega) le_rfl
  | succ m nm ih =>
    rw [factRatio_succ n m (by omega),show m+1-n=(m-n)+1 by omega,pow_succ]
    apply mul_le_mul ih _ (by positivity) (by unfold factRatio; positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    have low : n.factorial ≤ 2*(m+1)^(n-2) := factorial_two n (m+1) hn (by omega)
    have r : (n.factorial:ℝ) ≤ 2*((m:ℝ)+1)^(n-2) := by exact_mod_cast low
    have e : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ nm
    rw [show n-1=n-2+1 by omega,pow_succ]
    nlinarith [mul_le_mul e r (Nat.cast_nonneg _) (by positivity)]

theorem polynomial_absorb (E : ℝ) : ∃ K : ℕ, ∀ k ≥ K,
    ((k:ℝ)+2)*((k:ℝ)+1)*Real.exp E ≤ (2:ℝ)^k := by
  let a := 1/(4*Real.exp E)
  have pos : 0 < a := by dsimp [a]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds pos))
  refine ⟨max K 2,?_⟩
  intro k hk
  have h := hK k (le_trans (le_max_left ..) hk)
  change (k:ℝ)^2/2^k<a at h
  rw [div_lt_iff₀ (by positivity)] at h
  dsimp [a] at h
  have h' := mul_lt_mul_of_pos_right h (by positivity : (0:ℝ)<4*Real.exp E)
  field_simp at h'
  have s : (2:ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right ..) hk : 2 ≤ k)
  have low : ((k:ℝ)+2)*((k:ℝ)+1) ≤ 4*(k:ℝ)^2 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ k-2 by linarith) (show (0:ℝ) ≤ k+1 by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right low (Real.exp_pos E).le]

theorem negligible_repeats (d : ℕ) (hd : 1 ≤ d) (E : ℝ) : ∃ K : ℕ, ∀ k ≥ K, ∀ b ≥ k,
    (((k:ℝ)+2)*((k:ℝ)+1)*(d:ℝ)^k*Real.exp ((b:ℝ)*d+E))*
      ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b ≤ 1 := by
  obtain ⟨K,hK⟩ := polynomial_absorb E
  obtain ⟨J,hJ⟩ := exists_nat_ge (2*(d:ℝ)*Real.exp d*(((d-1:ℕ):ℝ)*d))
  refine ⟨max K J,?_⟩
  intro k hk b kb
  have big : 2*(d:ℝ)*Real.exp d*(((d-1:ℕ):ℝ)*d) ≤ k := hJ.trans (by exact_mod_cast (le_trans (le_max_right ..) hk : J ≤ k))
  have small : ((d:ℝ)*Real.exp d)*((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1)) ≤ 1/2 := by
    rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have raise := pow_le_pow_left₀ (by positivity) small b
  have ds : (d:ℝ)^k ≤ (d:ℝ)^b := pow_le_pow_right₀ (by exact_mod_cast hd) kb
  have pol := hK k (le_trans (le_max_left ..) hk)
  rw [Real.exp_add,Real.exp_nat_mul]
  calc
    _ ≤ (((k:ℝ)+2)*((k:ℝ)+1)*Real.exp E) * (((d:ℝ)*Real.exp d)*
          ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1)))^b := by
      rw [mul_pow,mul_pow]
      have e := mul_le_mul_of_nonneg_right ds (by positivity : (0:ℝ) ≤ ((k:ℝ)+2)*((k:ℝ)+1)*Real.exp E*(Real.exp d)^b*((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b)
      linarith
    _ ≤ (2:ℝ)^b*(1/2:ℝ)^b := mul_le_mul (pol.trans (pow_le_pow_right₀ (by norm_num) kb)) raise (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

/-- Uniform comparison with the multinomial baseline for row-labelled integer matrices. -/
def MatrixBand (d V : ℕ) : Prop := ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ,
  ∀ (μ : Row) (k b : ℕ), N ≤ k → k ≤ V*b → b ≤ V*k → μ.card=k*b →
    (∀ x, μ.count x ≤ d) →
    Real.exp ((b:ℝ)*density μ-E) ≤ matrixWeight μ k b ∧
    matrixWeight μ k b ≤ Real.exp ((b:ℝ)*density μ+E)

theorem density_ratio (n m d : ℕ) (E ρ : ℝ) (hn : 2 ≤ n) (lt : n < m)
    (hE : 0 ≤ E) (hρ : ρ ≤ d) (large : 2*Real.exp ((d:ℝ)+2*E) ≤ ((n:ℝ)+1)/2) :
    2*Real.exp ((m:ℝ)*ρ+E) ≤ Real.exp ((n:ℝ)*ρ-E)*factRatio n m := by
  let g := m-n
  have g1 : 1 ≤ g := by dsimp [g]; omega
  have cast : (g:ℝ)=(m:ℝ)-n := Nat.cast_sub lt.le
  have ge : (1:ℝ) ≤ g := by exact_mod_cast g1
  have e : (g:ℝ)*ρ+2*E ≤ g*((d:ℝ)+2*E) := by
    nlinarith [mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg g),mul_nonneg (sub_nonneg.mpr ge) hE]
  have gap : 2*Real.exp ((g:ℝ)*ρ+2*E) ≤ factRatio n m := calc
    _ ≤ (2:ℝ)^g*(Real.exp ((d:ℝ)+2*E))^g := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) g1)
        (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)
    _ ≤ (((n:ℝ)+1)/2)^g := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) large _
    _ ≤ _ := ratio_slope n m hn lt.le
  calc
    _ = Real.exp ((n:ℝ)*ρ-E)*(2*Real.exp ((g:ℝ)*ρ+2*E)) := by
      rw [mul_left_comm,← Real.exp_add]; congr 2; rw [cast]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le

theorem transpose_relative (μ : Row) (n m : ℕ) (hn : 0 < n) (lt : n < m)
    (h : Double.mass μ n m ≤ Double.mass μ m n*factRatio n m) :
    (racks μ n m).card ≤ (racks μ m n).card := by
  have scales : scale m n*factRatio n m=scale n m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    unfold scale factRatio; simp only [Nat.succ_sub_one,pow_succ]; field_simp
  unfold Double.mass at h
  rw [mul_assoc,scales] at h
  exact_mod_cast (le_of_mul_le_mul_right h (by unfold scale; positivity : 0 < scale n m))

/-- The sparse rectangular matrix estimate implies weak Foulkes at each fixed color cap
for all sufficiently large smaller sides, uniformly in the profile and in the longer side. -/
theorem matrix_band_suffices (d : ℕ) (hd : 1 ≤ d) (band : MatrixBand d (4*d^4)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, ∀ xs : List ℕ, xs.length=n*m →
      (∀ x, xs.count x ≤ d) → countPartitions xs n m ≤ countPartitions xs m n := by
  obtain ⟨E,hE,N,hN⟩ := band
  obtain ⟨K,hK⟩ := negligible_repeats d hd E
  obtain ⟨L,hL⟩ := exists_nat_ge (4*Real.exp ((d:ℝ)+2*E))
  refine ⟨N+K+L+4,?_⟩
  intro n bn m lt xs len cap
  by_cases far : 2*d^4*n ≤ m
  · exact bounded_far xs n m d (by omega) lt hd len cap far
  let μ : Row := ↑xs
  have cap' (x : ℕ) : μ.count x ≤ d := by simpa [μ] using cap x
  have size : μ.card=n*m := len
  have rev : μ.card=m*n := by rw [size,Nat.mul_comm]
  let k := n-2
  have kn : k+2=n := by dsimp [k]; omega
  have kg : N ≤ k := by dsimp [k]; omega
  have kb : k ≤ m := by dsimp [k]; omega
  have k2 : n ≤ 2*k := by dsimp [k]; omega
  have dp : 0 < d := by omega
  have v1 : 0 < 4*d^4 := by positivity
  have nm' : n ≤ 4*d^4*m := lt.le.trans (Nat.le_mul_of_pos_left m (by omega))
  have mk : m ≤ 4*d^4*k := calc
    _ ≤ 2*d^4*n := by omega
    _ ≤ 2*d^4*(2*k) := Nat.mul_le_mul_left _ k2
    _ = _ := by ring
  have mn' : m ≤ 4*d^4*n := mk.trans (Nat.mul_le_mul_left _ (by dsimp [k]; omega))
  have uh := (hN μ n m (by omega) nm' mn' size cap').2
  have lh := (hN μ m n (by omega) mn' nm' rev cap').1
  have re : ∀ B ∈ repeatable μ m, matrixWeight (leftover μ B) k m ≤ Real.exp ((m:ℝ)*d+E) := by
    intro B hB
    obtain ⟨opt,fit⟩ := mem_filter.mp hB
    have size' : (leftover μ B).card=k*m := by
      rw [leftover,Multiset.card_sub fit,Multiset.card_add,(mem_options.mp opt).2,size,← kn,Nat.add_mul]; omega
    have cap'' (x : ℕ) : (leftover μ B).count x ≤ d :=
      (Multiset.le_iff_count.mp (tsub_le_self : leftover μ B ≤ μ) x).trans (cap' x)
    apply (hN _ k m kg (kb.trans (Nat.le_mul_of_pos_left _ (by omega))) mk size' cap'').2.trans
    apply Real.exp_le_exp.mpr; gcongr; exact density_bound _ d cap''
  have bound := repeat_mass μ k m d (kn ▸ size) (by omega) cap' _ (Real.exp_pos _).le re
  have err := hK k (by dsimp [k]; omega) m kb
  rw [kn] at bound
  have J1 := weight_at_least_one μ n m size
  have upp : Double.mass μ n m ≤ (arrangements μ).card*(2*Real.exp ((m:ℝ)*density μ+E)) := by
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [err,uh,J1]
  have low := (mass_bounds μ m n d rev (by omega) cap').1
  have nr : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  have slope := density_ratio n m d E (density μ) (by omega) lt hE (density_bound _ d cap') (by linarith only [hL,nr])
  have r0 : 0 ≤ factRatio n m := by unfold factRatio; positivity
  have result := transpose_relative μ n m (by omega) lt (upp.trans (calc
    _ ≤ (arrangements μ).card*(Real.exp ((n:ℝ)*density μ-E)*factRatio n m) :=
      mul_le_mul_of_nonneg_left slope (by positivity)
    _ = ((arrangements μ).card*Real.exp ((n:ℝ)*density μ-E))*factRatio n m := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left lh (by positivity)).trans low) r0))
  have original (a b : ℕ) : countPartitions xs a b=(racks μ a b).card := by
    unfold countPartitions; congr 1; ext q; rw [equal_iff,mem_racks]
  rw [original,original]
  exact result

end Minority.General


namespace Minority.Double
open Finset Minority
noncomputable def diag (n : ℕ) : ℝ := ((n:ℝ)+1)^(n-1)/n.factorial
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

theorem diag_growth (n : ℕ) (hn : 128 ≤ n) :
    12/5 ≤ (1+1/((n:ℝ)+1))^n := by
  let a : ℝ := 1+1/((n:ℝ)+1)
  have q : 7*(n+1) ≤ 60*(n/8) := by omega
  have r : (7:ℝ)*((n:ℝ)+1) ≤ 60*(n/8:ℕ) := by exact_mod_cast q
  have pos : 0 < (n:ℝ)+1 := by positivity
  have base : (67:ℝ)/60 ≤ a^(n/8) := by
    apply le_trans _ (one_add_mul_le_pow (a:=(1/((n:ℝ)+1))) (by linarith [one_div_pos.mpr pos]) (n/8))
    rw [mul_one_div]
    have h : (7:ℝ)/60 ≤ (n/8:ℕ)/((n:ℝ)+1) := (le_div_iff₀ pos).mpr (by linarith)
    linarith
  have small : n/8*8 ≤ n := by omega
  calc
    _ ≤ ((67:ℝ)/60)^8 := by norm_num
    _ ≤ (a^(n/8))^8 := by gcongr
    _ ≤ a^n := by rw [← pow_mul]; exact pow_le_pow_right₀ (by dsimp [a]; linarith [one_div_pos.mpr pos]) small

end Minority.Double

namespace Minority.Double
open Finset Minority
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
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

end Minority.Double

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

noncomputable def prob (s : Multiset α) (w : List α) : ℝ :=
  if (↑w : Multiset α) ≤ s then ((arrangements (s-(↑w:Multiset α))).card:ℝ)/(arrangements s).card else 0

theorem arr_positive (s : Multiset α) : 0 < (arrangements s).card :=
  card_pos.mpr ⟨s.toList,mem_arrange.mpr (Multiset.coe_toList s)⟩

theorem prob_nonneg (s : Multiset α) (w : List α) : 0 ≤ prob s w := by
  unfold prob; split <;> positivity

@[simp] theorem prob_nil (s : Multiset α) : prob s []=1 := by
  simp [prob,ne_of_gt (arr_positive s)]

theorem prob_one (s : Multiset α) (x : α) : prob s [x]=(s.count x:ℝ)/s.card := by
  by_cases hx : x ∈ s
  · have h : ({x}:Multiset α) ≤ s := Multiset.singleton_le.mpr hx
    have del : s-({x}:Multiset α)=s.erase x := by simp
    have a := marked_letter s x hx
    have sp := (Multiset.count_pos.mpr hx).trans_le (Multiset.count_le_card x s)
    unfold prob; rw [show (↑[x]:Multiset α)={x} by rfl,if_pos h,del]
    apply (div_eq_div_iff (by exact_mod_cast (arr_positive s).ne') (by exact_mod_cast sp.ne')).mpr
    exact_mod_cast a.trans (Nat.mul_comm ..)
  · have h : ¬ ({x}:Multiset α) ≤ s := fun p => hx (Multiset.singleton_le.mp p)
    simp [prob,h,Multiset.count_eq_zero.mpr hx]

theorem prob_append (s : Multiset α) (v w : List α) :
    prob s (v++w)=prob s v*prob (s-(↑v:Multiset α)) w := by
  have both : (↑(v++w):Multiset α)=(↑v:Multiset α)+(↑w:Multiset α) := rfl
  by_cases hv : (↑v : Multiset α) ≤ s
  · have eq : (↑v:Multiset α)+(↑w:Multiset α) ≤ s ↔ (↑w:Multiset α) ≤ s-(↑v:Multiset α) := by
      nth_rw 1 [← tsub_add_cancel_of_le hv]; rw [add_comm (↑v:Multiset α),add_le_add_iff_right]
    unfold prob; rw [both,if_pos hv]
    split_ifs with a b c
    · rw [← tsub_tsub]; field_simp [ne_of_gt (arr_positive (s-(↑v:Multiset α)))]
    · exact (b (eq.mp a)).elim
    · exact (a (eq.mpr c)).elim
    · ring
  · have bad : ¬ (↑v:Multiset α)+(↑w:Multiset α) ≤ s := fun h => hv (le_trans (le_add_of_nonneg_right zero_le) h)
    unfold prob; rw [both,if_neg bad,if_neg hv,zero_mul]

noncomputable def words (U : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (U ×ˢ words U n).image (fun p => p.1::p.2)

@[simp] theorem mem_words (U : Finset α) (n : ℕ) (v : List α) :
    v ∈ words U n ↔ v.length=n ∧ ∀ x ∈ v,x ∈ U := by
  induction n generalizing v with
  | zero => simp [words]; intro h; subst v; simp
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons x v => simp [words,ih,and_assoc,and_left_comm,and_comm]

theorem sum_words {R : Type*} [AddCommMonoid R] (U : Finset α) (n : ℕ) (f : List α → R) :
    ∑ v ∈ words U (n+1), f v = ∑ x ∈ U,∑ v ∈ words U n, f (x::v) := by
  rw [words,sum_image (fun a _ b _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2),sum_product]

theorem prob_sum (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (n : ℕ) (hn : n ≤ s.card) :
    ∑ w ∈ words U n, prob s w=1 := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih =>
    rw [sum_words]
    have one (x : α) : ∑ v ∈ words U n, prob s (x::v)=prob s [x] := by
      have split (v : List α) : prob s (x::v)=prob s [x]*prob (s-({x}:Multiset α)) v := prob_append s [x] v
      calc
        _ = ∑ v ∈ words U n, prob s [x]*prob (s-({x}:Multiset α)) v := sum_congr rfl (fun v _ => split v)
        _ = _ := ?_
      rw [← mul_sum]
      by_cases hx : x ∈ s
      · rw [ih _ (fun a ha => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp ha)))) (by
          simp [Multiset.card_erase_of_mem hx]; omega),mul_one]
      · simp [prob_one,Multiset.count_eq_zero.mpr hx]
    rw [sum_congr rfl (fun x _ => one x)]
    simp_rw [prob_one]
    rw [← sum_div,← Nat.cast_sum,← Multiset.toFinset_sum_count_eq s]
    have all : ∑ x ∈ U,s.count x=∑ x ∈ s.toFinset,s.count x :=
      (sum_subset_zero_on_sdiff sup (fun x h => Multiset.count_eq_zero.mpr (fun m => (mem_sdiff.mp h).2 (Multiset.mem_toFinset.mpr m))) (fun _ _ => rfl)).symm
    rw [all,Multiset.toFinset_sum_count_eq,div_self]; exact_mod_cast (by omega : s.card ≠ 0)

theorem prob_upper (s : Multiset α) (w : List α) (b L : ℕ) (hL : 0 < L)
    (cap : ∀ x,s.count x ≤ b) (room : L+w.length ≤ s.card+1) :
    prob s w ≤ ((b:ℝ)/L)^w.length := by
  induction w generalizing s with
  | nil => simp
  | cons x w ih =>
    rw [show x::w=[x]++w by rfl,prob_append,prob_one,List.length_append]; simp only [List.length_cons,List.length_nil,zero_add]
    by_cases hx : x ∈ s
    · have t : (s-({x}:Multiset α)).card=s.card-1 := by simp [Multiset.card_erase_of_mem hx]
      have h : 0 < s.card := (Multiset.count_pos.mpr hx).trans_le (Multiset.count_le_card x s)
      have le : L ≤ s.card := by simp at room; omega
      have one : (s.count x:ℝ)/s.card ≤ (b:ℝ)/L := div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast cap x) (by exact_mod_cast hL) (by exact_mod_cast le)
      have tail := ih (s-({x}:Multiset α)) (fun y => (Multiset.le_iff_count.mp tsub_le_self y).trans (cap y)) (by rw [t]; simp at room; omega)
      rw [pow_add,pow_one]; exact mul_le_mul one tail (prob_nonneg ..) (by positivity)
    · simp [Multiset.count_eq_zero.mpr hx]; positivity

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

theorem prob_list_eq (s : Multiset α) {v w : List α} (e : (↑v:Multiset α)=↑w) : prob s v=prob s w := by
  simp only [prob,e]

theorem sum_last (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (v : List α) (room : v.length<s.card) :
    ∑ x ∈ U, prob s (x::v)=prob s v := by
  have split (x : α) : prob s (x::v)=prob s v*prob (s-(↑v:Multiset α)) [x] :=
    (prob_list_eq s (show (↑(x::v):Multiset α)=(↑(v++[x]):Multiset α) by change ({x}:Multiset α)+↑v=↑v+{x}; exact add_comm _ _)).trans (prob_append ..)
  rw [sum_congr rfl (fun x _ => split x),← mul_sum]
  by_cases fit : (↑v:Multiset α) ≤ s
  · have size : 1 ≤ (s-(↑v:Multiset α)).card := by rw [Multiset.card_sub fit]; change 1 ≤ s.card-v.length; omega
    have h := prob_sum (s-(↑v:Multiset α)) U
      (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp hx)))) 1 size
    rw [sum_words] at h
    simpa [words] using congrArg (fun z : ℝ => prob s v*z) h
  · simp [prob,fit]

theorem drop_head (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (r : ℕ) (room : r<s.card)
    (F : List α → ℝ) :
    ∑ x ∈ U,∑ v ∈ words U r, prob s (x::v)*F v = ∑ v ∈ words U r, prob s v*F v := by
  rw [sum_comm]; apply sum_congr rfl; intro v hv
  rw [← sum_mul,sum_last s U sup v (by rwa [(mem_words ..).mp hv |>.1])]

theorem fixed_head (s : Multiset α) (x : α) (U : Finset α) (r : ℕ) (F : List α → ℝ) :
    ∑ v ∈ words U r, prob s (x::v)*F v =
      prob s [x]*∑ v ∈ words U r, prob (s.erase x) v*F v := by
  rw [mul_sum]; apply sum_congr rfl; intro v _
  have h := prob_append s [x] v
  change prob s (x::v)=_ at h
  rw [h,mul_assoc]; simp

theorem mean_count (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (r : ℕ) (room : r ≤ s.card) (a : α) :
    ∑ w ∈ words U r, prob s w*(w.count a:ℝ)=r*prob s [a] := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    have term (x : α) (v : List α) : prob s (x::v)*((x::v).count a:ℝ) =
        prob s (x::v)*(v.count a:ℝ) + (if x=a then prob s (x::v) else 0) := by
      by_cases e : x=a <;> simp [e,mul_add]
    rw [sum_words]
    simp_rw [term,sum_add_distrib]
    rw [drop_head s U sup r room,ih (by omega)]
    have rest (x : α) : ∑ v ∈ words U r, (if x=a then prob s (x::v) else 0) =
        if x=a then prob s [a] else 0 := by
      by_cases e : x=a
      · subst x; simp only [if_true]
        have h := fixed_head s a U r (fun _ => 1)
        simp only [mul_one] at h
        rw [h]
        by_cases mem : a ∈ s
        · rw [prob_sum _ U (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.erase_le ..) (Multiset.mem_toFinset.mp h)))) r
            (by rw [Multiset.card_erase_of_mem mem,Nat.pred_eq_sub_one]; omega),mul_one]
        · simp [prob_one,Multiset.count_eq_zero.mpr mem]
      · simp [e]
    rw [sum_congr rfl (fun x _ => rest x)]
    by_cases au : a ∈ U
    · simp [au,add_mul]
    · have absent : a ∉ s := fun mem => au (sup (Multiset.mem_toFinset.mpr mem))
      simp [prob_one,Multiset.count_eq_zero.mpr absent]

def collisions : List α → ℕ
  | [] => 0
  | x::w => w.count x + collisions w

theorem collisions_le (w : List α) : collisions w+1 ≤ denom (↑w:Multiset α) := by
  induction w with
  | nil => simp [collisions,denom]
  | cons x w ih =>
    have h := denom_step (x ::ₘ (↑w:Multiset α)) x (Multiset.mem_cons_self ..)
    change _ ≤ denom (x ::ₘ (↑w:Multiset α))
    rw [h,Multiset.erase_cons_head,Multiset.count_cons_self]
    change w.count x+collisions w+1 ≤ ((↑w:Multiset α).count x+1)*_
    have c : (↑w:Multiset α).count x=w.count x := by simp
    rw [c]; nlinarith [Nat.mul_le_mul_left (w.count x) ih]

noncomputable def matchProb (s : Multiset α) (U : Finset α) : ℝ :=
  ∑ x ∈ U, prob s [x]*prob (s.erase x) [x]

theorem mean_collisions (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (r : ℕ) (room : r ≤ s.card) :
    ∑ w ∈ words U r, prob s w*(collisions w:ℝ)=(r.choose 2:ℝ)*matchProb s U := by
  induction r with
  | zero => simp [words,collisions]
  | succ r ih =>
    rw [sum_words]
    simp only [collisions,Nat.cast_add,mul_add,sum_add_distrib,drop_head s U sup r room,ih (by omega)]
    have point (x : α) : ∑ v ∈ words U r, prob s (x::v)*(v.count x:ℝ)=
        (r:ℝ)*(prob s [x]*prob (s.erase x) [x]) := by
      rw [fixed_head]
      by_cases mem : x ∈ s
      · rw [mean_count _ U (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.erase_le ..) (Multiset.mem_toFinset.mp h)))) r
          (by rw [Multiset.card_erase_of_mem mem,Nat.pred_eq_sub_one]; omega)]; ring
      · simp [prob_one,Multiset.count_eq_zero.mpr mem]
    rw [sum_congr rfl (fun x _ => point x),← mul_sum]
    simp [matchProb,Nat.choose_succ_succ,add_mul]

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

theorem word_card (U : Finset α) (r : ℕ) : (words U r).card=U.card^r := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    rw [words,card_image_of_injective _ (by intro a b e; exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2),card_product,ih,pow_succ,Nat.mul_comm]

theorem iid_factorial (U : Finset α) (r : ℕ) :
    ∑ w ∈ words U r, denom (↑w:Multiset α)=U.card.ascFactorial r := by
  induction r with
  | zero => simp [words,denom]
  | succ r ih =>
    rw [sum_words,sum_comm]
    have each (w : List α) (hw : w ∈ words U r) :
        ∑ x ∈ U, denom (↑(x::w):Multiset α)=(U.card+r)*denom (↑w:Multiset α) := by
      obtain ⟨len,sup⟩ := (mem_words ..).mp hw
      have step (x : α) : denom (↑(x::w):Multiset α)=((↑w:Multiset α).count x+1)*denom (↑w:Multiset α) := by
        have h := denom_step (x ::ₘ (↑w:Multiset α)) x (Multiset.mem_cons_self ..)
        change denom (x ::ₘ (↑w:Multiset α))=_
        simpa only [Multiset.count_cons_self,Multiset.erase_cons_head] using h
      have counts : ∑ x ∈ U,(↑w:Multiset α).count x = r := by
        rw [← len,← Multiset.coe_card,← Multiset.toFinset_sum_count_eq (↑w:Multiset α)]
        symm
        apply sum_subset_zero_on_sdiff (fun x hx => sup x (Multiset.mem_toFinset.mp hx))
        · intro x hx; exact Multiset.count_eq_zero.mpr (fun h => (mem_sdiff.mp hx).2 (Multiset.mem_toFinset.mpr h))
        · simp
      simp_rw [step]
      rw [← sum_mul,sum_add_distrib,counts]; simp [Nat.add_comm]
    rw [sum_congr rfl each,← mul_sum,ih,Nat.ascFactorial_succ]

noncomputable def excess (w : List α) : ℝ := (denom (↑w:Multiset α):ℝ)-1

theorem excess_nonneg (w : List α) : 0 ≤ excess w :=
  sub_nonneg.mpr (by exact_mod_cast denom_pos (↑w:Multiset α))

theorem excess_total (U : Finset α) (r : ℕ) :
    ∑ w ∈ words U r, excess w=(U.card.ascFactorial r:ℝ)-(U.card:ℝ)^r := by
  simp only [excess,sum_sub_distrib,← Nat.cast_sum,iid_factorial,sum_const,nsmul_eq_mul,mul_one,word_card,Nat.cast_pow]

theorem choose_term (n : ℕ) : (n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]; ring

theorem factorial_pairs (r : ℕ) : 1+r.choose 2 ≤ r.factorial := by
  induction r with
  | zero => decide
  | succ j hj =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left j hj]

/-- Second-order remainder of the unsigned Stirling polynomial. -/
theorem rising_bound (k r : ℕ) (hk : 1 ≤ k) :
    (k.ascFactorial r:ℝ) ≤ (k:ℝ)^r*(1+(r.choose 2:ℝ)/k+(r.factorial:ℝ)/k^2) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  let x : ℝ := 1/k
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have x1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ kp).mpr; simpa using (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have gen (r : ℕ) :
      (k.ascFactorial r:ℝ) ≤ (k:ℝ)^r*(1+(r.choose 2:ℝ)*x+((r.factorial:ℝ)-1-(r.choose 2:ℝ))*x^2) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have choose : ((r+1).choose 2:ℝ)=(r.choose 2:ℝ)+r := by rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]; ring
      have coeff := factorial_pairs r
      have cr : (1:ℝ)+(r.choose 2:ℝ) ≤ r.factorial := by exact_mod_cast coeff
      have c0 : 0 ≤ (r.factorial:ℝ)-1-(r.choose 2:ℝ) := by linarith
      have dec : ((r.factorial:ℝ)-1-(r.choose 2:ℝ))*r*x^3 ≤ ((r.factorial:ℝ)-1-(r.choose 2:ℝ))*r*x^2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg c0 (Nat.cast_nonneg r))
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) x1
      rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,pow_succ,choose,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      have eq : (k:ℝ)+r=k*(1+r*x) := by dsimp [x]; field_simp
      apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℝ)+r)).trans
      rw [eq]; ring_nf at dec ⊢
      nlinarith only [mul_le_mul_of_nonneg_left dec (by positivity : 0 ≤ (k:ℝ)^r*k)]
  apply (gen r).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp [x]; rw [mul_one_div,div_pow,one_pow,mul_one_div]
  gcongr; linarith [Nat.cast_nonneg (α:=ℝ) (r.choose 2)]

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

/-- Draw one color group without replacement and apply a continuation to the remaining inventory. -/
noncomputable def draw (U : Finset α) (t : ℕ) (h : List α → ℝ)
    (F : Multiset α → ℝ) (s : Multiset α) : ℝ :=
  ∑ w ∈ words U t, prob s w*h w*F (s-(↑w:Multiset α))

theorem draw_le (U : Finset α) (s : Multiset α) (t : ℕ) (h : List α → ℝ)
    (h0 : ∀ w, 0 ≤ h w) (F G : Multiset α → ℝ)
    (le : ∀ w ∈ words U t,(↑w:Multiset α) ≤ s → F (s-↑w) ≤ G (s-↑w)) :
    draw U t h F s ≤ draw U t h G s := by
  apply sum_le_sum; intro w hw
  by_cases fit : (↑w:Multiset α) ≤ s
  · exact mul_le_mul_of_nonneg_left (le w hw fit) (mul_nonneg (prob_nonneg ..) (h0 w))
  · simp [prob,fit]

theorem draw_mul (U : Finset α) (s : Multiset α) (t : ℕ) (h : List α → ℝ)
    (F : Multiset α → ℝ) (c : ℝ) :
    draw U t h (fun v => c*F v) s=c*draw U t h F s := by
  unfold draw; rw [mul_sum]; apply sum_congr rfl; intro w _; ring

theorem draw_one (U : Finset α) (s : Multiset α) (t : ℕ) (room : t ≤ s.card) (sup : s.toFinset ⊆ U) :
    draw U t (fun _ => 1) (fun _ => 1) s=1 := by simpa [draw] using prob_sum s U sup t room

theorem draw_commute (U : Finset α) (s : Multiset α) (u v : ℕ) (g h : List α → ℝ)
    (F : Multiset α → ℝ) :
    draw U u g (draw U v h F) s=draw U v h (draw U u g F) s := by
  simp only [draw,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro w _
  apply sum_congr rfl; intro l _
  have same : prob s l*prob (s-(↑l:Multiset α)) w=prob s w*prob (s-(↑w:Multiset α)) l := by
    rw [← prob_append,← prob_append]; unfold prob
    rw [show (↑(l++w):Multiset α)=(↑(w++l):Multiset α) by change (↑l:Multiset α)+↑w=↑w+↑l; exact add_comm ..]
  have rest : s-(↑l:Multiset α)-↑w=s-↑w-↑l := by rw [tsub_tsub,tsub_tsub,add_comm]
  rw [rest]
  linear_combination (g l*h w*F (s-↑w-↑l))*same

noncomputable def grouped (U : Finset α) (h : List α → ℝ) :
    List ℕ → (Multiset α → ℝ) → Multiset α → ℝ
  | [], F => F
  | t::ts, F => draw U t h (grouped U h ts F)

theorem grouped_commute (U : Finset α) (s : Multiset α) (g h : List α → ℝ)
    (t : ℕ) (ts : List ℕ) (F : Multiset α → ℝ) :
    draw U t g (grouped U h ts F) s=grouped U h ts (draw U t g F) s := by
  induction ts generalizing s with
  | nil => rfl
  | cons u ts ih =>
    simp only [grouped,draw_commute U s t u g h]
    congr 1; funext a; exact ih a

theorem grouped_congr (U : Finset α) (s : Multiset α) (h : List α → ℝ) (ts : List ℕ)
    (F G : Multiset α → ℝ)
    (eq : ∀ v ≤ s,v.card+ts.sum=s.card → F v=G v) : grouped U h ts F s=grouped U h ts G s := by
  induction ts generalizing s with
  | nil => exact eq s le_rfl (by simp)
  | cons t ts ih =>
    unfold grouped draw; apply sum_congr rfl; intro w hw
    by_cases fit : (↑w:Multiset α) ≤ s
    · rw [ih _ (fun v hv card => eq v (hv.trans tsub_le_self) (by
        rw [Multiset.card_sub fit] at card
        have len := ((mem_words ..).mp hw).1
        have ar := Multiset.card_le_card fit
        change w.length ≤ s.card at ar
        change v.card+ts.sum=s.card-w.length at card
        simp; omega))]
    · simp [prob,fit]

theorem grouped_neutral (U : Finset α) (s : Multiset α) (sup : s.toFinset ⊆ U) (h : List α → ℝ)
    (t : ℕ) (ts : List ℕ) (room : t+ts.sum ≤ s.card) :
    draw U t (fun _ => 1) (grouped U h ts (fun _ => 1)) s=grouped U h ts (fun _ => 1) s := by
  rw [grouped_commute]
  apply grouped_congr
  intro v le eq
  exact draw_one U v t (by omega) (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le le (Multiset.mem_toFinset.mp hx))))

def subsets {γ : Type*} : List γ → List (List γ)
  | [] => [[]]
  | a::as => subsets as ++ (subsets as).map (List.cons a)

theorem sub_sum (ts u : List ℕ) (hu : u ∈ subsets ts) : u.sum ≤ ts.sum := by
  induction ts generalizing u with
  | nil => have e : u=[] := by simpa [subsets] using hu
           simp [e]
  | cons t ts ih =>
    rcases List.mem_append.mp hu with h | h
    · exact (ih _ h).trans (by simp)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; simp; exact ih _ hv

theorem draw_sum {γ : Type*} (U : Finset α) (s : Multiset α) (t : ℕ) (h : List α → ℝ)
    (ls : List γ) (G : γ → Multiset α → ℝ) :
    draw U t h (fun a => (ls.map (fun j => G j a)).sum) s =
      (ls.map (fun j => draw U t h (G j) s)).sum := by
  induction ls with
  | nil => simp [draw]
  | cons j ls ih =>
    simp only [List.map_cons,List.sum_cons]
    change (∑ w ∈ words U t, _)=_
    simp_rw [mul_add,sum_add_distrib]; rw [← ih]; rfl

theorem grouped_expansion (U : Finset α) (s : Multiset α) (ts : List ℕ) (sup : s.toFinset ⊆ U)
    (room : ts.sum ≤ s.card) (h : List α → ℝ) :
    grouped U (fun w => 1+h w) ts (fun _ => 1) s=
      ((subsets ts).map (fun vs => grouped U h vs (fun _ => 1) s)).sum := by
  induction ts generalizing s with
  | nil => simp [grouped,subsets]
  | cons t ts ih =>
    let G (v : List ℕ) := grouped U h v (fun _ => 1)
    let F (s : Multiset α) := ((subsets ts).map (fun v => G v s)).sum
    have exp : grouped U (fun w => 1+h w) (t::ts) (fun _ => 1) s =
        draw U t (fun w => 1+h w) F s := by
      unfold grouped draw; apply sum_congr rfl; intro w hw
      by_cases fit : (↑w:Multiset α) ≤ s
      · rw [ih _ (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp hx)))) (by
          rw [Multiset.card_sub fit]; change ts.sum ≤ s.card-w.length; have a := ((mem_words ..).mp hw).1; simp at room; omega)]
      · simp [prob,fit]
    rw [exp]
    have split : draw U t (fun w => 1+h w) F s=draw U t (fun _ => 1) F s+draw U t h F s := by
      unfold draw; rw [← sum_add_distrib]; apply sum_congr rfl; intro w _; ring
    rw [split]
    unfold F
    rw [draw_sum,draw_sum,subsets,List.map_append,List.sum_append,List.map_map]
    congr 1
    · congr 1; apply List.map_congr_left; intro v hv
      exact grouped_neutral U s sup h t v ((Nat.add_le_add_left (sub_sum ts v hv) t).trans room)

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

theorem count_on (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) :
    ∑ x ∈ U,(s.count x:ℝ)=s.card := by
  rw [← Nat.cast_sum,← Multiset.toFinset_sum_count_eq s]
  congr 1; symm
  exact sum_subset_zero_on_sdiff sup (fun _ hx => Multiset.count_eq_zero.mpr (fun h => (mem_sdiff.mp hx).2 (Multiset.mem_toFinset.mpr h))) (fun _ _ => rfl)

theorem match_formula (s : Multiset α) (U : Finset α) :
    matchProb s U= (∑ x ∈ U, ((s.count x:ℝ)^2-s.count x))/((s.card:ℝ)*(s.card-1:ℕ)) := by
  unfold matchProb
  rw [sum_div]
  apply sum_congr rfl; intro x _
  by_cases mem : x ∈ s
  · have pos := Multiset.count_pos.mpr mem
    rw [prob_one,prob_one,Multiset.card_erase_of_mem mem,Multiset.count_erase_self,Nat.pred_eq_sub_one,Nat.cast_sub pos,Nat.cast_one]
    rw [div_mul_div_comm]; congr 1; ring
  · simp [prob_one,Multiset.count_eq_zero.mpr mem]

theorem match_lower (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (hS : 2 ≤ s.card) (kpos : 0 < U.card) :
    (1-(U.card:ℝ)/s.card)/U.card ≤ matchProb s U := by
  have N : (1:ℝ)<s.card := by exact_mod_cast hS
  have k : (0:ℝ)<U.card := by exact_mod_cast kpos
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun x => (s.count x:ℝ))
  rw [count_on s U sup] at cauchy
  rw [match_formula,sum_sub_distrib,count_on s U sup,Nat.cast_sub (by omega : 1 ≤ s.card),Nat.cast_one]
  by_cases small : (s.card:ℝ) ≤ U.card
  · have neg : 1-(U.card:ℝ)/s.card ≤ 0 := sub_nonpos.mpr ((one_le_div (by linarith)).mpr small)
    apply (div_nonpos_of_nonpos_of_nonneg neg k.le).trans
    apply div_nonneg _ (by positivity)
    rw [← count_on s U sup,← sum_sub_distrib]
    apply sum_nonneg; intro x _
    by_cases z : s.count x=0
    · simp [z]
    · have z' : (1:ℝ) ≤ s.count x := by exact_mod_cast (show 1 ≤ s.count x by omega)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ s.count x by positivity) (sub_nonneg.mpr z')]
  · have forward : (1-(U.card:ℝ)/s.card)/U.card =
          ((s.card:ℝ)^2-U.card*s.card)/(U.card*(s.card:ℝ)^2) := by field_simp
    rw [forward]
    apply (div_le_div_of_nonneg_right (by linarith only [cauchy] :
      (s.card:ℝ)^2-U.card*s.card ≤ U.card*((∑ x ∈ U,(s.count x:ℝ)^2)-s.card)) (by positivity : 0 ≤ U.card*(s.card:ℝ)^2)).trans
    calc
      _ = ((∑ x ∈ U,(s.count x:ℝ)^2)-s.card)/(s.card:ℝ)^2 := by field_simp
      _ ≤ _ := by
        have numerator : 0 ≤ (∑ x ∈ U,(s.count x:ℝ)^2)-s.card := by
          have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) (show (0:ℝ) ≤ s.card by positivity)
          by_contra! hh
          nlinarith only [h,cauchy,mul_lt_mul_of_pos_left hh k]
        exact div_le_div_of_nonneg_left numerator (by positivity) (by nlinarith)

theorem block_lower (s : Multiset α) (U : Finset α) (sup : s.toFinset ⊆ U) (t : ℕ)
    (room : t ≤ s.card) (hS : 2 ≤ s.card) (kpos : 0 < U.card) :
    (t.choose 2:ℝ)*((1-(U.card:ℝ)/s.card)/U.card) ≤ draw U t excess (fun _ => 1) s := by
  apply (mul_le_mul_of_nonneg_left (match_lower s U sup hS kpos) (Nat.cast_nonneg _)).trans
  rw [← mean_collisions s U sup t room]
  unfold draw; apply sum_le_sum; intro w _
  rw [mul_one]; apply mul_le_mul_of_nonneg_left _ (prob_nonneg ..)
  have v : (collisions w:ℝ)+1 ≤ denom (↑w:Multiset α) := by exact_mod_cast collisions_le w
  dsimp [excess]; linarith

theorem block_upper (s : Multiset α) (U : Finset α) (b t L : ℕ) (hL : 0 < L)
    (cap : ∀ x,s.count x ≤ b) (room : L+t ≤ s.card+1) (ku : 0 < U.card) :
    draw U t excess (fun _ => 1) s ≤ ((U.card:ℝ)*b/L)^t *
        ((t.choose 2:ℝ)/U.card+(t.factorial:ℝ)/(U.card:ℝ)^2) := by
  have point : draw U t excess (fun _ => 1) s ≤ ((b:ℝ)/L)^t*∑ w ∈ words U t, excess w := by
    unfold draw; rw [mul_sum]; apply sum_le_sum; intro w hw; rw [mul_one]
    have len := ((mem_words ..).mp hw).1
    exact mul_le_mul_of_nonneg_right (by simpa only [len] using prob_upper s w b L hL cap (by rwa [len])) (excess_nonneg w)
  apply point.trans
  rw [excess_total]
  have val := rising_bound U.card t ku
  calc
    _ ≤ ((b:ℝ)/L)^t*((U.card:ℝ)^t*((t.choose 2:ℝ)/U.card+(t.factorial:ℝ)/(U.card:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [val]
    _ = _ := by rw [← mul_assoc,← mul_pow]; congr 2; ring

theorem excess_trivial (w : List α) (d : ℕ) (size : w.length ≤ d) : excess w ≤ d.factorial := by
  have f := arrange_factorial (↑w:Multiset α)
  have pos := arr_positive (↑w:Multiset α)
  have num : denom (↑w:Multiset α) ≤ w.length.factorial := by
    change _ = w.length.factorial at f
    simpa only [← f] using Nat.le_mul_of_pos_left (denom (↑w:Multiset α)) pos
  have bound : (denom (↑w:Multiset α):ℝ) ≤ d.factorial := by exact_mod_cast num.trans (Nat.factorial_le size)
  unfold excess; linarith

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

noncomputable def marked (U : Finset α) (ts : List ℕ) (s : Multiset α) :=
  grouped U excess ts (fun _ => 1) s

def productBy (f : ℕ → ℝ) (ts : List ℕ) := (ts.map f).prod

theorem productBy_nonneg (f : ℕ → ℝ) (ts : List ℕ) (h : ∀ t ∈ ts,0 ≤ f t) :
    0 ≤ productBy f ts := by
  induction ts with
  | nil => simp [productBy]
  | cons t ts ih => exact mul_nonneg (h t List.mem_cons_self) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem uniform_draw (U : Finset α) (s : Multiset α) (t : ℕ) (c : ℝ) :
    draw U t excess (fun _ => c) s=draw U t excess (fun _ => 1) s*c := by
  simp [draw,sum_mul]

theorem group_bracket (U : Finset α) (s : Multiset α) (ts : List ℕ) (L : ℕ)
    (room : L+ts.sum ≤ s.card) (f g : ℕ → ℝ) (f0 : ∀ t ∈ ts,0 ≤ f t)
    (bound : ∀ v ≤ s, ∀ t ∈ ts, L+t ≤ v.card →
      f t ≤ draw U t excess (fun _ => 1) v ∧ draw U t excess (fun _ => 1) v ≤ g t) :
    productBy f ts ≤ marked U ts s ∧ marked U ts s ≤ productBy g ts := by
  induction ts generalizing s with
  | nil => simp [productBy,marked,grouped]
  | cons t ts ih =>
    have single := bound s le_rfl t List.mem_cons_self (by simp at room; omega)
    have tail {w : List α} (hw : w ∈ words U t) (fit : (↑w:Multiset α) ≤ s) :=
      ih (s-↑w) (by rw [Multiset.card_sub fit]; change L+ts.sum ≤ s.card-w.length
                    have ll := ((mem_words ..).mp hw).1; simp at room; omega)
        (fun v hv => f0 v (List.mem_cons_of_mem _ hv))
        (fun v hv a ha => bound v (hv.trans tsub_le_self) a (List.mem_cons_of_mem _ ha))
    have fl : 0 ≤ productBy f ts := productBy_nonneg _ _ (fun v hv => f0 v (List.mem_cons_of_mem _ hv))
    have gl : 0 ≤ productBy g ts := by
      apply productBy_nonneg; intro v hv
      have tsum : v ≤ ts.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) v hv
      have h := bound s le_rfl v (List.mem_cons_of_mem _ hv) (by simp at room; omega)
      exact (f0 v (List.mem_cons_of_mem _ hv)).trans (h.1.trans h.2)
    change f t*productBy f ts ≤ draw U t excess (marked U ts) s ∧
      draw U t excess (marked U ts) s ≤ g t*productBy g ts
    constructor
    · apply (mul_le_mul_of_nonneg_right single.1 fl).trans
      rw [← uniform_draw]
      exact draw_le _ _ _ _ excess_nonneg _ _ (fun _ hw fit => (tail hw fit).1)
    · apply (draw_le U s t excess excess_nonneg _ (fun _ => productBy g ts) (fun _ hw fit => (tail hw fit).2)).trans
      rw [uniform_draw]; exact mul_le_mul_of_nonneg_right single.2 gl

theorem marked_nonneg (U : Finset α) (s : Multiset α) (ts : List ℕ) : 0 ≤ marked U ts s := by
  induction ts generalizing s with
  | nil => simp [marked,grouped]
  | cons t ts ih =>
    exact sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (prob_nonneg ..) (excess_nonneg _)) (ih (s-(↑w:Multiset α))))

theorem marked_crude (U : Finset α) (s : Multiset α) (sup : s.toFinset ⊆ U)
    (ts : List ℕ) (d : ℕ) (cap : ∀ t ∈ ts,t ≤ d) (room : ts.sum ≤ s.card) :
    marked U ts s ≤ (d.factorial:ℝ)^ts.length := by
  have b := (group_bracket U s ts 0 (by simpa using room) (fun _ => 0) (fun _ => (d.factorial:ℝ))
    (by simp) (fun v hv t ht rt => by
      constructor
      · exact sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (prob_nonneg ..) (excess_nonneg _)) zero_le_one)
      · have total := prob_sum v U (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hv (Multiset.mem_toFinset.mp hx)))) t (by simpa using rt)
        calc
          _ ≤ (∑ w ∈ words U t, prob v w)*(d.factorial:ℝ) := ?_
          _ = _ := by rw [total,one_mul]
        rw [sum_mul]; unfold draw
        apply sum_le_sum; intro w hw; rw [mul_one]
        exact mul_le_mul_of_nonneg_left (excess_trivial _ _ (((mem_words ..).mp hw).1.le.trans (cap t ht))) (prob_nonneg ..))).2
  simpa [productBy,List.map_const'] using b

theorem marked_split (U : Finset α) (s : Multiset α) (sup : s.toFinset ⊆ U)
    (us vs : List ℕ) (d : ℕ) (cap : ∀ t ∈ vs,t ≤ d) (room : us.sum+vs.sum ≤ s.card) :
    marked U (us++vs) s ≤ marked U us s*(d.factorial:ℝ)^vs.length := by
  induction us generalizing s with
  | nil => simpa [marked,grouped] using marked_crude U s sup vs d cap (by simpa using room)
  | cons u us ih =>
    change draw U u excess (marked U (us++vs)) s ≤ draw U u excess (marked U us) s*_
    rw [mul_comm (draw ..),← draw_mul]
    apply draw_le _ _ _ _ excess_nonneg; intro w hw fit
    rw [mul_comm]
    apply ih _ (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp hx))))
    rw [Multiset.card_sub fit]; change _ ≤ s.card-w.length
    have len := ((mem_words ..).mp hw).1; simp at room; omega

theorem product_sum (f : ℕ → ℝ) (ts : List ℕ) :
    ((subsets ts).map (productBy f)).sum=productBy (fun t => 1+f t) ts := by
  induction ts with
  | nil => simp [subsets,productBy]
  | cons t ts ih =>
    simp only [subsets,List.map_append,List.sum_append,List.map_map]
    have h : ((subsets ts).map (fun v => productBy f (t::v))).sum=f t*((subsets ts).map (productBy f)).sum := by
      change ((subsets ts).map (fun v => f t*productBy f v)).sum=_
      exact (List.sum_map_mul_left ..).symm.symm
    change _+((subsets ts).map (fun v => productBy f (t::v))).sum=(1+f t)*_
    rw [h,ih,add_mul,one_mul]; rfl

theorem subset_count {γ : Type*} (xs : List γ) : (subsets xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subsets,ih,pow_succ]; omega

theorem subset_sublist {γ : Type*} (xs u : List γ) (mem : u ∈ subsets xs) : u.Sublist xs := by
  induction xs generalizing u with
  | nil => have e : u=[] := by simpa [subsets] using mem
           simp [e]
  | cons x xs ih =>
    rcases List.mem_append.mp mem with h|h
    · exact (ih _ h).cons _
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact (ih _ hv).cons_cons _

theorem sum_cap (ts : List ℕ) (d : ℕ) (cap : ∀ t ∈ ts,t ≤ d) : ts.sum ≤ d*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simpa [Nat.mul_succ,Nat.add_comm] using Nat.add_le_add (cap t List.mem_cons_self) (ih (fun a h => cap a (List.mem_cons_of_mem _ h)))

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

def coarse (d : ℕ) := 2^d*(d^2+d.factorial)
def drift (d T : ℕ) := 2*d*T*2^d
def fine (d T : ℕ) := d.factorial+drift d T*(d^2+d.factorial)

theorem choose_cap (t d : ℕ) (le : t ≤ d) : (t.choose 2:ℝ) ≤ (d:ℝ)^2 := by
  rw [choose_term]; have e : (t:ℝ)^2 ≤ (d:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

theorem power_chord (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) (d : ℕ) :
    (1+z)^d ≤ 1+((2:ℝ)^d-1)*z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by linarith)).trans
    have e : 0 ≤ (2:ℝ)^d-1 := by have h : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num); linarith
    nlinarith [mul_nonneg e (mul_nonneg h0 (sub_nonneg.mpr h1))]

theorem coarse_block (s : Multiset α) (U : Finset α) (d b L t : ℕ)
    (ku : 0 < U.card) (lp : 0 < L) (td : t ≤ d) (cap : ∀ x,s.count x ≤ b) (room : L+t ≤ s.card+1)
    (fraction : (U.card:ℝ)*b/L ≤ 2) :
    draw U t excess (fun _ => 1) s ≤ (coarse d:ℝ)/U.card := by
  have prev := block_upper s U b t L lp cap room ku
  have k1 : (1:ℝ) ≤ U.card := by exact_mod_cast ku
  have p : ((U.card:ℝ)*b/L)^t ≤ (2:ℝ)^d :=
    (pow_le_pow_left₀ (by positivity) fraction t).trans (pow_le_pow_right₀ (by norm_num) td)
  have q : (t.factorial:ℝ)/(U.card:ℝ)^2 ≤ (d.factorial:ℝ)/U.card := by
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_le td) (by positivity) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (sub_nonneg.mpr k1)])
  apply prev.trans
  calc
    _ ≤ (2:ℝ)^d*((d:ℝ)^2/U.card+(d.factorial:ℝ)/U.card) := mul_le_mul p
      (add_le_add (div_le_div_of_nonneg_right (choose_cap t d td) (by positivity)) q) (by positivity) (by positivity)
    _ = _ := by unfold coarse; push_cast; ring

theorem fine_block (s : Multiset α) (U : Finset α) (d b L t T : ℕ)
    (ku : 0 < U.card) (lp : 0 < L) (td : t ≤ d) (cap : ∀ x,s.count x ≤ b) (room : L+t ≤ s.card+1)
    (large : 2*d*T ≤ U.card)
    (fraction : (U.card:ℝ)*b/L ≤ 1+(2*(d:ℝ)*T)/U.card) :
    draw U t excess (fun _ => 1) s ≤ (t.choose 2:ℝ)/U.card+(fine d T:ℝ)/(U.card:ℝ)^2 := by
  let k : ℝ := U.card
  let Y : ℝ := drift d T
  let z := 2*(d:ℝ)*T/k
  have kp : 0<k := by unfold k; exact_mod_cast ku
  have k1 : 1≤k := by unfold k; exact_mod_cast ku
  have z0 : 0 ≤ z := by dsimp [z,k]; positivity
  have z1 : z ≤ 1 := (div_le_one kp).mpr (by unfold k; exact_mod_cast large)
  have frac : ((U.card:ℝ)*b/L)^t ≤ 1+Y/k := calc
    _ ≤ (1+z)^d := (pow_le_pow_left₀ (by positivity) fraction _).trans (pow_le_pow_right₀ (by linarith) td)
    _ ≤ 1+((2:ℝ)^d-1)*z := power_chord z z0 z1 d
    _ ≤ _ := by
      have drop := mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)^d-1 ≤ 2^d) z0
      apply (add_le_add (le_refl 1) drop).trans_eq
      dsimp [Y,drift,z]; push_cast; ring
  have q : (t.factorial:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_le td
  have a := choose_cap t d td
  have u := block_upper s U b t L lp cap room ku
  have yy : 0 ≤ Y := by dsimp [Y]; positivity
  apply u.trans (le_trans (mul_le_mul_of_nonneg_right frac (by positivity)) _)
  change (1+Y/k)*((t.choose 2:ℝ)/k+(t.factorial:ℝ)/k^2) ≤ (t.choose 2:ℝ)/k+(fine d T:ℝ)/k^2
  have F : (fine d T:ℝ)=(d.factorial:ℝ)+Y*((d:ℝ)^2+d.factorial) := by simp [fine,Y]
  rw [F]; field_simp
  nlinarith only [mul_le_mul_of_nonneg_right q kp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a yy) kp.le,
    mul_le_mul_of_nonneg_left q yy,
    mul_nonneg (mul_nonneg yy (Nat.cast_nonneg (α:=ℝ) d.factorial)) (sub_nonneg.mpr k1)]

theorem near_fraction (k b c : ℕ) (kp : 0 < k) (bp : 0 < b) (big : 2*c ≤ k) :
    (k:ℝ)*b/((k-c:ℕ)*b:ℕ) ≤ 1+2*(c:ℝ)/k := by
  have le : c ≤ k := by omega
  have pos : 0 < k-c := by omega
  have hr : (2:ℝ)*c ≤ k := by exact_mod_cast big
  push_cast
  rw [Nat.cast_sub le]
  have k0 : (0:ℝ)<k := by exact_mod_cast kp
  have diff : (0:ℝ)<k-c := by
    have h : (c:ℝ)<k := by exact_mod_cast (Nat.sub_pos_iff_lt.mp pos)
    linarith
  apply (div_le_iff₀ (mul_pos diff (by positivity))).mpr
  field_simp
  nlinarith [mul_nonneg (show (0:ℝ) ≤ b*c by positivity) (sub_nonneg.mpr hr)]

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

theorem split_words {R : Type*} [AddCommMonoid R] (U : Finset α) (a b : ℕ) (F : List α → R) :
    ∑ w ∈ words U (a+b), F w=∑ u ∈ words U a,∑ v ∈ words U b, F (u++v) := by
  induction a generalizing F with
  | zero => simp [words]
  | succ a ih =>
    rw [Nat.succ_add,sum_words,sum_words]
    apply sum_congr rfl; intro x _
    simpa only [List.cons_append] using ih (fun w => F (x::w))

def score : List ℕ → List α → ℕ
  | [],_ => 1
  | t::ts,w => denom (↑(w.take t):Multiset α)*score ts (w.drop t)

theorem grouped_score (U : Finset α) (s : Multiset α) (ts : List ℕ) :
    grouped U (fun w => (denom (↑w:Multiset α):ℝ)) ts (fun _ => 1) s=
      ∑ w ∈ words U ts.sum, prob s w*score ts w := by
  induction ts generalizing s with
  | nil => simp [grouped,words,score]
  | cons t ts ih =>
    simp only [grouped,draw,List.sum_cons,split_words,ih,mul_sum]
    apply sum_congr rfl; intro v hv
    apply sum_congr rfl; intro w _
    have len := ((mem_words ..).mp hv).1
    rw [prob_append,score,← len,List.take_left,List.drop_left,Nat.cast_mul]; ring

theorem grouped_full (U : Finset α) (s : Multiset α) (ts : List ℕ) (room : ts.sum=s.card)
    (sup : s.toFinset ⊆ U) :
    grouped U (fun w => (denom (↑w:Multiset α):ℝ)) ts (fun _ => 1) s=
      (∑ w ∈ arrangements s, (score ts w:ℝ))/(arrangements s).card := by
  rw [grouped_score,room,sum_div]
  have sub : arrangements s ⊆ words U s.card := by
    intro w hw; have h := mem_arrange.mp hw
    exact (mem_words ..).mpr ⟨congrArg Multiset.card h,fun x hx => sup (Multiset.mem_toFinset.mpr (h ▸ (show x ∈ (↑w:Multiset α) from hx)))⟩
  symm
  apply sum_subset_zero_on_sdiff sub
  · intro w hw
    have z := mem_sdiff.mp hw
    have sz := ((mem_words ..).mp z.1).1
    have bad : ¬ (↑w:Multiset α) ≤ s := fun l => z.2 (mem_arrange.mpr (Multiset.eq_of_le_of_card_le l (le_of_eq sz.symm)))
    simp [prob,bad]
  · intro w hw; have fit := mem_arrange.mp hw; simp [prob,fit,arrangements,div_eq_mul_inv,mul_comm]

def colorWord (f : ℕ → ℕ) (keys : List ℕ) := keys.flatMap (fun x => List.replicate (f x) x)

theorem color_mem (f : ℕ → ℕ) (keys : List ℕ) (x : ℕ) (h : x ∈ colorWord f keys) : x ∈ keys := by
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  exact hc

@[simp] theorem color_length (f : ℕ → ℕ) (keys : List ℕ) : (colorWord f keys).length=(keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons x keys ih => simp [colorWord] at ih ⊢

theorem color_inventory (μ : Row) :
    (↑(colorWord μ.count μ.toFinset.toList):Row)=μ := by
  apply Multiset.ext.mpr; intro a
  have keys_count (keys : List ℕ) (uniq : keys.Nodup) :
      (colorWord μ.count keys).count a = (if a ∈ keys then μ.count a else 0) := by
    induction keys with
    | nil => simp [colorWord]
    | cons x keys ih =>
      obtain ⟨no,uq⟩ := List.nodup_cons.mp uniq
      change (List.replicate (μ.count x) x ++ colorWord μ.count keys).count a=_
      rw [List.count_append,ih uq,List.count_replicate]
      by_cases e : x=a
      · subst x; simp [no]
      · simp [e,Ne.symm e]
  rw [Multiset.coe_count,keys_count _ (nodup_toList _)]
  by_cases aμ : a ∈ μ
  · simp [aμ]
  · simp [aμ]

theorem color_zip (f : ℕ → ℕ) (keys : List ℕ) (uniq : keys.Nodup) (v : List α)
    (len : v.length=(keys.map f).sum) :
    denom (↑((colorWord f keys).zip v):Multiset (ℕ × α))=score (keys.map f) v := by
  induction keys generalizing v with
  | nil => simp [colorWord,score,denom]
  | cons x keys ih =>
    obtain ⟨no,uq⟩ := List.nodup_cons.mp uniq
    let u := v.take (f x)
    let w := v.drop (f x)
    have fits : f x ≤ v.length := by simp at len; omega
    have lu : u.length=f x := by simp [u,List.length_take,fits]
    have lw : w.length=(keys.map f).sum := by simp [w,len]
    have first : (List.replicate (f x) x).zip u=u.map (fun y => (x,y)) := by
      rw [← lu]; clear lu; clear_value u
      induction u with
      | nil => simp
      | cons y u ih => simp [List.replicate_succ,ih]
    have dis : ∀ p ∈ (↑(u.map (fun y => (x,y))):Multiset (ℕ × α)),p ∉ (↑((colorWord f keys).zip w):Multiset (ℕ × α)) := by
      intro p hp bad
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      exact no (color_mem f keys x (List.of_mem_zip bad).1)
    change denom (↑((List.replicate (f x) x++colorWord f keys).zip v):Multiset (ℕ × α))=
      denom (↑u:Multiset α)*score (keys.map f) w
    conv_lhs => rw [← List.take_append_drop (f x) v]
    rw [List.zip_append (by rw [List.length_replicate]; exact lu.symm),first]
    change denom ((↑(u.map (fun y => (x,y))):Multiset (ℕ × α))+(↑((colorWord f keys).zip w):Multiset (ℕ × α)))=_
    rw [denom_separate _ _ dis,ih uq w lw]; congr 1
    exact denom_embedding (↑u:Multiset α) _ (fun _ _ e => congrArg Prod.snd e)

noncomputable def sizes (μ : Row) := μ.toFinset.toList.map μ.count

theorem sizes_sum (μ : Row) : (sizes μ).sum=μ.card := by
  exact (color_length μ.count μ.toFinset.toList).symm.trans (congrArg Multiset.card (color_inventory μ))

theorem tags_support (b k : ℕ) : (↑(tags b k):Row).toFinset ⊆ range k := by
  intro x hx; apply mem_range.mpr
  have h : x ∈ tags b k := Multiset.mem_toFinset.mp hx
  clear hx; induction k generalizing x with
  | zero => simp [tags] at h
  | succ k ih =>
    rcases List.mem_append.mp h with left | right
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp left; omega
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp right
      exact Nat.succ_lt_succ (ih ha)

theorem matrix_grouped (μ : Row) (k b : ℕ) (len : μ.card=k*b) :
    matrixWeight μ k b=grouped (range k) (fun v => (denom (↑v:Row):ℝ)) (sizes μ) (fun _ => 1) (↑(tags b k):Row) := by
  let v := tags b k
  let keys := μ.toFinset.toList
  let c := colorWord μ.count keys
  have hc : (↑c:Row)=μ := color_inventory μ
  have cv : c.length=v.length := by change (↑c:Row).card=_; rw [hc,len]; simp [v]
  have swap := word_exchange c v cv denom
  rw [hc] at swap
  have lhs : ∑ w ∈ arrangements μ, denom (↑(w.zip v):Multiset (ℕ × ℕ))=(ordered μ k b).card*b.factorial^k := by
    rw [← ordered_weight μ k b len]; apply sum_congr rfl; intro w hw
    exact weight_cut k b w ((congrArg Multiset.card (mem_arrange.mp hw)).trans len)
  have rhs : ∑ w ∈ arrangements (↑v:Row), denom (↑(c.zip w):Multiset (ℕ × ℕ))=
      ∑ w ∈ arrangements (↑v:Row), score (sizes μ) w := by
    apply sum_congr rfl; intro w hw
    apply color_zip μ.count keys (nodup_toList _)
    exact (congrArg Multiset.card (mem_arrange.mp hw)).trans (cv.symm.trans (color_length ..))
  rw [lhs,rhs] at swap
  rw [grouped_full _ _ _ (by change (sizes μ).sum=v.length; rw [sizes_sum,len,tags_length]) (tags_support ..),matrixWeight,← Nat.cast_sum]
  apply (div_eq_div_iff (by exact_mod_cast (arr_positive μ).ne') (by exact_mod_cast (arr_positive (↑v:Row)).ne')).mpr
  exact_mod_cast swap.trans (Nat.mul_comm ..)

end Minority.General

namespace Minority.General
open Minority Minority.Double

theorem power_tail (r cut : ℕ) (rc : cut ≤ r) (q : ℝ) (hq : 0 ≤ q) :
    q^r ≤ (2*q)^r/2^cut := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_pow,mul_comm]; gcongr; norm_num

theorem subset_power (fs : List ℕ) (q : ℝ) :
    ((subsets fs).map (fun v => q^v.length)).sum=(1+q)^fs.length := by
  have e : productBy (fun _ => q)=(fun v => q^v.length) := by funext v; simp [productBy,List.map_const']
  rw [← e,product_sum]; simp [productBy,List.map_const']

theorem exp_budget (k b C T : ℕ) (kp : 0 < k) (room : 4*C ≤ T) (n : ℕ) (small : n ≤ k*b) :
    (1+(2*(C:ℝ)/k))^n ≤ (2:ℝ)^(T*b) := by
  have k0 : (0:ℝ)<k := by exact_mod_cast kp
  have nr : (n:ℝ) ≤ (k:ℝ)*b := by exact_mod_cast small
  have e : 1+2*(C:ℝ)/k ≤ Real.exp (2*(C:ℝ)/k) := by simpa [add_comm] using Real.add_one_le_exp (2*(C:ℝ)/k)
  apply (pow_le_pow_left₀ (by positivity) e n).trans
  rw [← Real.exp_nat_mul]
  have le : (n:ℝ)*(2*(C:ℝ)/k) ≤ 2*(C:ℝ)*b := calc
    _ ≤ ((k:ℝ)*b)*(2*(C:ℝ)/k) := mul_le_mul_of_nonneg_right nr (by positivity)
    _ = _ := by field_simp
  have exp1 : Real.exp 1 ≤ (2:ℝ)^2 := by nlinarith [Real.exp_one_lt_d9]
  apply (Real.exp_le_exp.mpr le).trans
  have eq : 2*(C:ℝ)*b=((2*C*b:ℕ):ℝ)*1 := by push_cast; ring
  rw [eq,Real.exp_nat_mul]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le exp1 _).trans
  rw [← pow_mul]; apply pow_le_pow_right₀ (by norm_num)
  calc
    2*(2*C*b)=4*C*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ room

theorem sub_estimate (fs : List ℕ) (M : List ℕ → ℝ) (f g : ℕ → ℝ)
    (k b C T H : ℕ) (kp : 0 < k) (len : fs.length ≤ k*b) (budget : 4*C ≤ T)
    (pos : ∀ v ∈ subsets fs,0 ≤ M v) (f0 : ∀ t ∈ fs,0 ≤ f t) (g0 : ∀ t ∈ fs,0 ≤ g t)
    (fC : ∀ t ∈ fs,f t ≤ (C:ℝ)/k)
    (tight : ∀ v ∈ subsets fs,v.length ≤ T*b → productBy f v ≤ M v ∧ M v ≤ productBy g v)
    (middle : ∀ v ∈ subsets fs,v.length ≤ H → M v ≤ ((C:ℝ)/k)^v.length)
    (high : ∀ v ∈ subsets fs,H < v.length → M v ≤ 1/(2:ℝ)^(k*b)) :
    productBy (fun t => 1+f t) fs ≤ ((subsets fs).map M).sum+1 ∧
    ((subsets fs).map M).sum ≤ productBy (fun t => 1+g t) fs+2 := by
  let q := (C:ℝ)/k
  let B (v : List ℕ) := (2*q)^v.length/(2:ℝ)^(T*b)
  let Z := 1/(2:ℝ)^(k*b)
  have q0 : 0 ≤ q := by unfold q; positivity
  have B0 (v : List ℕ) : 0 ≤ B v := by dsimp [B,q]; positivity
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have raw (v : List ℕ) (hv : v ∈ subsets fs) : productBy f v ≤ q^v.length := by
    have mem := (subset_sublist fs v hv).subset
    clear hv
    induction v with
    | nil => simp [productBy]
    | cons x v ih =>
      change f x*productBy f v ≤ q^(v.length+1)
      rw [pow_succ']
      exact mul_le_mul (fC x (mem List.mem_cons_self)) (ih (fun _ h => mem (List.mem_cons_of_mem _ h)))
        (productBy_nonneg _ _ (fun y hy => f0 y (mem (List.mem_cons_of_mem _ hy)))) q0
  have lower (v : List ℕ) (hv : v ∈ subsets fs) : productBy f v ≤ M v+B v := by
    by_cases small : v.length ≤ T*b
    · exact ((tight v hv small).1).trans (le_add_of_nonneg_right (B0 v))
    · exact ((raw v hv).trans (power_tail _ _ (by omega) _ q0)).trans (le_add_of_nonneg_left (pos v hv))
  have upper (v : List ℕ) (hv : v ∈ subsets fs) : M v ≤ productBy g v+B v+Z := by
    have gg := productBy_nonneg g v (fun t ht => g0 t ((subset_sublist fs v hv).subset ht))
    by_cases small : v.length ≤ T*b
    · linarith only [(tight v hv small).2,B0 v,Z0]
    by_cases mid : v.length ≤ H
    · have h : M v ≤ B v := (middle v hv mid).trans (power_tail _ _ (by omega) _ q0)
      linarith only [h,gg,Z0]
    · linarith only [high v hv (by omega),gg,B0 v]
  have sumB : ((subsets fs).map B).sum ≤ 1 := by
    change ((subsets fs).map (fun v => (2*q)^v.length/(2:ℝ)^(T*b))).sum ≤ 1
    have eq : ((subsets fs).map (fun v => (2*q)^v.length/(2:ℝ)^(T*b))).sum =
        ((subsets fs).map (fun v => (2*q)^v.length)).sum/(2:ℝ)^(T*b) := by
      simp only [div_eq_mul_inv,List.sum_map_mul_right]
    rw [eq,subset_power,div_le_one (by positivity)]
    simpa [q,mul_div_assoc] using exp_budget k b C T kp budget fs.length len
  have sumZ : ((subsets fs).map (fun _ => Z)).sum ≤ 1 := by
    simp only [List.map_const',List.sum_replicate,subset_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold Z; rw [mul_one_div,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) len
  have lo := List.sum_le_sum (l:=subsets fs) lower
  have up := List.sum_le_sum (l:=subsets fs) upper
  rw [List.sum_map_add,product_sum] at lo
  rw [List.sum_map_add,List.sum_map_add,product_sum] at up
  exact ⟨by linarith only [lo,sumB],by linarith only [up,sumB,sumZ]⟩

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
variable {α : Type*} [DecidableEq α]

def midRows (N d : ℕ) := N/(4*d)

theorem mid_size (N d : ℕ) (hd : 1 ≤ d) (big : 8*d ≤ N) :
    2*(d*midRows N d) ≤ N ∧ N ≤ (8*d)*midRows N d := by
  have p : 0 < 4*d := by omega
  have h := Nat.div_mul_le_self N (4*d)
  have h' := Nat.lt_mul_div_succ N p
  have one : 1 ≤ N/(4*d) := (Nat.le_div_iff_mul_le p).mpr (by omega)
  unfold midRows
  constructor <;> nlinarith

noncomputable def lowWeight (k V t : ℕ) : ℝ := ((t.choose 2:ℝ)/k)*(1-2*(V:ℝ)/k)
noncomputable def upWeight (k d T t : ℕ) : ℝ := (t.choose 2:ℝ)/k+(fine d T:ℝ)/(k:ℝ)^2

theorem sharp_mark (s : Multiset α) (U : Finset α) (k b d T V : ℕ) (kb : s.card=k*b)
    (ku : U.card=k) (kp : 0 < k) (bp : 0 < b) (large : 2*(d*T)+2 ≤ k) (vlarge : 2*V ≤ k)
    (aspect : k ≤ V*b) (sup : s.toFinset ⊆ U) (cap : ∀ x,s.count x ≤ b)
    (ts : List ℕ) (td : ∀ t ∈ ts,t ≤ d) (short : ts.length ≤ T*b) :
    productBy (lowWeight k V) ts ≤ marked U ts s ∧ marked U ts s ≤ productBy (upWeight k d T) ts := by
  let L := (k-d*T)*b
  have le : d*T ≤ k := by omega
  have lbig : 2 ≤ L := by dsimp [L]; exact (show 2 ≤ k-d*T by omega).trans (Nat.le_mul_of_pos_right _ bp)
  have len : ts.sum ≤ (d*T)*b := (sum_cap ts d td).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left d short)
  have fit : L+ts.sum ≤ s.card := by
    rw [kb]; exact (Nat.add_le_add_left len L).trans_eq (by dsimp [L]; rw [← Nat.add_mul,Nat.sub_add_cancel le])
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have vl : 2*(V:ℝ)/k ≤ 1 := (div_le_one kr).mpr (by exact_mod_cast vlarge)
  apply group_bracket U s ts L fit _ _ (fun _ _ => mul_nonneg (by positivity) (sub_nonneg.mpr vl))
  intro v sub t mem hl
  have u0 : 0 < U.card := by omega
  have vS : 2 ≤ v.card := by omega
  have more : k*b ≤ 2*v.card := calc
    _ ≤ 2*L := by dsimp [L]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have vs : (0:ℝ)<v.card := by exact_mod_cast (show 0<v.card by omega)
  have vr : (k:ℝ)/v.card ≤ 2*(V:ℝ)/k := by
    apply (div_le_div_iff₀ vs kr).mpr
    have a := (Nat.mul_le_mul_left k aspect).trans (by
      change k*(V*b) ≤ V*(2*v.card)
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left V more)
    exact_mod_cast (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using a : k*k ≤ 2*V*v.card)
  constructor
  · apply le_trans _ (block_lower v U (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hx)))) t (by omega) vS u0)
    rw [ku]
    calc
      _ = (t.choose 2:ℝ)*((1-2*(V:ℝ)/k)/k) := by ring
      _ ≤ _ := by gcongr
  · unfold upWeight; rw [← ku]
    apply fine_block v U d b L t T u0 (by omega) (td _ mem)
      (fun x => (Multiset.le_iff_count.mp sub x).trans (cap x)) (by omega) (by rw [ku,Nat.mul_assoc]; omega)
    rw [ku]
    simpa only [L,Nat.cast_mul,mul_assoc] using near_fraction k b (d*T) kp bp (by omega)

theorem mid_mark (s : Multiset α) (U : Finset α) (k b d : ℕ) (kb : s.card=k*b) (ku : U.card=k)
    (kp : 0 < k) (bp : 0 < b) (hd : 1 ≤ d) (big : 8*d ≤ k*b) (cap : ∀ x,s.count x ≤ b)
    (ts : List ℕ) (td : ∀ t ∈ ts,t ≤ d) (short : ts.length ≤ midRows (k*b) d) :
    marked U ts s ≤ ((coarse d:ℝ)/k)^ts.length := by
  let H := midRows (k*b) d
  let L := k*b-d*H
  obtain ⟨half,_⟩ := mid_size (k*b) d hd big
  change 2*(d*H) ≤ k*b at half
  have len := (sum_cap ts d td).trans (Nat.mul_le_mul_left d short)
  change ts.sum ≤ d*H at len
  have Np : 0 < k*b := Nat.mul_pos kp bp
  have Lp : 0<L := by dsimp [L]; omega
  have fit : L+ts.sum ≤ s.card := by rw [kb]; dsimp [L]; omega
  have g := (group_bracket U s ts L fit (fun _ => 0) (fun _ => (coarse d:ℝ)/k) (by simp) (fun v sub t mem sz => by
    constructor
    · exact sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (prob_nonneg ..) (excess_nonneg _)) zero_le_one)
    · rw [← ku]
      apply coarse_block v U d b L t (by omega) Lp (td _ mem)
        (fun x => (Multiset.le_iff_count.mp sub x).trans (cap x)) (by omega)
      apply (div_le_iff₀ (by exact_mod_cast Lp)).mpr
      rw [ku]; exact_mod_cast (show k*b ≤ 2*L by dsimp [L]; omega))).2
  simpa [productBy,List.map_const'] using g

theorem high_mark (s : Multiset α) (U : Finset α) (k b d : ℕ) (kb : s.card=k*b) (ku : U.card=k)
    (kp : 0 < k) (bp : 0 < b) (hd : 1 ≤ d) (big : 8*d ≤ k*b)
    (huge : coarse d*(2*d.factorial)^(8*d) ≤ k) (sup : s.toFinset ⊆ U) (cap : ∀ x,s.count x ≤ b)
    (ts : List ℕ) (td : ∀ t ∈ ts,t ≤ d) (room : ts.sum ≤ s.card) (count : ts.length ≤ k*b)
    (long : midRows (k*b) d < ts.length) :
    marked U ts s ≤ 1/(2:ℝ)^(k*b) := by
  let H := midRows (k*b) d
  let u := ts.take H
  let v := ts.drop H
  have eq : u++v=ts := List.take_append_drop .. 
  have ulen : u.length=H := by simp [u,H,long.le]
  have vlen : v.length ≤ k*b := by dsimp [v]; rw [List.length_drop]; omega
  have ut (t : ℕ) (h : t ∈ u) := td t (List.mem_of_mem_take h)
  have vt (t : ℕ) (h : t ∈ v) := td t (List.mem_of_mem_drop h)
  have split := marked_split U s sup u v d vt (by simpa only [← List.sum_append,eq] using room)
  rw [eq] at split
  have mid := mid_mark s U k b d kb ku kp bp hd big cap u ut ulen.le
  rw [ulen] at mid
  have den := (mid_size (k*b) d hd big).2
  let D : ℝ := d.factorial
  have D1 : 1 ≤ D := by unfold D; exact_mod_cast Nat.factorial_pos d
  have Ck : ((coarse d:ℝ)/k)*(2*D)^(8*d) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    unfold D; exact_mod_cast huge
  have all : ((coarse d:ℝ)/k)^H*(2*D)^(k*b) ≤ 1 := calc
    _ ≤ ((coarse d:ℝ)/k)^H*(2*D)^((8*d)*H) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) den) (by positivity)
    _ = (((coarse d:ℝ)/k)*(2*D)^(8*d))^H := by rw [pow_mul,← mul_pow]
    _ ≤ _ := pow_le_one₀ (by dsimp [D]; positivity) Ck
  apply split.trans
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul mid (pow_le_pow_right₀ D1 vlen) (by positivity) (by positivity)) (by positivity)).trans
  rw [mul_pow] at all
  linarith only [all]

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double
noncomputable def lead (k : ℕ) (ts : List ℕ) : ℝ := (ts.map (fun t => (t.choose 2:ℝ)/k)).sum

theorem sizes_length (μ : Row) : (sizes μ).length ≤ μ.card := by
  simp [sizes,Multiset.toFinset_card_le]

theorem sizes_cap (μ : Row) (d : ℕ) (cap : ∀ x,μ.count x ≤ d) : ∀ t ∈ sizes μ,t ≤ d := by
  intro t mem; obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem; exact cap x

theorem lead_density (μ : Row) (k b : ℕ) (kb : μ.card=k*b) (kp : 0<k) (bp : 0<b) :
    lead k (sizes μ)=(b:ℝ)*density μ := by
  let U := μ.toFinset
  have w (x : ℕ) (hx : x ∈ U) : ((μ.count x).choose 2:ℝ)/k =
      (μ.count x:ℝ)*(μ.count x-1:ℕ)/(2*k) := by
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
    rw [choose_term,Nat.cast_sub pos,Nat.cast_one]; ring
  unfold lead sizes
  simp only [List.map_map]
  rw [Finset.sum_map_toList]
  change (∑ x ∈ U, ((μ.count x).choose 2:ℝ)/k)=_
  rw [sum_congr rfl w,← sum_div]
  unfold density; rw [kb,Nat.cast_mul]; dsimp [U]; field_simp

theorem exp_quadratic (x : ℝ) (hx : 0 ≤ x) : Real.exp (x-x^2) ≤ 1+x := by
  have p : 0 < 1+x := by linarith
  rw [← Real.exp_log p,Real.exp_le_exp]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos p)
  rw [le_sub_iff_add_le,inv_eq_one_div,← le_sub_iff_add_le']
  apply (div_le_iff₀ p).mpr; nlinarith [pow_nonneg hx 3]

def loss (d V : ℕ) := 2*V*d^2+d^4

theorem factor_lower (k d V t : ℕ) (kp : 0 < k) (td : t ≤ d) (big : 2*V ≤ k) :
    Real.exp ((t.choose 2:ℝ)/k-(loss d V:ℝ)/(k:ℝ)^2) ≤ 1+lowWeight k V t := by
  let p : ℝ := (t.choose 2:ℝ)/k
  let q := lowWeight k V t
  have k0 : (0:ℝ)<k := by exact_mod_cast kp
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have vl : 2*(V:ℝ)/k ≤ 1 := (div_le_one k0).mpr (by exact_mod_cast big)
  have q0 : 0 ≤ q := mul_nonneg p0 (sub_nonneg.mpr vl)
  have qp : q ≤ p := mul_le_of_le_one_right p0 (by linarith [show 0 ≤ 2*(V:ℝ)/k by positivity] : 1-2*(V:ℝ)/k ≤ 1)
  have cap := choose_cap t d td
  have sqcap : (t.choose 2:ℝ)^2 ≤ (d:ℝ)^4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (t.choose 2)) cap 2
    simpa only [← pow_mul] using h
  apply (Real.exp_le_exp.mpr _).trans (exp_quadratic q q0)
  apply le_trans _ (sub_le_sub_left (pow_le_pow_left₀ q0 qp 2) q)
  change p-(loss d V:ℝ)/(k:ℝ)^2 ≤ q-p^2
  unfold q lowWeight p loss; push_cast
  field_simp
  nlinarith only [sqcap,mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2*(V:ℝ))]

theorem product_lower (k d V : ℕ) (ts : List ℕ) (kp : 0<k) (big : 2*V ≤ k) (cap : ∀ t ∈ ts,t ≤ d) :
    Real.exp (lead k ts-ts.length*(loss d V:ℝ)/(k:ℝ)^2) ≤ productBy (fun t => 1+lowWeight k V t) ts := by
  induction ts with
  | nil => simp [lead,productBy]
  | cons t ts ih =>
    have tail := ih (fun x h => cap x (List.mem_cons_of_mem _ h))
    have first := factor_lower k d V t kp (cap t List.mem_cons_self) big
    have pos : 0 ≤ 1+lowWeight k V t := (Real.exp_pos _).le.trans first
    apply (le_of_eq _).trans (mul_le_mul first tail (Real.exp_pos _).le pos)
    rw [← Real.exp_add]; congr 1; simp [lead]; ring

theorem product_upper (k d T : ℕ) (ts : List ℕ) :
    productBy (fun t => 1+upWeight k d T t) ts ≤ Real.exp (lead k ts+ts.length*(fine d T:ℝ)/(k:ℝ)^2) := by
  induction ts with
  | nil => simp [lead,productBy]
  | cons t ts ih =>
    have h : 1+upWeight k d T t ≤ Real.exp (upWeight k d T t) := by simpa [add_comm] using Real.add_one_le_exp (upWeight k d T t)
    apply (mul_le_mul h ih (productBy_nonneg _ _ (fun _ _ => by unfold upWeight; positivity)) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]; congr 1; simp [lead,upWeight]; ring

theorem expense (k b V X n : ℕ) (kp : 0 < k) (room : n ≤ k*b) (aspect : b ≤ V*k) :
    (n:ℝ)*X/(k:ℝ)^2 ≤ (V:ℝ)*X := by
  have a := room.trans (Nat.mul_le_mul_left k aspect)
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (by simpa [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right X a : n*X ≤ V*X*k^2)

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

def width (d : ℕ) := 4*coarse d
def orderCut (d V : ℕ) := 2*(d*width d)+2+2*V+8*d+coarse d*(2*d.factorial)^(8*d)
def errorCut (d V : ℕ) := V*(fine d (width d)+loss d V)+3

private theorem to_band (J a l h : ℝ) (j : 1 ≤ J) (p : 0 ≤ a) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (lo : Real.exp (a-l) ≤ J+1) (up : J ≤ Real.exp (a+h)+2) :
    Real.exp (a-(h+l+3)) ≤ J ∧ J ≤ Real.exp (a+(h+l+3)) := by
  have e3 : 3 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have e1 : 1 ≤ Real.exp (a+h) := Real.one_le_exp (by linarith)
  constructor
  · apply (Real.exp_le_exp.mpr (by linarith : a-(h+l+3) ≤ a-l-3)).trans
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    linarith only [lo,j,mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ J)]
  · apply up.trans
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : a+h+3 ≤ a+(h+l+3)))
    rw [Real.exp_add (a+h) 3]
    nlinarith [mul_le_mul_of_nonneg_left e3 (Real.exp_pos (a+h)).le]

/-- An elementary two-sided estimate, uniform in the column frequencies and the aspect ratio. -/
theorem elementary_estimate (d V : ℕ) (hd : 1 ≤ d) (μ : Row) (k b : ℕ)
    (big : orderCut d V ≤ k) (bp : 0 < b) (lower : k ≤ V*b) (upper : b ≤ V*k)
    (sz : μ.card=k*b) (cap : ∀ x,μ.count x ≤ d) :
    Real.exp ((b:ℝ)*density μ-errorCut d V) ≤ matrixWeight μ k b ∧
    matrixWeight μ k b ≤ Real.exp ((b:ℝ)*density μ+errorCut d V) := by
  let C := coarse d
  let T := width d
  let H := midRows (k*b) d
  let s : Row := ↑(tags b k)
  let U := range k
  let fs := sizes μ
  have ku : U.card=k := card_range _
  have sN : s.card=k*b := tags_length .. 
  have F : fs.sum=k*b := (sizes_sum μ).trans sz
  have fN : fs.length ≤ k*b := (sizes_length μ).trans_eq sz
  have bounded := sizes_cap μ d cap
  have threshold : 2*(d*T)+2+2*V+8*d+C*(2*d.factorial)^(8*d) ≤ k := big
  have kp : 0<k := by omega
  have v1 : 2*V ≤ k := by omega
  have mid : 8*d ≤ k*b := (show 8*d ≤ k by omega).trans (Nat.le_mul_of_pos_right _ bp)
  have capS (x : ℕ) : s.count x ≤ b := by simpa [s] using tags_cap b k x
  have large : C*(2*d.factorial)^(8*d) ≤ k := by omega
  have esc := grouped_expansion U s fs (tags_support ..) (by omega) excess
  have one (w : List ℕ) : 1+excess w=(denom (↑w:Row):ℝ) := by unfold excess; ring
  simp_rw [one] at esc
  have J : matrixWeight μ k b=((subsets fs).map (fun v => marked U v s)).sum :=
    (matrix_grouped μ k b sz).trans esc
  have vpos : 0 ≤ 1-2*(V:ℝ)/k := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast v1))
  have fit (t : ℕ) (ht : t ∈ fs) : lowWeight k V t ≤ (C:ℝ)/k := by
    let a : ℝ := (t.choose 2:ℝ)/k
    apply (mul_le_of_le_one_right (by dsimp [a]; positivity : 0 ≤ a) (by linarith [show 0 ≤ 2*(V:ℝ)/k by positivity] : 1-2*(V:ℝ)/k ≤ 1)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (choose_cap t d (bounded t ht)).trans
    have h : d^2 ≤ coarse d := calc
      _ ≤ d^2+d.factorial := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast h
  have bounds := sub_estimate fs (fun v => marked U v s) (lowWeight k V) (upWeight k d T)
    k b C T H kp fN le_rfl (fun v _ => marked_nonneg ..) (fun _ _ => mul_nonneg (by positivity) vpos)
    (fun _ _ => by unfold upWeight; positivity) fit
    (fun v hv hs => sharp_mark s U k b d T V sN ku kp bp (by omega) v1 lower (tags_support ..) capS v
      (fun t ht => bounded t ((subset_sublist fs v hv).subset ht)) hs)
    (fun v hv hs => mid_mark s U k b d sN ku kp bp hd mid capS v (fun t ht => bounded t ((subset_sublist fs v hv).subset ht)) hs)
    (fun v hv hs => high_mark s U k b d sN ku kp bp hd mid large (tags_support ..) capS v
      (fun t ht => bounded t ((subset_sublist fs v hv).subset ht))
      ((sub_sum fs v hv).trans (by omega)) ((subset_sublist fs v hv).length_le.trans fN) hs)
  rw [← J] at bounds
  have l := (product_lower k d V fs kp v1 bounded).trans bounds.1
  have h := bounds.2.trans (add_le_add (product_upper k d T fs) le_rfl)
  have dens : lead k fs=(b:ℝ)*density μ := lead_density μ k b sz kp bp
  rw [dens] at l h
  have lo : Real.exp ((b:ℝ)*density μ-(V:ℝ)*loss d V) ≤ matrixWeight μ k b+1 :=
    (Real.exp_le_exp.mpr (sub_le_sub_left (expense k b V _ _ kp fN upper) _)).trans l
  have up : matrixWeight μ k b ≤ Real.exp ((b:ℝ)*density μ+V*(fine d T:ℝ))+2 :=
    h.trans (add_le_add (Real.exp_le_exp.mpr (add_le_add le_rfl (expense k b V _ _ kp fN upper))) le_rfl)
  have result := to_band _ _ _ _ (weight_at_least_one μ k b sz) (mul_nonneg (Nat.cast_nonneg _) (density_nonneg μ)) (by positivity) (by positivity) lo up
  have E : (errorCut d V:ℝ)=(V:ℝ)*fine d T+V*(loss d V:ℝ)+3 := by simp [errorCut,T,mul_add]
  rwa [E]

theorem elementary_band (d V : ℕ) (hd : 1 ≤ d) : MatrixBand d V := by
  refine ⟨errorCut d V,Nat.cast_nonneg _,orderCut d V,?_⟩
  intro μ k b hk low up sz cap
  have kp : 0<k := by unfold orderCut at hk; omega
  have bp : 0<b := by
    by_contra! h
    have z : b=0 := by omega
    simp [z] at low
    omega
  exact elementary_estimate d V hd μ k b hk bp low up sz cap

theorem bounded_eventual (d : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, ∀ xs : List ℕ, xs.length=n*m →
      (∀ x, xs.count x ≤ d) → countPartitions xs n m ≤ countPartitions xs m n :=
  matrix_band_suffices d hd (elementary_band d _ hd)

end Minority.General

namespace Minority.General
open Minority Minority.Double

theorem exp_nat_bound (j : ℕ) : Real.exp (j:ℝ) ≤ (2:ℝ)^(2*j) := by
  have h : Real.exp 1 ≤ (2:ℝ)^2 := by nlinarith [Real.exp_one_lt_d9]
  rw [pow_mul]
  have e := pow_le_pow_left₀ (Real.exp_pos _).le h j
  rwa [← Real.exp_nat_mul,mul_one] at e

theorem poly_two (j : ℕ) (hj : 16 ≤ j) : (2*j+3)*(2*j+2) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]; calc
      _ ≤ (2*j+3)*(2*j+2)*2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem poly_cert (k E : ℕ) (g : 32+4*E ≤ k) :
    ((k:ℝ)+2)*((k:ℝ)+1)*Real.exp (E:ℝ) ≤ (2:ℝ)^k := by
  let j := k/2
  have pj := poly_two j (by dsimp [j]; omega)
  have lo : (k+2)*(k+1) ≤ 2^j := (Nat.mul_le_mul (by dsimp [j]; omega : k+2 ≤ 2*j+3)
    (by dsimp [j]; omega : k+1 ≤ 2*j+2)).trans pj
  have c : ((k:ℝ)+2)*((k:ℝ)+1) ≤ (2:ℝ)^j := by exact_mod_cast lo
  apply (mul_le_mul c (exp_nat_bound E) (Real.exp_pos _).le (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by dsimp [j]; omega)

theorem repeats_at (d k E b : ℕ) (hd : 1 ≤ d) (kb : k ≤ b) (poly : 32+4*E ≤ k)
    (large : 2*d^3*2^(2*d) ≤ k) :
    (((k:ℝ)+2)*((k:ℝ)+1)*(d:ℝ)^k*Real.exp ((b:ℝ)*d+E))*
      ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b ≤ 1 := by
  have ed := exp_nat_bound d
  have comparison : 2*(d:ℝ)*Real.exp d*(((d-1:ℕ):ℝ)*d) ≤ 2*(d:ℝ)^3*(2:ℝ)^(2*d) := calc
    _ ≤ 2*(d:ℝ)*(2:ℝ)^(2*d)*(d*d) := by gcongr; exact Nat.sub_le _ _
    _ = _ := by ring
  have big : 2*(d:ℝ)*Real.exp d*(((d-1:ℕ):ℝ)*d) ≤ k := comparison.trans (by exact_mod_cast large)
  have small : ((d:ℝ)*Real.exp d)*((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1)) ≤ 1/2 := by
    rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have raise := pow_le_pow_left₀ (by positivity) small b
  have ds : (d:ℝ)^k ≤ (d:ℝ)^b := pow_le_pow_right₀ (by exact_mod_cast hd) kb
  have pol := poly_cert k E poly
  rw [Real.exp_add,Real.exp_nat_mul]
  calc
    _ ≤ (((k:ℝ)+2)*((k:ℝ)+1)*Real.exp E) * (((d:ℝ)*Real.exp d)*
          ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1)))^b := by
      rw [mul_pow,mul_pow]
      have e := mul_le_mul_of_nonneg_right ds (by positivity : (0:ℝ) ≤ ((k:ℝ)+2)*((k:ℝ)+1)*Real.exp E*(Real.exp d)^b*((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b)
      linarith
    _ ≤ (2:ℝ)^b*(1/2:ℝ)^b := mul_le_mul (pol.trans (pow_le_pow_right₀ (by norm_num) kb)) raise (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem diag_doubling (n : ℕ) (hn : 128 ≤ n) : (2:ℝ)^(n-128) ≤ diag n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [diag,Nat.factorial]
  | succ n big ih =>
    rw [diag_step n (by omega),show n+1-128=(n-128)+1 by omega,pow_succ]
    apply mul_le_mul ih _ (by norm_num) (by unfold diag; positivity)
    exact (by norm_num : (2:ℝ) ≤ 12/5).trans (diag_growth n big)

theorem ratio_diag_pow (n m : ℕ) (hn : 0 < n) (nm : n ≤ m) : (diag n)^(m-n) ≤ factRatio n m := by
  induction m,nm using Nat.le_induction with
  | base => simp only [Nat.sub_self,pow_zero]; exact ratio_one _ _ hn le_rfl
  | succ m nm ih =>
    rw [factRatio_succ n m (by omega),show m+1-n=(m-n)+1 by omega,pow_succ]
    apply mul_le_mul ih _ (by unfold diag; positivity) (by unfold factRatio; positivity)
    unfold diag; gcongr

theorem effective_density (n m d E : ℕ) (ρ : ℝ) (lt : n < m) (cap : ρ ≤ d)
    (big : 129+2*(d+2*E) ≤ n) :
    2*Real.exp ((m:ℝ)*ρ+E) ≤ Real.exp ((n:ℝ)*ρ-E)*factRatio n m := by
  let g := m-n
  have g1 : 1 ≤ g := by dsimp [g]; omega
  have cast : (g:ℝ)=(m:ℝ)-n := Nat.cast_sub lt.le
  have ge : (1:ℝ) ≤ g := by exact_mod_cast g1
  have more : 2*Real.exp ((d:ℝ)+2*E) ≤ diag n := calc
    _ ≤ 2*(2:ℝ)^(2*(d+2*E)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast exp_nat_bound (d+2*E)
    _ = (2:ℝ)^(2*(d+2*E)+1) := by rw [pow_succ,mul_comm]
    _ ≤ (2:ℝ)^(n-128) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := diag_doubling n (by omega)
  have e : (g:ℝ)*ρ+2*E ≤ g*((d:ℝ)+2*E) := by
    nlinarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg g),mul_nonneg (sub_nonneg.mpr ge) (Nat.cast_nonneg (α:=ℝ) E)]
  have gap : 2*Real.exp ((g:ℝ)*ρ+2*E) ≤ factRatio n m := calc
    _ ≤ (2:ℝ)^g*(Real.exp ((d:ℝ)+2*E))^g := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) g1)
        (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)
    _ ≤ (diag n)^g := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) more _
    _ ≤ _ := ratio_diag_pow n m (by omega) lt.le
  calc
    _ = Real.exp ((n:ℝ)*ρ-E)*(2*Real.exp ((g:ℝ)*ρ+2*E)) := by
      rw [mul_left_comm,← Real.exp_add]; congr 2; rw [cast]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le

end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

def explicitCut (d : ℕ) :=
  let V := 4*d^4
  let E := errorCut d V
  orderCut d V+2*d^3*2^(2*d)+8*E+2*d+256

/-- A computable sufficient smaller side for all larger sides and all profiles at cap d. -/
theorem effective_all (d n m : ℕ) (xs : List ℕ) (hd : 1 ≤ d) (lower : explicitCut d ≤ n)
    (lt : n < m) (len : xs.length=n*m) (cap : ∀ x, xs.count x ≤ d) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let V := 4*d^4
  let N := orderCut d V
  let E := errorCut d V
  have bn : N+2*d^3*2^(2*d)+8*E+2*d+256 ≤ n := lower
  have hN := elementary_estimate d V hd
  by_cases far : 2*d^4*n ≤ m
  · exact bounded_far xs n m d (by omega) lt hd len cap far
  let μ : Row := ↑xs
  have cap' (x : ℕ) : μ.count x ≤ d := by simpa [μ] using cap x
  have size : μ.card=n*m := len
  have rev : μ.card=m*n := by rw [size,Nat.mul_comm]
  let k := n-2
  have kn : k+2=n := by dsimp [k]; omega
  have kg : N ≤ k := by dsimp [k]; omega
  have kb : k ≤ m := by dsimp [k]; omega
  have k2 : n ≤ 2*k := by dsimp [k]; omega
  have dp : 0 < d := by omega
  have v1 : 0 < 4*d^4 := by positivity
  have nm' : n ≤ 4*d^4*m := lt.le.trans (Nat.le_mul_of_pos_left m (by omega))
  have mk : m ≤ 4*d^4*k := calc
    _ ≤ 2*d^4*n := by omega
    _ ≤ 2*d^4*(2*k) := Nat.mul_le_mul_left _ k2
    _ = _ := by ring
  have mn' : m ≤ 4*d^4*n := mk.trans (Nat.mul_le_mul_left _ (by dsimp [k]; omega))
  have uh := (hN μ n m (by omega) (by omega) nm' mn' size cap').2
  have lh := (hN μ m n (by omega) (by omega) mn' nm' rev cap').1
  have re : ∀ B ∈ repeatable μ m, matrixWeight (leftover μ B) k m ≤ Real.exp ((m:ℝ)*d+E) := by
    intro B hB
    obtain ⟨opt,fit⟩ := mem_filter.mp hB
    have size' : (leftover μ B).card=k*m := by
      rw [leftover,Multiset.card_sub fit,Multiset.card_add,(mem_options.mp opt).2,size,← kn,Nat.add_mul]; omega
    have cap'' (x : ℕ) : (leftover μ B).count x ≤ d :=
      (Multiset.le_iff_count.mp (tsub_le_self : leftover μ B ≤ μ) x).trans (cap' x)
    apply (hN _ k m kg (by omega) (kb.trans (Nat.le_mul_of_pos_left _ (by omega))) mk size' cap'').2.trans
    apply Real.exp_le_exp.mpr; gcongr; exact density_bound _ d cap''
  have bound := repeat_mass μ k m d (kn ▸ size) (by omega) cap' _ (Real.exp_pos _).le re
  have err := repeats_at d k E m hd kb (by dsimp [k]; omega) (by dsimp [k]; omega)
  rw [kn] at bound
  have J1 := weight_at_least_one μ n m size
  have upp : Double.mass μ n m ≤ (arrangements μ).card*(2*Real.exp ((m:ℝ)*density μ+E)) := by
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [err,uh,J1]
  have low := (mass_bounds μ m n d rev (by omega) cap').1
  have slope := effective_density n m d E (density μ) lt (density_bound _ d cap') (by omega)
  have r0 : 0 ≤ factRatio n m := by unfold factRatio; positivity
  have result := transpose_relative μ n m (by omega) lt (upp.trans (calc
    _ ≤ (arrangements μ).card*(Real.exp ((n:ℝ)*density μ-E)*factRatio n m) :=
      mul_le_mul_of_nonneg_left slope (by positivity)
    _ = ((arrangements μ).card*Real.exp ((n:ℝ)*density μ-E))*factRatio n m := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left lh (by positivity)).trans low) r0))
  have original (a b : ℕ) : countPartitions xs a b=(racks μ a b).card := by
    unfold countPartitions; congr 1; ext q; rw [equal_iff,mem_racks]
  rw [original,original]
  exact result

end Minority.General

theorem OMA.solution : OMA.R_mo_295408_R1_H2_R2.H1 := Minority.General.bounded_eventual
