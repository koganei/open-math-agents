import OMAReductions.R_mo_295408_R1_H2_R2
import Mathlib

/-! A linear frequency range of Harman's weak Foulkes conjecture (Conjecture 4.4).
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. Nate posed the question and darij grinberg identified the Foulkes
connection. @MBMMurad formalized the count and @alexbesp18 split off distinct entries.
Balancing two row margins lowers the matrix count normalized by independent seats.
A permutation-cycle expansion controls the loss from sampling without replacement. A weighted
sum over removable duplicate blocks compares the original unordered counts in both orientations. -/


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

end Minority.General


namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408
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


end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408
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


end Minority.General

namespace Minority.Double
open Finset Minority Minority.Double OMA.S_mo_295408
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
open Finset Minority Minority.Double OMA.S_mo_295408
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
open Finset Minority Minority.Double OMA.S_mo_295408
theorem sum_cap (ts : List ℕ) (d : ℕ) (cap : ∀ t ∈ ts,t ≤ d) : ts.sum ≤ d*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simpa [Nat.mul_succ,Nat.add_comm] using Nat.add_le_add (cap t List.mem_cons_self) (ih (fun a h => cap a (List.mem_cons_of_mem _ h)))


end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408
theorem choose_cap (t d : ℕ) (le : t ≤ d) : (t.choose 2:ℝ) ≤ (d:ℝ)^2 := by
  rw [choose_term]; have e : (t:ℝ)^2 ≤ (d:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]


end Minority.General

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408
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


end Minority.General

namespace Minority.General
open Minority Minority.Double OMA.S_mo_295408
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


end Minority.General

namespace Minority.Rank
open Finset Polynomial

noncomputable def coeffZ (p : ℤ[X]) (i : ℤ) : ℤ := if 0 ≤ i then p.coeff i.toNat else 0

@[simp] theorem coeffZ_nat (p : ℤ[X]) (i : ℕ) : coeffZ p i=p.coeff i := by simp [coeffZ]
@[simp] theorem coeffZ_zero (i : ℤ) : coeffZ 0 i=0 := by simp [coeffZ]
theorem coeffZ_add (p q : ℤ[X]) (i : ℤ) : coeffZ (p+q) i=coeffZ p i+coeffZ q i := by
  unfold coeffZ; split_ifs <;> simp
theorem coeffZ_sub (p q : ℤ[X]) (i : ℤ) : coeffZ (p-q) i=coeffZ p i-coeffZ q i := by
  unfold coeffZ; split_ifs <;> simp

theorem coeffZ_term (p : ℤ[X]) (a : ℤ) (j : ℕ) (i : ℤ) :
    coeffZ (C a*X^j*p) i=a*coeffZ p (i-j) := by
  by_cases q : (j:ℤ) ≤ i
  · have nn : 0 ≤ i := by omega
    have nn' : 0 ≤ i-(j:ℤ) := by omega
    have le : j ≤ i.toNat := by omega
    rw [coeffZ,if_pos nn,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos le,coeffZ,if_pos nn']
    congr 2; omega
  · have neg : ¬0 ≤ i-(j:ℤ) := by omega
    have right : coeffZ p (i-j)=0 := by rw [coeffZ,if_neg neg]
    rw [right,mul_zero]
    by_cases nn : 0 ≤ i
    · rw [coeffZ,if_pos nn,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero]
    · simp [coeffZ,nn]

theorem coeffZ_sum {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (i : ℤ) :
    coeffZ (∑ j ∈ s,p j) i=∑ j ∈ s,coeffZ (p j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [sum_insert hx,coeffZ_add,ih]

noncomputable def box (f : ℕ) : ℤ[X] := ∑ j ∈ range (f+1),X^j
noncomputable def poly (fs : List ℕ) : ℤ[X] := (fs.map box).prod

theorem conv_box (f : ℕ) (p : ℤ[X]) (z : ℤ) :
    coeffZ (box f*p) z=∑ j ∈ range (f+1),coeffZ p (z-j) := by
  rw [box,sum_mul,coeffZ_sum]; apply sum_congr rfl; intro j _
  simpa using coeffZ_term p 1 j z

theorem sum_reflect {R : Type*} [AddCommMonoid R] (n : ℕ) (F : ℕ → R) :
    ∑ j ∈ range (n+1), F (n-j) = ∑ j ∈ range (n+1),F j := by
  apply sum_nbij' (fun j => n-j) (fun j => n-j)
  · intro j _; exact mem_range.mpr (by omega)
  · intro j _; exact mem_range.mpr (by omega)
  · intro j hj; have := mem_range.mp hj; omega
  · intro j hj; have := mem_range.mp hj; omega
  · simp

theorem mirror (fs : List ℕ) (z : ℤ) : coeffZ (poly fs) (fs.sum-z)=coeffZ (poly fs) z := by
  induction fs generalizing z with
  | nil =>
    by_cases eq : z=0
    · simp [eq]
    · simp only [List.sum_nil,Nat.cast_zero,zero_sub,poly,List.map_nil,List.prod_nil,coeffZ,coeff_one]
      split_ifs <;> omega
  | cons f fs ih =>
    change coeffZ (box f*poly fs) ((f+fs.sum:ℕ)-z)=_
    rw [conv_box]; change _=coeffZ (box f*poly fs) z; rw [conv_box,← sum_reflect f (fun j => coeffZ (poly fs) (z-j))]
    apply sum_congr rfl; intro j hj; have le := mem_range.mp hj
    rw [← ih (z-(f-j:ℕ))]
    congr 1; omega

theorem conv_difference (f : ℕ) (p : ℤ[X]) (z : ℤ) :
    coeffZ (box f*p) (z+1)-coeffZ (box f*p) z=coeffZ p (z+1)-coeffZ p (z-f) := by
  rw [conv_box,conv_box,sum_range_succ',sum_range_succ]
  have equal : ∑ j ∈ range f, coeffZ p (z+1-(j+1:ℕ))=∑ j ∈ range f, coeffZ p (z-j) := by
    apply sum_congr rfl; intro j _; congr 1; omega
  rw [equal]; simp

theorem radial (fs : List ℕ) (x y : ℤ) (le : x ≤ y) (side : x+y ≤ fs.sum) :
    coeffZ (poly fs) x ≤ coeffZ (poly fs) y := by
  induction fs generalizing x y with
  | nil =>
    simp only [poly,List.map_nil,List.prod_nil,coeffZ,coeff_one] 
    simp only [List.sum_nil,Nat.cast_zero] at side
    split_ifs <;> omega
  | cons f fs ih =>
    let N : ℤ := f+fs.sum
    have step (i : ℤ) (ok : 2*i+1 ≤ N) : coeffZ (box f*poly fs) i ≤ coeffZ (box f*poly fs) (i+1) := by
      have h := ih (i-f) (i+1) (by omega) (by dsimp [N] at ok; omega)
      have eq := conv_difference f (poly fs) i; omega
    have chain (a b : ℤ) (ab : a ≤ b) (endpt : 2*b-1 ≤ N) :
        coeffZ (box f*poly fs) a ≤ coeffZ (box f*poly fs) b := by
      induction b,ab using Int.leInduction with
      | base => rfl
      | succ b h ih' => exact (ih' (by omega)).trans (step b (by omega))
    change coeffZ (box f*poly fs) x ≤ coeffZ (box f*poly fs) y
    by_cases sy : 2*y ≤ N
    · exact chain x y le (by omega)
    · have ref := mirror (f::fs) y
      change coeffZ (box f*poly fs) (N-y)=coeffZ (box f*poly fs) y at ref
      rw [← ref]
      have ss : x+y ≤ N := by simpa [N] using side
      apply chain <;> omega

end Minority.Rank

namespace Minority.Rank
open Finset Polynomial

noncomputable def diff (s : ℕ) (p : ℤ[X]) := C (s:ℤ)*p-(1+X)*p.derivative

theorem diff_prod (s t : ℕ) (p q : ℤ[X]) :
    diff (s+t) (p*q)=diff s p*q+p*diff t q := by
  unfold diff; rw [Nat.cast_add,map_add,derivative_mul]; ring

theorem box_coeff (f i : ℕ) : (box f).coeff i=if i ≤ f then 1 else 0 := by
  rw [box,finsetSum_coeff]
  simp only [coeff_X_pow]
  classical
  by_cases h : i ≤ f
  · simp [h,show i<f+1 by omega]
  · simp [h,show ¬i<f+1 by omega]

theorem coeff_diff (s i : ℕ) (p : ℤ[X]) :
    (diff s p).coeff i=((s:ℤ)-i)*p.coeff i-((i:ℤ)+1)*p.coeff (i+1) := by
  unfold diff
  rw [add_mul,one_mul,coeff_sub,coeff_C_mul,coeff_add,coeff_derivative]
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

theorem diff_box (f : ℕ) :
    diff f (box f)=∑ j ∈ range f, C ((f:ℤ)-1-2*j)*X^j := by
  ext i
  rw [coeff_diff,box_coeff,box_coeff,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h : i<f
  · simp [Nat.le_of_lt h,h,show i+1 ≤ f by omega]; ring
  · by_cases eq : i=f
    · subst i; simp 
    · simp [show ¬ i ≤ f by omega,show ¬ i+1 ≤ f by omega,h]

theorem box_diff_positive (f : ℕ) (fs : List ℕ) (i : ℕ) (left : 2*i+1 ≤ f+fs.sum) :
    0 ≤ coeffZ (diff f (box f)*poly fs) i := by
  rw [diff_box,sum_mul,coeffZ_sum]
  simp only [coeffZ_term]
  cases f with
  | zero => simp
  | succ f =>
    let w (j : ℕ) : ℤ := ((f:ℤ)-2*j)*coeffZ (poly fs) ((i:ℤ)-j)
    change 0 ≤ ∑ j ∈ range (f+1), ((↑(f+1:ℕ):ℤ)-1-2*j)*_
    have z : (↑(f+1:ℕ):ℤ)-1=(f:ℤ) := by omega
    rw [z]
    change 0 ≤ ∑ j ∈ range (f+1), w j
    have pair (j : ℕ) (hj : j ≤ f) : 0 ≤ w j+w (f-j) := by
      let l := f-j
      have le : (l:ℤ)=(f:ℤ)-j := by dsimp [l]; omega
      by_cases first : j ≤ l
      · have order := radial fs ((i:ℤ)-l) ((i:ℤ)-j) (by omega) (by omega)
        have p : 0 ≤ (f:ℤ)-2*j := by omega
        change 0 ≤ ((f:ℤ)-2*j)*_+((f:ℤ)-2*l)*_
        rw [le] at *; nlinarith only [mul_nonneg p (sub_nonneg.mpr order)]
      · have order := radial fs ((i:ℤ)-j) ((i:ℤ)-l) (by omega) (by omega)
        have p : 0 ≤ 2*(j:ℤ)-f := by omega
        change 0 ≤ ((f:ℤ)-2*j)*_+((f:ℤ)-2*l)*_
        rw [le] at *; nlinarith only [mul_nonneg p (sub_nonneg.mpr order)]
    have sum := sum_nonneg (s:=range (f+1)) (fun j hj => pair j (by have h := mem_range.mp hj; omega))
    rw [sum_add_distrib,sum_reflect] at sum; omega

set_option maxHeartbeats 800000 in
theorem diff_positive (fs extra : List ℕ) (i : ℕ) (left : 2*i+1 ≤ fs.sum+extra.sum) :
    0 ≤ coeffZ (diff fs.sum (poly fs)*poly extra) i := by
  induction fs generalizing extra with
  | nil => simp [diff,poly]
  | cons f fs ih =>
    have e : poly (fs++extra)=poly fs*poly extra := by simp [poly]
    have a := box_diff_positive f (fs++extra) i (by simpa [List.sum_append,Nat.add_assoc] using left)
    have b := ih (f::extra) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using left)
    change 0 ≤ coeffZ (diff (f+fs.sum) (box f*poly fs)*poly extra) i
    rw [diff_prod,add_mul,coeffZ_add]
    apply add_nonneg
    · rwa [mul_assoc,← e]
    · change 0 ≤ coeffZ (diff fs.sum (poly fs)*(box f*poly extra)) i at b
      rwa [mul_left_comm,← mul_assoc] at b

theorem rank_balance (fs : List ℕ) (i : ℕ) (left : 2*i+1 ≤ fs.sum) :
    ((i:ℤ)+1)*(poly fs).coeff (i+1) ≤ ((fs.sum:ℤ)-i)*(poly fs).coeff i := by
  have h := diff_positive fs [] i (by simpa using left)
  change 0 ≤ coeffZ (diff fs.sum (poly fs)*1) i at h
  rw [mul_one,coeffZ_nat,coeff_diff] at h
  omega

end Minority.Rank

namespace Minority.Rank
open Finset Polynomial Minority Minority.Double Minority.General

def choices (f : ℕ → ℕ) : List ℕ → Finset Row
  | [] => {0}
  | x::xs => (range (f x+1) ×ˢ choices f xs).image (fun p => Multiset.replicate p.1 x+p.2)

theorem mem_choices (f : ℕ → ℕ) (xs : List ℕ) (q : Row) :
    q ∈ choices f xs ↔ q ≤ (↑(colorWord f xs):Row) := by
  induction xs generalizing q with
  | nil => simp [choices,colorWord]
  | cons x xs ih =>
    rw [choices]
    change _ ↔ q ≤ Multiset.replicate (f x) x+(↑(colorWord f xs):Row)
    constructor
    · intro h; obtain ⟨⟨j,v⟩,p,rfl⟩ := mem_image.mp h
      obtain ⟨jbound,vm⟩ := mem_product.mp p
      exact add_le_add ((Multiset.replicate_le_replicate _).mpr (by have := mem_range.mp jbound; omega)) ((ih v).mp vm)
    · intro le
      let j := min (q.count x) (f x)
      let a := Multiset.replicate j x
      have fit : a ≤ q := Multiset.le_count_iff_replicate_le.mp (min_le_left ..)
      have rest : q-a ≤ (↑(colorWord f xs):Row) := by
        apply Multiset.le_iff_count.mpr; intro y
        have h := Multiset.le_iff_count.mp le y
        rw [Multiset.count_add,Multiset.count_replicate] at h
        rw [Multiset.count_sub]; unfold a; rw [Multiset.count_replicate]
        by_cases e : y=x
        · subst y; simp only [if_true] at *; dsimp [j]; omega
        · simpa [e,Ne.symm e] using h
      exact mem_image.mpr ⟨(j,q-a),mem_product.mpr ⟨mem_range.mpr (by dsimp [j]; omega),(ih _).mpr rest⟩,add_tsub_cancel_of_le fit⟩

theorem choices_poly (f : ℕ → ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    poly (xs.map f)=∑ q ∈ choices f xs,(X:ℤ[X])^q.card := by
  induction xs with
  | nil => simp [poly,choices]
  | cons x xs ih =>
    obtain ⟨not_mem,uniq⟩ := List.nodup_cons.mp nd
    have no (r : Row) (hr : r ∈ choices f xs) : r.count x=0 := by
      apply Multiset.count_eq_zero.mpr; intro mem
      exact not_mem (color_mem f xs x (Multiset.mem_of_le ((mem_choices ..).mp hr) mem))
    have inj : Set.InjOn (fun p : ℕ × Row => Multiset.replicate p.1 x+p.2) ↑(range (f x+1) ×ˢ choices f xs) := by
      intro ⟨i,r⟩ ir ⟨j,v⟩ jv eq
      have e := congrArg (Multiset.count x) eq
      simp only [Multiset.count_add,Multiset.count_replicate_self,no r (mem_product.mp ir).2,no v (mem_product.mp jv).2,add_zero] at e
      subst j; exact Prod.ext rfl (add_left_cancel eq)
    change box (f x)*poly (xs.map f)=_
    rw [ih uniq,box,sum_mul,choices,sum_image inj,sum_product]
    apply sum_congr rfl; intro i _
    rw [mul_sum]; apply sum_congr rfl; intro v _
    simp [Multiset.card_add,pow_add]

theorem rank_options (μ : Row) (i : ℕ) :
    (poly (sizes μ)).coeff i = ((options μ i).card:ℤ) := by
  rw [sizes,choices_poly _ _ (nodup_toList _),finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_boole]; congr 2; ext q
  simp only [mem_filter,mem_choices,color_inventory,mem_options]
  tauto

theorem options_shift (μ : Row) (i : ℕ) (left : 2*i+1 ≤ μ.card) :
    (i+1)*(options μ (i+1)).card ≤ (μ.card-i)*(options μ i).card := by
  have h := rank_balance (sizes μ) i (by rwa [sizes_sum])
  rw [rank_options,rank_options,sizes_sum,← Nat.cast_sub (by omega : i ≤ μ.card)] at h
  exact_mod_cast h

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General
noncomputable def within (w : List ℕ) : ℝ := denom (↑w:Row)
noncomputable def energy (U : Finset ℕ) (rs : List ℕ) (s : Row) := grouped U within rs (fun _ => 1) s

theorem energy_nonneg (U : Finset ℕ) (rs : List ℕ) (s : Row) : 0 ≤ energy U rs s := by
  induction rs generalizing s with
  | nil => simp [energy,grouped]
  | cons t ts ih => exact sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (prob_nonneg ..) (Nat.cast_nonneg _)) (ih (s-(↑w:Row))))

theorem two_energy (s : Row) (U : Finset ℕ) (sup : s.toFinset ⊆ U) (a b : ℕ) (len : s.card=a+b) :
    energy U [a,b] s=((options s a).card:ℝ)*a.factorial*b.factorial/(arrangements s).card := by
  let Q := options s a
  let P (A : Row) := arrangements A ×ˢ arrangements (s-A)
  let W (A : Row) := (P A).image (fun q => q.1++q.2)
  have ends (A : Row) (hA : A ∈ Q) {q : List ℕ × List ℕ} (hq : q ∈ P A) :
      q.1.length=a ∧ q.2.length=b := by
    obtain ⟨le,card⟩ := mem_options.mp hA
    obtain ⟨l,r⟩ := mem_product.mp hq
    refine ⟨(congrArg Multiset.card (mem_arrange.mp l)).trans card,?_⟩
    change (↑q.2:Row).card=b
    rw [mem_arrange.mp r,Multiset.card_sub le,len,card]; omega
  have split {A : Row} (hA : A ∈ Q) {w : List ℕ} (hw : w ∈ W A) :
      (↑(w.take a):Row)=A ∧ (↑(w.drop a):Row)=s-A ∧ (w.drop a).length=b := by
    obtain ⟨⟨l,r⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨la,rb⟩ := ends A hA hp
    change l.length=a at la
    simp only [← la,List.take_left,List.drop_left]
    exact ⟨mem_arrange.mp (mem_product.mp hp).1,mem_arrange.mp (mem_product.mp hp).2,rb⟩
  have dis : (Q : Set Row).PairwiseDisjoint W := by
    intro A hA B hB ne; apply disjoint_left.mpr; intro w ha hb
    exact ne ((split hA ha).1.symm.trans (split hB hb).1)
  have all : arrangements s=Q.biUnion W := by
    ext w; constructor
    · intro hw
      let l := w.take a
      let r := w.drop a
      have e : (↑l:Row)+(↑r:Row)=s := calc
        _ = (↑(w.take a++w.drop a):Row) := rfl
        _ = s := by rw [List.take_append_drop,mem_arrange.mp hw]
      have wl : w.length=s.card := congrArg Multiset.card (mem_arrange.mp hw)
      have ca : l.length=a := by simp [l,List.length_take,show a ≤ w.length by omega]
      have sub : (↑l:Row) ≤ s := e ▸ le_add_of_nonneg_right zero_le
      refine mem_biUnion.mpr ⟨↑l,mem_options.mpr ⟨sub,ca⟩,mem_image.mpr ⟨(l,r),mem_product.mpr ⟨mem_arrange.mpr rfl,?_⟩,List.take_append_drop ..⟩⟩
      apply mem_arrange.mpr
      rw [← e,add_tsub_cancel_left]
    · intro hw; obtain ⟨A,hA,hw⟩ := mem_biUnion.mp hw
      obtain ⟨ta,da,_⟩ := split hA hw
      apply mem_arrange.mpr
      calc
        _ = (↑(w.take a):Row)+↑(w.drop a) := congrArg (fun z : List ℕ => (↑z:Row)) (List.take_append_drop a w).symm
        _ = s := by rw [ta,da,add_tsub_cancel_of_le (mem_options.mp hA).1]
  have value (A : Row) (hA : A ∈ Q) : ∑ w ∈ W A,score [a,b] w=a.factorial*b.factorial := by
    have each (w : List ℕ) (hw : w ∈ W A) : score [a,b] w=denom A*denom (s-A) := by
      obtain ⟨ta,da,rb⟩ := split hA hw
      simp only [score,mul_one,ta,← rb,List.take_length,da]
    have card : (W A).card=(arrangements A).card*(arrangements (s-A)).card := by
      unfold W; rw [card_image_of_injOn,card_product]
      intro p hp q hq h; exact Prod.ext
        ((List.append_inj h ((ends A hA hp).1.trans (ends A hA hq).1.symm)).1)
        ((List.append_inj h ((ends A hA hp).1.trans (ends A hA hq).1.symm)).2)
    have rest : (s-A).card=b := by rw [Multiset.card_sub (mem_options.mp hA).1,len,(mem_options.mp hA).2]; omega
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card,Nat.cast_id]
    calc
      _ = ((arrangements A).card*denom A)*((arrangements (s-A)).card*denom (s-A)) := by ring
      _ = _ := by rw [arrange_factorial,arrange_factorial,(mem_options.mp hA).2,rest]
  have total : ∑ w ∈ arrangements s,score [a,b] w = (options s a).card*a.factorial*b.factorial := by
    rw [all,sum_biUnion dis,sum_congr rfl value,sum_const,nsmul_eq_mul,Nat.cast_id]; dsimp only [Q]; ring
  change grouped U (fun w => (denom (↑w:Row):ℝ)) [a,b] (fun _ => 1) s=_
  rw [grouped_full _ _ _ (by simpa using len.symm) sup,← Nat.cast_sum,total]; push_cast; rfl

theorem two_balance (s : Row) (U : Finset ℕ) (sup : s.toFinset ⊆ U) (a b : ℕ)
    (ab : a ≤ b) (len : s.card=a+(b+1)) :
    energy U [a+1,b] s ≤ energy U [a,b+1] s := by
  rw [two_energy _ _ sup _ _ (by omega),two_energy _ _ sup _ _ len]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := options_shift s a (by omega)
  rw [show s.card-a=b+1 by omega] at h
  rw [Nat.factorial_succ a,Nat.factorial_succ b]
  exact_mod_cast (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (a.factorial*b.factorial) h :
    (options s (a+1)).card*((a+1)*a.factorial)*b.factorial ≤ (options s a).card*a.factorial*((b+1)*b.factorial))

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

theorem perm_energy (U : Finset ℕ) {rs qs : List ℕ} (p : rs.Perm qs) (s : Row) :
    energy U rs s=energy U qs s := by
  induction p generalizing s with
  | nil => rfl
  | cons t p ih =>
    change draw U t within (energy U _) s=draw U t within (energy U _) s
    congr 1; funext a; exact ih a
  | swap t u ts => exact draw_commute .. 
  | trans p q ih jh => exact (ih s).trans (jh s)

theorem compare_tail (U : Finset ℕ) (s : Row) (sup : s.toFinset ⊆ U)
    (initial : List ℕ) (a b : ℕ) (le : a ≤ b) (sz : s.card=initial.sum+a+(b+1)) :
    energy U (initial++[a+1,b]) s ≤ energy U (initial++[a,b+1]) s := by
  induction initial generalizing s with
  | nil => exact two_balance s U sup a b le (by simpa using sz)
  | cons t ts ih =>
    change draw U t within (energy U (ts++[a+1,b])) s ≤ draw U t within (energy U (ts++[a,b+1])) s
    apply draw_le _ _ _ _ (fun _ => Nat.cast_nonneg _); intro w hw fit
    apply ih _ (fun x hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp hx))))
    rw [Multiset.card_sub fit]; change s.card-w.length=_
    have wl := ((mem_words ..).mp hw).1; simp at sz; omega

def spread (b : ℕ) (rs : List ℕ) := (rs.map (fun a => a-b)).sum

theorem get_pair (b : ℕ) (rs : List ℕ) (sum : rs.sum=rs.length*b) (unequal : ∃ a ∈ rs,a≠b) :
    (∃ l ∈ rs,l<b) ∧ ∃ h ∈ rs,b<h := by
  have nonneg (vs : List ℕ) (each : ∀ x ∈ vs,b ≤ x) : vs.length*b ≤ vs.sum := by
    induction vs with
    | nil => simp
    | cons v vs ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (each _ List.mem_cons_self) (ih (fun x hx => each _ (List.mem_cons_of_mem _ hx)))
  have upper (vs : List ℕ) (each : ∀ x ∈ vs,x ≤ b) : vs.sum ≤ vs.length*b := by
    simpa [Nat.mul_comm] using sum_cap vs b each
  obtain ⟨x,hx,ne⟩ := unequal
  have perm := List.perm_cons_erase hx
  have len := perm.length_eq
  have eq := perm.sum_eq
  simp only [List.length_cons,List.sum_cons] at len eq
  rw [len,Nat.succ_mul] at sum
  constructor
  · by_contra! h
    have rest := nonneg (rs.erase x) (fun t ht => h _ (List.mem_of_mem_erase ht))
    have one := h _ hx; omega
  · by_contra! h
    have rest := upper (rs.erase x) (fun t ht => h _ (List.mem_of_mem_erase ht))
    have one := h _ hx; omega

/-- Normalized labeled row weight is minimized by equal row sizes. -/
theorem balanced_min (U : Finset ℕ) (s : Row) (sup : s.toFinset ⊆ U) (k b : ℕ)
    (pool : s.card=k*b) (rs : List ℕ) (len : rs.length=k) (sz : rs.sum=k*b) :
    energy U (List.replicate k b) s ≤ energy U rs s := by
  induction bound : spread b rs using Nat.strong_induction_on generalizing rs with
  | h n ih =>
    by_cases all : ∀ x ∈ rs,x=b
    · have eq : rs=List.replicate k b := List.eq_replicate_iff.mpr ⟨len,all⟩
      rw [eq]
    obtain ⟨⟨a,ha,lo⟩,⟨h,hh,hi⟩⟩ := get_pair b rs (by rwa [len]) (by simpa using all)
    have ha' : h ∈ rs.erase a := (List.mem_erase_of_ne (by omega : h≠a)).mpr hh
    let tail := (rs.erase a).erase h
    have p : rs.Perm (a::h::tail) := (List.perm_cons_erase ha).trans ((List.perm_cons_erase ha').cons a)
    have perm : rs.Perm (tail++[a,h]) := p.trans (List.perm_append_comm (l₁:=[a,h]) (l₂:=tail))
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    let next := tail++[a+1,u]
    have ll : next.length=k := by
      have e := perm.length_eq; simp [next] at e ⊢; omega
    have nn : next.sum=k*b := by
      have e := perm.sum_eq; simp [next] at e ⊢; omega
    have smaller : spread b next < n := by
      rw [← bound]
      have pp := (perm.map (fun v => v-b)).sum_eq
      simp [spread,next] at pp ⊢; omega
    have step := compare_tail U s sup tail a u (by omega) (by
      have e := perm.sum_eq; simp at e; omega)
    apply (ih (spread b next) smaller next ll nn rfl).trans
    exact step.trans_eq (perm_energy U perm s).symm

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

noncomputable def countsOn (s : Row) (U : Finset ℕ) := U.toList.map s.count

theorem keys_count (s : Row) (keys : List ℕ) (nd : keys.Nodup) (a : ℕ) :
    (colorWord s.count keys).count a = (if a ∈ keys then s.count a else 0) := by
  induction keys with
  | nil => simp [colorWord]
  | cons x keys ih =>
    obtain ⟨abs,uniq⟩ := List.nodup_cons.mp nd
    change (List.replicate (s.count x) x++colorWord s.count keys).count a=_
    rw [List.count_append,ih uniq,List.count_replicate]
    by_cases e : x=a
    · subst x; simp [abs]
    · simp [e,Ne.symm e]

theorem inventory_on (s : Row) (U : Finset ℕ) (sup : s.toFinset ⊆ U) :
    (↑(colorWord s.count U.toList):Row)=s := by
  apply Multiset.ext.mpr; intro a
  rw [Multiset.coe_count,keys_count _ _ (nodup_toList _)]
  by_cases h : a ∈ U
  · simp [h]
  · simp [h,Multiset.count_eq_zero.mpr (fun m => h (sup (Multiset.mem_toFinset.mpr m)))]

theorem counts_sum (s : Row) (U : Finset ℕ) (sup : s.toFinset ⊆ U) : (countsOn s U).sum=s.card :=
  (color_length s.count U.toList).symm.trans (congrArg Multiset.card (inventory_on s U sup))

theorem denom_swap (v w : List ℕ) : denom (↑(v.zip w):Multiset (ℕ × ℕ))=denom (↑(w.zip v):Multiset (ℕ × ℕ)) := by
  rw [← List.zip_swap v w]
  exact (denom_embedding (↑(v.zip w):Multiset (ℕ × ℕ)) Prod.swap Prod.swap_injective).symm

theorem energy_exchange (s t : Row) (U V : Finset ℕ) (su : s.toFinset ⊆ U) (tv : t.toFinset ⊆ V)
    (same : s.card=t.card) :
    energy U (countsOn t V) s=energy V (countsOn s U) t := by
  let c := colorWord s.count U.toList
  let r := colorWord t.count V.toList
  have cc : (↑c:Row)=s := inventory_on s U su
  have rr : (↑r:Row)=t := inventory_on t V tv
  have len : c.length=r.length := (congrArg Multiset.card cc).trans (same.trans (congrArg Multiset.card rr).symm)
  have swap := word_exchange c r len denom
  rw [cc,rr] at swap
  have left (w : List ℕ) (hw : w ∈ arrangements s) : denom (↑(w.zip r):Multiset (ℕ × ℕ))=score (countsOn t V) w := by
    rw [denom_swap]; apply color_zip _ _ (nodup_toList _)
    exact (congrArg Multiset.card (mem_arrange.mp hw)).trans (same.trans (counts_sum _ _ tv).symm)
  have right (w : List ℕ) (hw : w ∈ arrangements t) : denom (↑(c.zip w):Multiset (ℕ × ℕ))=score (countsOn s U) w := by
    apply color_zip _ _ (nodup_toList _)
    exact (congrArg Multiset.card (mem_arrange.mp hw)).trans (same.symm.trans (counts_sum _ _ su).symm)
  rw [sum_congr rfl left,sum_congr rfl right] at swap
  unfold energy within
  rw [grouped_full U s _ ((counts_sum _ _ tv).trans same.symm) su,
    grouped_full V t _ ((counts_sum _ _ su).trans same) tv,← Nat.cast_sum,← Nat.cast_sum]
  apply (div_eq_div_iff (by exact_mod_cast (arr_positive s).ne') (by exact_mod_cast (arr_positive t).ne')).mpr
  exact_mod_cast swap.trans (Nat.mul_comm ..)

theorem tag_count (k b x : ℕ) (inrow : x<k) : (tags b k).count x=b := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases x with
    | zero => simp [tags,List.count_eq_zero.mpr (by simp : 0 ∉ (tags b k).map Nat.succ)]
    | succ x =>
      have eq := Multiset.count_map_eq_count' Nat.succ (↑(tags b k):Row) Nat.succ_injective x
      have count : ((tags b k).map Nat.succ).count (x+1)=(tags b k).count x := by simpa using eq
      simp [tags,List.count_replicate,count,ih x (by omega)]

theorem balanced_matrix (μ : Row) (k b : ℕ) (len : μ.card=k*b) :
    matrixWeight μ k b=energy μ.toFinset (List.replicate k b) μ := by
  let s : Row := ↑(tags b k)
  have tag : countsOn s (range k)=List.replicate k b := by
    apply List.eq_replicate_iff.mpr; constructor
    · simp [countsOn]
    · intro v hv; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      simpa [s] using tag_count k b x (mem_range.mp (mem_toList.mp hx))
  have eq := energy_exchange μ s μ.toFinset (range k) (Subset.rfl) (tags_support ..) (by change μ.card=(tags b k).length; rwa [tags_length])
  rw [tag] at eq
  exact (matrix_grouped μ k b len).trans eq.symm

theorem balanced_min_pool (μ s : Row) (k b : ℕ) (len : μ.card=k*b) (pool : s.card=k*b) (sup : s.toFinset ⊆ range k) :
    matrixWeight μ k b ≤ energy (range k) (sizes μ) s := by
  rw [balanced_matrix μ k b len]
  have ly : (countsOn s (range k)).length=k := by simp [countsOn]
  have h := balanced_min μ.toFinset μ (Subset.rfl) k b len (countsOn s (range k)) ly ((counts_sum _ _ sup).trans pool)
  exact h.trans_eq (energy_exchange μ s _ _ (Subset.rfl) sup (len.trans pool.symm))

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

theorem iid_score (U : Finset ℕ) (fs : List ℕ) :
    ∑ w ∈ words U fs.sum,score fs w=(fs.map (fun f => U.card.ascFactorial f)).prod := by
  induction fs with
  | nil => simp [words,score]
  | cons f fs ih =>
    rw [List.sum_cons,split_words]
    have term (v : List ℕ) (hv : v ∈ words U f) :
        ∑ w ∈ words U fs.sum, score (f::fs) (v++w)=denom (↑v:Row)*(fs.map (fun a => U.card.ascFactorial a)).prod := by
      have len := ((mem_words ..).mp hv).1
      simp only [score,← len,List.take_left,List.drop_left,← mul_sum,ih]
    rw [sum_congr rfl term,← sum_mul,iid_factorial]; rfl

theorem pool_average (U : Finset ℕ) (fs : List ℕ) :
    ∑ w ∈ words U fs.sum, energy U fs (↑w:Row)=∑ w ∈ words U fs.sum, (score fs w:ℝ) := by
  let S := words U fs.sum
  let hist (w : List ℕ) : Row := ↑w
  let pools := S.image hist
  have hmap (w : List ℕ) (hw : w ∈ S) : hist w ∈ pools := mem_image_of_mem _ hw
  have fiber (s : Row) (hs : s ∈ pools) :
      S.filter (fun w => hist w=s)=arrangements s ∧ s.card=fs.sum ∧ s.toFinset ⊆ U := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    obtain ⟨wl,ok⟩ := (mem_words ..).mp hw
    refine ⟨?_,wl,fun x hx => ok x (Multiset.mem_toFinset.mp hx)⟩
    ext v; rw [mem_filter,mem_arrange]; change (v ∈ S ∧ (↑v:Row)=↑w) ↔ (↑v:Row)=↑w
    refine and_iff_right_iff_imp.mpr (fun eq => (mem_words ..).mpr ⟨(congrArg Multiset.card eq).trans wl,?_⟩)
    intro x hx; exact ok x ((Multiset.coe_eq_coe.mp eq).mem_iff.mp hx)
  change ∑ w ∈ S, energy U fs (hist w)=∑ w ∈ S, (score fs w:ℝ)
  rw [← sum_fiberwise_of_maps_to hmap (fun w => energy U fs (hist w)),← sum_fiberwise_of_maps_to hmap (fun w => (score fs w:ℝ))]
  apply sum_congr rfl; intro s hs
  obtain ⟨set,sz,sup⟩ := fiber s hs
  rw [set]
  have term (w : List ℕ) (hw : w ∈ arrangements s) : energy U fs (hist w)=energy U fs s := by rw [show hist w=s from mem_arrange.mp hw]
  rw [sum_congr rfl term,sum_const,nsmul_eq_mul]
  change (arrangements s).card*grouped U (fun w => (denom (↑w:Row):ℝ)) fs (fun _ => 1) s=_
  rw [grouped_full U s fs sz.symm sup]
  field_simp [ne_of_gt (arr_positive s)]

theorem rising_exp (k f : ℕ) (kp : 0 < k) :
    (k.ascFactorial f:ℝ) ≤ (k:ℝ)^f*Real.exp ((f.choose 2:ℝ)/k) := by
  induction f with
  | zero => simp
  | succ f ih =>
    have pos : (0:ℝ)<k := by exact_mod_cast kp
    rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,pow_succ,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,add_div,Real.exp_add]
    have h : (k:ℝ)+f ≤ k*Real.exp ((f:ℝ)/k) := calc
      _ = k*(1+(f:ℝ)/k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp ((f:ℝ)/k)) pos.le
    have e := mul_le_mul h ih (Nat.cast_nonneg _) (by positivity)
    linarith only [e]

theorem iid_exp (k : ℕ) (kp : 0 < k) (fs : List ℕ) :
    (((fs.map (fun f => k.ascFactorial f)).prod:ℕ):ℝ) ≤ (k:ℝ)^fs.sum*Real.exp (General.lead k fs) := by
  induction fs with
  | nil => simp [General.lead]
  | cons f fs ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,List.sum_cons,pow_add]
    have e := mul_le_mul (rising_exp k f kp) ih (Nat.cast_nonneg _) (by positivity)
    change _ ≤ _*Real.exp ((f.choose 2:ℝ)/k+General.lead k fs)
    rw [Real.exp_add]; linarith only [e]

/-- The balanced row margins minimize the normalized matrix count among all row margins.
Averaging over independent row tags then gives an exact one-sided bound for every profile. -/
theorem matrix_upper (μ : Row) (k b : ℕ) (kp : 0<k) (bp : 0<b) (len : μ.card=k*b) :
    matrixWeight μ k b ≤ Real.exp ((b:ℝ)*density μ) := by
  let fs := sizes μ
  let U := range k
  have sz : fs.sum=k*b := (sizes_sum _).trans len
  have each (w : List ℕ) (hw : w ∈ words U fs.sum) : matrixWeight μ k b ≤ energy U fs (↑w:Row) := by
    obtain ⟨wl,ok⟩ := (mem_words ..).mp hw
    exact balanced_min_pool μ (↑w:Row) k b len (wl.trans sz) (fun _ hx => ok _ (Multiset.mem_toFinset.mp hx))
  have total := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,word_card,pool_average,← Nat.cast_sum,iid_score] at total
  have uk : U.card=k := card_range _
  rw [uk,Nat.cast_pow] at total
  have h := total.trans (iid_exp k kp fs)
  rw [← lead_density μ k b len kp bp]
  exact le_of_mul_le_mul_left h (by positivity : 0 < (k:ℝ)^fs.sum)

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double OMA.S_mo_295408
theorem within_cons (x : ℕ) (w : List ℕ) : within (x::w)=((w.count x:ℝ)+1)*within w := by
  have h := denom_step (x ::ₘ (↑w:Row)) x (Multiset.mem_cons_self ..)
  rw [Multiset.erase_cons_head,Multiset.count_cons_self] at h
  unfold within
  simp only [Multiset.coe_count] at h
  exact_mod_cast h


end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double OMA.S_mo_295408
theorem absorb_tail (d K k : ℕ) (hd : 1 ≤ d) :
    1+(d:ℝ)^(2*K+2-k) ≤ 2*(d:ℝ)^2*(d:ℝ)^(2*K+2-(k+2)) := by
  have ex : 2*K+2-k ≤ (2*K+2-(k+2))+2 := by omega
  have r : (1:ℝ) ≤ d := by exact_mod_cast hd
  have p := pow_le_pow_right₀ r ex
  have o : 1 ≤ (d:ℝ)^(2*K+2-k) := one_le_pow₀ r
  rw [pow_add] at p
  linarith only [p,o]


end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

noncomputable def value (g : ℕ → ℝ) (B : Row) : ℝ := (B.map g).prod

theorem value_nonneg (g : ℕ → ℝ) (g0 : ∀ x,0 ≤ g x) (B : Row) : 0 ≤ value g B := by
  exact Multiset.prod_nonneg (fun z hz => by obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz; exact g0 x)

theorem prob_weight (s : Row) (w : List ℕ) (g : ℕ → ℝ) (cap : ∀ x,(s.count x:ℝ) ≤ g x)
    (L : ℕ) (Lp : 0<L) (room : L+w.length ≤ s.card+1) :
    prob s w*(L:ℝ)^w.length ≤ value g (↑w:Row) := by
  have g0 (x : ℕ) : 0 ≤ g x := (Nat.cast_nonneg _).trans (cap x)
  induction w generalizing s with
  | nil => simp [value]
  | cons x w ih =>
    rw [show x::w=[x]++w by rfl,prob_append]
    rw [show s-(↑[x]:Row)=s.erase x by simp]
    change prob s [x]*prob (s.erase x) w*(L:ℝ)^(w.length+1) ≤ value g (x ::ₘ (↑w:Row))
    rw [show value g (x ::ₘ (↑w:Row))=g x*value g (↑w:Row) by simp [value]]
    by_cases hx : x ∈ s
    · have lr : L ≤ s.card := by simp at room; omega
      have first : prob s [x]*L ≤ g x := by
        rw [prob_one,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast (show 0<s.card by omega))]
        exact mul_le_mul (cap x) (by exact_mod_cast lr) (Nat.cast_nonneg _) (g0 _)
      have rest := ih (s.erase x) (fun y => (Nat.cast_le.mpr (Multiset.le_iff_count.mp (Multiset.erase_le ..) y)).trans (cap y))
        (by rw [Multiset.card_erase_of_mem hx,Nat.pred_eq_sub_one]; simp at room; omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul first rest (mul_nonneg (prob_nonneg ..) (pow_nonneg (Nat.cast_nonneg L) _)) (g0 _)
    · rw [prob_one,Multiset.count_eq_zero.mpr hx,Nat.cast_zero,zero_div,zero_mul,zero_mul]
      exact mul_nonneg (g0 _) (value_nonneg g g0 _)

theorem geom_exp (x : ℝ) (h : 0 ≤ x) (lim : x ≤ 1/2) (t : ℕ) :
    ∑ j ∈ range (t+1),x^j ≤ Real.exp (2*x) := by
  have bnd (i : ℕ) : (∑ j ∈ range i,x^j)*(1-x) ≤ 1 := by
    have r := geom_sum_mul x i
    nlinarith only [r,pow_nonneg h i]
  have ge : (1+2*x)*(1-x) ≥ 1 := by nlinarith only [mul_nonneg h (sub_nonneg.mpr lim)]
  have z : 0<1-x := by linarith
  apply le_trans _ (by simpa [add_comm] using Real.add_one_le_exp (2*x))
  exact le_of_mul_le_mul_right ((bnd _).trans ge) z

theorem choice_exp (f : ℕ → ℕ) (g : ℕ → ℝ) (xs : List ℕ) (g0 : ∀ x,0 ≤ g x) (lim : ∀ x,g x ≤ 1/2) :
    ∑ B ∈ choices f xs,value g B ≤ Real.exp (2*(xs.map g).sum) := by
  induction xs with
  | nil => simp [choices,value]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Real.exp_add]
    apply le_trans _ (mul_le_mul (geom_exp (g x) (g0 _) (lim _) (f x)) ih
      (sum_nonneg fun B _ => value_nonneg g g0 B) (Real.exp_pos _).le)
    rw [choices]
    apply (sum_image_le_of_nonneg _).trans
    · rw [sum_product,sum_mul]
      apply sum_le_sum; intro j _
      rw [mul_sum]; apply sum_le_sum; intro B _
      simp only [value,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate]
      exact le_rfl
    · intro a _; exact value_nonneg g g0 _

theorem value_scale (f : ℕ → ℝ) (z : ℝ) (B : Row) :
    value (fun x => f x^2/z) B=value f B^2/z^B.card := by
  induction B using Multiset.induction_on with
  | empty => simp [value]
  | cons x B ih =>
    simp only [value,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ] at ih ⊢
    rw [ih]; ring

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

set_option maxHeartbeats 800000 in
theorem weighted_sample (μ : Row) (k b d : ℕ) (kp : 2 ≤ k) (bp : 0<b) (hd : 1 ≤ d) (kd : d ≤ k)
    (sz : μ.card=(k+2)*b) (cap : ∀ x,μ.count x ≤ d) :
    (∑ B ∈ repeatable μ b, ((arrangements (leftover μ B)).card:ℝ))*(b.factorial:ℝ)^2 ≤
      (arrangements μ).card*(16*(d:ℝ)/k)^b := by
  let f (x : ℕ) : ℝ := μ.count x
  let z := 2*(k:ℝ)*d
  let g (x : ℕ) := f x^2/z
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have dr : (0:ℝ)<d := by exact_mod_cast hd
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have zp : 0<z := by dsimp [z]; positivity
  have f0 (x : ℕ) : 0 ≤ f x := Nat.cast_nonneg _
  have fd (x : ℕ) : f x ≤ d := by dsimp only [f]; exact_mod_cast cap x
  have g0 (x : ℕ) : 0 ≤ g x := div_nonneg (sq_nonneg _) zp.le
  have lim (x : ℕ) : g x ≤ 1/2 := by
    apply (div_le_iff₀ zp).mpr
    have ed : (d:ℝ) ≤ k := by exact_mod_cast kd
    dsimp only [z]; nlinarith only [pow_le_pow_left₀ (f0 x) (fd x) 2,mul_le_mul_of_nonneg_right ed dr.le]
  let S := repeatable μ b
  let keys := μ.toFinset.toList
  have sumf : (keys.map f).sum=μ.card := by
    change (keys.map (fun x => ((μ.count x:ℕ):ℝ))).sum=(μ.card:ℝ)
    rw [← sizes_sum μ,Nat.cast_list_sum]; simp [sizes,keys,List.map_map,Function.comp_def]
  have lead : (keys.map g).sum ≤ (keys.map (fun x => f x*d/z)).sum := by
    apply List.sum_le_sum; intro x _; apply div_le_div_of_nonneg_right _ zp.le
    nlinarith only [mul_le_mul_of_nonneg_left (fd x) (f0 x)]
  have eq : (keys.map (fun x => f x*d/z)).sum=(keys.map f).sum*(d/z) := by
    induction keys with
    | nil => simp
    | cons x keys ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  have lg : 2*(keys.map g).sum ≤ 2*(b:ℝ) := by
    rw [eq,sumf,sz] at lead
    have L : (↑((k+2)*b):ℝ)*(d/z)=((k:ℝ)+2)*b/(2*k) := by dsimp [z]; push_cast; field_simp
    rw [L] at lead
    have kk : (2:ℝ) ≤ k := by exact_mod_cast kp
    have zz := (le_div_iff₀ (by positivity : 0<2*(k:ℝ))).mp lead
    nlinarith only [zz,mul_le_mul_of_nonneg_right kk br.le,kr]
  have cut := (choice_exp μ.count g keys g0 lim).trans (Real.exp_le_exp.mpr lg)
  have ch : S ⊆ choices μ.count keys := by
    intro B h
    rw [mem_choices,show (↑(colorWord μ.count keys):Row)=μ from color_inventory μ]
    exact (mem_options.mp (mem_filter.mp h).1).1
  have eqs : (∑ B ∈ S,value g B) ≤ (8:ℝ)^b := by
    apply (sum_le_sum_of_subset_of_nonneg ch (fun i _ _ => value_nonneg g g0 i)).trans (cut.trans _)
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1,sq_nonneg (2.719-Real.exp 1)]
  have single (B : Row) (mem : B ∈ S) :
      ((arrangements (leftover μ B)).card:ℝ)*(k:ℝ)^(2*b)*(b:ℝ)^(2*b) ≤
        (arrangements μ).card*value g B*z^b := by
    obtain ⟨o,fit⟩ := mem_filter.mp mem
    have bc := (mem_options.mp o).2
    let w := B.toList++B.toList
    have inv : (↑w:Row)=B+B := by change (↑B.toList:Row)+(↑B.toList:Row)=_; simp
    have len : w.length=2*b := by simp [w,bc]; omega
    have h := prob_weight μ w f (fun _ => le_rfl) (k*b) (by positivity) (by rw [len,sz]; nlinarith)
    rw [prob,inv,if_pos fit,len,Nat.cast_mul,mul_pow] at h
    have e : value f (B+B)=value f B^2 := by simp [value,pow_two]
    rw [e] at h
    have A : (0:ℝ)<(arrangements μ).card := by exact_mod_cast arr_positive μ
    have mult := mul_le_mul_of_nonneg_left h A.le
    have v := value_scale f z B
    change value g B=_ at v
    rw [bc,eq_div_iff (pow_ne_zero _ zp.ne')] at v
    rw [← v] at mult
    dsimp only [leftover]; field_simp at mult; linarith only [mult]
  have H := sum_le_sum single
  rw [← sum_mul,← sum_mul,← sum_mul,← mul_sum] at H
  have hf : (b.factorial:ℝ) ≤ (b:ℝ)^b := by exact_mod_cast Nat.factorial_le_pow b
  have bf : (b:ℝ)^(2*b)=((b:ℝ)^b)^2 := by rw [Nat.mul_comm,pow_mul]
  have sites : 0 ≤ ∑ B ∈ S,((arrangements (leftover μ B)).card:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have P := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2) (mul_nonneg sites (pow_nonneg kr.le (2*b)))
  have right := H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eqs (by positivity)) (pow_nonneg zp.le b))
  rw [bf] at right
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos kr b)]
  have r := P.trans right
  dsimp only [z] at r
  rw [pow_mul,show (k:ℝ)^2=(k:ℝ)*k by ring,mul_pow,mul_pow,mul_pow] at r
  have key : (16*(d:ℝ))^b=(8:ℝ)^b*(2:ℝ)^b*(d:ℝ)^b := by rw [← mul_pow,← mul_pow]; norm_num
  rw [key]
  apply le_of_mul_le_mul_right _ (pow_pos kr b)
  linarith only [r]

end Minority.Rank

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

def tally {α : Type*} (xs : List α) (F : α → ℝ) := (xs.map F).sum
@[simp] theorem tally_nil {α} (F : α → ℝ) : tally [] F=0 := rfl
@[simp] theorem tally_cons {α} (x : α) (xs : List α) (F : α → ℝ) : tally (x::xs) F=F x+tally xs F := rfl
theorem tally_add {α} (xs : List α) (F G : α → ℝ) : tally xs (fun x => F x+G x)=tally xs F+tally xs G := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]; ring
theorem tally_mul {α} (xs : List α) (a : ℝ) (F : α → ℝ) : tally xs (fun x => a*F x)=a*tally xs F := by
  induction xs with | nil => simp | cons x xs ih => simp [ih,mul_add]
theorem tally_congr {α} (xs : List α) {F G : α → ℝ} (h : ∀ x∈xs,F x=G x) : tally xs F=tally xs G := by
  unfold tally; rw [List.map_congr_left h]
theorem tally_mono {α} (xs : List α) {F G : α → ℝ} (h : ∀ x∈xs,F x ≤ G x) : tally xs F ≤ tally xs G := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

@[simp] theorem tally_append {α} (xs ys : List α) (F : α → ℝ) : tally (xs++ys) F=tally xs F+tally ys F := by simp [tally]
@[simp] theorem tally_map {α β} (xs : List α) (G : α → β) (F : β → ℝ) : tally (xs.map G) F=tally xs (fun x => F (G x)) := by simp [tally,Function.comp_def]
@[simp] theorem tally_rep {α} (n : ℕ) (a : α) (F : α → ℝ) : tally (List.replicate n a) F=n*F a := by simp [tally]
theorem tally_flat {α β} (xs : List α) (G : α → List β) (F : β → ℝ) :
    tally (xs.flatMap G) F=tally xs (fun x => tally (G x) F) := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]
theorem tally_sum {α β} (xs : List α) (s : Finset β) (F : α → β → ℝ) :
    tally xs (fun x => ∑ y ∈ s,F x y)=∑ y ∈ s,tally xs (fun x => F x y) := by
  induction xs with | nil => simp | cons x xs ih => simp only [tally_cons,ih,sum_add_distrib]

/-- Insert a new position after one of the old positions in an existing permutation cycle. -/
def bump : List ℕ → List (List ℕ)
  | [] => []
  | t::ts => List.replicate t ((t+1)::ts)++(bump ts).map (List.cons t)

def cycles : ℕ → List (List ℕ)
  | 0 => [[]]
  | t+1 => (cycles t).flatMap (fun ls => (1::ls)::bump ls)

theorem bump_stat (ts v : List ℕ) (mem : v ∈ bump ts) :
    v.sum=ts.sum+1 ∧ v.length=ts.length := by
  induction ts generalizing v with
  | nil => simp [bump] at mem
  | cons t ts ih =>
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; simp; omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨sz,len⟩ := ih u hu
      simp [sz,len]; omega

theorem cycles_sum (t : ℕ) (ts : List ℕ) (mem : ts ∈ cycles t) : ts.sum=t := by
  induction t generalizing ts with
  | zero => simpa [cycles] using (List.mem_singleton.mp mem ▸ rfl : ts.sum=0)
  | succ t ih =>
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp h with e|h
    · rw [e,List.sum_cons,ih u hu]; omega
    · rw [(bump_stat u ts h).1,ih u hu]

def shapes : List ℕ → List (List ℕ)
  | [] => [[]]
  | t::ts => (cycles t).flatMap (fun u => (shapes ts).map (fun v => u++v))

def cost (ts : List ℕ) := (ts.map (fun i => i.choose 2)).sum

noncomputable def weight (k : ℕ) (ts : List ℕ) : ℝ := (k:ℝ)^ts.length

theorem bump_length (ts : List ℕ) : (bump ts).length=ts.sum := by
  induction ts with | nil => simp [bump] | cons t ts ih => simp [bump,ih]

theorem bump_cost (ts : List ℕ) :
    tally (bump ts) (fun v => (cost v:ℝ))=ts.sum* (cost ts:ℝ)+2*cost ts+ts.sum := by
  induction ts with
  | nil => simp [bump,cost,tally]
  | cons t ts ih =>
    have cs (a : ℕ) (u : List ℕ) : (cost (a::u):ℝ)=(a.choose 2:ℝ)+cost u := by simp [cost]
    simp only [bump,tally_append,tally_rep,tally_map,cs,tally_add,ih]
    have cc : tally (bump ts) (fun _ => (t.choose 2:ℝ))=ts.sum*(t.choose 2:ℝ) := by simp [tally,bump_length]
    rw [cc,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [List.sum_cons,Nat.cast_add]
    rw [choose_term]; ring

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem stats_insert (k : ℕ) (ls : List ℕ) :
    tally ((1::ls)::bump ls) (weight k)=((k:ℝ)+ls.sum)*weight k ls ∧
    tally ((1::ls)::bump ls) (fun v => weight k v*cost v)=
      ((k:ℝ)+ls.sum+2)*(weight k ls*cost ls)+ls.sum*weight k ls := by
  have eq (v : List ℕ) (hv : v ∈ bump ls) : weight k v=weight k ls := by
    unfold weight; rw [(bump_stat ls v hv).2]
  have b0 : tally (bump ls) (weight k)=ls.sum*weight k ls := by
    rw [tally_congr _ eq]; simp [tally,bump_length]
  have b1 : tally (bump ls) (fun v => weight k v*cost v)=weight k ls*(ls.sum* (cost ls:ℝ)+2*cost ls+ls.sum) := by
    rw [tally_congr _ (fun v hv => congrArg (fun z : ℝ => z*cost v) (eq v hv)),tally_mul,bump_cost]
  have newc : cost (1::ls)=cost ls := by simp [cost]
  have w : weight k (1::ls)=(k:ℝ)*weight k ls := by simp [weight,pow_succ,mul_comm]
  simp only [tally_cons,w,newc,b0,b1]; constructor <;> ring

theorem cycle_stats (k t : ℕ) :
    tally (cycles t) (weight k)=k.ascFactorial t ∧
    ((k:ℝ)+1)*tally (cycles t) (fun v => weight k v*cost v)=(k.ascFactorial t:ℝ)*t.choose 2 := by
  induction t with
  | zero => simp [cycles,cost,weight,tally]
  | succ t ih =>
    have w := fun v hv => (cycles_sum t v hv)
    have a := tally_congr (cycles t) (fun v hv => (stats_insert k v).1.trans (by rw [w v hv]))
    have b := tally_congr (cycles t) (fun v hv => (stats_insert k v).2.trans (by rw [w v hv]))
    simp only [cycles,tally_flat,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add]
    constructor
    · rw [a,tally_mul,ih.1]
    · rw [b,tally_add,tally_mul,tally_mul,ih.1,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
      have c := ih.2
      have ch := choose_term t
      nlinarith only [c,congrArg (fun z : ℝ => ((k:ℝ)+t+2)*z) c,
        congrArg (fun z : ℝ => (k.ascFactorial t:ℝ)*z) ch]

theorem shape_size (fs ls : List ℕ) (mem : ls ∈ shapes fs) : ls.sum=fs.sum := by
  induction fs generalizing ls with
  | nil => obtain rfl := List.mem_singleton.mp mem; rfl
  | cons t fs ih =>
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [cycles_sum t u hu,ih v hv]

theorem entry_le_sum (ls : List ℕ) (l : ℕ) (hl : l ∈ ls) : l ≤ ls.sum := by
  induction ls with
  | nil => simp at hl
  | cons a ls ih =>
    rcases List.mem_cons.mp hl with e|h
    · simp [e]
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem shape_cap (fs ls : List ℕ) (h : ls ∈ shapes fs) (d : ℕ) (cap : ∀ t∈fs,t ≤ d) :
    ∀ l∈ls,l ≤ d := by
  induction fs generalizing ls with
  | nil => obtain rfl := List.mem_singleton.mp h; simp
  | cons t fs ih =>
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    intro l hl; rcases List.mem_append.mp hl with a|a
    · have z := entry_le_sum u l a
      exact z.trans ((cycles_sum t u hu).le.trans (cap t List.mem_cons_self))
    · exact ih v hv (fun x hx => cap x (List.mem_cons_of_mem _ hx)) l a

noncomputable def normal (k : ℕ) (fs : List ℕ) : ℝ := ((fs.map (fun t => k.ascFactorial t)).prod:ℕ)

theorem shape_stats (k : ℕ) (fs : List ℕ) :
    tally (shapes fs) (weight k)=normal k fs ∧
    ((k:ℝ)+1)*tally (shapes fs) (fun v => weight k v*cost v)=normal k fs*cost fs := by
  induction fs with
  | nil => simp [shapes,tally,weight,cost,normal]
  | cons t fs ih =>
    have wa (u v : List ℕ) : weight k (u++v)=weight k u*weight k v := by simp [weight,pow_add]
    have ca (u v : List ℕ) : (cost (u++v):ℝ)=cost u+cost v := by simp [cost]
    have Z := (cycle_stats k t).1
    have Q := (cycle_stats k t).2
    have a (u : List ℕ) : tally (shapes fs) (fun v => weight k (u++v))=normal k fs*weight k u := by
      simp_rw [wa]; rw [tally_mul,ih.1,mul_comm]
    have b (u : List ℕ) : tally (shapes fs) (fun v => weight k (u++v)*cost (u++v))=
        normal k fs*(weight k u*cost u)+tally (shapes fs) (fun v => weight k v*cost v)*weight k u := by
      have eq (v : List ℕ) : weight k (u++v)*cost (u++v)=
          (weight k u*cost u)*weight k v+weight k u*(weight k v*cost v) := by rw [wa,ca]; ring
      rw [tally_congr _ (fun v _ => eq v),tally_add,tally_mul,tally_mul,ih.1]; ring
    simp only [shapes,tally_flat,tally_map,a,b,tally_add,tally_mul,Z]
    have norm : normal k (t::fs)=(k.ascFactorial t:ℝ)*normal k fs := by simp [normal]
    have cf : (cost (t::fs):ℝ)=(t.choose 2:ℝ)+cost fs := by simp [cost]
    rw [norm,cf]; constructor
    · ring
    · nlinarith only [congrArg (fun z : ℝ => normal k fs*z) Q,
        congrArg (fun z : ℝ => (k.ascFactorial t:ℝ)*z) ih.2]

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

noncomputable def place (U : Finset ℕ) : List ℕ → (Row → ℝ) → ℝ
  | [], H => H 0
  | l::ls,H => ∑ x ∈ U,place U ls (fun B => H (Multiset.replicate l x+B))

theorem place_add (U : Finset ℕ) (ls : List ℕ) (F G : Row → ℝ) :
    place U ls (fun B => F B+G B)=place U ls F+place U ls G := by
  induction ls generalizing F G with
  | nil => rfl
  | cons l ls ih => simp only [place,ih,sum_add_distrib]

theorem place_mul (U : Finset ℕ) (ls : List ℕ) (z : ℝ) (F : Row → ℝ) :
    place U ls (fun B => z*F B)=z*place U ls F := by
  induction ls generalizing F with
  | nil => rfl
  | cons l ls ih => simp only [place,ih,mul_sum]

theorem place_sum (U : Finset ℕ) (ls : List ℕ) {α} (V : Finset α) (F : α → Row → ℝ) :
    place U ls (fun B => ∑ a ∈ V,F a B)=∑ a ∈ V,place U ls (F a) := by
  induction ls generalizing F with
  | nil => rfl
  | cons l ls ih =>
    simp only [place,ih]; rw [sum_comm]

theorem bump_place (U : Finset ℕ) (ls : List ℕ) (H : Row → ℝ) :
    tally (bump ls) (fun v => place U v H)=
      place U ls (fun B => ∑ x ∈ U,(B.count x:ℝ)*H (x ::ₘ B)) := by
  induction ls generalizing H with
  | nil => simp [bump,place]
  | cons t ls ih =>
    simp only [bump,tally_append,tally_rep,tally_map,place,tally_sum,ih,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro y hy
    rw [← place_mul,← place_add]
    congr 1; funext B
    have split (x : ℕ) : (((Multiset.replicate t y+B).count x):ℝ)*H (x ::ₘ (Multiset.replicate t y+B)) =
        (if x=y then t*H (Multiset.replicate (t+1) y+B) else 0)+(B.count x:ℝ)*H (Multiset.replicate t y+(x ::ₘ B)) := by
      rw [Multiset.count_add,Nat.cast_add,add_mul,Multiset.count_replicate]
      by_cases e : x=y
      · subst x; simp [Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons]
      · simp [e,Ne.symm e,Multiset.add_cons]
    simp_rw [split,sum_add_distrib]
    simp [hy]

theorem color_place (U : Finset ℕ) (t : ℕ) (H : Row → ℝ) :
    ∑ w ∈ words U t,within w*H (↑w:Row)=tally (cycles t) (fun ls => place U ls H) := by
  induction t generalizing H with
  | zero => simp [words,within,denom,cycles,place,tally]
  | succ t ih =>
    rw [sum_words,sum_comm]
    have one (w : List ℕ) : (∑ x ∈ U,within (x::w)*H (↑(x::w):Row))=
        within w*((∑ x ∈ U,H (x ::ₘ (↑w:Row)))+∑ x ∈ U,((↑w:Row).count x:ℝ)*H (x ::ₘ (↑w:Row))) := by
      rw [mul_add,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intro x _
      rw [within_cons,Multiset.coe_count]; change _*H (x ::ₘ (↑w:Row))=_; ring
    rw [sum_congr rfl (fun w _ => one w),ih (fun B => (∑ x ∈ U,H (x ::ₘ B))+∑ x ∈ U,(B.count x:ℝ)*H (x ::ₘ B)),cycles,tally_flat]
    apply tally_congr; intro ls _
    rw [tally_cons,bump_place,place_add,place_sum]
    simp only [place,Multiset.replicate_one,Multiset.singleton_add]

noncomputable def clump (U : Finset ℕ) (l : ℕ) (F : Row → ℝ) (s : Row) :=
    ∑ x ∈ U,prob s (List.replicate l x)*F (s-Multiset.replicate l x)

noncomputable def takeClumps (U : Finset ℕ) : List ℕ → (Row → ℝ) → Row → ℝ
  | [],F => F
  | l::ls,F => clump U l (takeClumps U ls F)

theorem place_draw (U : Finset ℕ) (s : Row) (ls : List ℕ) (F : Row → ℝ) :
    takeClumps U ls F s=place U ls (fun B => prob s B.toList*F (s-B)) := by
  induction ls generalizing s with
  | nil => simp [takeClumps,place]
  | cons l ls ih =>
    change (∑ x ∈ U,prob s (List.replicate l x)*takeClumps U ls F (s-Multiset.replicate l x))=_
    rw [place]; apply sum_congr rfl; intro x _
    rw [ih,← place_mul]
    congr 1; funext B
    have same : (↑(List.replicate l x++B.toList):Row)=Multiset.replicate l x+B := by change Multiset.replicate l x+(↑B.toList:Row)=_; rw [Multiset.coe_toList]
    have h := prob_append s (List.replicate l x) B.toList
    rw [show (↑(List.replicate l x):Row)=Multiset.replicate l x by rfl] at h
    rw [← mul_assoc,← h,tsub_tsub]
    rw [prob_list_eq s (same.trans (Multiset.coe_toList _).symm)]

theorem draw_cycles (U : Finset ℕ) (s : Row) (t : ℕ) (F : Row → ℝ) :
    draw U t within F s=tally (cycles t) (fun ls => takeClumps U ls F s) := by
  let H (B : Row) := prob s B.toList*F (s-B)
  apply Eq.trans _ (Eq.trans (color_place U t H) _)
  · unfold draw; apply sum_congr rfl; intro w _
    have h := prob_list_eq s (Multiset.coe_toList (↑w:Row))
    dsimp [H]; rw [h]; ring
  · apply tally_congr; intro ls _; exact (place_draw U s ls F).symm

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem take_nonneg (U : Finset ℕ) (s : Row) (ls : List ℕ) : 0 ≤ takeClumps U ls (fun _ => 1) s := by
  induction ls generalizing s with
  | nil => exact zero_le_one
  | cons l ls ih => exact sum_nonneg fun x _ => mul_nonneg (prob_nonneg ..) (ih _)

theorem take_tally {α} (U : Finset ℕ) (s : Row) (ls : List ℕ) (as : List α) (F : α → Row → ℝ) :
    takeClumps U ls (fun z => tally as (fun a => F a z)) s=tally as (fun a => takeClumps U ls (F a) s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
    simp only [takeClumps,clump,ih,← tally_mul,← tally_sum]

theorem take_append (U : Finset ℕ) (s : Row) (ls vs : List ℕ) (F : Row → ℝ) :
    takeClumps U (ls++vs) F s=takeClumps U ls (takeClumps U vs F) s := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih => simp only [List.cons_append,takeClumps,clump,ih]

theorem energy_shapes (U : Finset ℕ) (s : Row) (fs : List ℕ) :
    energy U fs s=tally (shapes fs) (fun ls => takeClumps U ls (fun _ => 1) s) := by
  induction fs generalizing s with
  | nil => simp [energy,grouped,shapes,tally,takeClumps]
  | cons t fs ih =>
    change draw U t within (energy U fs) s=_
    rw [draw_cycles,shapes,tally_flat]
    apply tally_congr; intro u _
    rw [show energy U fs=(fun z => tally (shapes fs) (fun v => takeClumps U v (fun _ => 1) z)) by funext z; exact ih z,take_tally,tally_map]
    apply tally_congr; intro v _; exact (take_append U s u v _).symm

theorem place_perm (U : Finset ℕ) {us vs : List ℕ} (p : us.Perm vs) (F : Row → ℝ) :
    place U us F=place U vs F := by
  induction p generalizing F with
  | nil => rfl
  | cons x _ ih => simp only [place]; apply sum_congr rfl; intro y _; apply ih
  | swap x y ts =>
      simp only [place]; rw [sum_comm]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; congr 1; funext B; rw [add_left_comm]
  | trans _ _ a b => exact (a F).trans (b F)

theorem take_congr (U : Finset ℕ) (s : Row) (ls : List ℕ) (F G : Row → ℝ)
    (eq : ∀ v ≤ s,v.card+ls.sum=s.card → F v=G v) : takeClumps U ls F s=takeClumps U ls G s := by
  induction ls generalizing s with
  | nil => exact eq s le_rfl (by simp)
  | cons l ls ih =>
    unfold takeClumps clump; apply sum_congr rfl; intro x _
    by_cases fit : Multiset.replicate l x ≤ s
    · rw [ih _ (fun v sub vc => eq v (sub.trans tsub_le_self) (by
        rw [Multiset.card_sub fit,Multiset.card_replicate] at vc
        have r := Multiset.card_le_card fit; simp at r; simp; omega))]
    · have bad : ¬ (↑(List.replicate l x):Row) ≤ s := fit
      simp [prob,bad]

theorem take_ones (U : Finset ℕ) (s : Row) (ls : List ℕ) (sup : s.toFinset ⊆ U)
    (room : ls.sum ≤ s.card) (ones : ∀ l∈ls,l=1) : takeClumps U ls (fun _ => 1) s=1 := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
    obtain rfl := ones l List.mem_cons_self
    have h := prob_sum s U sup 1 (by simp at room; omega)
    rw [sum_words] at h
    simp only [words,sum_singleton] at h
    unfold takeClumps clump
    apply Eq.trans _ h
    apply sum_congr rfl; intro x _
    by_cases hx : x∈s
    · simp only [List.replicate_one,Multiset.replicate_one,Multiset.sub_singleton]
      rw [ih _ (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.erase_le ..) (Multiset.mem_toFinset.mp h))))
        (by rw [Multiset.card_erase_of_mem hx,Nat.pred_eq_sub_one]; simp at room; omega) (fun a ha => ones a (List.mem_cons_of_mem _ ha)),mul_one]
    · simp [prob_one,Multiset.count_eq_zero.mpr hx]

def active (ls : List ℕ) := ls.filter (fun l => l != 1)

theorem ignore_ones (U : Finset ℕ) (s : Row) (ls : List ℕ) (sup : s.toFinset ⊆ U) (room : ls.sum ≤ s.card) :
    takeClumps U ls (fun _ => 1) s=takeClumps U (active ls) (fun _ => 1) s := by
  let vs := ls.filter (fun l => !(l != 1))
  have perm : (active ls++vs).Perm ls := List.filter_append_perm _ _
  have sz : (active ls).sum+vs.sum=ls.sum := by simpa using perm.sum_eq
  rw [place_draw,← place_perm U perm,← place_draw U s (active ls++vs) (fun _ => 1),take_append]
  apply take_congr; intro v sub len
  apply take_ones U v vs (fun _ hx => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hx)))) (by omega)
  intro l hl; simpa using (List.mem_filter.mp hl).2

theorem active_cost (ls : List ℕ) : cost (active ls)=cost ls ∧ (active ls).sum ≤ 2*cost ls := by
  induction ls with
  | nil => simp [active,cost]
  | cons l ls ih =>
    by_cases e : l=1
    · subst l; simpa [active,cost] using ih
    · have c : l ≤ 2*l.choose 2 := by
        have v := choose_term l
        have h : (l:ℝ) ≤ 2*(l.choose 2:ℝ) := by
          rcases l with _|j
          · norm_num
          · have j1 : 1 ≤ j := by omega
            push_cast at v ⊢; have z : (1:ℝ) ≤ j := by exact_mod_cast j1
            nlinarith only [v,z,mul_nonneg (sub_nonneg.mpr z) (Nat.cast_nonneg (α:=ℝ) j)]
        exact_mod_cast h
      simp only [active,List.filter_cons,bne_iff_ne.mpr e,if_true,List.sum_cons] at *
      simp [cost] at *; omega

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem same_lower (s : Row) (x a S l : ℕ) (S0 : 0<S) (size : s.card ≤ S)
    (enough : a+l ≤ s.count x+1) :
    ((a:ℝ)/S)^l ≤ prob s (List.replicate l x) := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    by_cases az : a=0
    · simp only [az,Nat.cast_zero,zero_div,zero_pow (Nat.succ_ne_zero _)]
      exact prob_nonneg .. 
    have hx : x ∈ s := Multiset.count_pos.mp (by omega)
    have n0 := (Multiset.count_pos.mpr hx).trans_le (Multiset.count_le_card x s)
    have room : a+l ≤ (s.erase x).count x+1 := by rw [Multiset.count_erase_self]; omega
    have h := ih (s.erase x) ((Multiset.card_le_card (Multiset.erase_le ..)).trans size) room
    have first : (a:ℝ)/S ≤ prob s [x] := by
      rw [prob_one]; exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (show a ≤ s.count x by omega))
        (by exact_mod_cast n0) (by exact_mod_cast size)
    rw [List.replicate_succ,show x :: List.replicate l x=[x]++List.replicate l x by rfl,prob_append,pow_succ]
    change _ ≤ prob s [x]*prob (s-{x}) (List.replicate l x)
    rw [Multiset.sub_singleton,mul_comm (((a:ℝ)/S)^l)]
    exact mul_le_mul first h (by positivity) (prob_nonneg ..)

theorem exp_loss (x : ℝ) (x0 : 0 ≤ x) (small : x ≤ 1/2) : Real.exp (-2*x) ≤ 1-x := by
  rw [show -2*x= -(2*x) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have e : 1+2*x ≤ Real.exp (2*x) := by simpa [add_comm] using Real.add_one_le_exp (2*x)
  have h := mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1-x)
  nlinarith only [h,mul_nonneg x0 (sub_nonneg.mpr small)]

theorem same_average (s : Row) (U : Finset ℕ) (k b l : ℕ) (ku : U.card=k) (kp : 0<k) (bp : 0<b)
    (lp : 1 ≤ l) (cap : 4*l ≤ b) (pool : k*b ≤ 2*s.card) (sup : s.toFinset ⊆ U) :
    (k:ℝ)/(k:ℝ)^l*Real.exp (-8*(l.choose 2:ℝ)/b) ≤ ∑ x ∈ U,prob s (List.replicate l x) := by
  let S := s.card
  let a (x : ℕ) := s.count x-(l-1)
  have Spos : 0<S := by dsimp [S]; nlinarith [Nat.mul_pos kp bp]
  have sr : (0:ℝ)<S := by exact_mod_cast Spos
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have br : (0:ℝ)<b := by exact_mod_cast bp
  let v (x : ℕ) : ℝ := (a x:ℝ)/S
  have v0 (x : ℕ) : 0 ≤ v x := div_nonneg (Nat.cast_nonneg _) sr.le
  have point (x : ℕ) (_hx : x ∈ U) : (v x)^l ≤ prob s (List.replicate l x) := by
    by_cases z : a x=0
    · simp only [v,z,Nat.cast_zero,zero_div,zero_pow (by omega : l≠0)]
      exact prob_nonneg ..
    · apply same_lower s x (a x) S l Spos le_rfl
      dsimp only [a] at z ⊢; omega
  have sumc : ∑ x ∈ U,s.count x=S := by
    dsimp only [S]; rw [← Multiset.toFinset_sum_count_eq s]
    exact (sum_subset_zero_on_sdiff sup (fun i hi => Multiset.count_eq_zero.mpr
      (fun m => (mem_sdiff.mp hi).2 (Multiset.mem_toFinset.mpr m))) (fun _ _ => rfl)).symm
  have lcast : ((l-1:ℕ):ℝ)=(l:ℝ)-1 := by rw [Nat.cast_sub lp,Nat.cast_one]
  have aq : (S:ℝ)-(k:ℝ)*(l-1:ℕ) ≤ ∑ x ∈ U,(a x:ℝ) := by
    have h := sum_le_sum (s:=U) (fun x _ => show (s.count x:ℝ)-((l-1:ℕ):ℝ) ≤ (a x:ℝ) by
      apply sub_le_iff_le_add.mpr; exact_mod_cast (show s.count x ≤ a x+(l-1) by dsimp [a]; omega))
    rw [sum_sub_distrib,← Nat.cast_sum,sumc,sum_const,nsmul_eq_mul,ku] at h; exact h
  have p : (k:ℝ)*b ≤ 2*S := by exact_mod_cast pool
  have small : 2*((l:ℝ)-1)/b ≤ 1/2 := by
    apply (div_le_iff₀ br).mpr
    have c : 4*(l:ℝ) ≤ b := by exact_mod_cast cap
    linarith
  have lx : 0 ≤ (l:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast lp)
  have ex := exp_loss (2*((l:ℝ)-1)/b) (by positivity) small
  have av : Real.exp (-4*((l:ℝ)-1)/b)/k ≤ ∑ x ∈ U,(1/(k:ℝ))*v x := by
    simp only [← mul_sum,v,← sum_div]
    have shift : 1-(k:ℝ)*((l:ℝ)-1)/S ≤ (∑ x ∈ U,(a x:ℝ))/S := by
      rw [lcast] at aq
      field_simp; linarith only [aq]
    have rate : (k:ℝ)*((l:ℝ)-1)/S ≤ 2*((l:ℝ)-1)/b := by
      rw [div_le_div_iff₀ sr br]
      nlinarith only [mul_le_mul_of_nonneg_right p lx]
    have e : Real.exp (-4*((l:ℝ)-1)/b) ≤ (∑ x ∈ U,(a x:ℝ))/S := by
      apply le_trans _ ((sub_le_sub_left rate 1).trans shift)
      rwa [show -4*((l:ℝ)-1)/b = -2*(2*((l:ℝ)-1)/b) by ring]
    rw [div_eq_inv_mul,one_div]; exact mul_le_mul_of_nonneg_left e (inv_nonneg.mpr kr.le)
  have wsum : ∑ _x ∈ U,1/(k:ℝ)=1 := by simp [ku,kr.ne']
  have J := (convexOn_pow (𝕜:=ℝ) l).map_sum_le (t:=U) (w:=fun _ => 1/(k:ℝ)) (p:=v)
    (fun x _ => by positivity) wsum (fun x _ => v0 x)
  simp only [smul_eq_mul,← mul_sum] at J
  rw [← mul_sum] at av
  have h := (pow_le_pow_left₀ (by positivity) av l).trans J
  have eq : (Real.exp (-4*((l:ℝ)-1)/b))^l=Real.exp (-8*(l.choose 2:ℝ)/b) := by
    rw [← Real.exp_nat_mul,choose_term]; congr 1; ring
  rw [div_pow,eq] at h
  apply le_trans _ (sum_le_sum point)
  have res := mul_le_mul_of_nonneg_left h kr.le
  field_simp at res ⊢
  linarith only [res]

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

noncomputable def factor (k f : ℕ) : ℝ := ∏ i ∈ range f, (1+(i:ℝ)/k)
noncomputable def iid (k : ℕ) (μ : Row) := ∏ x ∈ μ.toFinset,factor k (μ.count x)

theorem factor_ge (k f : ℕ) : 1 ≤ factor k f := by
  unfold factor; apply one_le_prod; intro i _; linarith [show 0 ≤ (i:ℝ)/k by positivity]

theorem iid_pos (k : ℕ) (μ : Row) : 0 < iid k μ := by
  unfold iid; exact prod_pos (fun x _ => lt_of_lt_of_le zero_lt_one (factor_ge ..))

theorem rise_factor (k f : ℕ) (kp : 0<k) : (k.ascFactorial f:ℝ)=(k:ℝ)^f*factor k f := by
  have r : (0:ℝ)<k := by exact_mod_cast kp
  induction f with
  | zero => simp [factor]
  | succ f ih =>
    rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,ih,pow_succ]
    simp only [factor,prod_range_succ]
    have e : (k:ℝ)*(1+(f:ℝ)/k)=k+f := by field_simp
    rw [← e]; ring

theorem normal_iid (μ : Row) (k : ℕ) (kp : 0<k) :
    normal k (sizes μ)=(k:ℝ)^μ.card*iid k μ := by
  have fold (fs : List ℕ) : normal k fs=(k:ℝ)^fs.sum*(fs.map (factor k)).prod := by
    induction fs with
    | nil => simp [normal]
    | cons t ts ih =>
      have e : normal k (t::ts)=(k.ascFactorial t:ℝ)*normal k ts := by simp [normal]
      rw [e,ih,rise_factor k t kp]; simp only [List.sum_cons,pow_add,List.map_cons,List.prod_cons]; ring
  rw [fold,sizes_sum]; congr 1
  simp [iid,sizes,List.map_map,Function.comp_def]

theorem iid_upper (μ : Row) (k b : ℕ) (kp : 0<k) (sz : μ.card=k*b) : matrixWeight μ k b ≤ iid k μ := by
  let fs := sizes μ
  let U := range k
  have total := sum_le_sum (s:=words U fs.sum) (fun w hw =>
    balanced_min_pool μ (↑w:Row) k b sz (((mem_words ..).mp hw).1.trans ((sizes_sum _).trans sz))
      (fun _ hx => ((mem_words ..).mp hw).2 _ (Multiset.mem_toFinset.mp hx)))
  change (∑ _w ∈ words U fs.sum, matrixWeight μ k b) ≤ ∑ w ∈ words U fs.sum,energy U fs (↑w:Row) at total
  rw [sum_const,nsmul_eq_mul,word_card,pool_average,← Nat.cast_sum,iid_score,show U.card=k from card_range _,Nat.cast_pow] at total
  change (k:ℝ)^(sizes μ).sum*matrixWeight μ k b ≤ normal k (sizes μ) at total
  rw [sizes_sum,normal_iid μ k kp] at total
  exact le_of_mul_le_mul_left total (by positivity)

theorem iid_support (μ : Row) (k : ℕ) (U : Finset ℕ) (sub : μ.toFinset ⊆ U) :
    iid k μ=∏ x ∈ U,factor k (μ.count x) := by
  apply prod_subset sub; intro x _ hx
  rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]; simp [factor]

theorem iid_mono {μ ν : Row} (k : ℕ) (sub : μ ≤ ν) : iid k μ ≤ iid k ν := by
  rw [iid_support μ k ν.toFinset (fun _ h => Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp h)))]
  apply prod_le_prod (fun x _ => zero_le_one.trans (factor_ge k (μ.count x)))
  intro x _; unfold factor
  apply prod_le_prod_of_subset_of_one_le (range_mono <| Multiset.le_iff_count.mp sub x) (fun i _ => by positivity)
  intro i _ _; linarith [show 0 ≤ (i:ℝ)/k by positivity]

theorem iid_ratio (μ : Row) (n m d : ℕ) (hn : 0<n) (nm : n ≤ m) (cap : ∀ x, μ.count x ≤ d) :
    iid n μ ≤ iid m μ * Real.exp ((μ.card:ℝ)*(((m:ℝ)-n)*d/(n*m))) := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have mr : (0:ℝ) < m := by exact_mod_cast hn.trans_le nm
  have gap : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast nm)
  let c := ((m:ℝ)-n)*d/(n*m)
  have c0 : 0 ≤ c := div_nonneg (mul_nonneg gap (Nat.cast_nonneg _)) (mul_pos nr mr).le
  have each (x i : ℕ) (hi : i ∈ range (μ.count x)) :
      1+(i:ℝ)/n ≤ (1+(i:ℝ)/m)*Real.exp c := by
    have id' : (i:ℝ) ≤ d := by exact_mod_cast (mem_range.mp hi).le.trans (cap x)
    have e := Real.add_one_le_exp c
    have dist : (i:ℝ)/n-(i:ℝ)/m ≤ c := by
      dsimp only [c]; field_simp
      nlinarith only [mul_le_mul_of_nonneg_left id' gap]
    have a : 0 ≤ (i:ℝ)/m := by positivity
    nlinarith only [dist,e,mul_nonneg a (by linarith : 0 ≤ Real.exp c-1)]
  have term (x : ℕ) : factor n (μ.count x) ≤ factor m (μ.count x)*(Real.exp c)^(μ.count x) := by
    unfold factor; rw [show (Real.exp c)^(μ.count x)=∏ _i ∈ range (μ.count x),Real.exp c by simp,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => by positivity) (fun i hi => each x i hi)
  have v := prod_le_prod (s:=μ.toFinset) (fun i _ => zero_le_one.trans (factor_ge n (μ.count i))) (fun i _ => term i)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,Multiset.toFinset_sum_count_eq,← Real.exp_nat_mul] at v
  exact v

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank
set_option maxHeartbeats 600000 in
/-- Ordered-to-unordered bound in the original scale, including possible repeated rows. -/
theorem repeat_weighted (μ : Row) (k b d : ℕ) (len : μ.card=(k+2)*b) (hb : 0<b) (kp : 2 ≤ k) (hd : 1 ≤ d) (kd : d ≤ k)
    (cap : ∀ x, μ.count x ≤ d) (C : ℝ) (non : 0 ≤ C)
    (rem : ∀ B ∈ repeatable μ b, Double.mass (leftover μ B) k b ≤ (arrangements (leftover μ B)).card*C) :
    Double.mass μ (k+2) b ≤ (arrangements μ).card *
      (matrixWeight μ (k+2) b + (((k:ℝ)+2)*((k:ℝ)+1)*C)*
        (16*(d:ℝ)/k)^b) := by
  let P := repeatable μ b
  let J : ℝ := ((k:ℝ)+2)*((k:ℝ)+1)*(b.factorial:ℝ)^2
  have j0 : 0 ≤ J := by unfold J; positivity
  have link : scale (k+2) b = scale k b*J := by
    unfold scale J; rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_add]; push_cast; ring
  have sum : ((racks μ (k+2) b).card : ℝ) ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ) := by exact_mod_cast repeated_step μ k b
  have lowsum : (∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ))*scale (k+2) b ≤
      (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ))*J*C := by
    rw [link]
    calc
      _ = (∑ B ∈ P, Double.mass (leftover μ B) k b)*J := by
        rw [sum_mul,sum_mul]; apply sum_congr rfl; intro B _; unfold Double.mass; ring
      _ ≤ (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ)*C)*J :=
        mul_le_mul_of_nonneg_right (sum_le_sum rem) j0
      _ = _ := by rw [← sum_mul]; ring
  have sample := weighted_sample μ k b d kp hb hd kd len cap
  have bound : (∑ B ∈ P, ((arrangements (leftover μ B)).card:ℝ))*J ≤
      (arrangements μ).card*((k:ℝ)+2)*((k:ℝ)+1)*(16*(d:ℝ)/k)^b := by
    have h := mul_le_mul_of_nonneg_left sample (by positivity : 0 ≤ ((k:ℝ)+2)*((k:ℝ)+1))
    dsimp only [J,P]; linarith only [h]
  apply (mul_le_mul_of_nonneg_right sum (by unfold scale; positivity : (0:ℝ) ≤ scale (k+2) b)).trans
  rw [add_mul,mul_add]
  apply add_le_add (fresh_matrix μ _ b len)
  apply lowsum.trans
  apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ C)).trans_eq
  ring

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

def linearCut (d : ℕ) := 32+256*d

theorem linear_contraction (k b d : ℕ) (hd : 1 ≤ d) (large : linearCut d ≤ k) (kb : k ≤ b) :
    (((k:ℝ)+2)*((k:ℝ)+1))*(Real.exp (2*(d:ℝ)/k)*(16*(d:ℝ)/k))^b*
      (2*(d:ℝ)^2) ≤ 1 := by
  have lk : 32+256*d ≤ k := large
  have dp : 0 < d := hd
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ds : 2*(d:ℝ)/k ≤ 1 := (div_le_one kr).mpr (by exact_mod_cast (show 2*d ≤ k by omega))
  have e : Real.exp (2*(d:ℝ)/k) ≤ 4 := (Real.exp_le_exp.mpr ds).trans (by nlinarith [Real.exp_one_lt_d9])
  have small : Real.exp (2*(d:ℝ)/k)*(16*(d:ℝ)/k) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ kr]
    have hi : 32+256*(d:ℝ) ≤ k := by exact_mod_cast lk
    nlinarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 16*(d:ℝ)),hi]
  have P : ((k:ℝ)+2)*((k:ℝ)+1) ≤ (2:ℝ)^b := by
    have h := poly_cert k 0 (by omega)
    simp only [Nat.cast_zero,Real.exp_zero,mul_one] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) kb)
  have d2 : 2*(d:ℝ)^2 ≤ (2:ℝ)^b := by
    apply le_trans _ P
    have g : 2*(d:ℝ) ≤ k := by exact_mod_cast (show 2*d ≤ k by omega)
    nlinarith only [pow_le_pow_left₀ (by positivity) g 2,kr.le]
  apply (mul_le_mul (mul_le_mul P (pow_le_pow_left₀ (by positivity) small b) (by positivity) (by positivity))
    d2 (by positivity) (by positivity)).trans_eq
  rw [← mul_pow,← mul_pow]; norm_num

/-- Consecutive removals absorb the crude stabilizer contribution at the starting size. -/
theorem linear_transfer (d b k : ℕ) (hd : 1 ≤ d) (kb : k ≤ b) (large : linearCut d ≤ k)
    (μ : Row) (sz : μ.card=k*b) (cap : ∀ x, μ.count x ≤ d) :
    Double.mass μ k b ≤ (arrangements μ).card*iid k μ*
      (1+(d:ℝ)^(2*linearCut d+2-k)) := by
  let K := linearCut d
  have Kdef : K=32+256*d := rfl
  induction k using Nat.strong_induction_on generalizing μ with
  | h k ih =>
    have kp : 0<k := by change K ≤ k at large; omega
    have bp : 0<b := by omega
    by_cases start : k < K+2
    · have crude := (mass_bounds μ k b d sz bp cap).2
      have m := iid_upper μ k b kp sz
      apply crude.trans
      apply mul_le_mul (mul_le_mul_of_nonneg_left m (by positivity)) _ (by positivity) (mul_nonneg (Nat.cast_nonneg _) (iid_pos ..).le)
      have p := pow_le_pow_right₀ (by exact_mod_cast hd : (1:ℝ) ≤ d) (show k ≤ 2*K+2-k by omega)
      change _ ≤ 1+(d:ℝ)^(2*K+2-k)
      linarith
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have jl : linearCut d ≤ j := by change K ≤ j; omega
    have jp : 0<j := by change K ≤ j at jl; omega
    let B := 1+(d:ℝ)^(2*K+2-j)
    let T := (d:ℝ)^(2*K+2-(j+2))
    let C := (iid (j+2) μ*Real.exp ((b:ℝ)*(2*(d:ℝ)/j)))*B
    have rem (a : Row) (ma : a ∈ repeatable μ b) :
        Double.mass (leftover μ a) j b ≤ (arrangements (leftover μ a)).card*C := by
      obtain ⟨opt,fit⟩ := mem_filter.mp ma
      have len : (leftover μ a).card=j*b := by
        rw [leftover,Multiset.card_sub fit,Multiset.card_add,(mem_options.mp opt).2,sz,Nat.add_mul]; omega
      have cap' (x : ℕ) := (Multiset.le_iff_count.mp (tsub_le_self : leftover μ a ≤ μ) x).trans (cap x)
      have h := ih j (by omega) (by omega) jl _ len cap'
      have m := (iid_mono j (tsub_le_self : leftover μ a ≤ μ)).trans (iid_ratio μ j (j+2) d jp (by omega) cap)
      have eq : (μ.card:ℝ)*(((↑(j+2):ℝ)-j)*d/(j*(↑(j+2):ℝ)))=(b:ℝ)*(2*(d:ℝ)/j) := by
        rw [sz]; push_cast; field_simp; ring
      rw [eq] at m
      apply h.trans
      dsimp only [C]; rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right m (by positivity)
    have non : 0 ≤ C := by dsimp only [C]; exact mul_nonneg (mul_nonneg (iid_pos ..).le (Real.exp_pos _).le) (by dsimp [B]; positivity)
    have h := repeat_weighted μ j b d sz bp (by change K ≤ j at jl; omega) hd (by change K ≤ j at jl; omega) cap C non rem
    have v := linear_contraction j b d hd jl (by omega)
    have add := absorb_tail d K j hd
    let q := 16*(d:ℝ)/j
    let x := (((j:ℝ)+2)*((j:ℝ)+1))*(Real.exp (2*(d:ℝ)/j)*q)^b
    have x0 : 0 ≤ x := by dsimp [x,q]; positivity
    have c : x*B ≤ T := calc
      _ ≤ x*(2*(d:ℝ)^2*T) := mul_le_mul_of_nonneg_left add x0
      _ = (x*(2*(d:ℝ)^2))*T := (mul_assoc ..).symm
      _ ≤ 1*T := mul_le_mul_of_nonneg_right v (by dsimp [T]; positivity)
      _ = T := one_mul _
    calc
      _ ≤ _ := h
      _ ≤ (arrangements μ).card*(iid (j+2) μ*(1+T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have up := iid_upper μ (j+2) b (by omega) sz
        have corr := mul_le_mul_of_nonneg_left c (iid_pos (j+2) μ).le
        dsimp only [x] at corr
        rw [mul_pow] at corr
        dsimp only [C]; rw [Real.exp_nat_mul (2*(d:ℝ)/j) b]
        change _+_*q^b ≤ _
        linarith only [up,corr]
      _ = _ := (mul_assoc ..).symm

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

noncomputable def freeWeight (k : ℕ) (ls : List ℕ) := weight k ls/(k:ℝ)^ls.sum
theorem free_cons (k l : ℕ) (ls : List ℕ) : freeWeight k (l::ls)=((k:ℝ)/k^l)*freeWeight k ls := by
  simp only [freeWeight,weight,List.length_cons,List.sum_cons,pow_succ,pow_add,div_mul_div_comm]; ring

theorem free_active (k : ℕ) (kp : 0<k) (ls : List ℕ) : freeWeight k (active ls)=freeWeight k ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases e : l=1
    · subst l; simp [active] at ih ⊢; rw [free_cons,ih,pow_one,div_self (by exact_mod_cast kp.ne'),one_mul]
    · have eq : active (l::ls)=l::active ls := by simp [active,e]
      rw [eq,free_cons,free_cons,ih]

theorem cost_cons (l : ℕ) (ls : List ℕ) : (cost (l::ls):ℝ)=(l.choose 2:ℝ)+cost ls := by simp [cost]

theorem clumps_lower (s : Row) (U : Finset ℕ) (ls : List ℕ) (k b d : ℕ) (kp : 0<k) (bp : 0<b)
    (ku : U.card=k) (sup : s.toFinset ⊆ U) (budget : k*b+2*ls.sum ≤ 2*s.card)
    (dim : 4*d ≤ b) (cap : ∀ l∈ls,l ≤ d) :
    freeWeight k ls*Real.exp (-8*(cost ls:ℝ)/b) ≤ takeClumps U ls (fun _ => 1) s := by
  induction ls generalizing s with
  | nil => simp [takeClumps,freeWeight,weight,cost]
  | cons l ls ih =>
    let E := freeWeight k ls*Real.exp (-8*(cost ls:ℝ)/b)
    have ep : 0 ≤ E := by dsimp [E,freeWeight,weight]; positivity
    have term (x : ℕ) (_hx : x ∈ U) : prob s (List.replicate l x)*E ≤
        prob s (List.replicate l x)*takeClumps U ls (fun _ => 1) (s-Multiset.replicate l x) := by
      by_cases fit : Multiset.replicate l x ≤ s
      · apply mul_le_mul_of_nonneg_left _ (prob_nonneg ..)
        apply ih _ (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp h))))
          (by rw [Multiset.card_sub fit,Multiset.card_replicate]; simp at budget; omega)
          (fun z hz => cap z (List.mem_cons_of_mem _ hz))
      · have no : ¬(↑(List.replicate l x):Row) ≤ s := fit
        simp [prob,no]
    have avg : ((k:ℝ)/k^l)*Real.exp (-8*(l.choose 2:ℝ)/b) ≤ ∑ x ∈ U,prob s (List.replicate l x) := by
      by_cases lz : l=0
      · subst l; simp [ku]
      · exact same_average s U k b l ku kp bp (by omega) ((Nat.mul_le_mul_left 4 (cap l List.mem_cons_self)).trans dim) (by omega) sup
    have summ := sum_le_sum term
    rw [← sum_mul] at summ
    have trough := (mul_le_mul_of_nonneg_right avg ep).trans summ
    apply le_trans _ trough
    dsimp only [E]
    rw [free_cons,cost_cons,show -8*((l.choose 2:ℝ)+cost ls)/b=(-8*(l.choose 2:ℝ)/b)+(-8*(cost ls:ℝ)/b) by ring,Real.exp_add]
    exact le_of_eq (by ring)

theorem good_probability (s : Row) (U : Finset ℕ) (ls : List ℕ) (k b d : ℕ) (kp : 0<k) (bp : 0<b)
    (ku : U.card=k) (sz : s.card=k*b) (supply : ls.sum=s.card) (sup : s.toFinset ⊆ U)
    (dim : 4*d ≤ b) (many : 8*d ≤ k) (cap : ∀ l∈ls,l ≤ d) (good : cost ls ≤ 2*b*d) :
    freeWeight k ls*Real.exp (-16*(d:ℝ)) ≤ takeClumps U ls (fun _ => 1) s := by
  rw [ignore_ones U s ls sup supply.le]
  have ac := active_cost ls
  have lim : k*b+2*(active ls).sum ≤ 2*s.card := by
    rw [sz]; nlinarith only [ac.2,good,Nat.mul_le_mul_right b many]
  have h := clumps_lower s U (active ls) k b d kp bp ku sup lim dim
    (fun x hx => cap x (List.mem_filter.mp hx).1)
  rw [ac.1,free_active k kp ls] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by dsimp [freeWeight,weight]; positivity)
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by exact_mod_cast bp : (0:ℝ)<b)).mpr
  have c : (cost ls:ℝ) ≤ 2*(b:ℝ)*d := by exact_mod_cast good
  linarith only [c]

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem profile_cost (fs : List ℕ) (d : ℕ) (cap : ∀ t∈fs,t ≤ d) : (cost fs:ℝ) ≤ d*fs.sum := by
  induction fs with
  | nil => simp [cost]
  | cons t ts ih =>
    have h := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    have f : (t:ℝ) ≤ d := by exact_mod_cast cap t List.mem_cons_self
    rw [cost_cons,choose_term,List.sum_cons,Nat.cast_add]
    nlinarith only [h,mul_le_mul_of_nonneg_right f (Nat.cast_nonneg t),Nat.cast_nonneg (α:=ℝ) t,sq_nonneg (t:ℝ)]

/-- Permutation cycles provide a relative lower bound for the independent-label normalization. -/
theorem iid_lower (μ : Row) (k b d : ℕ) (kp : 0<k) (bp : 0<b) (hd : 1 ≤ d) (dim : 4*d ≤ b)
    (many : 8*d ≤ k) (sz : μ.card=k*b) (cap : ∀ x, μ.count x ≤ d) :
    iid k μ ≤ (2*Real.exp (16*(d:ℝ)))*matrixWeight μ k b := by
  let fs := sizes μ
  let ls := shapes fs
  let s : Row := ↑(tags b k)
  let U := range k
  let N := k*b
  let A := (k:ℝ)^N
  let W := weight k
  let P (u : List ℕ) := takeClumps U u (fun _ => 1) s
  let T := 2*(b:ℝ)*d
  have kp' : (0:ℝ)<k := by exact_mod_cast kp
  have bp' : (0:ℝ)<b := by exact_mod_cast bp
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have Tp : 0<T := by dsimp [T]; positivity
  have Ap : 0<A := pow_pos kp' _
  have fsN : fs.sum=N := (sizes_sum μ).trans sz
  have sN : s.card=k*b := tags_length b k
  have cap' : ∀ x∈fs,x ≤ d := sizes_cap μ d cap
  have J : tally ls P=matrixWeight μ k b := by
    rw [matrix_grouped μ k b sz]; exact (energy_shapes U s fs).symm
  have each (u : List ℕ) (hu : u ∈ ls) :
      W u ≤ (A*Real.exp (16*(d:ℝ)))*P u+(1/T)*(W u*cost u) := by
    have size := (shape_size fs u hu).trans fsN
    have w0 : 0 ≤ W u := by dsimp [W,weight]; positivity
    by_cases good : cost u ≤ 2*b*d
    · have h := good_probability s U u k b d kp bp (card_range _) sN (size.trans sN.symm) (tags_support ..) dim many
        (shape_cap fs u hu d cap') good
      change W u/(k:ℝ)^u.sum*Real.exp (-16*(d:ℝ)) ≤ P u at h
      rw [size,show -16*(d:ℝ)= -(16*(d:ℝ)) by ring,Real.exp_neg] at h
      change W u/A*(Real.exp (16*(d:ℝ)))⁻¹ ≤ P u at h
      have e := mul_le_mul_of_nonneg_left h (mul_nonneg Ap.le (Real.exp_pos (16*(d:ℝ))).le)
      have eq : (A*Real.exp (16*(d:ℝ)))*(W u/A*(Real.exp (16*(d:ℝ)))⁻¹)=W u := by field_simp
      rw [eq] at e
      exact e.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg w0 (Nat.cast_nonneg _))))
    · have overCut : T ≤ (cost u:ℝ) := by dsimp only [T]; exact_mod_cast (Nat.le_of_not_ge good)
      have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ Tp).mpr (show 1*T ≤ (cost u:ℝ) by simpa using overCut)) w0
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (mul_nonneg Ap.le (Real.exp_pos (16*(d:ℝ))).le) (take_nonneg U s u)))
      rw [mul_one] at h
      exact h.trans_eq (by ring)
  have sum := tally_mono ls each
  rw [tally_add,tally_mul,tally_mul,J] at sum
  obtain ⟨Z,Q⟩ := shape_stats k fs
  change tally ls W=normal k fs at Z
  rw [Z] at sum
  have costbd := profile_cost fs d cap'
  rw [fsN] at costbd
  have T2 : (cost fs:ℝ) ≤ ((k:ℝ)+1)*(T/2) := by
    dsimp only [T,N] at *; push_cast at costbd
    nlinarith only [costbd,mul_nonneg bp'.le dp.le]
  have z0 : 0 ≤ normal k fs := Nat.cast_nonneg _
  have av : tally ls (fun u => W u*cost u) ≤ normal k fs*(T/2) := by
    apply le_of_mul_le_mul_left (a:=((k:ℝ)+1)) _ (by positivity)
    change _ ≤ ((k:ℝ)+1)*(normal k fs*(T/2))
    rw [Q]
    nlinarith only [mul_le_mul_of_nonneg_left T2 z0]
  have hi := mul_le_mul_of_nonneg_left av (by positivity : 0 ≤ 1/T)
  have eq : (1/T)*(normal k fs*(T/2))=normal k fs/2 := by field_simp
  rw [eq] at hi
  have low : normal k fs ≤ (A*(2*Real.exp (16*(d:ℝ))))*matrixWeight μ k b := by linarith only [sum,hi]
  change normal k (sizes μ) ≤ _ at low
  rw [normal_iid μ k kp,sz] at low
  exact le_of_mul_le_mul_left (a:=A) (by linarith only [low]) Ap

end Minority.Cycles

namespace Minority.Cycles
open Minority Minority.Double Minority.General Minority.Rank OMA.S_mo_295408

theorem linear_ratio (n m d : ℕ) (lt : n < m) (big : 130+34*d ≤ n) :
    4*Real.exp (((m:ℝ)-n)*d+16*d) ≤ factRatio n m := by
  let g := m-n
  have g1 : 1 ≤ g := by dsimp [g]; omega
  have gr : (g:ℝ)=(m:ℝ)-n := Nat.cast_sub lt.le
  have ge : (1:ℝ) ≤ g := by exact_mod_cast g1
  have diag' : 4*Real.exp (17*(d:ℝ)) ≤ diag n := calc
    _ ≤ 4*(2:ℝ)^(2*(17*d)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast exp_nat_bound (17*d)
    _ = (2:ℝ)^(2*(17*d)+2) := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^(n-128) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := diag_doubling n (by omega)
  have exp' : ((m:ℝ)-n)*d+16*d ≤ g*(17*(d:ℝ)) := by rw [← gr]; nlinarith only [mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg (α:=ℝ) d)]
  apply le_trans _ (ratio_diag_pow n m (by omega) lt.le)
  change _ ≤ (diag n)^g
  apply le_trans _ (pow_le_pow_left₀ (by positivity) diag' g)
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) g1)
    (Real.exp_le_exp.mpr exp') (Real.exp_pos _).le (by positivity)

/-- The maximum color frequency may grow linearly with the shorter side, uniformly over all larger sides. -/
theorem linear_all (d n m : ℕ) (xs : List ℕ) (hd : 1 ≤ d) (large : 66+512*d ≤ n)
    (lt : n < m) (len : xs.length=n*m) (cap : ∀ x,xs.count x ≤ d) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let μ : Row := ↑xs
  have sz : μ.card=n*m := len
  have rev : μ.card=m*n := by rw [sz,Nat.mul_comm]
  have cap' (x : ℕ) : μ.count x ≤ d := by simpa [μ] using cap x
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have up := linear_transfer d m n hd lt.le (by unfold linearCut; omega) μ sz cap'
  rw [show 2*linearCut d+2-n=0 by unfold linearCut; omega,pow_zero] at up
  have lo := iid_lower μ m n d (by omega) (by omega) hd (by omega) (by omega) rev cap'
  have switch := iid_ratio μ n m d (by omega) lt.le cap'
  rw [sz,Nat.cast_mul,show (n:ℝ)*m*(((m:ℝ)-n)*d/(n*m))=((m:ℝ)-n)*d by field_simp] at switch
  have R := linear_ratio n m d lt (by omega)
  rw [Real.exp_add] at R
  have scale := (mass_bounds μ m n d rev (by omega) cap').1
  have r0 : 0 ≤ factRatio n m := by unfold factRatio; positivity
  have A0 : (0:ℝ) ≤ (arrangements μ).card := Nat.cast_nonneg _
  have J0 : 0 ≤ matrixWeight μ m n := by unfold matrixWeight; positivity
  have source : Double.mass μ n m ≤ Double.mass μ m n*factRatio n m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right scale r0)
    have h := mul_le_mul_of_nonneg_right lo (Real.exp_pos (((m:ℝ)-n)*d)).le
    have step := mul_le_mul_of_nonneg_left (switch.trans h) A0
    have rhs := mul_le_mul_of_nonneg_left R (mul_nonneg A0 J0)
    linarith only [up,step,rhs]
  have orig (a b : ℕ) : countPartitions xs a b=(racks μ a b).card := by
    unfold countPartitions; congr 1; ext q; rw [equal_iff,mem_racks]
  rw [orig,orig]
  exact transpose_relative μ n m (by omega) lt source

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

def squares (μ : Row) := ∑ x ∈ μ.toFinset,(μ.count x)^2

theorem squares_mono {μ ν : Row} (sub : μ ≤ ν) : squares μ ≤ squares ν := by
  have inc : μ.toFinset ⊆ ν.toFinset := fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hx))
  apply (sum_le_sum (s:=μ.toFinset) (fun x _ => Nat.pow_le_pow_left (Multiset.le_iff_count.mp sub x) 2)).trans (sum_le_sum_of_subset inc)

theorem cost_sq (μ : Row) : (cost (sizes μ):ℝ) ≤ (squares μ:ℝ) := by
  unfold cost sizes squares
  rw [List.map_map,Finset.sum_map_toList]
  push_cast; apply sum_le_sum; intro x _
  dsimp [Function.comp_def]; rw [choose_term]; nlinarith [sq_nonneg (μ.count x:ℝ),Nat.cast_nonneg (α:=ℝ) (μ.count x)]

theorem good_cap (ls : List ℕ) (b d : ℕ) (good : cost ls ≤ 2*b*d) (large : 128*d+16 ≤ b) :
    ∀ l∈ls,4*l ≤ b := by
  intro l hl
  have h : l.choose 2 ≤ cost ls := entry_le_sum _ _ (List.mem_map.mpr ⟨l,hl,rfl⟩)
  have ch := choose_term l
  have lo : (l.choose 2:ℝ) ≤ 2*(b:ℝ)*d := by exact_mod_cast h.trans good
  have bg : 128*(d:ℝ)+16 ≤ b := by exact_mod_cast large
  by_contra! bad
  have br : (b:ℝ) ≤ 4*(l:ℝ) := by exact_mod_cast bad.le
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  nlinarith only [ch,lo,bg,br,mul_le_mul_of_nonneg_left bg (Nat.cast_nonneg (α:=ℝ) b),
    pow_le_pow_left₀ (Nat.cast_nonneg _) br 2, mul_le_mul_of_nonneg_right br (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left (by linarith only [br,bg] : 32*(d:ℝ)+4 ≤ l) (sub_nonneg.mpr l1)]

theorem iid_ratio_sq (μ : Row) (n m : ℕ) (hn : 0<n) (nm : n ≤ m) :
    iid n μ ≤ iid m μ * Real.exp ((((m:ℝ)-n)/((n:ℝ)*m))*(squares μ:ℝ)) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have mr : (0:ℝ) < m := by exact_mod_cast hn.trans_le nm
  have gap : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast nm)
  let c := ((m:ℝ)-n)/((n:ℝ)*m)
  have c0 : 0 ≤ c := div_nonneg gap (mul_pos nr mr).le
  have term (x : ℕ) : factor n (μ.count x) ≤ factor m (μ.count x)*Real.exp (c*(μ.count x:ℝ)^2) := by
    let f := μ.count x
    have each (i : ℕ) (hi : i ∈ range f) : 1+(i:ℝ)/n ≤ (1+(i:ℝ)/m)*Real.exp (c*f) := by
      have id' : (i:ℝ) ≤ f := by exact_mod_cast (mem_range.mp hi).le
      have e := Real.add_one_le_exp (c*f)
      have dist : (i:ℝ)/n-(i:ℝ)/m ≤ c*f := by
        dsimp only [c]; field_simp
        nlinarith only [mul_le_mul_of_nonneg_left id' gap]
      have a : 0 ≤ (i:ℝ)/m := by positivity
      have cf : 0 ≤ c*(f:ℝ) := mul_nonneg c0 (Nat.cast_nonneg _)
      nlinarith only [dist,e,mul_nonneg a (by linarith : 0 ≤ Real.exp (c*f)-1)]
    have h := prod_le_prod (s:=range f) (fun i _ => by positivity : ∀ i∈range f,0 ≤ 1+(i:ℝ)/n) each
    rw [prod_mul_distrib,prod_const,card_range,← Real.exp_nat_mul] at h
    apply h.trans_eq; congr 2; ring
  have h := prod_le_prod (s:=μ.toFinset) (fun i _ => zero_le_one.trans (factor_ge n (μ.count i))) (fun i _ => term i)
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at h
  simpa only [iid,c,squares,Nat.cast_sum,Nat.cast_pow] using h

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank
theorem good_probability_sq (s : Row) (U : Finset ℕ) (ls : List ℕ) (k b d : ℕ) (kp : 0<k) (bp : 0<b)
    (ku : U.card=k) (sz : s.card=k*b) (supply : ls.sum=s.card) (sup : s.toFinset ⊆ U)
    (dim : 128*d+16 ≤ b) (many : 8*d ≤ k) (good : cost ls ≤ 2*b*d) :
    freeWeight k ls*Real.exp (-16*(d:ℝ)) ≤ takeClumps U ls (fun _ => 1) s := by
  rw [ignore_ones U s ls sup supply.le]
  have ac := active_cost ls
  have lim : k*b+2*(active ls).sum ≤ 2*s.card := by
    rw [sz]; nlinarith only [ac.2,good,Nat.mul_le_mul_right b many]
  have h := clumps_lower s U (active ls) k b (b/4) kp bp ku sup lim (by omega)
    (fun x hx => by have z := good_cap ls b d good dim x (List.mem_filter.mp hx).1; omega)
  rw [ac.1,free_active k kp ls] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by dsimp [freeWeight,weight]; positivity)
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by exact_mod_cast bp : (0:ℝ)<b)).mpr
  have c : (cost ls:ℝ) ≤ 2*(b:ℝ)*d := by exact_mod_cast good
  linarith only [c]

/-- Permutation cycles provide a relative lower bound for the independent-label normalization. -/
theorem iid_lower_sq (μ : Row) (k b d : ℕ) (kp : 0<k) (bp : 0<b) (hd : 1 ≤ d) (dim : 128*d+16 ≤ b)
    (many : 8*d ≤ k) (sz : μ.card=k*b) (cap : squares μ ≤ k*b*d) :
    iid k μ ≤ (2*Real.exp (16*(d:ℝ)))*matrixWeight μ k b := by
  let fs := sizes μ
  let ls := shapes fs
  let s : Row := ↑(tags b k)
  let U := range k
  let N := k*b
  let A := (k:ℝ)^N
  let W := weight k
  let P (u : List ℕ) := takeClumps U u (fun _ => 1) s
  let T := 2*(b:ℝ)*d
  have kp' : (0:ℝ)<k := by exact_mod_cast kp
  have bp' : (0:ℝ)<b := by exact_mod_cast bp
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have Tp : 0<T := by dsimp [T]; positivity
  have Ap : 0<A := pow_pos kp' _
  have fsN : fs.sum=N := (sizes_sum μ).trans sz
  have sN : s.card=k*b := tags_length b k
  have J : tally ls P=matrixWeight μ k b := by
    rw [matrix_grouped μ k b sz]; exact (energy_shapes U s fs).symm
  have each (u : List ℕ) (hu : u ∈ ls) :
      W u ≤ (A*Real.exp (16*(d:ℝ)))*P u+(1/T)*(W u*cost u) := by
    have size := (shape_size fs u hu).trans fsN
    have w0 : 0 ≤ W u := by dsimp [W,weight]; positivity
    by_cases good : cost u ≤ 2*b*d
    · have h := good_probability_sq s U u k b d kp bp (card_range _) sN (size.trans sN.symm) (tags_support ..) dim many good
      change W u/(k:ℝ)^u.sum*Real.exp (-16*(d:ℝ)) ≤ P u at h
      rw [size,show -16*(d:ℝ)= -(16*(d:ℝ)) by ring,Real.exp_neg] at h
      change W u/A*(Real.exp (16*(d:ℝ)))⁻¹ ≤ P u at h
      have e := mul_le_mul_of_nonneg_left h (mul_nonneg Ap.le (Real.exp_pos (16*(d:ℝ))).le)
      have eq : (A*Real.exp (16*(d:ℝ)))*(W u/A*(Real.exp (16*(d:ℝ)))⁻¹)=W u := by field_simp
      rw [eq] at e
      exact e.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg w0 (Nat.cast_nonneg _))))
    · have overCut : T ≤ (cost u:ℝ) := by dsimp only [T]; exact_mod_cast (Nat.le_of_not_ge good)
      have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ Tp).mpr (show 1*T ≤ (cost u:ℝ) by simpa using overCut)) w0
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (mul_nonneg Ap.le (Real.exp_pos (16*(d:ℝ))).le) (take_nonneg U s u)))
      rw [mul_one] at h
      exact h.trans_eq (by ring)
  have sum := tally_mono ls each
  rw [tally_add,tally_mul,tally_mul,J] at sum
  obtain ⟨Z,Q⟩ := shape_stats k fs
  change tally ls W=normal k fs at Z
  rw [Z] at sum
  have costbd : (cost fs:ℝ) ≤ d*N := (cost_sq μ).trans (by dsimp only [N]; exact_mod_cast (show squares μ ≤ d*(k*b) by nlinarith only [cap]))
  have T2 : (cost fs:ℝ) ≤ ((k:ℝ)+1)*(T/2) := by
    dsimp only [T,N] at *; push_cast at costbd
    nlinarith only [costbd,mul_nonneg bp'.le dp.le]
  have z0 : 0 ≤ normal k fs := Nat.cast_nonneg _
  have av : tally ls (fun u => W u*cost u) ≤ normal k fs*(T/2) := by
    apply le_of_mul_le_mul_left (a:=((k:ℝ)+1)) _ (by positivity)
    change _ ≤ ((k:ℝ)+1)*(normal k fs*(T/2))
    rw [Q]
    nlinarith only [mul_le_mul_of_nonneg_left T2 z0]
  have hi := mul_le_mul_of_nonneg_left av (by positivity : 0 ≤ 1/T)
  have eq : (1/T)*(normal k fs*(T/2))=normal k fs/2 := by field_simp
  rw [eq] at hi
  have low : normal k fs ≤ (A*(2*Real.exp (16*(d:ℝ))))*matrixWeight μ k b := by linarith only [sum,hi]
  change normal k (sizes μ) ≤ _ at low
  rw [normal_iid μ k kp,sz] at low
  exact le_of_mul_le_mul_left (a:=A) (by linarith only [low]) Ap

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

noncomputable def sat (k f : ℕ) : ℝ := (f:ℝ)/((k:ℝ)+f-1)

theorem sat_den (k f : ℕ) (kp : 2 ≤ k) : 0 < (k:ℝ)+f-1 := by
  have v : (2:ℝ) ≤ k := by exact_mod_cast kp
  linarith [Nat.cast_nonneg (α:=ℝ) f]

theorem sat_nonneg (k f : ℕ) (kp : 2 ≤ k) : 0 ≤ sat k f :=
  div_nonneg (Nat.cast_nonneg _) (sat_den k f kp).le

theorem sat_le_one (k f : ℕ) (kp : 2 ≤ k) : sat k f ≤ 1 := (div_le_one (sat_den k f kp)).mpr (by
  have h : (2:ℝ) ≤ k := by exact_mod_cast kp
  linarith)

theorem sat_mono (k f g : ℕ) (kp : 2 ≤ k) (fg : f ≤ g) : sat k f ≤ sat k g := by
  apply (div_le_div_iff₀ (sat_den k f kp) (sat_den k g kp)).mpr
  have h : (f:ℝ) ≤ g := by exact_mod_cast fg
  have d : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr d)]

theorem sat_small (k f : ℕ) (kp : 2 ≤ k) : sat k f ≤ (f:ℝ)/k := by
  by_cases z : f=0
  · simp [sat,z]
  · have fg : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (show 0<k by omega)) (by linarith)

theorem iid_cons (k x : ℕ) (r : Row) : iid k (x ::ₘ r)=iid k r*(1+(r.count x:ℝ)/k) := by
  let U := (x ::ₘ r).toFinset
  have inc : r.toFinset ⊆ U := fun _ h => Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp h))
  have xu : x ∈ U := Multiset.mem_toFinset.mpr (Multiset.mem_cons_self ..)
  rw [iid_support r k U inc,iid_support (x ::ₘ r) k U le_rfl]
  rw [← U.prod_erase_mul (fun a => factor k ((x ::ₘ r).count a)) xu,← U.prod_erase_mul (fun a => factor k (r.count a)) xu]
  have same : (∏ a ∈ U.erase x,factor k ((x ::ₘ r).count a))=∏ a ∈ U.erase x,factor k (r.count a) := by
    apply prod_congr rfl; intro a ha
    rw [Multiset.count_cons_of_ne (ne_of_mem_erase ha)]
  rw [same,Multiset.count_cons_self]
  simp only [factor,prod_range_succ]; ring

theorem next_tilt (s : Row) (k x : ℕ) (kp : 2 ≤ k) (hx : x∈s) :
    prob s [x]*iid k (s.erase x)=(iid k s)*((k:ℝ)/s.card)*sat k (s.count x) := by
  have r := iid_cons k x (s.erase x)
  rw [Multiset.cons_erase hx,Multiset.count_erase_self] at r
  have hr : (1:ℕ) ≤ s.count x := Multiset.count_pos.mpr hx
  rw [Nat.cast_sub hr,Nat.cast_one] at r
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have sr : (0:ℝ)<s.card := by exact_mod_cast hr.trans (Multiset.count_le_card x s)
  rw [prob_one,r]; unfold sat
  field_simp [ne_of_gt (sat_den k (s.count x) kp)]; ring

theorem tilted_word (s μ : Row) (w : List ℕ) (k b : ℕ) (kp : 2 ≤ k) (_bp : 0<b) (sub : s ≤ μ)
    (room : k*b+w.length ≤ s.card+1) :
    prob s w*iid k (s-(↑w:Row))*(b:ℝ)^w.length ≤ iid k s*value (fun x => sat k (μ.count x)) (↑w:Row) := by
  let f (x : ℕ) := sat k (μ.count x)
  have f0 (x : ℕ) : 0 ≤ f x := sat_nonneg _ _ kp
  induction w generalizing s with
  | nil => simp [value]
  | cons x w ih =>
    rw [show x::w=[x]++w by rfl,prob_append]
    have inv : s-(↑([x]++w):Row)=s.erase x-(↑w:Row) := by
      change s-({x}+(↑w:Row))=_; rw [← tsub_tsub,Multiset.sub_singleton]
    rw [inv,show s-(↑[x]:Row)=s.erase x by simp]
    change _*_ * iid k (s.erase x-(↑w:Row))*(b:ℝ)^(w.length+1) ≤ iid k s*value f (x ::ₘ (↑w:Row))
    rw [show value f (x ::ₘ (↑w:Row))=f x*value f (↑w:Row) by simp [value],pow_succ]
    by_cases hx : x∈s
    · have tail := ih (s.erase x) ((Multiset.erase_le ..).trans sub) (by rw [Multiset.card_erase_of_mem hx,Nat.pred_eq_sub_one]; simp at room; omega)
      have h : (k:ℝ)/s.card*b ≤ 1 := by
        rw [div_mul_eq_mul_div,div_le_one (by exact_mod_cast (Multiset.count_pos.mpr hx).trans_le (Multiset.count_le_card x s))]
        exact_mod_cast (show k*b ≤ s.card by simp at room; omega)
      have small : prob s [x]*iid k (s.erase x)*b ≤ iid k s*f x := by
        rw [next_tilt s k x kp hx]
        have a := mul_le_mul_of_nonneg_right h (mul_nonneg (iid_pos k s).le (sat_nonneg k (s.count x) kp))
        have c := mul_le_mul_of_nonneg_left (sat_mono k _ _ kp (Multiset.le_iff_count.mp sub x)) (iid_pos k s).le
        change _ ≤ iid k s*sat k (μ.count x)
        linarith only [a,c]
      have upper := mul_le_mul_of_nonneg_left tail (mul_nonneg (prob_nonneg s [x]) (Nat.cast_nonneg b))
      have endpt := mul_le_mul_of_nonneg_right small (value_nonneg f f0 (↑w:Row))
      linarith only [upper,endpt]
    · rw [prob_one,Multiset.count_eq_zero.mpr hx,Nat.cast_zero,zero_div,zero_mul,zero_mul,zero_mul]
      exact mul_nonneg (iid_pos k s).le (mul_nonneg (f0 _) (value_nonneg f f0 _))

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem factorial_pairing (b : ℕ) (lb : 8 ≤ b) :
    (b.factorial:ℝ)^2 ≤ (b:ℝ)^(2*b)*((9/16:ℝ)^2)^b := by
  let f (i : ℕ) : ℝ := i+1
  have F : ∏ i ∈ range b,f i=(b.factorial:ℝ) := by
    dsimp only [f]; exact_mod_cast prod_range_add_one_eq_factorial b
  have rev := prod_range_reflect f b
  have p : (b.factorial:ℝ)^2=∏ i ∈ range b,(f i*f (b-1-i)) := by rw [prod_mul_distrib,rev,F,pow_two]
  rw [p]
  have bound (i : ℕ) (hi : i ∈ range b) : f i*f (b-1-i) ≤ (b*(9/16:ℝ))^2 := by
    have j := mem_range.mp hi
    have eq : f i+f (b-1-i)=b+1 := by dsimp only [f]; exact_mod_cast (show i+1+(b-1-i+1)=b+1 by omega)
    have big : (8:ℝ) ≤ b := by exact_mod_cast lb
    have non : 0 ≤ f i+f (b-1-i) := by dsimp [f]; positivity
    have sq := pow_le_pow_left₀ non (by linarith only [eq,big] : f i+f (b-1-i) ≤ 2*(b*(9/16:ℝ))) 2
    nlinarith only [sq,sq_nonneg (f i-f (b-1-i))]
  have z := prod_le_prod (fun i _ => by dsimp [f]; positivity : ∀ i∈range b,0 ≤ f i*f (b-1-i)) bound
  rw [prod_const,card_range,mul_pow,mul_pow,← pow_mul] at z
  exact z

theorem tilt_sample (μ : Row) (k b : ℕ) (kp : 2 ≤ k) (bp : 0<b) (sz : μ.card=(k+2)*b) :
    (∑ B ∈ repeatable μ b,(arrangements (leftover μ B)).card*iid k (leftover μ B))*(b:ℝ)^(2*b) ≤
      (arrangements μ).card*iid k μ*Real.exp ((squares μ:ℝ)/(k:ℝ)^2)*(2:ℝ)^b := by
  let f (x : ℕ) := sat k (μ.count x)
  let g (x : ℕ) := f x^2/2
  let keys := μ.toFinset.toList
  let S := repeatable μ b
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have f0 (x : ℕ) : 0 ≤ f x := sat_nonneg k (μ.count x) kp
  have g0 (x : ℕ) : 0 ≤ g x := by dsimp [g]; positivity
  have small (x : ℕ) : g x ≤ 1/2 := by
    have h := pow_le_pow_left₀ (f0 x) (sat_le_one k (μ.count x) kp) 2
    dsimp only [g]; simpa using div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
  have sub : S ⊆ Rank.choices μ.count keys := by
    intro B h; rw [Rank.mem_choices,show (↑(colorWord μ.count keys):Row)=μ from color_inventory μ]
    exact (mem_options.mp (mem_filter.mp h).1).1
  have gs : 2*(keys.map g).sum ≤ (squares μ:ℝ)/(k:ℝ)^2 := by
    dsimp only [keys]; rw [Finset.sum_map_toList,mul_sum]
    unfold squares; push_cast; rw [sum_div]
    apply sum_le_sum; intro x _
    have h := pow_le_pow_left₀ (f0 x) (sat_small k (μ.count x) kp) 2
    rw [div_pow] at h; linarith only [h]
  have total : ∑ B ∈ S,value g B ≤ Real.exp ((squares μ:ℝ)/(k:ℝ)^2) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun B _ _ => value_nonneg g g0 B)).trans ((choice_exp μ.count g keys g0 small).trans (Real.exp_le_exp.mpr gs))
  have point (B : Row) (mem : B ∈ S) :
      ((arrangements (leftover μ B)).card*iid k (leftover μ B))*(b:ℝ)^(2*b) ≤
        ((arrangements μ).card*iid k μ)*value g B*(2:ℝ)^b := by
    obtain ⟨o,fit⟩ := mem_filter.mp mem
    have bc := (mem_options.mp o).2
    let w := B.toList++B.toList
    have inv : (↑w:Row)=B+B := by change (↑B.toList:Row)+(↑B.toList:Row)=_; simp
    have len : w.length=2*b := by simp [w,bc]; omega
    have h := tilted_word μ μ w k b kp bp le_rfl (by rw [len,sz]; nlinarith)
    rw [prob,inv,if_pos fit,len] at h
    change _ ≤ iid k μ*value f (B+B) at h
    have a : value f (B+B)=value f B^2 := by simp [value,pow_two]
    have v := value_scale f 2 B
    change value g B=_ at v
    rw [bc,eq_div_iff (by positivity)] at v
    rw [a,← v] at h
    have A : (0:ℝ)<(arrangements μ).card := by exact_mod_cast arr_positive μ
    dsimp only [leftover]; field_simp at h; linarith only [h]
  have H := sum_le_sum point
  rw [← sum_mul,← sum_mul,← mul_sum] at H
  apply H.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (mul_nonneg (Nat.cast_nonneg _) (iid_pos ..).le)) (by positivity)

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem exp_small : Real.exp (3/256) ≤ (33:ℝ)/32 := by
  have g := Real.add_one_le_exp (-(3/256:ℝ))
  rw [Real.exp_neg] at g
  have V := mul_le_mul_of_nonneg_right g (Real.exp_pos (3/256:ℝ)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at V
  linarith only [V]

theorem square_sample (μ : Row) (k b : ℕ) (kp : 2 ≤ k) (lb : 8 ≤ b) (sz : μ.card=(k+2)*b)
    (sq : 256*squares μ ≤ k^2*b) :
    (∑ B ∈ repeatable μ b,(arrangements (leftover μ B)).card*iid k (leftover μ B))*(b.factorial:ℝ)^2 ≤
      (arrangements μ).card*iid (k+2) μ*(2/3:ℝ)^b := by
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have br : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have A0 : (0:ℝ) ≤ (arrangements μ).card := Nat.cast_nonneg _
  let S := (∑ B ∈ repeatable μ b,(arrangements (leftover μ B)).card*iid k (leftover μ B))
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (iid_pos ..).le
  let a := (squares μ:ℝ)/(k:ℝ)^2
  let c := (((↑(k+2):ℝ)-k)/((k:ℝ)*(↑(k+2):ℝ)))*(squares μ:ℝ)
  have comp : iid k μ ≤ iid (k+2) μ*Real.exp c := iid_ratio_sq μ k (k+2) (by omega) (by omega)
  have sR : 256*(squares μ:ℝ) ≤ (k:ℝ)^2*b := by exact_mod_cast sq
  have da : a ≤ (b:ℝ)/256 := by apply (div_le_iff₀ (pow_pos kr _)).mpr; linarith only [sR]
  have dc : c ≤ 2*a := by
    dsimp only [c,a]; push_cast
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (squares μ)) kr.le]
  have ex : Real.exp c*Real.exp a ≤ (33/32:ℝ)^b := by
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (by linarith only [da,dc] : c+a ≤ b*(3/256:ℝ))).trans
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le exp_small _
  have raw := tilt_sample μ k b kp (by omega) sz
  have base := mul_le_mul_of_nonneg_left (factorial_pairing b lb) S0
  let h := ((9/16:ℝ)^2)^b
  have h0 : 0 ≤ h := by dsimp [h]; positivity
  have final := mul_le_mul_of_nonneg_right raw h0
  have ref := mul_le_mul_of_nonneg_right comp (mul_nonneg A0
    (mul_nonneg (Real.exp_pos a).le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^b) h0)))
  have final' := mul_le_mul_of_nonneg_left ex (mul_nonneg (mul_nonneg A0 (iid_pos (k+2) μ).le) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^b) h0))
  have numeric : (33/32:ℝ)^b*(2:ℝ)^b*h ≤ (2/3:ℝ)^b := by
    dsimp only [h]; rw [← mul_pow,← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have top := mul_le_mul_of_nonneg_left numeric (mul_nonneg A0 (iid_pos (k+2) μ).le)
  change S*(b:ℝ)^(2*b) ≤ (arrangements μ).card*iid k μ*Real.exp a*2^b at raw
  change S*(b:ℝ)^(2*b)*h ≤ (arrangements μ).card*iid k μ*Real.exp a*2^b*h at final
  change S*(b.factorial:ℝ)^2 ≤ S*((b:ℝ)^(2*b)*h) at base
  change S*(b.factorial:ℝ)^2 ≤ _
  linarith only [base,final,ref,final',top]

theorem poly_contract (b : ℕ) (lb : 128 ≤ b) :
    ((b:ℝ)+2)*((b:ℝ)+1)*(2*(b:ℝ)^2)*(2/3:ℝ)^b ≤ 1 := by
  have grow (t : ℕ) (big : 128 ≤ t) :
      ((t:ℝ)+3)*((t:ℝ)+2)*(2*((t:ℝ)+1)^2)*(2/3) ≤
      ((t:ℝ)+2)*((t:ℝ)+1)*(2*(t:ℝ)^2) := by
    have t0 : (128:ℝ) ≤ t := by exact_mod_cast big
    have h : ((t:ℝ)+3)*((t:ℝ)+1)*(2/3) ≤ (t:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr t0) (Nat.cast_nonneg (α:=ℝ) t),t0]
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*((t:ℝ)+2)*((t:ℝ)+1))]
  induction b,lb using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    push_cast; rw [pow_succ (2/3:ℝ) t]
    have v := mul_le_mul_of_nonneg_right (grow t ht) (by positivity : 0 ≤ (2/3:ℝ)^t)
    apply le_trans _ ih; linarith only [v]

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank
set_option maxHeartbeats 600000 in
/-- Ordered-to-unordered bound in the original scale, including possible repeated rows. -/
theorem square_step (μ : Row) (k b : ℕ) (len : μ.card=(k+2)*b) (lb : 8 ≤ b) (kp : 2 ≤ k)
    (sq : 256*squares μ ≤ k^2*b) (C : ℝ) (non : 0 ≤ C)
    (rem : ∀ B ∈ repeatable μ b, Double.mass (leftover μ B) k b ≤ ((arrangements (leftover μ B)).card*iid k (leftover μ B))*C) :
    Double.mass μ (k+2) b ≤ (arrangements μ).card *
      (matrixWeight μ (k+2) b + (iid (k+2) μ*((k:ℝ)+2)*((k:ℝ)+1)*C)*
        (2/3:ℝ)^b) := by
  let P := repeatable μ b
  let J : ℝ := ((k:ℝ)+2)*((k:ℝ)+1)*(b.factorial:ℝ)^2
  have j0 : 0 ≤ J := by unfold J; positivity
  have link : scale (k+2) b = scale k b*J := by
    unfold scale J; rw [Nat.factorial_succ (k+1),Nat.factorial_succ k,pow_add]; push_cast; ring
  have sum : ((racks μ (k+2) b).card : ℝ) ≤ (fresh μ (k+2) b).card +
      ∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ) := by exact_mod_cast repeated_step μ k b
  have lowsum : (∑ B ∈ P, ((racks (leftover μ B) k b).card:ℝ))*scale (k+2) b ≤
      (∑ B ∈ P, ((arrangements (leftover μ B)).card*iid k (leftover μ B)))*J*C := by
    rw [link]
    calc
      _ = (∑ B ∈ P, Double.mass (leftover μ B) k b)*J := by
        rw [sum_mul,sum_mul]; apply sum_congr rfl; intro B _; unfold Double.mass; ring
      _ ≤ (∑ B ∈ P, ((arrangements (leftover μ B)).card*iid k (leftover μ B))*C)*J :=
        mul_le_mul_of_nonneg_right (sum_le_sum rem) j0
      _ = _ := by rw [← sum_mul]; ring
  have sample := square_sample μ k b kp lb len sq
  have bound : (∑ B ∈ P, ((arrangements (leftover μ B)).card*iid k (leftover μ B)))*J ≤
      (arrangements μ).card*iid (k+2) μ*((k:ℝ)+2)*((k:ℝ)+1)*(2/3:ℝ)^b := by
    have h := mul_le_mul_of_nonneg_left sample (by positivity : 0 ≤ ((k:ℝ)+2)*((k:ℝ)+1))
    dsimp only [J,P]; linarith only [h]
  apply (mul_le_mul_of_nonneg_right sum (by unfold scale; positivity : (0:ℝ) ≤ scale (k+2) b)).trans
  rw [add_mul,mul_add]
  apply add_le_add (fresh_matrix μ _ b len)
  apply lowsum.trans
  apply (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ C)).trans_eq
  ring



theorem mass_basic (μ : Row) (k b : ℕ) (len : μ.card=k*b) (kb : k ≤ b) :
    Double.mass μ k b ≤ (arrangements μ).card*matrixWeight μ k b*(b:ℝ)^k := by
  have l : μ.toList.length=k*b := by simpa using len
  have e := weighted_identity μ.toList k b l
  rw [Multiset.coe_toList] at e
  have re : Double.mass μ k b = ∑ w ∈ arrangements μ,
      ((denom (inventory (cut b k w))*rowDen (inventory (cut b k w)):ℕ):ℝ) := by
    unfold Double.mass scale racks; exact_mod_cast e.symm
  rw [re,← weight_normalization μ k b len,sum_mul]
  apply sum_le_sum; intro w hw
  have pp := partitions_cut μ.toList k b l (by simpa using hw)
  obtain ⟨total,num,sz⟩ := (equal_iff ..).mp pp
  rw [Multiset.coe_toList] at total
  let q := inventory (cut b k w)
  have fit (B : Row) : q.count B ≤ b := (Multiset.count_le_card B q).trans (num.trans_le kb)
  have z := denom_cap q b fit
  rw [num] at z
  exact_mod_cast (by simpa [mul_comm] using Nat.mul_le_mul_right (rowDen q) z :
    denom q*rowDen q ≤ rowDen q*b^k)

end Minority.Cycles

namespace Minority.Cycles
open Finset Minority Minority.Double Minority.General Minority.Rank

theorem square_transfer (K k b : ℕ) (base : 128 ≤ K) (start : K ≤ k) (kb : k ≤ b)
    (μ : Row) (sz : μ.card=k*b) (sq : 256*squares μ ≤ K^2*b) :
    Double.mass μ k b ≤ (arrangements μ).card*iid k μ*(1+(b:ℝ)^(2*K+2-k)) := by
  induction k using Nat.strong_induction_on generalizing μ with
  | h k ih =>
    have kp : 0<k := by omega
    have bp : 0<b := by omega
    have br : (1:ℝ) ≤ b := by exact_mod_cast bp
    by_cases small : k < K+2
    · apply (mass_basic μ k b sz kb).trans
      apply mul_le_mul (mul_le_mul_of_nonneg_left (iid_upper μ k b kp sz) (by positivity)) _ (by positivity) (mul_nonneg (Nat.cast_nonneg _) (iid_pos k μ).le)
      have h := pow_le_pow_right₀ br (show k ≤ 2*K+2-k by omega)
      linarith only [h]
    obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
    have next : K ≤ j := by omega
    have jl : 2 ≤ j := by omega
    let B := 1+(b:ℝ)^(2*K+2-j)
    let T := (b:ℝ)^(2*K+2-(j+2))
    have rem (a : Row) (ha : a∈repeatable μ b) :
        Double.mass (leftover μ a) j b ≤ (arrangements (leftover μ a)).card*iid j (leftover μ a)*B := by
      obtain ⟨opt,fit⟩ := mem_filter.mp ha
      have len : (leftover μ a).card=j*b := by rw [leftover,Multiset.card_sub fit,Multiset.card_add,(mem_options.mp opt).2,sz,Nat.add_mul]; omega
      exact ih j (by omega) next (by omega) _ len ((Nat.mul_le_mul_left _ (squares_mono (tsub_le_self : leftover μ a ≤ μ))).trans sq)
    have S := square_step μ j b sz (by omega) jl (sq.trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_left next 2))) B (by dsimp [B]; positivity) rem
    have v := poly_contract b (by omega)
    let x := (((j:ℝ)+2)*((j:ℝ)+1))*(2/3:ℝ)^b
    have x0 : 0 ≤ x := by dsimp [x]; positivity
    have contract : x*(2*(b:ℝ)^2) ≤ 1 := by
      have sb : (j:ℝ) ≤ b := by exact_mod_cast (show j ≤ b by omega)
      have P : ((j:ℝ)+2)*((j:ℝ)+1) ≤ ((b:ℝ)+2)*((b:ℝ)+1) := by gcongr
      have f := mul_le_mul_of_nonneg_right P (by positivity : 0 ≤ (2*(b:ℝ)^2)*(2/3:ℝ)^b)
      dsimp only [x]; linarith only [v,f]
    have a := absorb_tail b K j bp
    have c : x*B ≤ T := calc
      _ ≤ x*(2*(b:ℝ)^2*T) := mul_le_mul_of_nonneg_left a x0
      _ = (x*(2*(b:ℝ)^2))*T := (mul_assoc ..).symm
      _ ≤ 1*T := mul_le_mul_of_nonneg_right contract (by dsimp [T]; positivity)
      _ = T := one_mul _
    apply S.trans
    rw [mul_assoc ((arrangements μ).card:ℝ) (iid (j+2) μ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have J := iid_upper μ (j+2) b (by omega) sz
    have r := mul_le_mul_of_nonneg_left c (iid_pos (j+2) μ).le
    dsimp only [x,T] at r; linarith only [J,r]

end Minority.Cycles

namespace Minority.Cycles
open Minority Minority.Double Minority.General Minority.Rank OMA.S_mo_295408

/-- The maximum frequency can be replaced by the mean frequency seen by a random entry. -/
theorem square_all (d n m : ℕ) (xs : List ℕ) (hd : 1 ≤ d) (big : 512+2048*d ≤ n)
    (lt : n < m) (len : xs.length=n*m) (sq : squares (↑xs:Row) ≤ n*m*d) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let μ : Row := ↑xs
  have sz : μ.card=n*m := len
  have rev : μ.card=m*n := by rw [sz,Nat.mul_comm]
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let K := (n-2)/2
  have kb : 128 ≤ K := by dsimp only [K]; omega
  have kn : K ≤ n := by dsimp only [K]; omega
  have rest : 2*K+2-n=0 := by dsimp only [K]; omega
  have nk : n ≤ 3*K := by dsimp only [K]; omega
  have kd : 768*d ≤ K := by dsimp only [K]; omega
  have cap : 256*squares μ ≤ K^2*m := by
    have p := Nat.mul_le_mul nk kd
    have u : 256*n*d ≤ K^2 := by nlinarith only [p]
    nlinarith only [Nat.mul_le_mul_right m u,sq]
  have up := square_transfer K n m kb kn lt.le μ sz cap
  rw [rest,pow_zero] at up
  have so : squares μ ≤ m*n*d := by simpa only [Nat.mul_comm n m] using sq
  have lo := iid_lower_sq μ m n d (by omega) (by omega) hd (by omega) (by omega) rev so
  have adj := iid_ratio_sq μ n m (by omega) lt.le
  have rate : (((m:ℝ)-n)/((n:ℝ)*m))*(squares μ:ℝ) ≤ ((m:ℝ)-n)*d := by
    have h : (squares μ:ℝ) ≤ (n:ℝ)*m*d := by exact_mod_cast sq
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos np mp)]
    nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (by exact_mod_cast lt.le : (n:ℝ) ≤ m))]
  have switch := adj.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (iid_pos m μ).le)
  have R := linear_ratio n m d lt (by omega)
  rw [Real.exp_add] at R
  have scale := (mass_bounds μ m n μ.card rev (by omega) (fun x => Multiset.count_le_card x μ)).1
  have r0 : 0 ≤ factRatio n m := by unfold factRatio; positivity
  have A0 : (0:ℝ) ≤ (arrangements μ).card := Nat.cast_nonneg _
  have J0 : 0 ≤ matrixWeight μ m n := by unfold matrixWeight; positivity
  have source : Double.mass μ n m ≤ Double.mass μ m n*factRatio n m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right scale r0)
    have h := mul_le_mul_of_nonneg_right lo (Real.exp_pos (((m:ℝ)-n)*d)).le
    have step := mul_le_mul_of_nonneg_left (switch.trans h) A0
    have rhs := mul_le_mul_of_nonneg_left R (mul_nonneg A0 J0)
    linarith only [up,step,rhs]
  have orig (a b : ℕ) : countPartitions xs a b=(racks μ a b).card := by
    unfold countPartitions; congr 1; ext q; rw [equal_iff,mem_racks]
  rw [orig,orig]
  exact transpose_relative μ n m (by omega) lt source

end Minority.Cycles

theorem OMA.solution : OMA.R_mo_295408_R1_H2_R2.H1 := by
  intro d n m xs hd lt len range
  rcases range with ⟨cap,large|⟨hn,far⟩⟩ | ⟨sq,large⟩ | test
  · exact Minority.Cycles.linear_all d n m xs hd large lt len cap
  · exact Minority.General.bounded_far xs n m d hn lt hd len cap far
  · exact Minority.Cycles.square_all d n m xs hd large lt len (by simpa [Minority.Cycles.squares] using sq)
  · exact Minority.General.profile_criterion xs n m len (by omega) (by simpa [Minority.Double.denom] using test)
