import OMAReductions.R_mo_295408_R1_H2_R2
import Mathlib

/-! A polynomial range of Harman's weak Foulkes conjecture (Conjecture 4.4).
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. Nate posed the question and darij grinberg identified the Foulkes
connection. @MBMMurad formalized the count and @alexbesp18 split off distinct entries.
Balancing two row margins lowers the matrix count normalized by independent seats.
Sampling pairs gives a matching lower bound at bounded color frequency. Removing duplicate
blocks compares the original unordered counts in both orientations. -/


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
open Finset Minority Minority.Double Minority.General

theorem energy_ge_one (s : Row) (U : Finset ℕ) (fs : List ℕ) (sup : s.toFinset ⊆ U) (room : fs.sum ≤ s.card) :
    1 ≤ energy U fs s := by
  induction fs generalizing s with
  | nil => simp [energy,grouped]
  | cons t ts ih =>
    have rt : t ≤ s.card := by simp at room; omega
    rw [← draw_one U s t rt sup]
    change draw U t (fun _ => 1) (fun _ => 1) s ≤ draw U t within (energy U ts) s
    unfold draw; apply sum_le_sum; intro w hw
    by_cases fit : (↑w:Row) ≤ s
    · have wl := ((mem_words ..).mp hw).1
      have tail := ih (s-(↑w:Row)) (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp h)))) (by
        rw [Multiset.card_sub fit]; change _ ≤ s.card-w.length; simp at room; omega)
      have pos : 1 ≤ within w := by unfold within; exact_mod_cast denom_pos (↑w:Row)
      exact mul_le_mul (mul_le_mul_of_nonneg_left pos (prob_nonneg ..)) tail zero_le_one (mul_nonneg (prob_nonneg ..) (le_trans zero_le_one pos))
    · simp [prob,fit]

theorem lead_cap (k d : ℕ) (fs : List ℕ) (cap : ∀ t ∈ fs,t ≤ d) :
    General.lead k fs ≤ (d:ℝ)*fs.sum/k := by
  induction fs with
  | nil => simp [General.lead]
  | cons t fs ih =>
    have bound : (t.choose 2:ℝ) ≤ (d:ℝ)*t := by
      rw [choose_term]
      have h : (t:ℝ) ≤ d := by exact_mod_cast cap t List.mem_cons_self
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t),sq_nonneg (t:ℝ),Nat.cast_nonneg (α:=ℝ) t]
    have tail := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    change (t.choose 2:ℝ)/k+General.lead k fs ≤ _
    simp only [List.sum_cons,Nat.cast_add,mul_add,add_div]
    exact add_le_add (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)) tail

theorem lead_nonneg (k : ℕ) (fs : List ℕ) : 0 ≤ General.lead k fs := by
  induction fs with
  | nil => simp [General.lead]
  | cons x xs ih => exact add_nonneg (by positivity : 0 ≤ (x.choose 2:ℝ)/k) ih

noncomputable def fraction (k d : ℕ) : ℝ := 1-1/(8*(d:ℝ))-(d:ℝ)^2/k

theorem local_lower (s : Row) (U : Finset ℕ) (d t k : ℕ) (ku : U.card=k) (kp : 0<k) (hd : 1 ≤ d)
    (large : 8*d*k ≤ s.card) (room : t ≤ s.card) (td : t ≤ d) (sup : s.toFinset ⊆ U) :
    Real.exp (fraction k d*((t.choose 2:ℝ)/k)) ≤ draw U t within (fun _ => 1) s := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have dr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith
  have two : 2 ≤ s.card := by nlinarith [Nat.mul_le_mul hd kp]
  have den : (0:ℝ)<s.card := by exact_mod_cast (show 0<s.card by omega)
  have rr : (k:ℝ)/s.card ≤ 1/(8*(d:ℝ)) := (div_le_div_iff₀ den (by positivity)).mpr (by
    have e : 8*(d:ℝ)*k ≤ s.card := by exact_mod_cast large
    linarith)
  let p : ℝ := (t.choose 2:ℝ)/k
  let q := p*(1-1/(8*(d:ℝ)))
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have q0 : 0 ≤ q := mul_nonneg p0 (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
  have qp : q ≤ p := mul_le_of_le_one_right p0 (by linarith [show 0 ≤ 1/(8*(d:ℝ)) by positivity])
  have cap' : p ≤ (d:ℝ)^2/k := div_le_div_of_nonneg_right (choose_cap t d td) kr.le
  have exp := exp_quadratic q q0
  have first : Real.exp (fraction k d*p) ≤ 1+q := by
    apply (Real.exp_le_exp.mpr _).trans exp
    unfold fraction
    have qs := pow_le_pow_left₀ q0 qp 2
    dsimp [q] at *
    nlinarith only [qs,mul_le_mul_of_nonneg_right cap' p0]
  have low := block_lower s U sup t room two (by omega : 0 < U.card)
  rw [ku] at low
  have bound : q ≤ draw U t excess (fun _ => 1) s := by
    apply le_trans _ low
    dsimp [q,p]; rw [div_mul_eq_mul_div,← mul_div_assoc]
    gcongr
  have total := prob_sum s U sup t room
  have eq : draw U t within (fun _ => 1) s=1+draw U t excess (fun _ => 1) s := by
    unfold draw; simp only [mul_one]
    calc
      _ = ∑ w ∈ words U t,(prob s w+prob s w*excess w) := by
        apply sum_congr rfl; intro w _; unfold excess within; ring
      _ = _ := by rw [sum_add_distrib,total]
  rw [eq]; exact first.trans (add_le_add le_rfl bound)

theorem energy_lower (s : Row) (U : Finset ℕ) (d k : ℕ) (fs : List ℕ)
    (ku : U.card=k) (kp : 0<k) (hd : 1 ≤ d) (sz : fs.sum=s.card) (sup : s.toFinset ⊆ U) (cap : ∀ t ∈ fs,t ≤ d) :
    Real.exp (fraction k d*General.lead k fs-8*(d:ℝ)^2) ≤ energy U fs s := by
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  induction fs generalizing s with
  | nil => simp [General.lead,energy,grouped]
  | cons t ts ih =>
    by_cases small : s.card<8*d*k
    · apply le_trans _ (energy_ge_one s U _ sup sz.le)
      apply Real.exp_le_one_iff.mpr
      have L := lead_cap k d (t::ts) cap
      rw [sz] at L
      have l : (s.card:ℝ) ≤ 8*(d:ℝ)*k := by exact_mod_cast small.le
      have budget : General.lead k (t::ts) ≤ 8*(d:ℝ)^2 := L.trans ((div_le_iff₀ kr).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) d)]))
      have fr : fraction k d ≤ 1 := by unfold fraction; linarith [show 0 ≤ 1/(8*(d:ℝ)) by positivity,show 0 ≤ (d:ℝ)^2/k by positivity]
      exact sub_nonpos.mpr ((mul_le_of_le_one_left (lead_nonneg k _) fr).trans budget)
    have v := local_lower s U d t k ku kp hd (by omega) (by simp at sz; omega) (cap _ List.mem_cons_self) sup
    let B := Real.exp (fraction k d*General.lead k ts-8*(d:ℝ)^2)
    have start : Real.exp (fraction k d*General.lead k (t::ts)-8*(d:ℝ)^2)=Real.exp (fraction k d*((t.choose 2:ℝ)/k))*B := by
      unfold B; rw [← Real.exp_add]; congr 1; change fraction k d*((t.choose 2:ℝ)/k+General.lead k ts)-8*(d:ℝ)^2=fraction k d*((t.choose 2:ℝ)/k)+(fraction k d*General.lead k ts-8*(d:ℝ)^2); ring
    rw [start]
    apply (mul_le_mul_of_nonneg_right v (Real.exp_pos _).le).trans
    change draw U t within (fun _ => 1) s*B ≤ draw U t within (energy U ts) s
    rw [mul_comm,← draw_mul]
    apply draw_le _ _ _ _ (fun w => Nat.cast_nonneg _)
    intro w hw fit; simp only [mul_one]
    apply ih _ (by rw [Multiset.card_sub fit]; change ts.sum=s.card-w.length
                   have wl := ((mem_words ..).mp hw).1; simp at sz; omega)
      (fun _ h => sup (Multiset.mem_toFinset.mpr (Multiset.mem_of_le tsub_le_self (Multiset.mem_toFinset.mp h))))
      (fun x hx => cap _ (List.mem_cons_of_mem _ hx))

theorem matrix_lower (μ : Row) (k b d : ℕ) (kp : 0<k) (bp : 0<b) (hd : 1 ≤ d)
    (bk : b ≤ k) (sz : μ.card=k*b) (cap : ∀ x, μ.count x ≤ d) :
    Real.exp ((b:ℝ)*density μ-((b:ℝ)/8+(d:ℝ)^3+8*(d:ℝ)^2)) ≤ matrixWeight μ k b := by
  let s : Row := ↑(tags b k)
  have h := energy_lower s (range k) d k (sizes μ) (card_range _) kp hd ((sizes_sum _).trans (sz.trans (tags_length b k).symm))
    (tags_support ..) (sizes_cap μ d cap)
  have e : energy (range k) (sizes μ) s=matrixWeight μ k b := (matrix_grouped μ k b sz).symm
  have h' := h.trans_eq e
  rw [lead_density μ k b sz kp bp] at h'
  apply (Real.exp_le_exp.mpr _).trans h'
  have den := density_bound μ d cap
  have dr : (0:ℝ)<d := by exact_mod_cast hd
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have bden := mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α:=ℝ) b)
  have bk' : (b:ℝ) ≤ k := by exact_mod_cast bk
  have p : 1/(8*(d:ℝ))*(b*density μ) ≤ (b:ℝ)/8 := by
    rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [bden]
  have q : (d:ℝ)^2/k*(b*density μ) ≤ (d:ℝ)^3 := by
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ kr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bden (sq_nonneg (d:ℝ)),mul_le_mul_of_nonneg_right bk' (pow_nonneg dr.le 3)]
  unfold fraction; linarith only [p,q]

end Minority.Rank

namespace Minority.Rank
open Finset Minority Minority.Double Minority.General

theorem density_count_le {r s : Row} (sub : r ≤ s) :
    (∑ x ∈ r.toFinset,(r.count x:ℝ)*(r.count x-1:ℕ)) ≤
    ∑ x ∈ s.toFinset,(s.count x:ℝ)*(s.count x-1:ℕ) := by
  have le := Multiset.le_iff_count.mp sub
  have inc : r.toFinset ⊆ s.toFinset := fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hx))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity))
  apply sum_le_sum; intro x _; gcongr

theorem density_rem (μ B : Row) (k b d : ℕ) (kp : 0<k) (bp : 0<b) (sz : μ.card=(k+2)*b)
    (cap : ∀ x,μ.count x ≤ d) (mem : B ∈ repeatable μ b) :
    density (leftover μ B) ≤ density μ+2*(d:ℝ)/k := by
  obtain ⟨opt,fit⟩ := mem_filter.mp mem
  let r := leftover μ B
  have len : r.card=k*b := by dsimp only [r]; rw [leftover,Multiset.card_sub fit,Multiset.card_add,(mem_options.mp opt).2,sz,Nat.add_mul]; omega
  have bound := density_count_le (tsub_le_self : r ≤ μ)
  change (∑ x ∈ r.toFinset,(r.count x:ℝ)*(r.count x-1:ℕ)) ≤ _ at bound
  have r0 : (0:ℝ)<k := by exact_mod_cast kp
  have m0 : (0:ℝ)<b := by exact_mod_cast bp
  have link : (k:ℝ)*density r ≤ ((k:ℝ)+2)*density μ := by
    unfold density; rw [len,sz]; push_cast
    field_simp; exact bound
  change density r ≤ _
  rw [← sub_le_iff_le_add',le_div_iff₀ r0]
  have d0 := density_bound μ d cap
  nlinarith only [link,d0]

theorem relative_error (k b d : ℕ) (hd : 1 ≤ d) (large : 16*d^3+32 ≤ k) (kb : k ≤ b) (ρ : ℝ) :
    (((k:ℝ)+2)*((k:ℝ)+1)*(d:ℝ)^k*Real.exp ((b:ℝ)*(ρ+2*(d:ℝ)/k)))*
      ((((d-1:ℕ):ℝ)*d)/((k:ℝ)+1))^b ≤ Real.exp ((b:ℝ)*ρ) := by
  have kp : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have dd : d ≤ d^3 := le_self_pow₀ hd (by decide)
  have small : 2*(d:ℝ)/k ≤ 1 := (div_le_one kr).mpr (by exact_mod_cast (show 2*d ≤ k by omega))
  have e : Real.exp (2*(d:ℝ)/k) ≤ 4 := (Real.exp_le_exp.mpr small).trans (by nlinarith [Real.exp_one_lt_d9])
  let q := (((d-1:ℕ):ℝ)*d)/((k:ℝ)+1)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have P : (d:ℝ)*Real.exp (2*(d:ℝ)/k)*q ≤ 1/2 := by
    unfold q; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have c : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have hi : 16*(d:ℝ)^3+32 ≤ k := by exact_mod_cast large
    nlinarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (d:ℝ)*(((d-1:ℕ):ℝ)*d)),
      mul_le_mul_of_nonneg_right c (sq_nonneg (d:ℝ)),hi]
  have pr := pow_le_pow_left₀ (by positivity) P b
  have pol : ((k:ℝ)+2)*((k:ℝ)+1) ≤ (2:ℝ)^b := by
    have h := poly_cert k 0 (by omega)
    simp only [Nat.cast_zero,Real.exp_zero,mul_one] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) kb)
  have ds : (d:ℝ)^k ≤ (d:ℝ)^b := pow_le_pow_right₀ (by exact_mod_cast hd) kb
  rw [mul_add (b:ℝ),Real.exp_add,Real.exp_nat_mul (2*(d:ℝ)/k) b]
  change _*q^b ≤ _
  calc
    _ ≤ (((k:ℝ)+2)*((k:ℝ)+1))*((d:ℝ)*Real.exp (2*(d:ℝ)/k)*q)^b*Real.exp ((b:ℝ)*ρ) := by
      rw [mul_pow,mul_pow]
      have h := mul_le_mul_of_nonneg_right ds (by positivity : 0 ≤ ((k:ℝ)+2)*((k:ℝ)+1)*(Real.exp (2*(d:ℝ)/k))^b*Real.exp ((b:ℝ)*ρ)*q^b)
      linarith only [h]
    _ ≤ ((2:ℝ)^b*(1/2:ℝ)^b)*Real.exp ((b:ℝ)*ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul pol pr (by positivity) (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [← mul_pow]; norm_num

theorem unordered_upper (μ : Row) (k b d : ℕ) (hd : 1 ≤ d) (large : 16*d^3+32 ≤ k) (kb : k ≤ b)
    (sz : μ.card=(k+2)*b) (cap : ∀ x,μ.count x ≤ d) :
    Double.mass μ (k+2) b ≤ (arrangements μ).card*(2*Real.exp ((b:ℝ)*density μ)) := by
  have kp : 0<k := by omega
  have bp : 0<b := by omega
  let C := Real.exp ((b:ℝ)*(density μ+2*(d:ℝ)/k))
  have rem (B : Row) (mem : B ∈ repeatable μ b) : matrixWeight (leftover μ B) k b ≤ C := by
    have fit := mem_filter.mp mem
    have len : (leftover μ B).card=k*b := by rw [leftover,Multiset.card_sub fit.2,Multiset.card_add,(mem_options.mp fit.1).2,sz,Nat.add_mul]; omega
    exact (matrix_upper _ k b kp bp len).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (density_rem μ B k b d kp bp sz cap mem) (Nat.cast_nonneg b)))
  apply (repeat_mass μ k b d sz bp cap C (Real.exp_pos _).le rem).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have up := matrix_upper μ (k+2) b (by omega) bp sz
  have corr := relative_error k b d hd large kb (density μ)
  dsimp only [C]; linarith only [up,corr]

end Minority.Rank

namespace Minority.Rank
open Minority Minority.Double Minority.General OMA.S_mo_295408

theorem one_sided_density (n m d E : ℕ) (ρ : ℝ) (lt : n < m) (cap : ρ ≤ d)
    (big : 129+2*(d+E) ≤ n) :
    2*Real.exp ((m:ℝ)*ρ) ≤ Real.exp ((n:ℝ)*ρ-E)*factRatio n m := by
  let g := m-n
  have g1 : 1 ≤ g := by dsimp [g]; omega
  have cast : (g:ℝ)=(m:ℝ)-n := Nat.cast_sub lt.le
  have ge : (1:ℝ) ≤ g := by exact_mod_cast g1
  have more : 2*Real.exp ((d:ℝ)+E) ≤ diag n := calc
    _ ≤ 2*(2:ℝ)^(2*(d+E)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast exp_nat_bound (d+E)
    _ = (2:ℝ)^(2*(d+E)+1) := by rw [pow_succ,mul_comm]
    _ ≤ (2:ℝ)^(n-128) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := diag_doubling n (by omega)
  have e : (g:ℝ)*ρ+E ≤ g*((d:ℝ)+E) := by
    nlinarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg g),mul_nonneg (sub_nonneg.mpr ge) (Nat.cast_nonneg (α:=ℝ) E)]
  have gap : 2*Real.exp ((g:ℝ)*ρ+E) ≤ factRatio n m := calc
    _ ≤ (2:ℝ)^g*(Real.exp ((d:ℝ)+E))^g := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) g1)
        (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)
    _ ≤ (diag n)^g := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) more _
    _ ≤ _ := ratio_diag_pow n m (by omega) lt.le
  calc
    _ = Real.exp ((n:ℝ)*ρ-E)*(2*Real.exp ((g:ℝ)*ρ+E)) := by
      rw [mul_left_comm,← Real.exp_add]; congr 2; rw [cast]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le

/-- Uniform polynomial threshold, including the first off-diagonal rectangle. -/
theorem cubic_all (d n m : ℕ) (xs : List ℕ) (hd : 1 ≤ d) (large : 256+32*d^3 ≤ n)
    (lt : n < m) (len : xs.length=n*m) (cap : ∀ x, xs.count x ≤ d) :
    countPartitions xs n m ≤ countPartitions xs m n := by
  let μ : Row := ↑xs
  have sz : μ.card=n*m := len
  have rev : μ.card=m*n := by rw [sz,Nat.mul_comm]
  have cap' (x : ℕ) : μ.count x ≤ d := by simpa [μ] using cap x
  let k := n-2
  have kn : k+2=n := by dsimp [k]; omega
  have up := unordered_upper μ k m d hd (by dsimp [k]; omega) (by dsimp [k]; omega) (kn ▸ sz) cap'
  rw [kn] at up
  have low := matrix_lower μ m n d (by omega) (by omega) hd lt.le rev cap'
  let E := n/8+1+d^3+8*d^2
  have dd : d ≤ d^3 := le_self_pow₀ hd (by decide)
  have sq : d^2 ≤ d^3 := pow_le_pow_right₀ hd (by decide)
  have big : 129+2*(d+E) ≤ n := by dsimp [E]; omega
  have slope := one_sided_density n m d E (density μ) lt (density_bound _ d cap') big
  have ceil : (n:ℝ)/8 ≤ (n/8+1:ℕ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact_mod_cast (show n ≤ (n/8+1)*8 by omega)
  have loss : (n:ℝ)/8+(d:ℝ)^3+8*(d:ℝ)^2 ≤ E := by dsimp only [E]; push_cast at ceil ⊢; linarith
  have low' := (Real.exp_le_exp.mpr (sub_le_sub_left loss ((n:ℝ)*density μ))).trans low
  have M := (mass_bounds μ m n d rev (by omega) cap').1
  have r0 : 0 ≤ factRatio n m := by unfold factRatio; positivity
  have result := transpose_relative μ n m (by omega) lt (up.trans (calc
    _ ≤ (arrangements μ).card*(Real.exp ((n:ℝ)*density μ-E)*factRatio n m) :=
      mul_le_mul_of_nonneg_left slope (by positivity)
    _ = ((arrangements μ).card*Real.exp ((n:ℝ)*density μ-E))*factRatio n m := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left low' (by positivity)).trans M) r0))
  have orig (a b : ℕ) : countPartitions xs a b=(racks μ a b).card := by
    unfold countPartitions; congr 1; ext q; rw [equal_iff,mem_racks]
  rw [orig,orig]
  exact result

end Minority.Rank

theorem OMA.solution : OMA.R_mo_295408_R1_H2_R2.H1 := by
  intro d n m xs hd lt len cap range
  rcases range with large | ⟨hn,far⟩
  · exact Minority.Rank.cubic_all d n m xs hd large lt len cap
  · exact Minority.General.bounded_far xs n m d hn lt hd len cap far
