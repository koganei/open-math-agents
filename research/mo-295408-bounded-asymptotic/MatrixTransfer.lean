import OMAReductions.R_mo_295408_R1_H2_R1_H2_R1
import Mathlib

/-! A test for partitions of multisets into equal blocks, with no bound on the alphabet.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. Nate posed the question and darij grinberg connected it to Foulkes.
The statement is by @MBMMurad and the original reduction by @alexbesp18.
Counting colored arrangements and undoing the block and seat permutations bounds the
unordered count between the distinguishable count and its quotient by the color stabilizer.
This proves a factorial test and, for colors occurring at most d times, the range
2 ≤ n < m with 2 d^4 n ≤ m. -/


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

namespace Minority.General
open Finset Minority Minority.Double OMA.S_mo_295408

noncomputable def moment2 (μ : Row) : ℝ :=
  ∑ x ∈ μ.toFinset, (μ.count x:ℝ)*(μ.count x-1:ℕ)
noncomputable def moment3 (μ : Row) : ℝ :=
  ∑ x ∈ μ.toFinset, (μ.count x:ℝ)*(μ.count x-1:ℕ)*(μ.count x-2:ℕ)

/-- The five lower-order terms in Greenhill--McKay, Theorem 1.3, written
with normalized moments u=S₂/N, v=S₃/N, a=T₂/N, c=T₃/N. -/
noncomputable def correction (N u v a c : ℝ) : ℝ :=
  u*a/(2*N)+v*c/(3*N)-u*a*(u+a)/(4*N)-(u^2*c+v*a^2)/(2*N)+u^2*a^2/(2*N)

theorem correction_abs (N B D u v a c : ℝ) (pos : 0 < N) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (uB : u ≤ B) (vB : v ≤ B^2) (aD : a ≤ D) (cD : c ≤ D^2) :
    |correction N u v a c| ≤ 5*B^2*D^2/N := by
  let T := B^2*D^2
  have b0 : 0 ≤ B := by linarith
  have d0 : 0 ≤ D := by linarith
  have ub2 : u^2 ≤ B^2 := pow_le_pow_left₀ hu uB _
  have ad2 : a^2 ≤ D^2 := pow_le_pow_left₀ ha aD _
  have bb : B ≤ B^2 := by nlinarith [mul_nonneg b0 (sub_nonneg.mpr hB)]
  have dd : D ≤ D^2 := by nlinarith [mul_nonneg d0 (sub_nonneg.mpr hD)]
  have p1 : u*a ≤ T := mul_le_mul (uB.trans bb) (aD.trans dd) ha (sq_nonneg _)
  have p2 : v*c ≤ T := mul_le_mul vB cD hc (sq_nonneg _)
  have p3 : u^2*a ≤ T := mul_le_mul ub2 (aD.trans dd) ha (sq_nonneg _)
  have p4 : u*a^2 ≤ T := mul_le_mul (uB.trans bb) ad2 (sq_nonneg _) (sq_nonneg _)
  have p5 : u^2*c ≤ T := mul_le_mul ub2 cD hc (sq_nonneg _)
  have p6 : v*a^2 ≤ T := mul_le_mul vB ad2 (sq_nonneg _) (sq_nonneg _)
  have p7 : u^2*a^2 ≤ T := mul_le_mul ub2 ad2 (sq_nonneg _) (sq_nonneg _)
  have z : 0 ≤ T := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold correction
  rw [abs_le]
  constructor <;> field_simp <;>
    nlinarith only [p1,p2,p3,p4,p5,p6,p7,z,mul_nonneg hu ha,mul_nonneg hv hc,
      mul_nonneg (sq_nonneg u) ha,mul_nonneg hu (sq_nonneg a),mul_nonneg (sq_nonneg u) hc,
      mul_nonneg hv (sq_nonneg a),mul_nonneg (sq_nonneg u) (sq_nonneg a)]

theorem moment_bounds (μ : Row) (d : ℕ) (cap : ∀ x, μ.count x ≤ d) :
    moment2 μ ≤ μ.card*(d:ℝ) ∧ moment3 μ ≤ μ.card*(d:ℝ)^2 := by
  have sum' : ∑ x ∈ μ.toFinset, (μ.count x:ℝ) = μ.card := by exact_mod_cast Multiset.toFinset_sum_count_eq μ
  constructor
  · unfold moment2
    rw [← sum',sum_mul]
    apply sum_le_sum; intro x _; gcongr
    exact (Nat.sub_le _ _).trans (cap x)
  · unfold moment3
    rw [← sum',sum_mul]
    apply sum_le_sum; intro x _
    rw [mul_assoc,sq]; gcongr <;> exact (Nat.sub_le _ _).trans (cap x)

/-- The specific specialization of Greenhill--McKay 1.3 used here. The absolute constant
M in the error may depend on the fixed color and aspect-ratio bounds. -/
def SparseExpansion (d V : ℕ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℕ,
  ∀ (μ : Row) (k b : ℕ), L ≤ k → 1 ≤ b → k ≤ V*b → b ≤ V*k → μ.card=k*b →
    (∀ x, μ.count x ≤ d) → ∃ e : ℝ,
    let N := (μ.card:ℝ)
    let u := ((b-1:ℕ):ℝ)
    let v := u*((b-2:ℕ):ℝ)
    let a := moment2 μ/N
    let c := moment3 μ/N
    |e| ≤ M*((b:ℝ)*d)^3/N^2 ∧
    matrixWeight μ k b = Real.exp (u*a/2+correction N u v a c+e)

theorem expansion_to_band (d V : ℕ) (hd : 1 ≤ d) (ext : SparseExpansion d V) :
    MatrixBand d V := by
  obtain ⟨M,hM,L,hL⟩ := ext
  let E := 5*(V:ℝ)*(d:ℝ)^2+M*(V:ℝ)*(d:ℝ)^3+d
  refine ⟨E,by dsimp [E]; positivity,L+1,?_⟩
  intro μ k b hk lower upper sz cap
  have kp : 0 < k := by omega
  have bp : 0 < b := by
    by_contra! z
    have e : b=0 := by omega
    simp [e] at lower
    omega
  have Npos : 0 < (μ.card:ℝ) := by rw [sz]; positivity
  have B : (1:ℝ) ≤ b := by exact_mod_cast bp
  have D : (1:ℝ) ≤ d := by exact_mod_cast hd
  have K : (1:ℝ) ≤ k := by exact_mod_cast kp
  let u := ((b-1:ℕ):ℝ)
  let v := u*((b-2:ℕ):ℝ)
  let a := moment2 μ/(μ.card:ℝ)
  let c := moment3 μ/(μ.card:ℝ)
  have ub : u ≤ b := by unfold u; exact_mod_cast Nat.sub_le b 1
  have vb : v ≤ (b:ℝ)^2 := by
    unfold v; rw [sq]; exact mul_le_mul ub (by exact_mod_cast Nat.sub_le b 2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have a0 : 0 ≤ a := by unfold a moment2; positivity
  have c0 : 0 ≤ c := by unfold c moment3; positivity
  obtain ⟨am,cm⟩ := moment_bounds μ d cap
  have ad : a ≤ d := (div_le_iff₀ Npos).mpr (by linarith)
  have cd : c ≤ (d:ℝ)^2 := (div_le_iff₀ Npos).mpr (by linarith)
  have bound := correction_abs _ _ _ u v a c Npos B D (Nat.cast_nonneg _) (by unfold v u; positivity) a0 c0 ub vb ad cd
  obtain ⟨e,err,formula⟩ := hL μ k b (by omega) bp lower upper sz cap
  change matrixWeight μ k b=Real.exp (u*a/2+correction μ.card u v a c+e) at formula
  have den : (μ.card:ℝ)=(k:ℝ)*b := by exact_mod_cast sz
  have aspect : (b:ℝ) ≤ V*(k:ℝ) := by exact_mod_cast upper
  have upper' : (b:ℝ)/(k:ℝ) ≤ V := (div_le_iff₀ (by positivity)).mpr aspect
  have corr : |correction μ.card u v a c| ≤ 5*(V:ℝ)*(d:ℝ)^2 := by
    apply bound.trans
    calc
      _ = 5*((b:ℝ)/k)*(d:ℝ)^2 := by rw [den]; field_simp
      _ ≤ _ := by gcongr
  change |e| ≤ M*((b:ℝ)*d)^3/(μ.card:ℝ)^2 at err
  have size : (b:ℝ)/(k:ℝ)^2 ≤ V := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply aspect.trans
    gcongr; nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr K)]
  have rem : |e| ≤ M*(V:ℝ)*(d:ℝ)^3 := err.trans (calc
    _ = M*((b:ℝ)/(k:ℝ)^2)*(d:ℝ)^3 := by rw [den]; field_simp
    _ ≤ _ := by gcongr)
  have rho : a/2=density μ := by unfold a moment2 density; ring
  have ident : u*a/2=(b:ℝ)*density μ-density μ := by
    unfold u; rw [Nat.cast_sub bp,Nat.cast_one,← rho]; ring
  rw [formula,ident]
  obtain ⟨c1,c2⟩ := abs_le.mp corr
  obtain ⟨e1,e2⟩ := abs_le.mp rem
  have rd := density_bound μ d cap
  have r0 := density_nonneg μ
  constructor <;> apply Real.exp_le_exp.mpr <;> dsimp only [E] <;> linarith

theorem sparse_expansion_suffices (d : ℕ) (hd : 1 ≤ d) (h : SparseExpansion d (4*d^4)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, ∀ xs : List ℕ, xs.length=n*m →
      (∀ x, xs.count x ≤ d) → countPartitions xs n m ≤ countPartitions xs m n :=
  matrix_band_suffices d hd (expansion_to_band d _ hd h)

end Minority.General