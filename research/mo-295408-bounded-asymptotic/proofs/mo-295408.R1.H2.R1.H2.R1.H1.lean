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

theorem OMA.solution : OMA.R_mo_295408_R1_H2_R1_H2_R1.H1 := by
  intro k b xs hb len
  refine ⟨Minority.General.profile_upper xs k b len hb,?_⟩
  have a := Minority.Double.arrange_factorial (↑xs : Minority.Row)
  have lo := Minority.Double.base_lower xs k b len
  have h := Nat.mul_le_mul_right (Minority.Double.denom (↑xs : Minority.Row)) lo
  rw [a] at h
  simpa [Minority.Double.denom] using h
