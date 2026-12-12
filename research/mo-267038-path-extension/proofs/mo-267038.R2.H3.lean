import OMAReductions.R_mo_267038_R2
import Mathlib

/-! The single K3,3-minus-an-edge selector preserves every precolor and fixes its own
internal filling uniquely. The proofs connect the constructed graph to the actual bit language.
Fiala supplied the NP-complete source. @grp06 supplied the earlier two-block gadget. -/
namespace PathExtension
open Finset
noncomputable section

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Finset (Edge n)

structure Tile (n : ℕ) where
  left : Fin n
  right : Fin n
  leftEnd : Fin n
  rightEnd : Fin n
deriving DecidableEq, Fintype

def leg {n} (t : Tile n) (k : Fin 3) : Edge n :=
  ![(t.left,t.right),(t.left,t.rightEnd),(t.leftEnd,t.right)] k

def valid {n} (G : Board n) (t : Tile n) := t.left≠t.leftEnd ∧ t.right≠t.rightEnd ∧ ∀ k,leg t k∈G

def tiling {n} (G : Board n) (B : Finset (Tile n)) : Prop :=
  (∀ t∈B,valid G t) ∧ ∀ e∈G, ∃! t, t∈B ∧ ∃ k,leg t k=e

def row {n} (G : Board n) (v : Fin n) := G.filter (fun e => e.1=v)
def col {n} (G : Board n) (v : Fin n) := G.filter (fun e => e.2=v)
def cubic {n} (G : Board n) := (∀ v,(row G v).card=3) ∧ ∀ v,(col G v).card=3

def latin {n} (G : Board n) (c : Edge n → Fin 3) :=
  (∀ v k, ∃! e, e∈row G v ∧ c e=k) ∧ ∀ v k, ∃! e, e∈col G v ∧ c e=k

def colored {n} (c : Edge n → Fin 3) (t : Tile n) := ∀ k,c (leg t k)=k

theorem leg_inj {n} {G : Board n} {t : Tile n} (ok : valid G t) : Function.Injective (leg t) := by
  obtain ⟨hl,hr,_⟩ := ok
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [leg,Prod.ext_iff]

theorem tile_unique {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B)
    {t s} (ht : t∈B) (hs : s∈B) {i j} (same : leg t i=leg s j) : t=s ∧ i=j := by
  have edge := (h.1 t ht).2.2 i
  have uq := h.2 _ edge
  have ts := uq.unique ⟨ht,i,rfl⟩ ⟨hs,j,same.symm⟩
  subst s
  exact ⟨rfl,leg_inj (h.1 t ht) same⟩

theorem tile_count {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B) :
    B.card*3=G.card := by
  let f (x : B × Fin 3) : G := ⟨leg x.1.val x.2,(h.1 _ x.1.prop).2.2 x.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨t,ht⟩,i⟩ ⟨⟨s,hs⟩,j⟩ same
    obtain ⟨rfl,rfl⟩ := tile_unique h ht hs (congrArg Subtype.val same)
    rfl
  have surj : Function.Surjective f := by
    rintro ⟨e,he⟩
    obtain ⟨t,⟨ht,k,eq⟩,_⟩ := h.2 e he
    exact ⟨(⟨t,ht⟩,k),Subtype.ext eq⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

theorem cubic_card {n} {G : Board n} (h : cubic G) : G.card=n*3 := by
  have count := card_eq_sum_card_fiberwise (s := G) (t := (univ : Finset (Fin n))) (f := Prod.fst) (fun _ _ => mem_univ _)
  change G.card=∑ v : Fin n,(row G v).card at count
  simpa [h.1] using count

theorem four_edges {α : Type*} [DecidableEq α] {S : Finset α} (size : S.card=3)
    {a b x y : α} (am : a∈S) (bm : b∈S) (xm : x∈S) (ym : y∈S)
    (ab : a≠b) (xy : x≠y) (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y) : False := by
  have sub : {a,b,x,y} ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have big := card_le_card sub
  simp [ab,xy,ax,ay,bx,by',size] at big

theorem centers_bij {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B) (hg : cubic G) :
    Function.Bijective (fun t : B => t.val.left) ∧ Function.Bijective (fun t : B => t.val.right) := by
  have card : Fintype.card B=Fintype.card (Fin n) := by
    have eq := (tile_count h).trans (cubic_card hg)
    simpa using (Nat.eq_of_mul_eq_mul_right (by decide : 0<3) eq)
  have diff {s t : Tile n} (hs : s∈B) (ht : t∈B) (ne : s≠t) (i j : Fin 3) :
      leg s i ≠ leg t j := fun eq => ne (tile_unique h hs ht eq).1
  have own {t : Tile n} (ht : t∈B) {i j : Fin 3} (ne : i≠j) :
      leg t i≠leg t j := fun eq => ne (leg_inj (h.1 _ ht) eq)
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,card⟩
    rintro ⟨s,hs⟩ ⟨t,ht⟩ same
    apply Subtype.ext
    by_contra ne
    change s.left=t.left at same
    have s0 : leg s 0∈row G s.left := mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
    have s1 : leg s 1∈row G s.left := mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
    have t0 : leg t 0∈row G s.left := mem_filter.mpr ⟨(h.1 _ ht).2.2 _,same.symm⟩
    have t1 : leg t 1∈row G s.left := mem_filter.mpr ⟨(h.1 _ ht).2.2 _,same.symm⟩
    exact four_edges (hg.1 _) s0 s1 t0 t1 (own hs (by decide)) (own ht (by decide))
      (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _)
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,card⟩
    rintro ⟨s,hs⟩ ⟨t,ht⟩ same
    apply Subtype.ext
    by_contra ne
    change s.right=t.right at same
    have s0 : leg s 0∈col G s.right := mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
    have s2 : leg s 2∈col G s.right := mem_filter.mpr ⟨(h.1 _ hs).2.2 _,rfl⟩
    have t0 : leg t 0∈col G s.right := mem_filter.mpr ⟨(h.1 _ ht).2.2 _,same.symm⟩
    have t2 : leg t 2∈col G s.right := mem_filter.mpr ⟨(h.1 _ ht).2.2 _,same.symm⟩
    exact four_edges (hg.2 _) s0 s2 t0 t2 (own hs (by decide)) (own ht (by decide))
      (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _) (diff hs ht ne _ _)
end
end PathExtension


namespace PathExtension
open Finset
noncomputable section

def tileColor {n} (B : Finset (Tile n)) (e : Edge n) : Fin 3 :=
  if h : ∃ k,∃ t∈B,leg t k=e then h.choose else 0

theorem tileColor_leg {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B)
    {t} (ht : t∈B) : colored (tileColor B) t := by
  intro k
  have ex : ∃ i,∃ s∈B,leg s i=leg t k := ⟨k,t,ht,rfl⟩
  rw [tileColor,dif_pos ex]
  obtain ⟨s,hs,eq⟩ := ex.choose_spec
  exact (tile_unique h hs ht eq).2

theorem unique_leg_at {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B)
    (side : Edge n → Fin n) (center : Tile n → Fin n) (j : Fin 3)
    (bij : Function.Bijective (fun t : B => center t.val)) (role : ∀ t,side (leg t j)=center t)
    (v : Fin n) : ∃! e, e∈G.filter (fun e => side e=v) ∧ tileColor B e=j := by
  obtain ⟨t,ht⟩ := bij.2 v
  refine ⟨leg t.val j,⟨mem_filter.mpr ⟨(h.1 _ t.prop).2.2 _,(role _).trans ht⟩,tileColor_leg h t.prop j⟩,?_⟩
  rintro e ⟨hm,hj⟩
  obtain ⟨eg,sv⟩ := mem_filter.mp hm
  obtain ⟨s,⟨hs,k,rfl⟩,_⟩ := h.2 e eg
  rw [tileColor_leg h hs k] at hj
  subst j
  have eq : (⟨s,hs⟩:B)=t := bij.1 ((role s).symm.trans (sv.trans ht.symm))
  exact congrArg (fun x : B => leg x.val k) eq

theorem one_fiber {α : Type} [DecidableEq α] (S : Finset α) (c : α → Fin 3) (k : Fin 3) :
    (S.filter (fun x => c x=k)).card=1 ↔ ∃! x,x∈S ∧ c x=k := by
  rw [card_eq_one]
  constructor
  · rintro ⟨a,eq⟩
    have iff (x) : x∈S ∧ c x=k ↔ x=a := by
      simpa only [mem_filter,mem_singleton] using (show x∈S.filter (fun z => c z=k) ↔ x∈({a}:Finset α) by rw [eq])
    exact ⟨a,(iff a).mpr rfl,fun x h => (iff x).mp h⟩
  · rintro ⟨a,ha,uniq⟩
    refine ⟨a,?_⟩
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨uniq x,fun e => e ▸ ha⟩

theorem third_fiber {α : Type} [DecidableEq α] (S : Finset α) (c : α → Fin 3) (size : S.card=3)
    (h0 : ∃! x,x∈S ∧ c x=0) (h12 : (∃! x,x∈S ∧ c x=1) ∨ (∃! x,x∈S ∧ c x=2))
    (k : Fin 3) : ∃! x,x∈S ∧ c x=k := by
  have count := card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Fin 3))) (f := c) (fun _ _ => mem_univ _)
  rw [size,Fin.sum_univ_three] at count
  let M (j : Fin 3) := (S.filter (fun x => c x=j)).card
  change 3=M 0+M 1+M 2 at count
  have z : M 0=1 := (one_fiber S c 0).mpr h0
  have sides : M 1=1 ∨ M 2=1 := h12.imp (one_fiber S c 1).mpr (one_fiber S c 2).mpr
  apply (one_fiber S c k).mp
  change M k=1
  fin_cases k
  · exact z
  · change M 1=1; omega
  · change M 2=1; omega

theorem color_of_tiling {n} {G : Board n} {B : Finset (Tile n)} (h : tiling G B) (hg : cubic G) :
    latin G (tileColor B) := by
  obtain ⟨left,right⟩ := centers_bij h hg
  constructor
  · intro v
    apply third_fiber _ _ (hg.1 v) (unique_leg_at h Prod.fst Tile.left 0 left (fun _ => rfl) v)
    exact Or.inl (unique_leg_at h Prod.fst Tile.left 1 left (fun _ => rfl) v)
  · intro v
    apply third_fiber _ _ (hg.2 v) (unique_leg_at h Prod.snd Tile.right 0 right (fun _ => rfl) v)
    exact Or.inr (unique_leg_at h Prod.snd Tile.right 2 right (fun _ => rfl) v)

theorem left_unique {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c)
    {e f : Edge n} (eg : e∈G) (fg : f∈G) (eq : e.1=f.1) (color : c e=c f) : e=f :=
  (hc.1 f.1 (c f)).unique ⟨mem_filter.mpr ⟨eg,eq⟩,color⟩ ⟨mem_filter.mpr ⟨fg,rfl⟩,rfl⟩

theorem right_unique {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c)
    {e f : Edge n} (eg : e∈G) (fg : f∈G) (eq : e.2=f.2) (color : c e=c f) : e=f :=
  (hc.2 f.2 (c f)).unique ⟨mem_filter.mpr ⟨eg,eq⟩,color⟩ ⟨mem_filter.mpr ⟨fg,rfl⟩,rfl⟩

theorem make_tile {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c)
    (e : Edge n) (he : e∈G) (h0 : c e=0) :
    ∃ t, valid G t ∧ colored c t ∧ leg t 0=e := by
  rcases e with ⟨b,w⟩
  obtain ⟨⟨l,r⟩,⟨hx,h1⟩,_⟩ := hc.1 b 1
  obtain ⟨lx,lb⟩ := mem_filter.mp hx
  change l=b at lb
  subst l
  obtain ⟨⟨u,v⟩,⟨hy,h2⟩,_⟩ := hc.2 w 2
  obtain ⟨uy,vw⟩ := mem_filter.mp hy
  change v=w at vw
  subst v
  refine ⟨⟨b,w,u,r⟩,⟨?_,?_,?_⟩,?_,rfl⟩
  · change b≠u
    rintro rfl
    omega
  · change w≠r
    rintro rfl
    omega
  · intro k; fin_cases k <;> assumption
  · intro k; fin_cases k <;> assumption

theorem center_determines {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c)
    {t s : Tile n} (vt : valid G t) (vs : valid G s) (ct : colored c t) (cs : colored c s)
    (middle : leg t 0=leg s 0) : t=s := by
  have l := congrArg Prod.fst middle
  have r := congrArg Prod.snd middle
  have wing1 := left_unique hc (vt.2.2 1) (vs.2.2 1) l ((ct 1).trans (cs 1).symm)
  have wing2 := right_unique hc (vt.2.2 2) (vs.2.2 2) r ((ct 2).trans (cs 2).symm)
  cases t; cases s
  simp_all [leg,Prod.ext_iff]

theorem tiles_share {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c)
    {t s : Tile n} (vt : valid G t) (vs : valid G s) (ct : colored c t) (cs : colored c s)
    {i j} (same : leg t i=leg s j) : t=s := by
  have eq := (ct i).symm.trans ((congrArg c same).trans (cs j))
  subst j
  apply center_determines hc vt vs ct cs
  fin_cases i
  · exact same
  · exact left_unique hc (vt.2.2 0) (vs.2.2 0) (show t.left=s.left from congrArg Prod.fst same) ((ct 0).trans (cs 0).symm)
  · exact right_unique hc (vt.2.2 0) (vs.2.2 0) (show t.right=s.right from congrArg Prod.snd same) ((ct 0).trans (cs 0).symm)

theorem colored_cover {n} {G : Board n} {c : Edge n → Fin 3} (hc : latin G c) (e : Edge n) (he : e∈G) :
    ∃ t,valid G t ∧ colored c t ∧ ∃ i,leg t i=e := by
  generalize h : c e = k
  fin_cases k
  · obtain ⟨t,v,col,h⟩ := make_tile hc e he h
    exact ⟨t,v,col,0,h⟩
  · obtain ⟨f,⟨mem,c0⟩,_⟩ := hc.1 e.1 0
    obtain ⟨fg,row⟩ := mem_filter.mp mem
    obtain ⟨t,v,col,eq⟩ := make_tile hc f fg c0
    exact ⟨t,v,col,1,left_unique hc (v.2.2 1) he ((congrArg Prod.fst eq).trans row) ((col 1).trans h.symm)⟩
  · obtain ⟨f,⟨mem,c0⟩,_⟩ := hc.2 e.2 0
    obtain ⟨fg,column⟩ := mem_filter.mp mem
    obtain ⟨t,v,col,eq⟩ := make_tile hc f fg c0
    exact ⟨t,v,col,2,right_unique hc (v.2.2 2) he ((congrArg Prod.snd eq).trans column) ((col 2).trans h.symm)⟩

theorem extend_iff {n} (G : Board n) (req : Finset (Tile n)) (hg : cubic G) :
    (∃ B,tiling G B ∧ req⊆B) ↔ ∃ c,latin G c ∧ ∀ t∈req,valid G t ∧ colored c t := by
  classical
  constructor
  · rintro ⟨B,h,sub⟩
    exact ⟨tileColor B,color_of_tiling h hg,fun t ht => ⟨h.1 _ (sub ht),tileColor_leg h (sub ht)⟩⟩
  · rintro ⟨c,hc,reqc⟩
    let B := univ.filter (fun t => valid G t ∧ colored c t)
    refine ⟨B,⟨fun t h => (mem_filter.mp h).2.1,?_⟩,fun t ht => mem_filter.mpr ⟨mem_univ _,reqc t ht⟩⟩
    intro e he
    obtain ⟨t,vt,ct,k,tk⟩ := colored_cover hc e he
    refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,ct⟩,k,tk⟩,?_⟩
    rintro s ⟨sm,j,sj⟩
    have sc := (mem_filter.mp sm).2
    exact tiles_share hc sc.1 vt sc.2 ct (sj.trans tk.symm)
end
end PathExtension


namespace PathExtension
open Finset
noncomputable section

def box : Board 3 := univ.erase (0,0)
def pin (c : Fin 3) : Tile 3 := ⟨c+1,c+2,c,c⟩
def standard (c : Fin 3) (e : Edge 3) := e.1+e.2+c

abbrev distinct (f : Fin 3 → Fin 3) := f 0≠f 1 ∧ f 0≠f 2 ∧ f 1≠f 2
def opposite (m : Edge 3 → Fin 3) (out : Fin 3) (i j : Fin 3) :=
  if i=0 ∧ j=0 then out else m (i,j)
abbrev legalBox (m : Edge 3 → Fin 3) (out : Fin 3) :=
  (∀ i,distinct (fun j => m (i,j))) ∧ ∀ j,distinct (fun i => opposite m out i j)

def permRow (s : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] s

theorem classify_row (f : Fin 3 → Fin 3) (distinct' : distinct f) : ∃ s,f=permRow s := by
  have all : ∀ a b c : Fin 3,a≠b → a≠c → b≠c →
      ∃ s : Fin 6,permRow s 0=a ∧ permRow s 1=b ∧ permRow s 2=c := by decide +kernel
  obtain ⟨s,ha,hb,hc⟩ := all (f 0) (f 1) (f 2) distinct'.1 distinct'.2.1 distinct'.2.2
  exact ⟨s,funext fun i => by fin_cases i <;> first | exact ha.symm | exact hb.symm | exact hc.symm⟩

def fromRows (a b c : Fin 6) (x : Edge 3) : Fin 3 := ![permRow a,permRow b,permRow c] x.1 x.2

theorem classify_box (m : Edge 3 → Fin 3) (h : ∀ i,distinct (fun j => m (i,j))) :
    ∃ a b c,m=fromRows a b c := by
  obtain ⟨a,ha⟩ := classify_row _ (h 0)
  obtain ⟨b,hb⟩ := classify_row _ (h 1)
  obtain ⟨c,hc⟩ := classify_row _ (h 2)
  refine ⟨a,b,c,?_⟩
  funext ⟨i,j⟩
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j

set_option maxHeartbeats 2000000 in
theorem two_port (m : Edge 3 → Fin 3) (out : Fin 3) (h : legalBox m out) : out=m (0,0) := by
  have finite : ∀ a b c : Fin 6, ∀ y : Fin 3,
      (∀ j,distinct (fun i => opposite (fromRows a b c) y i j)) → y=fromRows a b c (0,0) := by decide +kernel
  obtain ⟨a,b,c,rfl⟩ := classify_box m h.1
  exact finite a b c out h.2

set_option maxHeartbeats 2000000 in
theorem pin_unique (m : Edge 3 → Fin 3) (out k : Fin 3) (h : legalBox m out) (pinned : colored m (pin k)) :
    out=k ∧ m=standard k := by
  have table : ∀ a b c : Fin 6, ∀ y k : Fin 3,
      (∀ j,distinct (fun i => opposite (fromRows a b c) y i j)) →
      (∀ j,fromRows a b c (leg (pin k) j)=j) →
      y=k ∧ ∀ i j,fromRows a b c (i,j)=standard k (i,j) := by decide +kernel
  obtain ⟨a,b,c,rfl⟩ := classify_box m h.1
  obtain ⟨eq,full⟩ := table a b c out k h.2 pinned
  exact ⟨eq,funext fun ⟨i,j⟩ => full i j⟩

theorem pin_exists (k : Fin 3) :
    valid box (pin k) ∧ colored (standard k) (pin k) ∧ legalBox (standard k) k := by
  have check : ∀ k : Fin 3, (pin k).left≠(pin k).leftEnd ∧ (pin k).right≠(pin k).rightEnd ∧
      (∀ i,leg (pin k) i∈box) ∧ (∀ i,standard k (leg (pin k) i)=i) ∧ legalBox (standard k) k := by decide +kernel
  obtain ⟨hl,hr,edge,color,legal⟩ := check k
  exact ⟨⟨hl,hr,edge⟩,color,legal⟩
end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

structure Labels (n m : ℕ) where
  L : Fin n → Fin m
  R : Fin n → Fin m
  li : Function.Injective L
  ri : Function.Injective R
  apart : ∀ i j,L i≠R j

def graph {n m} (d : Labels n m) (G : Board n) : SimpleGraph (Fin m) where
  Adj u v := ∃ i j,(i,j)∈G ∧ ((u=d.L i ∧ v=d.R j) ∨ (v=d.L i ∧ u=d.R j))
  symm := ⟨by rintro _ _ ⟨i,j,ij,h⟩; exact ⟨i,j,ij,h.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,j,_,h | h⟩ <;> exact d.apart i j (h.1.symm.trans h.2)⟩

def wire {n m} (d : Labels n m) (e : Edge n) := s(d.L e.1,d.R e.2)
theorem wire_inj {n m} (d : Labels n m) : Function.Injective (wire d) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  rcases Sym2.eq_iff.mp h with h|h
  · exact Prod.ext (d.li h.1) (d.ri h.2)
  · exact (d.apart i v h.1).elim

def vertices {n m} (d : Labels n m) (t : Tile n) : Fin 4 → Fin m :=
  ![d.R t.rightEnd,d.L t.left,d.R t.right,d.L t.leftEnd]
def wires {n m} (d : Labels n m) (t : Tile n) := (univ : Finset (Fin 3)).image (fun k => wire d (leg t k))

theorem path_wires {n m} (d : Labels n m) (t : Tile n) : pathEdges (vertices d t)=wires d t := by
  ext e
  simp [pathEdges,vertices,wires,leg,Fin.exists_fin_succ,wire,Sym2.eq_swap]
  tauto

theorem leg_set_inj {n} {G : Board n} {t s : Tile n} (vt : valid G t) (vs : valid G s)
    (ht : ∀ k,∃ j,leg t k=leg s j) : t=s := by
  obtain ⟨i,hi⟩ := ht 0
  obtain ⟨j,hj⟩ := ht 1
  obtain ⟨k,hk⟩ := ht 2
  obtain ⟨tl,tr,_⟩ := vt
  obtain ⟨sl,sr,_⟩ := vs
  cases t; cases s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [leg,Prod.ext_iff]

theorem wires_inj {n m} (d : Labels n m) {G : Board n} {t s : Tile n} (vt : valid G t) (vs : valid G s)
    (eq : wires d t=wires d s) : t=s := by
  apply leg_set_inj vt vs
  intro k
  have h : wire d (leg t k)∈wires d s := eq ▸ mem_image_of_mem _ (mem_univ k)
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact ⟨j,wire_inj d hj.symm⟩

theorem from_left {n m} (d : Labels n m) {G : Board n} (i : Fin n) (v : Fin m) :
    (graph d G).Adj (d.L i) v ↔ ∃ j,(i,j)∈G ∧ v=d.R j := by
  constructor
  · rintro ⟨u,j,edge,h|h⟩
    · exact ⟨j,d.li h.1 ▸ edge,h.2⟩
    · exact (d.apart _ _ h.2).elim
  · rintro ⟨j,edge,rfl⟩
    exact ⟨i,j,edge,Or.inl ⟨rfl,rfl⟩⟩

theorem from_right {n m} (d : Labels n m) {G : Board n} (j : Fin n) (v : Fin m) :
    (graph d G).Adj (d.R j) v ↔ ∃ i,(i,j)∈G ∧ v=d.L i := by
  constructor
  · rintro ⟨i,u,edge,h|h⟩
    · exact (d.apart _ _ h.1.symm).elim
    · exact ⟨i,d.ri h.2 ▸ edge,h.1⟩
  · rintro ⟨i,edge,rfl⟩
    exact ⟨i,j,edge,Or.inr ⟨rfl,rfl⟩⟩

theorem path_valid {n m} (d : Labels n m) {G : Board n} {t : Tile n} (v : valid G t) :
    IsPath (graph d G) (vertices d t) := by
  refine ⟨?_,(from_right d _ _).mpr ⟨_,v.2.2 1,rfl⟩,(from_left d _ _).mpr ⟨_,v.2.2 0,rfl⟩,(from_right d _ _).mpr ⟨_,v.2.2 2,rfl⟩⟩
  intro i j h
  have left := d.li.ne v.1
  have right := d.ri.ne v.2.1
  fin_cases i <;> fin_cases j <;> simp_all [vertices] <;> grind [d.apart]

def backwards {m} (a : Fin 4 → Fin m) : Fin 4 → Fin m := ![a 3,a 2,a 1,a 0]

theorem reverse_wires {m} (a : Fin 4 → Fin m) : pathEdges (backwards a)=pathEdges a := by
  ext e
  simp [pathEdges,backwards,Sym2.eq_swap]
  tauto

theorem normalize_path {n m} (d : Labels n m) {G : Board n} (a : Fin 4 → Fin m)
    (ok : IsPath (graph d G) a) : ∃ t,valid G t ∧ pathEdges a=wires d t := by
  obtain ⟨inj,h01,h12,h23⟩ := ok
  obtain ⟨i,j,mid,lr|rl⟩ := h12
  · obtain ⟨v,left,e0⟩ := (from_left d i (a 0)).mp (lr.1 ▸ h01.symm)
    obtain ⟨u,right,e3⟩ := (from_right d j (a 3)).mp (lr.2 ▸ h23)
    let t : Tile n := ⟨i,j,u,v⟩
    have aeq : a=vertices d t := by funext k; fin_cases k <;> first | exact e0 | exact lr.1 | exact lr.2 | exact e3
    refine ⟨t,⟨?_,?_,?_⟩,aeq ▸ path_wires d t⟩
    · intro h; exact (by decide : (1:Fin 4)≠3) (inj (lr.1.trans ((congrArg d.L h).trans e3.symm)))
    · intro h; exact (by decide : (2:Fin 4)≠0) (inj (lr.2.trans ((congrArg d.R h).trans e0.symm)))
    · intro k; fin_cases k <;> assumption
  · obtain ⟨v,left,e3⟩ := (from_left d i (a 3)).mp (rl.1 ▸ h23)
    obtain ⟨u,right,e0⟩ := (from_right d j (a 0)).mp (rl.2 ▸ h01.symm)
    let t : Tile n := ⟨i,j,u,v⟩
    have aeq : backwards a=vertices d t := by funext k; fin_cases k <;> first | exact e3 | exact rl.1 | exact rl.2 | exact e0
    refine ⟨t,⟨?_,?_,?_⟩,(reverse_wires a).symm.trans (aeq ▸ path_wires d t)⟩
    · intro h; exact (by decide : (2:Fin 4)≠0) (inj (rl.1.trans ((congrArg d.L h).trans e0.symm)))
    · intro h; exact (by decide : (1:Fin 4)≠3) (inj (rl.2.trans ((congrArg d.R h).trans e3.symm)))
    · intro k; fin_cases k <;> assumption

theorem wire_mem_edges {n m} (d : Labels n m) {G : Board n} (e : Edge n) :
    wire d e ∈ (graph d G).edgeSet ↔ e∈G := by
  change (graph d G).Adj (d.L e.1) (d.R e.2) ↔ e∈G
  rw [from_left]
  constructor
  · rintro ⟨j,edge,eq⟩
    simpa only [←d.ri eq] using edge
  · exact fun h => ⟨_,h,rfl⟩

theorem edge_wire {n m} (d : Labels n m) {G : Board n} (e : Sym2 (Fin m)) (h : e∈(graph d G).edgeSet) :
    ∃ f∈G,wire d f=e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨i,j,edge,eq|eq⟩ := h
    · exact ⟨(i,j),edge,by dsimp only at eq; rw [eq.1,eq.2]; rfl⟩
    · exact ⟨(i,j),edge,by dsimp only at eq; rw [eq.1,eq.2]; exact Sym2.eq_swap⟩

theorem mem_wires {n m} (d : Labels n m) (t : Tile n) (e : Edge n) :
    wire d e∈wires d t ↔ ∃ k,leg t k=e := by
  simp [wires,wire_inj d |>.eq_iff]
end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

theorem valid_of_path {n m} (d : Labels n m) {G : Board n} {t : Tile n} (h : IsPath (graph d G) (vertices d t)) :
    valid G t := by
  obtain ⟨inj,h01,h12,h23⟩ := h
  have p {i j} (edge : (graph d G).Adj (d.L i) (d.R j)) : (i,j)∈G := (wire_mem_edges d _).mp edge
  refine ⟨fun e => (by decide : (1:Fin 4)≠3) (inj (show vertices d t 1=vertices d t 3 from congrArg d.L e)),
    fun e => (by decide : (2:Fin 4)≠0) (inj (show vertices d t 2=vertices d t 0 from congrArg d.R e)),?_⟩
  intro k
  fin_cases k
  · exact p h12
  · exact p h01.symm
  · exact p h23.symm

/-- Equivalence with the exact unordered-edge-set notion in the registered MathOverflow statement. -/
theorem original_tiling {n m} (d : Labels n m) (G : Board n) (xs : List (Tile n)) :
    Extends (graph d G) (xs.map (vertices d)) ↔ ∃ B,tiling G B ∧ xs.toFinset⊆B := by
  classical
  constructor
  · rintro ⟨parts,req,paths,cover⟩
    let B := (univ : Finset (Tile n)).filter (fun t => valid G t ∧ wires d t∈parts)
    refine ⟨B,⟨fun t ht => (mem_filter.mp ht).2.1,?_⟩,?_⟩
    · intro e he
      obtain ⟨P,⟨Pin,inP⟩,unique⟩ := cover (wire d e) ((wire_mem_edges d e).mpr he)
      obtain ⟨a,ha,Peq⟩ := paths P Pin
      obtain ⟨t,vt,tP⟩ := normalize_path d a ha
      have full := Peq.trans tP
      refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,full ▸ Pin⟩,(mem_wires d t e).mp (full ▸ inP)⟩,?_⟩
      rintro s ⟨sm,contains⟩
      have sc := (mem_filter.mp sm).2
      exact wires_inj d sc.1 vt ((unique _ ⟨sc.2,(mem_wires d s e).mpr contains⟩).trans full)
    · intro t ht
      have inX := List.mem_toFinset.mp ht
      have spec := req _ (List.mem_map.mpr ⟨t,inX,rfl⟩)
      exact mem_filter.mpr ⟨mem_univ _,valid_of_path d spec.1,path_wires d t ▸ spec.2⟩
  · rintro ⟨B,h,sub⟩
    refine ⟨B.image (wires d),?_,?_,?_⟩
    · intro a ha
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp ha
      have ht := sub (List.mem_toFinset.mpr mem)
      exact ⟨path_valid d (h.1 _ ht),path_wires d t ▸ mem_image_of_mem _ ht⟩
    · intro P hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      exact ⟨vertices d t,path_valid d (h.1 _ ht),(path_wires d t).symm⟩
    · intro e he
      obtain ⟨f,fg,rfl⟩ := edge_wire d e he
      obtain ⟨t,⟨ht,tm⟩,uq⟩ := h.2 f fg
      refine ⟨wires d t,⟨mem_image_of_mem _ ht,(mem_wires d t f).mpr tm⟩,?_⟩
      rintro P ⟨pm,contains⟩
      obtain ⟨s,hs,rfl⟩ := mem_image.mp pm
      exact congrArg (wires d) (uq s ⟨hs,(mem_wires d s f).mp contains⟩)

theorem original_coloring {n m} (d : Labels n m) (G : Board n) (xs : List (Tile n)) (hg : cubic G) :
    Extends (graph d G) (xs.map (vertices d)) ↔ ∃ c,latin G c ∧ ∀ t∈xs,valid G t ∧ colored c t := by
  rw [original_tiling d G xs,extend_iff G xs.toFinset hg]
  simp
end
end PathExtension


namespace PathExtension
open Finset
noncomputable section

abbrev Node {n} (M : Finset (Edge n)) := Fin n ⊕ (M × Fin 3)
abbrev Slot {n} {M : Finset (Edge n)} : Node M → Type
  | .inl _ => Fin n
  | .inr _ => Fin 3

/-- The two halves have the same tagged-vertex type; adjacency always runs from left to right. -/
def connected {n} (G M : Board n) : Node M → Node M → Prop
  | .inl i,.inl j => (i,j)∈G ∧ (i,j)∉M
  | .inl i,.inr (s,j) => i=s.val.1 ∧ j=0
  | .inr (s,i),.inl j => j=s.val.2 ∧ i=0
  | .inr (s,i),.inr (t,j) => s=t ∧ ¬(i=0 ∧ j=0)

def port {n} (M : Board n) (right : Bool) (v : Node M) : Slot v → Node M :=
  match v with
  | .inl i => fun j =>
      let e : Edge n := if right then (j,i) else (i,j)
      if h : e∈M then .inr (⟨e,h⟩,0) else .inl j
  | .inr (s,i) => fun j => if i=0 ∧ j=0 then .inl (if right then s.val.1 else s.val.2) else .inr (s,j)

def allowed {n} {M : Board n} (G : Board n) (right : Bool) (v : Node M) : Slot v → Prop :=
  match v with
  | .inl i => fun j => (if right then (j,i) else (i,j))∈G
  | .inr _ => fun _ => True

theorem port_inj {n} (M : Board n) (right : Bool) (v : Node M) : Function.Injective (port M right v) := by
  cases v with
  | inl i =>
    intro j k eq
    cases right <;> simp only [port,Bool.false_eq_true,if_false,if_true] at eq <;>
      split at eq <;> split at eq <;> simp_all
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    intro j k eq
    simp only [port] at eq
    split at eq <;> split at eq <;> simp_all

theorem port_rel {n} (G M : Board n) (sub : M⊆G) (right : Bool) (v w : Node M) :
    (if right then connected G M w v else connected G M v w) ↔
      ∃ j,allowed G right v j ∧ port M right v j=w := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      cases right <;> simp only [connected,allowed,port,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨edge,off⟩
          exact ⟨j,edge,by simp [off]⟩
        · rintro ⟨k,edge,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨edge,by assumption⟩
    | inr pair =>
      obtain ⟨⟨⟨u,z⟩,mem⟩,k⟩ := pair
      cases right <;> simp only [connected,allowed,port,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,sub mem,by simp [mem]⟩
        · rintro ⟨j,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,rfl⟩
          · contradiction
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    cases w with
    | inl j =>
      cases right <;> simp only [connected,allowed,port,Bool.false_eq_true,if_false,if_true,true_and]
      all_goals
        constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨0,by simp⟩
        · rintro ⟨k,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,by tauto⟩
          · contradiction
    | inr pair =>
      obtain ⟨t,j⟩ := pair
      cases right <;> simp only [connected,allowed,port,Bool.false_eq_true,if_false,if_true,true_and]
      all_goals
        constructor
        · rintro ⟨rfl,off⟩
          exact ⟨j,by simp_all [and_comm]⟩
        · rintro ⟨k,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨rfl,by tauto⟩

def onceOn {α : Type} (ok : α → Prop) (c : α → Fin 3) := ∀ k,∃! x,ok x ∧ c x=k

theorem once_transport {α β : Type} (f : α → β) (inj : Function.Injective f) (ok : α → Prop)
    (ok' : β → Prop) (rel : ∀ y,ok' y ↔ ∃ x,ok x ∧ f x=y) (c : β → Fin 3) :
    onceOn ok' c ↔ onceOn ok (fun i => c (f i)) := by
  constructor
  · intro h k
    obtain ⟨y,⟨good,hy⟩,uq⟩ := h k
    obtain ⟨i,oi,rfl⟩ := (rel y).mp good
    exact ⟨i,⟨oi,hy⟩,fun j hj => inj (uq _ ⟨(rel _).mpr ⟨j,hj.1,rfl⟩,hj.2⟩)⟩
  · intro h k
    obtain ⟨i,⟨oi,ci⟩,uq⟩ := h k
    refine ⟨f i,⟨(rel _).mpr ⟨i,oi,rfl⟩,ci⟩,?_⟩
    rintro y ⟨oy,cy⟩
    obtain ⟨j,oj,rfl⟩ := (rel y).mp oy
    exact congrArg f (uq _ ⟨oj,cy⟩)

def legalPaint {α : Type} (R : α → α → Prop) (c : α → α → Fin 3) :=
  (∀ v,onceOn (R v) (c v)) ∧ ∀ v,onceOn (fun w => R w v) (fun w => c w v)

theorem slots_legal {n} (G M : Board n) (sub : M⊆G) (c : Node M → Node M → Fin 3) :
    legalPaint (connected G M) c ↔
      (∀ v,onceOn (allowed G false v) (fun j => c v (port M false v j))) ∧
      (∀ v,onceOn (allowed G true v) (fun i => c (port M true v i) v)) := by
  apply and_congr <;> apply forall_congr' <;> intro v
  · exact once_transport _ (port_inj M false v) _ _ (port_rel G M sub false v) _
  · exact once_transport _ (port_inj M true v) _ _ (port_rel G M sub true v) _
end
end PathExtension


namespace PathExtension
open Finset
noncomputable section

theorem perm3_iff (f : Fin 3 → Fin 3) : onceOn (fun _ => True) f ↔ distinct f := by
  constructor
  · intro h
    have inj : Function.Injective f := fun i j eq => (h (f j)).unique ⟨trivial,eq⟩ ⟨trivial,rfl⟩
    exact ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩
  · intro h
    obtain ⟨s,rfl⟩ := classify_row f h
    have tab : ∀ s : Fin 6,∀ k : Fin 3,∃! i,permRow s i=k := by unfold ExistsUnique; decide +kernel
    simpa [onceOn] using tab s

def localFace {n} {M : Board n} (c : Node M → Node M → Fin 3) (s : M) (e : Edge 3) :=
  c (.inr (s,e.1)) (port M false (.inr (s,e.1)) e.2)

def externalColor {n} {M : Board n} (c : Node M → Node M → Fin 3) (s : M) :=
  c (.inl s.val.1) (.inr (s,0))

theorem face_column {n} {M : Board n} (c : Node M → Node M → Fin 3) (s : M) (i j : Fin 3) :
    opposite (localFace c s) (externalColor c s) i j=c (port M true (.inr (s,j)) i) (.inr (s,j)) := by
  by_cases h : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · have rh : ¬(j=0 ∧ i=0) := by tauto
    simp [opposite,localFace,port,h,rh]

theorem face_legal {n} {G M : Board n} (sub : M⊆G) {c : Node M → Node M → Fin 3}
    (law : legalPaint (connected G M) c) (s : M) : legalBox (localFace c s) (externalColor c s) := by
  have slots := (slots_legal G M sub c).mp law
  refine ⟨fun i => (perm3_iff _).mp (slots.1 (.inr (s,i))),?_⟩
  intro j
  simp only [face_column]
  exact (perm3_iff _).mp (slots.2 (.inr (s,j)))

def readOriginal {n} {M : Board n} (c : Node M → Node M → Fin 3) (e : Edge n) :=
  c (.inl e.1) (port M false (.inl e.1) e.2)

theorem read_right {n} {G M : Board n} (sub : M⊆G) {c : Node M → Node M → Fin 3}
    (law : legalPaint (connected G M) c) (i j : Fin n) :
    readOriginal c (i,j)=c (port M true (.inl j) i) (.inl j) := by
  by_cases h : (i,j)∈M
  · have eq := two_port _ _ (face_legal sub law (⟨(i,j),h⟩:M))
    simpa [readOriginal,port,h,externalColor,localFace] using eq
  · simp [readOriginal,port,h]

theorem base_legal {n} (G : Board n) (c : Edge n → Fin 3) :
    latin G c ↔ legalPaint (fun i j => (i,j)∈G) (fun i j => c (i,j)) := by
  constructor
  · rintro ⟨rowLaw,colLaw⟩
    constructor
    · intro i k
      obtain ⟨⟨u,j⟩,⟨ok,col⟩,uq⟩ := rowLaw i k
      obtain ⟨mem,eq⟩ := mem_filter.mp ok
      change u=i at eq
      subst u
      exact ⟨j,⟨mem,col⟩,fun z hz => congrArg Prod.snd (uq (i,z) ⟨mem_filter.mpr ⟨hz.1,rfl⟩,hz.2⟩)⟩
    · intro j k
      obtain ⟨⟨i,v⟩,⟨ok,col⟩,uq⟩ := colLaw j k
      obtain ⟨mem,eq⟩ := mem_filter.mp ok
      change v=j at eq
      subst v
      exact ⟨i,⟨mem,col⟩,fun z hz => congrArg Prod.fst (uq (z,j) ⟨mem_filter.mpr ⟨hz.1,rfl⟩,hz.2⟩)⟩
  · rintro ⟨rowLaw,colLaw⟩
    constructor
    · intro i k
      obtain ⟨j,⟨mem,col⟩,uq⟩ := rowLaw i k
      refine ⟨(i,j),⟨mem_filter.mpr ⟨mem,rfl⟩,col⟩,?_⟩
      rintro ⟨u,v⟩ ⟨hm,cv⟩
      obtain ⟨edge,iv⟩ := mem_filter.mp hm
      change u=i at iv
      subst u
      exact Prod.ext rfl (uq v ⟨edge,cv⟩)
    · intro j k
      obtain ⟨i,⟨mem,col⟩,uq⟩ := colLaw j k
      refine ⟨(i,j),⟨mem_filter.mpr ⟨mem,rfl⟩,col⟩,?_⟩
      rintro ⟨u,v⟩ ⟨hm,cu⟩
      obtain ⟨edge,iv⟩ := mem_filter.mp hm
      change v=j at iv
      subst v
      exact Prod.ext (uq u ⟨edge,cu⟩) rfl

theorem read_legal {n} {G M : Board n} (sub : M⊆G) {c : Node M → Node M → Fin 3}
    (law : legalPaint (connected G M) c) : latin G (readOriginal c) := by
  have slots := (slots_legal G M sub c).mp law
  apply (base_legal ..).mpr
  constructor
  · intro i; exact slots.1 (.inl i)
  · intro j
    simp only [read_right sub law]
    exact slots.2 (.inl j)

def paint {n} (M : Board n) (c : Edge n → Fin 3) : Node M → Node M → Fin 3
  | .inl i,.inl j => c (i,j)
  | .inl _,.inr (s,_) => c s.val
  | .inr (s,_),.inl _ => c s.val
  | .inr (s,i),.inr (_,j) => standard (c s.val) (i,j)

theorem paint_old {n} (M : Board n) (c : Edge n → Fin 3) (i j : Fin n) :
    readOriginal (paint M c) (i,j)=c (i,j) ∧ paint M c (port M true (.inl j) i) (.inl j)=c (i,j) := by
  by_cases h : (i,j)∈M <;> simp [readOriginal,paint,port,h]

theorem paint_face {n} (M : Board n) (c : Edge n → Fin 3) (s : M) :
    localFace (paint M c) s=standard (c s.val) := by
  funext ⟨i,j⟩
  by_cases h : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := h
    simp [standard,localFace,paint,port]
  · simp [localFace,paint,port,h]

theorem paint_legal {n} {G M : Board n} (sub : M⊆G) {c : Edge n → Fin 3} (hc : latin G c) :
    legalPaint (connected G M) (paint M c) := by
  have old := (base_legal G c).mp hc
  apply (slots_legal G M sub _).mpr
  constructor
  · rintro (i|⟨s,i⟩)
    · change onceOn _ (fun j => readOriginal (paint M c) (i,j))
      simp only [(paint_old M c ..).1]
      exact old.1 i
    · change onceOn (fun _ => True) (fun j => localFace (paint M c) s (i,j))
      rw [paint_face,perm3_iff]
      exact (pin_exists (c s.val)).2.2.1 i
  · rintro (j|⟨s,j⟩)
    · simp only [(paint_old M c ..).2]
      exact old.2 j
    · simp only [←face_column,paint_face]
      exact (perm3_iff _).mpr ((pin_exists (c s.val)).2.2.2 j)

def physicallyPinned {n} {M : Board n} (c : Node M → Node M → Fin 3) (s : M) (k : Fin 3) :=
  ∀ i, c (.inr (s,(leg (pin k) i).1)) (.inr (s,(leg (pin k) i).2))=i

theorem pinned_iff {n} {M : Board n} (c : Node M → Node M → Fin 3) (s : M) (k : Fin 3) :
    physicallyPinned c s k ↔ colored (localFace c s) (pin k) := by
  apply forall_congr' fun i => ?_
  have allowed := (pin_exists k).1.2.2 i
  have off : ¬((leg (pin k) i).1=0 ∧ (leg (pin k) i).2=0) := by
    rintro ⟨h1,h2⟩
    exact (mem_erase.mp allowed).1 (Prod.ext h1 h2)
  simp [localFace,port,off]

theorem graft_equivalence {n} (G M : Board n) (sub : M⊆G) (wanted : M → Fin 3) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
    ∃ C,legalPaint (connected G M) C ∧ ∀ s : M,physicallyPinned C s (wanted s) := by
  constructor
  · rintro ⟨c,hc,pre⟩
    refine ⟨paint M c,paint_legal sub hc,fun s => (pinned_iff ..).mpr ?_⟩
    rw [paint_face,pre]
    exact (pin_exists (wanted s)).2.1
  · rintro ⟨C,legal,pins⟩
    refine ⟨readOriginal C,read_legal sub legal,?_⟩
    intro s
    have unique := pin_unique _ _ _ (face_legal sub legal s) ((pinned_iff ..).mp (pins s))
    obtain ⟨⟨i,j⟩,mem⟩ := s
    simpa [readOriginal,port,mem,externalColor] using unique.1
end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

def indexed {α : Type} {N} (f : α ≃ Fin N) (R : α → α → Prop) : Board N := by
  classical exact univ.filter (fun e => R (f.symm e.1) (f.symm e.2))

@[simp] theorem indexed_mem {α : Type} {N} (f : α ≃ Fin N) (R : α → α → Prop) (u v : Fin N) :
    (u,v) ∈ indexed f R ↔ R (f.symm u) (f.symm v) := by classical simp [indexed]

theorem once_equiv {α β : Type} (f : α ≃ β) (ok : β → Prop) (c : β → Fin 3) :
    onceOn ok c ↔ onceOn (fun i => ok (f i)) (fun i => c (f i)) :=
  once_transport f f.injective _ _ (fun y => ⟨fun h => ⟨f.symm y,by simpa using h,by simp⟩,
    fun ⟨x,h,eq⟩ => eq ▸ h⟩) _

theorem indexed_latin {α : Type} {N} (f : α ≃ Fin N) (R : α → α → Prop) (c : Edge N → Fin 3) :
    latin (indexed f R) c ↔ legalPaint R (fun i j => c (f i,f j)) := by
  rw [base_legal]
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro i
      simpa using (once_equiv f _ _).mp (left (f i))
    · intro j
      simpa using (once_equiv f _ _).mp (right (f j))
  · rintro ⟨left,right⟩
    constructor
    · intro i
      apply (once_equiv f _ _).mpr
      simpa using left (f.symm i)
    · intro j
      apply (once_equiv f _ _).mpr
      simpa using right (f.symm j)

def sideSet {n} (G : Board n) (right : Bool) (v : Fin n) := if right then col G v else row G v

def direction {n} (right : Bool) (v w : Fin n) : Edge n := if right then (w,v) else (v,w)

theorem side_card {n} (G : Board n) (right : Bool) (v : Fin n) :
    (sideSet G right v).card=((univ : Finset (Fin n)).filter (fun w => direction right v w∈G)).card := by
  classical
  symm
  apply card_bij (fun w _ => direction right v w)
  · intro w hw
    cases right <;> exact mem_filter.mpr ⟨(mem_filter.mp hw).2,rfl⟩
  · intro u _ w _ eq
    cases right
    · exact congrArg Prod.snd eq
    · exact congrArg Prod.fst eq
  · rintro ⟨i,j⟩ h
    cases right with
    | false =>
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      change i=v at eq
      subst i
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
    | true =>
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      change j=v at eq
      subst j
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩

instance slotFintype {n} {M : Board n} (v : Node M) : Fintype (Slot v) :=
  match v with
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr _ => inferInstanceAs (Fintype (Fin 3))

theorem index_size {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Node M ≃ Fin N)
    (right : Bool) (v : Node M) : (sideSet (indexed f (connected G M)) right (f v)).card=3 := by
  classical
  rw [side_card]
  let S := (univ : Finset (Fin N)).filter (fun w => direction right (f v) w∈indexed f (connected G M))
  let T := (univ : Finset (Slot v)).filter (allowed G right v)
  have edge (w : Fin N) : w∈S ↔ ∃ k,allowed G right v k ∧ f (port M right v k)=w := by
    have h := port_rel G M sub right v (f.symm w)
    cases right <;> simpa [S,direction,←f.eq_symm_apply] using h
  have sizes : T.card=S.card := by
    apply card_bij (fun k _ => f (port M right v k))
    · intro k hk
      exact (edge _).mpr ⟨k,(mem_filter.mp hk).2,rfl⟩
    · exact fun i _ j _ eq => port_inj M right v (f.injective eq)
    · intro w hw
      obtain ⟨k,hk,eq⟩ := (edge w).mp hw
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,eq⟩
  change S.card=3
  rw [←sizes]
  cases v with
  | inl i =>
    cases right
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction false i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G false i).symm.trans (hg.1 i)
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction true i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G true i).symm.trans (hg.2 i)
  | inr p =>
    calc
      T.card = (univ : Finset (Fin 3)).card := by
        congr 1
        ext w
        exact ⟨fun _ => mem_univ _,fun _ => mem_filter.mpr ⟨mem_univ _,trivial⟩⟩
      _ = _ := Fintype.card_fin 3

theorem graft_cubic {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Node M ≃ Fin N) :
    cubic (indexed f (connected G M)) := by
  constructor
  · intro v; simpa [sideSet] using index_size G M sub hg f false (f.symm v)
  · intro v; simpa [sideSet] using index_size G M sub hg f true (f.symm v)

def markTile {n N} {M : Board n} (f : Node M ≃ Fin N) (s : M) (k : Fin 3) : Tile N :=
  ⟨f (.inr (s,(pin k).left)),f (.inr (s,(pin k).right)),f (.inr (s,(pin k).leftEnd)),f (.inr (s,(pin k).rightEnd))⟩

theorem mark_leg {n N} {M : Board n} (f : Node M ≃ Fin N) (s : M) (k i : Fin 3) :
    leg (markTile f s k) i=(f (.inr (s,(leg (pin k) i).1)),f (.inr (s,(leg (pin k) i).2))) := by fin_cases i <;> rfl

theorem mark_good {n N} (G M : Board n) (f : Node M ≃ Fin N) (s : M) (k : Fin 3) :
    valid (indexed f (connected G M)) (markTile f s k) := by
  obtain ⟨left,right,edges⟩ := (pin_exists k).1
  refine ⟨fun e => left (by simpa [markTile] using f.injective e),
    fun e => right (by simpa [markTile] using f.injective e),?_⟩
  intro i
  have off := (mem_erase.mp (edges i)).1
  rw [mark_leg,indexed_mem]
  simp only [Equiv.symm_apply_apply,connected,true_and]
  exact fun h => off (Prod.ext h.1 h.2)

def prescribed {n N} {M : Board n} (f : Node M ≃ Fin N) (wanted : M → Fin 3) :=
  (univ : Finset M).toList.map (fun s => markTile f s (wanted s))

/-- Correctness of the complete graph construction against the project's actual path language. -/
theorem graft_extends {n N m} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3)
    (f : Node M ≃ Fin N) (d : Labels N m) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
      Extends (graph d (indexed f (connected G M))) ((prescribed f wanted).map (vertices d)) := by
  rw [graft_equivalence G M sub wanted,original_coloring d _ _ (graft_cubic G M sub hg f)]
  constructor
  · rintro ⟨C,hc,pins⟩
    let c (e : Edge N) := C (f.symm e.1) (f.symm e.2)
    refine ⟨c,(indexed_latin f _ c).mpr (by simpa [c] using hc),?_⟩
    intro t ht
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    refine ⟨mark_good ..,?_⟩
    intro i
    simpa [c,mark_leg] using pins s i
  · rintro ⟨c,hc,pins⟩
    refine ⟨_,(indexed_latin f _ c).mp hc,?_⟩
    intro s i
    have mem : markTile f s (wanted s)∈prescribed f wanted := List.mem_map.mpr ⟨s,by simp,rfl⟩
    simpa only [mark_leg] using (pins _ mem).2 i
end
end PathExtension


namespace PathExtension
open OMA.S_mo_267038
noncomputable section

def matrix {n} (G : SimpleGraph (Fin n)) : List Bool := by
  classical exact (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)
def bitLabel {n} (v : Fin n) := (List.finRange n).map fun w => decide (w=v)
def bitPath {n} (a : Fin 4 → Fin n) := (List.finRange 4).flatMap fun i => bitLabel (a i)

theorem dissect {n} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) :
    encode G paths=List.replicate n true++false::(matrix G++paths.flatMap bitPath) := by
  classical
  simp only [encode,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem prefix_free (n m : ℕ) (a b : List Bool)
    (eq : List.replicate n true++false::a=List.replicate m true++false::b) : n=m ∧ a=b := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at eq
    | succ m =>
      obtain ⟨rfl,rfl⟩ := ih m (by simpa [List.replicate_succ] using eq)
      exact ⟨rfl,rfl⟩

theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : ℕ) (size : ∀ x,(f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,size,Nat.succ_mul,Nat.add_comm]

theorem flat_compare {α β : Type} (xs : List α) (f g : α → List β) (size : ∀ x,(f x).length=(g x).length)
    (eq : xs.flatMap f=xs.flatMap g) : ∀ x∈xs,f x=g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.append_inj eq (size a)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact first
    · exact ih tail x hx

theorem matrix_length {n} (G : SimpleGraph (Fin n)) : (matrix G).length=n*n := by
  classical unfold matrix
  rw [flat_length _ _ n (by simp),List.length_finRange]

theorem matrix_inj {n} : Function.Injective (matrix (n := n)) := by
  classical
  intro G H eq
  ext i j
  have rows := flat_compare (List.finRange n) _ _ (by simp) eq i (by simp)
  have same := (List.map_inj_left.mp rows) j (by simp)
  change decide (G.Adj i j)=decide (H.Adj i j) at same
  simpa using same

theorem label_inj {n} : Function.Injective (bitLabel (n := n)) := by
  intro x y eq
  have h := (List.map_inj_left.mp eq) x (by simp)
  simpa using h

theorem path_size {n} (a : Fin 4 → Fin n) : (bitPath a).length=4*n := by
  unfold bitPath
  rw [flat_length _ _ n (by simp [bitLabel]),List.length_finRange]

theorem bitpath_inj {n} : Function.Injective (bitPath (n := n)) := by
  intro a b eq
  funext i
  exact label_inj (flat_compare (List.finRange 4) _ _ (by simp [bitLabel]) eq i (by simp))

theorem flat_inj {α β : Type} (f : α → List β) (hf : Function.Injective f) (k : ℕ)
    (pos : 0<k) (sz : ∀ a,(f a).length=k) : Function.Injective (fun xs : List α => xs.flatMap f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    have lens := congrArg List.length eq
    simp only [List.flatMap_nil,List.length_nil,flat_length ys f k sz] at lens
    have yl : ys.length=0 := by rcases Nat.mul_eq_zero.mp lens.symm with h|h <;> omega
    simpa using (List.length_eq_zero_iff.mp yl).symm
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) eq
    · have lens := congrArg List.length eq
      simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,sz] at lens
      omega
    · obtain ⟨first,tail⟩ := List.append_inj eq ((sz x).trans (sz y).symm)
      rw [hf first,ih tail]

theorem same_code {n} (G H : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n))
    (eq : encode G xs=encode H ys) : G=H ∧ xs=ys := by
  rw [dissect,dissect] at eq
  have payload := (prefix_free n n _ _ eq).2
  obtain ⟨gm,pm⟩ := List.append_inj payload ((matrix_length G).trans (matrix_length H).symm)
  refine ⟨matrix_inj gm,?_⟩
  cases n with
  | zero =>
    have empty (zs : List (Fin 4 → Fin 0)) : zs=[] := by
      cases zs with
      | nil => rfl
      | cons z _ => exact Fin.elim0 (z 0)
    rw [empty xs,empty ys]
  | succ n => exact flat_inj _ bitpath_inj (4*(n+1)) (by omega) path_size pm

theorem recognition_encode {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    Recognition (encode G xs) ↔
      (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧ Extends G xs := by
  constructor
  · rintro ⟨m,H,ys,eq,rest⟩
    have pref := eq
    rw [dissect,dissect] at pref
    obtain ⟨rfl,_⟩ := prefix_free m n _ _ pref
    obtain ⟨rfl,rfl⟩ := same_code H G ys xs eq
    exact rest
  · exact fun h => ⟨n,G,xs,rfl,h⟩
theorem code_length {n} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    (encode G xs).length=n+1+n*n+xs.length*(4*n) := by
  rw [dissect,List.length_append,List.length_cons,List.length_replicate,List.length_append,matrix_length,flat_length _ _ _ path_size]
  omega


end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

theorem cut_divisible {n} (G : Board n) (hg : cubic G) (l r : Fin n → ℤ) :
    3 ∣ ∑ e∈G,(l e.1-r e.2) := by
  have lhs := sum_fiberwise_of_maps_to' (s := G) (t := (univ : Finset (Fin n))) (g := Prod.fst) (fun _ _ => mem_univ _) l
  have rhs := sum_fiberwise_of_maps_to' (s := G) (t := (univ : Finset (Fin n))) (g := Prod.snd) (fun _ _ => mem_univ _) r
  change (∑ v : Fin n,∑ _e∈row G v,l v)=_ at lhs
  change (∑ v : Fin n,∑ _e∈col G v,r v)=_ at rhs
  rw [sum_sub_distrib,←lhs,←rhs]
  simp only [sum_const,hg.1,hg.2,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum,←mul_sub]
  exact dvd_mul_right _ _

theorem no_bridges {n m} (d : Labels n m) (G : Board n) (hg : cubic G) :
    ∀ e∈(graph d G).edgeSet,¬(graph d G).IsBridge e := by
  classical
  intro e he bridge
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := edge_wire d e he
  let deleted := (graph d G).deleteEdges {wire d (i,j)}
  let mark (v : Fin m) : ℤ := if deleted.Reachable (d.L i) v then 1 else 0
  have left : mark (d.L i)=1 := if_pos (SimpleGraph.Reachable.refl _)
  have right : mark (d.R j)=0 := if_neg bridge
  have equal (e : Edge n) (edge : e∈G) (ne : e≠(i,j)) : mark (d.L e.1)=mark (d.R e.2) := by
    have ok : deleted.Adj (d.L e.1) (d.R e.2) := SimpleGraph.deleteEdges_adj.mpr
      ⟨(from_left d _ _).mpr ⟨_,edge,rfl⟩,fun eq => ne (wire_inj d (Set.mem_singleton_iff.mp eq))⟩
    have iff : deleted.Reachable (d.L i) (d.L e.1) ↔ deleted.Reachable (d.L i) (d.R e.2) :=
      ⟨fun h => h.trans ok.reachable,fun h => h.trans ok.symm.reachable⟩
    simp only [mark,iff]
  have div := cut_divisible G hg (fun u => mark (d.L u)) (fun v => mark (d.R v))
  rw [sum_eq_single (i,j) (fun e edge ne => sub_eq_zero.mpr (equal e edge ne)) (fun off => (off ij).elim)] at div
  change 3 ∣ mark (d.L i)-mark (d.R j) at div
  rw [left,right] at div
  norm_num at div

def halves (n : ℕ) : Labels n (n+n) where
  L := Fin.castAdd n
  R := Fin.natAdd n
  li := by intro i j h; have v := congrArg Fin.val h; exact Fin.ext v
  ri := by intro i j h; have v := congrArg Fin.val h; apply Fin.ext; simpa using v
  apart := by intro i j h; have v := congrArg Fin.val h; change i.val=n+j.val at v; omega

theorem labels_cover (n : ℕ) (v : Fin (n+n)) :
    (∃ i,(halves n).L i=v) ∨ (∃ j,(halves n).R j=v) :=
  Fin.addCases (fun i => Or.inl ⟨i,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩) v

theorem graph_degree {n m} (d : Labels n m) (G : Board n) (hg : cubic G)
    (cover : ∀v,(∃ i,d.L i=v) ∨ (∃ j,d.R j=v)) :
    ∀ v,((graph d G).neighborSet v).ncard=3 := by
  classical
  intro v
  rcases cover v with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · let S := (univ : Finset (Fin n)).filter (fun j => (i,j)∈G)
    have eq : (graph d G).neighborSet (d.L i)=d.R '' (S:Set (Fin n)) := by
      ext v
      simpa [S,eq_comm] using (from_left d (G := G) i v)
    rw [eq,Set.ncard_image_of_injective _ d.ri,Set.ncard_coe_finset]
    exact (side_card G false i).symm.trans (hg.1 i)
  · let S := (univ : Finset (Fin n)).filter (fun i => (i,j)∈G)
    have eq : (graph d G).neighborSet (d.R j)=d.L '' (S:Set (Fin n)) := by
      ext v
      simpa [S,eq_comm] using (from_right d (G := G) j v)
    rw [eq,Set.ncard_image_of_injective _ d.li,Set.ncard_coe_finset]
    exact (side_card G true j).symm.trans (hg.2 j)

def targetBits {n N} (G M : Board n) (wanted : M → Fin 3) (f : Node M ≃ Fin N) :=
  encode (graph (halves N) (indexed f (connected G M))) ((prescribed f wanted).map (vertices (halves N)))

/-- The explicit gadget produces a yes word for the registered language exactly on the extendible precolorings. -/
theorem bit_reduction {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3) (f : Node M ≃ Fin N) :
    Recognition (targetBits G M wanted f) ↔ ∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s := by
  rw [targetBits,recognition_encode,←graft_extends G M sub hg wanted f]
  have reg := graft_cubic G M sub hg f
  exact ⟨fun h => h.2.2,fun h => ⟨graph_degree _ _ reg (labels_cover N),no_bridges _ _ reg,h⟩⟩
end
end PathExtension


namespace PathExtension
open Finset
noncomputable section

theorem repaint {n} {G M : Board n} (sub : M⊆G) {C : Node M → Node M → Fin 3}
    (law : legalPaint (connected G M) C) (wanted : M → Fin 3) (pins : ∀ s,physicallyPinned C s (wanted s))
    (v w : Node M) (edge : connected G M v w) : C v w=paint M (readOriginal C) v w := by
  have fixed (s : M) : readOriginal C s.val=wanted s := by
    have eq := (pin_unique _ _ _ (face_legal sub law s) ((pinned_iff ..).mp (pins s))).1
    obtain ⟨⟨i,j⟩,mem⟩ := s
    simpa [readOriginal,port,mem,externalColor] using eq
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      obtain ⟨_,off⟩ := edge
      simp [paint,readOriginal,port,off]
    | inr pair =>
      obtain ⟨s,j⟩ := pair
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨i,j⟩,mem⟩ := s
      simp [paint,readOriginal,port,mem]
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    cases w with
    | inl j =>
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨i,j⟩,mem⟩ := s
      simpa [paint,port,mem] using (read_right sub law i j).symm
    | inr pair =>
      obtain ⟨t,j⟩ := pair
      obtain ⟨rfl,off⟩ := edge
      have eq := (pin_unique _ _ _ (face_legal sub law s) ((pinned_iff ..).mp (pins s))).2
      simpa [localFace,port,off,paint,fixed] using congrFun eq (i,j)

/-- A legal edge coloring fixes the entire unordered partition. -/
theorem tiling_forced {n} {G : Board n} {B : Finset (Tile n)} {c : Edge n → Fin 3} (law : latin G c)
    (part : tiling G B) (roles : ∀ t∈B,colored c t) :
    ∀ t,t∈B ↔ valid G t ∧ colored c t := by
  intro t
  refine ⟨fun ht => ⟨part.1 t ht,roles t ht⟩,?_⟩
  rintro ⟨vt,ct⟩
  obtain ⟨s,⟨hs,j,eq⟩,_⟩ := part.2 _ (vt.2.2 0)
  exact tiles_share law (part.1 _ hs) vt (roles _ hs) ct eq ▸ hs

theorem coloring_forced {n} {G : Board n} {B : Finset (Tile n)} (part : tiling G B)
    {c : Edge n → Fin 3} (roles : ∀ t∈B,colored c t) (e : Edge n) (he : e∈G) : c e=tileColor B e := by
  obtain ⟨t,⟨ht,k,rfl⟩,_⟩ := part.2 e he
  exact (roles _ ht k).trans (tileColor_leg part ht k).symm
end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

abbrev Quad (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
def unpack {n} (t : Quad n) : Tile n := ⟨t.1.1,t.1.2,t.2.1,t.2.2⟩
def pack {n} (t : Tile n) : Quad n := ((t.left,t.right),(t.leftEnd,t.rightEnd))

def rawGraph {n} (G : Board n) := SimpleGraph.fromRel (fun x y : Fin (n+n) =>
  ∃ e∈G,x=Fin.castAdd n e.1 ∧ y=Fin.natAdd n e.2)

theorem raw_graph_eq {n} (G : Board n) : rawGraph G=graph (halves n) G := by
  ext x y
  rw [rawGraph,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,edge,l,r⟩|⟨⟨i,j⟩,edge,l,r⟩⟩
    · exact ⟨i,j,edge,Or.inl ⟨l,r⟩⟩
    · exact ⟨i,j,edge,Or.inr ⟨l,r⟩⟩
  · rintro ⟨i,j,edge,h|h⟩
    · exact ⟨fun eq => (halves n).apart i j (h.1.symm.trans (eq.trans h.2)),
        Or.inl ⟨(i,j),edge,h⟩⟩
    · exact ⟨fun eq => (halves n).apart i j (h.1.symm.trans (eq.symm.trans h.2)),
        Or.inr ⟨(i,j),edge,h⟩⟩

def rawVertices {n} (q : Quad n) : Fin 4 → Fin (n+n) :=
  ![Fin.natAdd n q.2.2,Fin.castAdd n q.1.1,Fin.natAdd n q.1.2,Fin.castAdd n q.2.1]

def rawColorable {n} (E : Board n) (xs : List (Quad n)) :=
  ∃ c : Edge n → Fin 3,
    (∀ i k,∃! j,(i,j)∈E ∧ c (i,j)=k) ∧ (∀ j k,∃! i,(i,j)∈E ∧ c (i,j)=k) ∧
    ∀ q∈xs, q.1.1≠q.2.1 ∧ q.1.2≠q.2.2 ∧ ∀ k : Fin 3,
      let z := ![q.1,(q.1.1,q.2.2),(q.2.1,q.1.2)] k
      z∈E ∧ c z=k

theorem canonical {n} (E : Board n) (xs : List (Quad n)) (hg : cubic E) :
    Recognition (encode (rawGraph E) (xs.map rawVertices)) ↔ rawColorable E xs := by
  have eq : xs.map rawVertices=(xs.map unpack).map (vertices (halves n)) := by rw [List.map_map]; rfl
  rw [raw_graph_eq,eq,recognition_encode]
  have reg := graph_degree (halves n) E hg (labels_cover n)
  have no := no_bridges (halves n) E hg
  rw [and_iff_right reg,and_iff_right no,original_coloring _ _ _ hg]
  constructor
  · rintro ⟨c,law,req⟩
    obtain ⟨left,right⟩ := (base_legal E c).mp law
    refine ⟨c,left,right,?_⟩
    intro q hq
    obtain ⟨v,colors⟩ := req (unpack q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    exact ⟨v.1,v.2.1,fun k => ⟨v.2.2 k,colors k⟩⟩
  · rintro ⟨c,left,right,req⟩
    refine ⟨c,(base_legal E c).mpr ⟨left,right⟩,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨l,r,legs⟩ := req q hq
    exact ⟨⟨l,r,fun k => (legs k).1⟩,fun k => (legs k).2⟩

/-- The board produced by the graph algorithm supplies the precise colored-path instances in H2. -/
theorem compiled_precolor {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3)
    (f : Node M ≃ Fin N) :
    let E := indexed f (connected G M)
    let qs := (prescribed f wanted).map pack
    cubic E ∧ targetBits G M wanted f=encode (rawGraph E) (qs.map rawVertices) ∧
      (rawColorable E qs ↔ ∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) := by
  dsimp only
  have cub := graft_cubic G M sub hg f
  have eq : targetBits G M wanted f=encode (rawGraph (indexed f (connected G M))) (((prescribed f wanted).map pack).map rawVertices) := by
    rw [raw_graph_eq]
    simp only [targetBits,List.map_map]
    rfl
  exact ⟨cub,eq,(canonical _ _ cub).symm.trans (eq ▸ bit_reduction G M sub hg wanted f)⟩
end
end PathExtension


namespace PathExtension
open Finset OMA.S_mo_267038
noncomputable section

theorem graft_size {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Node M ≃ Fin N) :
    N=n+3*M.card ∧ M.card≤3*n ∧ N≤10*n := by
  have eq := Fintype.card_congr f
  have order : N=n+M.card*3 := by simpa [Node] using eq.symm
  have small := (card_le_card sub).trans_eq (cubic_card hg)
  exact ⟨by simpa [mul_comm] using order,by omega,by omega⟩

/-- Mark records can be emitted in any chosen order. This includes the row-major order of the executable. -/
theorem ordered_bits {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G)
    (wanted : M → Fin 3) (f : Node M ≃ Fin N) (ms : List M) (allMarks : ∀ s,s∈ms) :
    let E := indexed f (connected G M)
    let ts := ms.map (fun s => markTile f s (wanted s))
    Recognition (encode (graph (halves N) E) (ts.map (vertices (halves N)))) ↔
      ∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s := by
  dsimp only
  have reg := graft_cubic G M sub hg f
  rw [recognition_encode,and_iff_right (graph_degree _ _ reg (labels_cover N)),
    and_iff_right (no_bridges _ _ reg),graft_extends G M sub hg wanted f (halves N),
    original_coloring _ _ _ reg,original_coloring _ _ _ reg]
  apply exists_congr fun c => and_congr_right fun _ => ?_
  apply forall_congr' fun t => ?_
  have eq : t∈ms.map (fun s => markTile f s (wanted s)) ↔ t∈prescribed f wanted := by
    simp [prescribed,allMarks]
  simp only [eq]

theorem binary_size {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G)
    (wanted : M → Fin 3) (f : Node M ≃ Fin N) (ms : List M) (allMarks : ∀ s,s∈ms) (nd : ms.Nodup) :
    let E := indexed f (connected G M)
    let ts := ms.map (fun s => markTile f s (wanted s))
    (encode (graph (halves N) E) (ts.map (vertices (halves N)))).length ≤ 1+20*n+640*n^2 := by
  have eq : ms.toFinset=univ := by ext s; simp [allMarks]
  have len : ms.length=M.card := by rw [←List.toFinset_card_of_nodup nd,eq,card_univ,Fintype.card_coe]
  obtain ⟨_,small,size⟩ := graft_size G M sub hg f
  dsimp only
  rw [code_length,List.length_map,List.length_map,len]
  have h1 := Nat.mul_le_mul size size
  have h2 := Nat.mul_le_mul small size
  nlinarith only [size,h1,h2]
end
end PathExtension


namespace PathExtension
open OMA.S_mo_267038

def readHeader : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false::tail => some (0,tail)
  | true::tail => (readHeader tail).map fun (n,rest) => (n+1,rest)

theorem read_header (n : ℕ) (tail : List Bool) :
    readHeader (List.replicate n true++false::tail)=some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,readHeader,ih]

def blocks {α : Type} (width : ℕ) : ℕ → List α → List (List α)
  | 0,_ => []
  | k+1,word => word.take width :: blocks width k (word.drop width)

theorem blocks_flat {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (size : ∀ a,(f a).length=k)
    (tail : List β) : blocks k l.length (l.flatMap f++tail)=l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.length_cons,List.flatMap_cons,List.append_assoc,blocks,
      List.take_left' (size a),List.drop_left' (size a),ih,List.map_cons]

def findLabel (n : ℕ) (word : List Bool) : Option (Fin n) :=
  (List.finRange n).find? fun i => ((List.finRange n).map fun j => decide (j=i)) == word

theorem find_label {n} (v : Fin n) : findLabel n (bitLabel v)=some v := by
  let test (i : Fin n) := bitLabel i == bitLabel v
  change (List.finRange n).find? test=some v
  have ok : ((List.finRange n).find? test).isSome :=
    List.find?_isSome.mpr ⟨v,by simp,by simp [test]⟩
  cases h : (List.finRange n).find? test with
  | none => simp [h] at ok
  | some w =>
    have found : test w := List.find?_some h
    have hv : w=v := label_inj (beq_iff_eq.mp found)
    rw [hv]

def parsePath (n : ℕ) (word : List Bool) : Option (Fin 4 → Fin n) := do
  let [x,y,z,t] ← (blocks n 4 word).mapM (findLabel n) | none
  return ![x,y,z,t]

theorem parse_path {n} (p : Fin 4 → Fin n) : parsePath n (bitPath p)=some p := by
  have split : blocks n 4 (bitPath p)=(List.finRange 4).map (fun i => bitLabel (p i)) := by
    simpa [bitPath] using blocks_flat (List.finRange 4) (fun i => bitLabel (p i)) n (by simp [bitLabel]) []
  have four : List.finRange 4=[0,1,2,3] := rfl
  simp [parsePath,split,four,find_label,List.mapM_cons,List.mapM_nil]
  funext i
  fin_cases i <;> rfl

def rowBits (n : ℕ) (word : List Bool) := blocks n n word

theorem matrix_rows {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (tail : List Bool) :
    rowBits n (matrix G++tail)=(List.finRange n).map (fun u => (List.finRange n).map fun v => decide (G.Adj u v)) := by
  classical
  unfold rowBits matrix
  have dec (u v : Fin n) : @decide (G.Adj u v) (Classical.propDecidable _) = decide (G.Adj u v) := by simp
  simp_rw [dec]
  simpa using blocks_flat (List.finRange n) (fun u => (List.finRange n).map fun v => decide (G.Adj u v)) n (by simp) tail
end PathExtension

namespace PathExtension
open Finset OMA.S_mo_267038

def markIndex {n} (xs : List (Edge n)) (nd : xs.Nodup) : (↥xs.toFinset) ≃ Fin xs.length where
  toFun s := ⟨xs.idxOf s.val,List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp s.prop)⟩
  invFun i := ⟨xs.get i,List.mem_toFinset.mpr (List.get_mem _ _)⟩
  left_inv _ := Subtype.ext (List.idxOf_get _)
  right_inv i := Fin.ext (List.get_idxOf nd i)

def coordinates {n} (xs : List (Edge n)) (nd : xs.Nodup) :
    Node xs.toFinset ≃ Fin (n+xs.length*3) :=
  (Equiv.sumCongr (Equiv.refl _) (((markIndex xs nd).prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv)).trans finSumFinEquiv

def listedMarks {n} (xs : List (Edge n)) (nd : xs.Nodup) : List (↥xs.toFinset) :=
  (List.finRange xs.length).map (markIndex xs nd).symm

theorem all_listed {n} (xs : List (Edge n)) (nd : xs.Nodup) (s : ↥xs.toFinset) : s∈listedMarks xs nd := by
  exact List.mem_map.mpr ⟨markIndex xs nd s,by simp,Equiv.symm_apply_apply _ _⟩

theorem listed_nodup {n} (xs : List (Edge n)) (nd : xs.Nodup) : (listedMarks xs nd).Nodup := by
  exact List.Nodup.map (Equiv.injective _) (List.nodup_finRange _)

instance {n} (G M : Board n) : DecidableRel (connected G M) := by
  intro u v
  cases u <;> cases v <;> simp only [connected] <;> infer_instance

def crossBit {N} (edge : Fin N → Fin N → Bool) (u v : Fin (N+N)) : Bool :=
  match finSumFinEquiv.symm u,finSumFinEquiv.symm v with
  | .inl i,.inr j | .inr j,.inl i => edge i j
  | _,_ => false

theorem cross_bit {N} (E : Board N) (edge : Fin N → Fin N → Bool)
    (he : ∀ i j,edge i j=true ↔ (i,j)∈E) (u v : Fin (N+N)) :
    crossBit edge u v=true ↔ (graph (halves N) E).Adj u v := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective v
  have le (i : Fin N) : (halves N).L i=finSumFinEquiv (Sum.inl i) := rfl
  have ri (i : Fin N) : (halves N).R i=finSumFinEquiv (Sum.inr i) := rfl
  cases i <;> cases j <;> simp only [crossBit,Equiv.symm_apply_apply,graph,le,ri,Equiv.apply_eq_iff_eq]
  all_goals simp [he]

def compiledWord {n} (G : Board n) (xs : List (Edge n)) (nd : xs.Nodup) (paint : Edge n → Fin 3) : List Bool :=
  let N := n+xs.length*3
  let f := coordinates xs nd
  let edge := fun i j => decide (connected G xs.toFinset (f.symm i) (f.symm j))
  let labels := (listedMarks xs nd).map (fun s => vertices (halves N) (markTile f s (paint s.val)))
  List.replicate (N+N) true ++ false::((List.finRange (N+N)).flatMap (fun u =>
    (List.finRange (N+N)).map (fun v => crossBit edge u v)) ++ labels.flatMap bitPath)

theorem compiled_word {n} (G : Board n) (xs : List (Edge n)) (nd : xs.Nodup) (paint : Edge n → Fin 3) :
    let f := coordinates xs nd
    let N := n+xs.length*3
    let E := indexed f (connected G xs.toFinset)
    let ts := (listedMarks xs nd).map (fun s => markTile f s (paint s.val))
    compiledWord G xs nd paint=encode (graph (halves N) E) (ts.map (vertices (halves N))) := by
  classical
  dsimp only
  rw [dissect]
  unfold compiledWord matrix
  dsimp only
  rw [List.map_map]
  congr 3
  congr 1
  funext u
  apply List.map_congr_left
  intro v _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact cross_bit _ _ (fun i j => by simp [indexed_mem]) u v

theorem compile_correct {n} (G : Board n) (xs : List (Edge n)) (nd : xs.Nodup) (paint : Edge n → Fin 3)
    (sub : xs.toFinset⊆G) (hg : cubic G) : Recognition (compiledWord G xs nd paint) ↔
    ∃ c,latin G c ∧ ∀ s : ↥xs.toFinset,c s.val=paint s.val := by
  rw [compiled_word]
  exact ordered_bits G xs.toFinset sub hg _ _ _ (all_listed xs nd)

theorem compile_size {n} (G : Board n) (xs : List (Edge n)) (nd : xs.Nodup) (paint : Edge n → Fin 3)
    (sub : xs.toFinset⊆G) (hg : cubic G) : (compiledWord G xs nd paint).length≤1+20*n+640*n^2 := by
  rw [compiled_word]
  exact binary_size G xs.toFinset sub hg _ _ _ (all_listed xs nd) (listed_nodup xs nd)
end PathExtension

namespace PathExtension
open Finset OMA.S_mo_267038

/-- An absent edge, a free edge, or one of three prescribed colors. -/
abbrev Symbol := Option (Option (Fin 3))

def symbolBits : Symbol → List Bool
  | none => [false,false,false]
  | some none => [true,false,false]
  | some (some c) => [true,c≠0,c≠1]

def readSymbol : List Bool → Option Symbol
  | [false,false,false] => some none
  | [true,false,false] => some (some none)
  | [true,false,true] => some (some (some 0))
  | [true,true,false] => some (some (some 1))
  | [true,true,true] => some (some (some 2))
  | _ => none

theorem read_symbol (s : Symbol) : readSymbol (symbolBits s)=some s := by
  rcases s with _|(_|c)
  · rfl
  · rfl
  · fin_cases c <;> rfl

theorem symbol_length (s : Symbol) : (symbolBits s).length=3 := by rcases s with _|(_|c) <;> rfl

def pairs (n : ℕ) : List (Edge n) := (List.finRange (n*n)).map finProdFinEquiv.symm

theorem pairs_mem {n} (e : Edge n) : e∈pairs n :=
  List.mem_map.mpr ⟨finProdFinEquiv e,by simp,Equiv.symm_apply_apply _ _⟩

def sourceWord {n} (table : Edge n → Symbol) : List Bool :=
  List.replicate n true ++ false::((pairs n).flatMap fun e => symbolBits (table e))

def sourceBoard {n} (table : Edge n → Symbol) : Board n :=
  univ.filter (fun e => (table e).isSome)

def marks {n} (table : Edge n → Symbol) : List (Edge n) :=
  (pairs n).filter (fun e => (table e).join.isSome)

theorem marks_nodup {n} (t : Edge n → Symbol) : (marks t).Nodup :=
  ((List.nodup_finRange _).map (Equiv.injective _)).filter _

theorem is_mark {n} (t : Edge n → Symbol) (e : Edge n) :
    e∈(marks t).toFinset ↔ (t e).join.isSome := by simp [marks,pairs_mem]

theorem marks_subset {n} (t : Edge n → Symbol) : (marks t).toFinset⊆sourceBoard t := by
  intro e h
  have := (is_mark t e).mp h
  simp only [sourceBoard,mem_filter,mem_univ,true_and]
  cases q : t e <;> simp_all

def givenColor {n} (t : Edge n → Symbol) (e : Edge n) := (t e).join.getD 0

def compatible {n} (table : Edge n → Symbol) :=
  ∃ c,latin (sourceBoard table) c ∧ ∀ e k,table e=some (some k) → c e=k

theorem marked_iff {n} (t : Edge n → Symbol) :
    (∃ c,latin (sourceBoard t) c ∧ ∀ s : ↥(marks t).toFinset,c s.val=givenColor t s.val) ↔ compatible t := by
  apply exists_congr fun c => and_congr_right fun _ => ?_
  constructor
  · intro h e k hk
    have m : e∈(marks t).toFinset := (is_mark t e).mpr (by simp [hk])
    simpa [givenColor,hk] using h ⟨e,m⟩
  · intro h ⟨e,hm⟩
    have := (is_mark t e).mp hm
    rcases eq : t e with _|(_|k) <;> simp_all [givenColor]

def compileTable {n} (t : Edge n → Symbol) :=
  compiledWord (sourceBoard t) (marks t) (marks_nodup t) (givenColor t)

theorem table_correct {n} (t : Edge n → Symbol) (h : cubic (sourceBoard t)) :
    Recognition (compileTable t) ↔ compatible t :=
  (compile_correct _ _ _ _ (marks_subset t) h).trans (marked_iff t)

theorem table_size {n} (t : Edge n → Symbol) (h : cubic (sourceBoard t)) :
    (compileTable t).length≤1+20*n+640*n^2 := compile_size _ _ _ _ (marks_subset t) h

def sourcePayload (n : ℕ) (bits : List Bool) : Option (Edge n → Symbol) := do
  let cells ← (blocks 3 (n*n) bits).mapM readSymbol
  return fun e => cells.getD (finProdFinEquiv e).val none

theorem source_payload {n} (t : Edge n → Symbol) :
    sourcePayload n ((pairs n).flatMap fun e => symbolBits (t e))=some t := by
  have b := blocks_flat (pairs n) (fun e => symbolBits (t e)) 3 (fun e => symbol_length _) []
  simp only [List.append_nil] at b
  have len : (pairs n).length=n*n := by simp [pairs]
  rw [len] at b
  have read (es : List (Edge n)) :
      (es.map fun e => symbolBits (t e)).mapM readSymbol=some (es.map t) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,List.mapM_cons,read_symbol,ih]; rfl
  unfold sourcePayload
  rw [b,read]
  change some (fun e => ((pairs n).map t).getD (finProdFinEquiv e).val none)=some t
  congr 1
  funext e
  unfold pairs
  rw [List.map_map,List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_finRange] using (finProdFinEquiv e).isLt)]
  simp only [List.getElem_map,List.getElem_finRange,Function.comp_apply]
  exact congrArg t (finProdFinEquiv.symm_apply_apply e)

def cubicCheck {n} (G : Board n) := decide ((∀ v,(row G v).card=3) ∧ ∀ v,(col G v).card=3)

theorem cubic_check {n} (G : Board n) : cubicCheck G=true ↔ cubic G := by rw [cubicCheck,decide_eq_true_eq]; rfl

/-- A fixed cubic no-instance: two adjacent edges in K3,3 demand the same color. -/
def conflict (e : Edge 3) : Symbol :=
  if e=(0,0) ∨ e=(0,1) then some (some 0) else some none

theorem conflict_cubic : cubic (sourceBoard conflict) := (cubic_check _).mp (by decide)

theorem conflict_impossible : ¬ compatible conflict := by
  rintro ⟨c,latinRule,h⟩
  have first := h (0,0) 0 (by decide)
  have second := h (0,1) 0 (by decide)
  have eq := (latinRule.1 0 0).unique ⟨by decide,first⟩ ⟨by decide,second⟩
  exact (by decide : ((0,0) : Edge 3)≠(0,1)) eq

theorem conflict_rejected : ¬ Recognition (compileTable conflict) :=
  fun h => conflict_impossible ((table_correct _ conflict_cubic).mp h)

def reduceWord (x : List Bool) : List Bool :=
  match readHeader x with
  | none => compileTable conflict
  | some (n,bits) =>
    match sourcePayload n bits with
    | none => compileTable conflict
    | some table =>
      if sourceWord table == x && cubicCheck (sourceBoard table) then compileTable table else compileTable conflict

def sourceLanguage (x : List Bool) :=
  ∃ (n : ℕ) (t : Edge n → Symbol),sourceWord t=x ∧ cubic (sourceBoard t) ∧ compatible t

theorem reduce_table {n} (t : Edge n → Symbol) (h : cubic (sourceBoard t)) :
    reduceWord (sourceWord t)=compileTable t := by
  unfold reduceWord
  rw [show readHeader (sourceWord t)=some (n,(pairs n).flatMap (fun e => symbolBits (t e))) from read_header _ _]
  simp [source_payload,(cubic_check _).mpr h]

theorem reduce_exact (x : List Bool) : sourceLanguage x ↔ Recognition (reduceWord x) := by
  constructor
  · rintro ⟨n,t,rfl,reg,ok⟩
    rw [reduce_table t reg,table_correct t reg]
    exact ok
  · intro accepted
    unfold reduceWord at accepted
    split at accepted
    · exact (conflict_rejected accepted).elim
    · next n bits hd =>
        split at accepted
        · exact (conflict_rejected accepted).elim
        · next t hp =>
            split at accepted
            · next yes =>
                obtain ⟨word,reg⟩ := Bool.and_eq_true_iff.mp yes
                have cub := (cubic_check _).mp reg
                exact ⟨n,t,beq_iff_eq.mp word,cub,(table_correct t cub).mp accepted⟩
            · exact (conflict_rejected accepted).elim
end PathExtension

namespace PathExtension
open OMA.S_mo_267038

/-- The exact input family required by the registered hardness child. -/
def coloredTarget (word : List Bool) :=
  ∃ (N : ℕ) (E : Board N) (qs : List (Quad N)),
    cubic E ∧ word=encode (rawGraph E) (qs.map rawVertices)

theorem compiled_target {n} (t : Edge n → Symbol) (reg : cubic (sourceBoard t)) :
    coloredTarget (compileTable t) := by
  let xs := marks t
  let f := coordinates xs (marks_nodup t)
  let E := indexed f (connected (sourceBoard t) xs.toFinset)
  let ts := (listedMarks xs (marks_nodup t)).map (fun s => markTile f s (givenColor t s.val))
  refine ⟨_,E,ts.map pack,graft_cubic _ _ (marks_subset t) reg f,?_⟩
  rw [raw_graph_eq,List.map_map]
  exact compiled_word _ _ _ _

theorem source_length {n} (t : Edge n → Symbol) : (sourceWord t).length=n+1+3*n^2 := by
  rw [sourceWord,List.length_append,List.length_cons,List.length_replicate,flat_length (pairs n) _ 3 (fun e => symbol_length (t e))]
  simp only [pairs,List.length_map,List.length_finRange]
  ring

theorem conflict_size : (compileTable conflict).length=487 := by
  rw [compileTable,compiled_word,code_length]
  have len : (marks conflict).length=2 := by decide
  simp [listedMarks,len]

theorem reduce_target (x : List Bool) : coloredTarget (reduceWord x) ∧ (reduceWord x).length≤487+214*x.length := by
  have fail : coloredTarget (compileTable conflict) ∧ (compileTable conflict).length≤487+214*x.length :=
    ⟨compiled_target _ conflict_cubic,by rw [conflict_size]; omega⟩
  unfold reduceWord
  split
  · exact fail
  · split
    · exact fail
    · next n bits hd t ht =>
        split
        · next ok =>
            obtain ⟨word,reg⟩ := Bool.and_eq_true_iff.mp ok
            have cub := (cubic_check _).mp reg
            refine ⟨compiled_target t cub,?_⟩
            have size := table_size t cub
            rw [←beq_iff_eq.mp word,source_length]
            nlinarith only [size]
        · exact fail

theorem reduce_colored (x : List Bool) :
    ∃ (N : ℕ) (E : Board N) (qs : List (Quad N)),cubic E ∧
      reduceWord x=encode (rawGraph E) (qs.map rawVertices) ∧ (sourceLanguage x ↔ rawColorable E qs) := by
  obtain ⟨N,E,qs,cub,word⟩ := (reduce_target x).1
  refine ⟨N,E,qs,cub,word,(reduce_exact x).trans ?_⟩
  rw [word,canonical _ _ cub]
end PathExtension

namespace PathExtension
open Finset OMA.S_mo_267038

theorem separate_blocks {n N m} {M : Board n} (f : Node M ≃ Fin N) (d : Labels N m)
    {s t : M} (ne : s≠t) (c k : Fin 3) (i j : Fin 4) :
    vertices d (markTile f s c) i≠vertices d (markTile f t k) j := by
  have diff (a b : Fin 3) : f (.inr (s,a))≠f (.inr (t,b)) :=
    fun h => ne (congrArg Prod.fst (Sum.inr.inj (f.injective h)))
  fin_cases i <;> fin_cases j <;> intro h
  all_goals first
    | exact diff _ _ (d.li h)
    | exact diff _ _ (d.ri h)
    | exact d.apart _ _ h
    | exact d.apart _ _ h.symm

/-- The graph is cubic and bridgeless, and the given paths form a vertex-disjoint partial partition. -/
def promised (word : List Bool) :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ps : List (Fin 4 → Fin n)),encode G ps=word ∧
    (∀ v,(G.neighborSet v).ncard=3) ∧ (∀ e∈G.edgeSet,¬G.IsBridge e) ∧
    (∀ p∈ps,IsPath G p) ∧ ps.Pairwise (fun p q => ∀ i j,p i≠q j)

theorem table_promised {n} (t : Edge n → Symbol) (reg : cubic (sourceBoard t)) : promised (compileTable t) := by
  let xs := marks t
  let f := coordinates xs (marks_nodup t)
  let N := n+xs.length*3
  let d := halves N
  let E := indexed f (connected (sourceBoard t) xs.toFinset)
  let labels := fun s : ↥xs.toFinset => vertices d (markTile f s (givenColor t s.val))
  let ps := (listedMarks xs (marks_nodup t)).map labels
  have cub : cubic E := graft_cubic _ _ (marks_subset t) reg f
  refine ⟨_,graph d E,ps,?_,graph_degree _ _ cub (labels_cover _),no_bridges _ _ cub,?_,?_⟩
  · rw [compileTable,compiled_word,List.map_map]; rfl
  · intro p hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    exact path_valid _ (mark_good _ _ _ s _)
  · apply List.pairwise_map.mpr
    exact (listed_nodup xs (marks_nodup t)).imp (fun h i j => separate_blocks f d h _ _ i j)

theorem reduce_promised (x : List Bool) : promised (reduceWord x) := by
  unfold reduceWord
  split
  · exact table_promised _ conflict_cubic
  · split
    · exact table_promised _ conflict_cubic
    · split
      · next h => exact table_promised _ ((cubic_check _).mp (Bool.and_eq_true_iff.mp h).2)
      · exact table_promised _ conflict_cubic
end PathExtension

namespace PathExtension
open Finset SimpleGraph OMA.S_mo_267038
noncomputable section

def proper {n} (G : Board n) (c : Edge n → Fin 3) :=
  ∀ e∈G,∀ f∈G,e≠f → e.1=f.1 ∨ e.2=f.2 → c e≠c f

theorem injective_three {α : Type} [DecidableEq α] (s : Finset α) (c : α → Fin 3) (size : s.card=3)
    (inj : ∀ e∈s,∀ f∈s,c e=c f → e=f) (k : Fin 3) : ∃! e,e∈s ∧ c e=k := by
  let color : s → Fin 3 := fun e => c e.val
  have h : Function.Injective color := fun a b eq => Subtype.ext (inj _ a.prop _ b.prop eq)
  have bij := (Fintype.bijective_iff_injective_and_card color).mpr ⟨h,by simpa using size⟩
  obtain ⟨a,ha⟩ := bij.surjective k
  exact ⟨a.val,⟨a.prop,ha⟩,fun b hb => inj b hb.1 a.val a.prop (hb.2.trans ha.symm)⟩

theorem proper_iff {n} (G : Board n) (c : Edge n → Fin 3) (hg : cubic G) : proper G c ↔ latin G c := by
  constructor
  · intro h
    have inject (f : Edge n → Fin n) (side : f=Prod.fst ∨ f=Prod.snd) (i : Fin n) :
        ∀ e∈G.filter (fun e => f e=i),∀ z∈G.filter (fun e => f e=i),c e=c z → e=z := by
      intro e he z hz eq
      obtain ⟨he,le⟩ := mem_filter.mp he
      obtain ⟨hz,lz⟩ := mem_filter.mp hz
      by_contra ne
      exact h e he z hz ne (by rcases side with rfl|rfl; exact Or.inl (le.trans lz.symm); exact Or.inr (le.trans lz.symm)) eq
    exact ⟨fun i => injective_three _ c (hg.1 i) (inject _ (Or.inl rfl) i),
      fun j => injective_three _ c (hg.2 j) (inject _ (Or.inr rfl) j)⟩
  · intro h e he z hz ne share eq
    rcases share with left|right
    · exact ne ((h.1 e.1 (c e)).unique ⟨mem_filter.mpr ⟨he,rfl⟩,rfl⟩ ⟨mem_filter.mpr ⟨hz,left.symm⟩,eq.symm⟩)
    · exact ne ((h.2 e.2 (c e)).unique ⟨mem_filter.mpr ⟨he,rfl⟩,rfl⟩ ⟨mem_filter.mpr ⟨hz,right.symm⟩,eq.symm⟩)

def edgeIndex {n m} (d : Labels n m) (G : Board n) : ↥G ≃ (graph d G).edgeSet :=
  Equiv.ofBijective (fun e => ⟨wire d e.val,(wire_mem_edges d _).mpr e.prop⟩) ⟨
    fun _ _ eq => Subtype.ext (wire_inj d (congrArg Subtype.val eq)),
    fun e => by obtain ⟨a,ha,h⟩ := edge_wire d e.val e.prop; exact ⟨⟨a,ha⟩,Subtype.ext h⟩⟩

theorem incident_ends {n m} (d : Labels n m) (G : Board n) (a b : G) :
    (graph d G).lineGraph.Adj (edgeIndex d G a) (edgeIndex d G b) ↔
    a≠b ∧ (a.val.1=b.val.1 ∨ a.val.2=b.val.2) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  change ((edgeIndex d G a≠edgeIndex d G b) ∧ ∃ v,v∈wire d a.val ∧ v∈wire d b.val) ↔ _
  simp only [ne_eq,Equiv.apply_eq_iff_eq]
  apply and_congr_right fun _ => ?_
  simp only [wire,Sym2.mem_iff]
  constructor
  · rintro ⟨v,(rfl|rfl),h|h⟩
    · exact Or.inl (d.li h)
    · exact (d.apart _ _ h).elim
    · exact (d.apart _ _ h.symm).elim
    · exact Or.inr (d.ri h)
  · rintro (h|h)
    · exact ⟨_,Or.inl rfl,Or.inl (congrArg d.L h)⟩
    · exact ⟨_,Or.inr rfl,Or.inr (congrArg d.R h)⟩

/-- Standard graph edge coloring, expressed as Mathlib's vertex coloring of its line graph. -/
def lineAt {n m} (d : Labels n m) (t : Edge n → Symbol) :=
  ∃ c : (graph d (sourceBoard t)).lineGraph.Coloring (Fin 3),
    ∀ (e : ↥(sourceBoard t)) k,t e.val=some (some k) → c (edgeIndex _ _ e)=k

theorem fiala_at {n m} (d : Labels n m) (t : Edge n → Symbol) (hg : cubic (sourceBoard t)) :
    lineAt d t ↔ compatible t := by
  let G := sourceBoard t
  let f := edgeIndex d G
  constructor
  · rintro ⟨C,hC⟩
    let c (e : Edge n) := if h : e∈G then C (f ⟨e,h⟩) else 0
    refine ⟨c,(proper_iff G c hg).mp ?_,?_⟩
    · intro e he z hz ne share
      have adj := (incident_ends d G ⟨e,he⟩ ⟨z,hz⟩).mpr ⟨fun eq => ne (congrArg Subtype.val eq),share⟩
      simpa [c,he,hz,f] using C.valid adj
    · intro e k hk
      have he : e∈G := by simp [G,sourceBoard,hk]
      simpa [c,he,f] using hC ⟨e,he⟩ k hk
  · rintro ⟨c,law,colors⟩
    have legal := (proper_iff G c hg).mpr law
    let C : (graph d G).lineGraph.Coloring (Fin 3) := Coloring.mk (fun v => c (f.symm v).val) (by
      intro v w adj
      obtain ⟨a,rfl⟩ := f.surjective v
      obtain ⟨b,rfl⟩ := f.surjective w
      obtain ⟨ne,share⟩ := (incident_ends _ _ _ _).mp adj
      simpa using legal a.val a.prop b.val b.prop (fun eq => ne (Subtype.ext eq)) share)
    refine ⟨C,?_⟩
    intro e k hk
    change c (f.symm (f e)).val=k
    simpa using colors e.val k hk

theorem standard_precolor {n} (t : Edge n → Symbol) (reg : cubic (sourceBoard t)) :
    lineAt (halves n) t ↔ Recognition (reduceWord (sourceWord t)) := by
  rw [reduce_table t reg,table_correct t reg,fiala_at (halves n) t reg]
end
end PathExtension

namespace PathExtension
open SimpleGraph Finset OMA.S_mo_267038
noncomputable section

def originalPrecolor {m} (G : SimpleGraph (Fin m)) (pre : Sym2 (Fin m) → Option (Fin 3)) :=
  ∃ C : G.lineGraph.Coloring (Fin 3),∀ (e : G.edgeSet) k,pre e.val=some k → C e=k

theorem original_at {n m} (d : Labels n m) (t : Edge n → Symbol)
    (G : SimpleGraph (Fin m)) (pre : Sym2 (Fin m) → Option (Fin 3))
    (eq : graph d (sourceBoard t)=G) (values : ∀ e∈sourceBoard t,t e=some (pre (wire d e))) :
    originalPrecolor G pre ↔ lineAt d t := by
  subst G
  apply exists_congr fun C => ?_
  constructor
  · intro h e k hk
    exact h (edgeIndex _ _ e) k (Option.some.inj ((values _ e.prop).symm.trans hk))
  · intro h e k hk
    obtain ⟨a,rfl⟩ := (edgeIndex d (sourceBoard t)).surjective e
    exact h a k ((values _ a.prop).trans (congrArg some hk))

theorem cubic_from_degrees {n m} (d : Labels n m) (E : Board n)
    (h : ∀ v,((graph d E).neighborSet v).ncard=3) : cubic E := by
  classical
  constructor
  · intro i
    let S := (univ : Finset (Fin n)).filter (fun j => (i,j)∈E)
    have eq : (graph d E).neighborSet (d.L i)=d.R '' (S:Set (Fin n)) := by
      ext v
      simpa [S,eq_comm] using (from_left d (G := E) i v)
    have count := h (d.L i)
    rw [eq,Set.ncard_image_of_injective _ d.ri,Set.ncard_coe_finset] at count
    exact (side_card E false i).trans count
  · intro j
    let S := (univ : Finset (Fin n)).filter (fun i => (i,j)∈E)
    have eq : (graph d E).neighborSet (d.R j)=d.L '' (S:Set (Fin n)) := by
      ext v
      simpa [S,eq_comm] using (from_right d (G := E) j v)
    have count := h (d.R j)
    rw [eq,Set.ncard_image_of_injective _ d.li,Set.ncard_coe_finset] at count
    exact (side_card E true j).trans count

/-- Every finite labeled cubic bipartite graph, with arbitrary partial edge colors, occurs in
our source language. The graph reconstructed using these labels is literally the input graph. -/
theorem represent_precolor {m} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (L R : Finset (Fin m)) (bip : G.IsBipartiteWith L R) (reg : ∀ v,G.degree v=3)
    (pre : Sym2 (Fin m) → Option (Fin 3)) :
    ∃ (n : ℕ) (d : Labels n m) (t : Edge n → Symbol),
      graph d (sourceBoard t)=G ∧ cubic (sourceBoard t) ∧
      (originalPrecolor G pre ↔ Recognition (reduceWord (sourceWord t))) := by
  classical
  have bal := isBipartiteWith_sum_degrees_eq bip
  simp only [reg,sum_const,nsmul_eq_mul] at bal
  change L.card*3=R.card*3 at bal
  have eq : R.card=L.card := by omega
  let l : Fin L.card ≃ ↥L := (Fintype.equivFinOfCardEq (by simp)).symm
  let r : Fin L.card ≃ ↥R := (Fintype.equivFinOfCardEq (by simpa using eq)).symm
  let d : Labels L.card m := ⟨fun i => (l i).val,fun j => (r j).val,
    fun _ _ h => l.injective (Subtype.ext h),fun _ _ h => r.injective (Subtype.ext h),
    fun i j h => Set.disjoint_left.mp bip.disjoint (l i).prop (h ▸ (r j).prop)⟩
  let t (e : Edge L.card) : Symbol := if G.Adj (d.L e.1) (d.R e.2) then some (pre (wire d e)) else none
  have edges (e : Edge L.card) : e∈sourceBoard t ↔ G.Adj (d.L e.1) (d.R e.2) := by
    by_cases h : G.Adj (d.L e.1) (d.R e.2) <;> simp [sourceBoard,t,h]
  have cross {u v} (lu : u∈L) (rv : v∈R) (uv : G.Adj u v) :
      ∃ i j,(i,j)∈sourceBoard t ∧ u=d.L i ∧ v=d.R j := by
    obtain ⟨i,hi⟩ := l.surjective ⟨u,lu⟩
    obtain ⟨j,hj⟩ := r.surjective ⟨v,rv⟩
    have ei : d.L i=u := congrArg Subtype.val hi
    have ej : d.R j=v := congrArg Subtype.val hj
    exact ⟨i,j,(edges _).mpr (ei ▸ ej ▸ uv),ei.symm,ej.symm⟩
  have same : graph d (sourceBoard t)=G := by
    ext u v
    constructor
    · rintro ⟨i,j,mem,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (edges _).mp mem
      · exact ((edges _).mp mem).symm
    · intro h
      rcases bip.mem_of_adj h with ⟨lu,rv⟩|⟨ru,lv⟩
      · obtain ⟨i,j,e,p⟩ := cross lu rv h
        exact ⟨i,j,e,Or.inl p⟩
      · obtain ⟨i,j,e,p⟩ := cross lv ru h.symm
        exact ⟨i,j,e,Or.inr p⟩
  have cub := cubic_from_degrees d (sourceBoard t) (fun v => by
    rw [same,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,reg])
  have values (e) (h : e∈sourceBoard t) : t e=some (pre (wire d e)) := if_pos ((edges e).mp h)
  refine ⟨_,d,t,same,cub,?_⟩
  exact (original_at d t G pre same values).trans ((fiala_at d t cub).trans (by rw [reduce_table t cub,table_correct t cub]))
end
end PathExtension

namespace PathExtension.Completion
open Finset

abbrev Cell := Option (Option (Fin 3))
abbrev Table (A B : Type) := A → B → Cell

def support {I : Type} [Fintype I] (r : I → Cell) : Finset I := univ.filter fun i => (r i).isSome
def deg {I : Type} [Fintype I] (r : I → Cell) := (support r).card

def fits {I : Type} (r : I → Cell) (c : I → Fin 3) : Prop :=
  (∀ i j, (r i).isSome → (r j).isSome → c i=c j → i=j) ∧
    ∀ i k, r i=some (some k) → c i=k

def feasible {A B : Type} (t : Table A B) : Prop :=
  ∃ c : A → B → Fin 3, (∀ a, fits (t a) (c a)) ∧ ∀ b, fits (fun a => t a b) (fun a => c a b)

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def marker {X : Type} [DecidableEq X] (base : X) (d : ℕ) (p : X) : Cell :=
  if p=base ∧ d<3 then some none else none

def grow (t : Table I J) : Table (I ⊕ J) (J ⊕ I)
  | .inl a,.inl b => t a b
  | .inr b,.inr a => t a b
  | .inl a,.inr a' => marker a (deg (t a)) a'
  | .inr b,.inl b' => marker b (deg fun a => t a b) b'

theorem marker_mem {X : Type} [DecidableEq X] (a b : X) (d : ℕ) :
    (marker a d b).isSome=true ↔ b=a ∧ d<3 := by
  by_cases h : b=a ∧ d<3 <;> simp [marker,h]

theorem marker_symm {X : Type} [DecidableEq X] (a b : X) (d : X → ℕ) :
    marker a (d a) b = marker b (d b) a := by
  by_cases h : a=b
  · subst b; rfl
  · simp [marker,h,Ne.symm h]

omit [DecidableEq I] [DecidableEq J] in
theorem merge_degree (r : I → Cell) (s : J → Cell) : deg (Sum.elim r s)=deg r+deg s := by
  have e : support (Sum.elim r s) = (support r).disjSum (support s) := by
    ext x; cases x <;> simp [support]
  rw [deg,e,card_disjSum]; rfl

theorem marker_degree {X : Type} [Fintype X] [DecidableEq X] (a : X) (d : ℕ) :
    deg (marker a d) = if d<3 then 1 else 0 := by
  have e : support (marker a d) = if d<3 then {a} else ∅ := by
    ext b
    by_cases h : d<3 <;> simp [support,marker_mem,h]
  rw [deg,e]; split <;> simp

def inc (d : ℕ) := if d<3 then d+1 else d

theorem inc_add (d : ℕ) : d+(if d<3 then 1 else 0)=inc d := by
  by_cases h : d<3 <;> simp [inc,h]

theorem row_degree (t : Table I J) (v : I ⊕ J) :
    deg (grow t v) = inc (Sum.elim (fun a => deg (t a)) (fun b => deg (fun a => t a b)) v) := by
  cases v with
  | inl a =>
    have e : grow t (.inl a) = Sum.elim (t a) (marker a (deg (t a))) := by funext b; cases b <;> rfl
    rw [e,merge_degree,marker_degree]
    exact inc_add _
  | inr b =>
    have e : grow t (.inr b) = Sum.elim (marker b (deg fun a => t a b)) (fun a => t a b) := by funext a; cases a <;> rfl
    rw [e,merge_degree,marker_degree]
    exact (Nat.add_comm _ _).trans (inc_add _)

theorem col_degree (t : Table I J) (v : J ⊕ I) :
    deg (fun x => grow t x v) = inc (Sum.elim (fun b => deg (fun a => t a b)) (fun a => deg (t a)) v) := by
  cases v with
  | inl b =>
    have e : (fun x => grow t x (.inl b)) = Sum.elim (fun a => t a b) (marker b (deg fun a => t a b)) := by
      funext x; cases x with
      | inl => rfl
      | inr j => exact marker_symm j b (fun z => deg fun a => t a z)
    rw [e,merge_degree,marker_degree]
    exact inc_add _
  | inr a =>
    have e : (fun x => grow t x (.inr a)) = Sum.elim (marker a (deg (t a))) (t a) := by
      funext x; cases x with
      | inl j => exact marker_symm j a (fun z => deg (t z))
      | inr => rfl
    rw [e,merge_degree,marker_degree]
    exact (Nat.add_comm _ _).trans (inc_add _)
end

section
variable {I J : Type}
theorem merge_fits (r : I → Cell) (s : J → Cell) (f : I → Fin 3) (g : J → Fin 3)
    (hr : fits r f) (hs : fits s g) (disjoint : ∀ i j, (r i).isSome → (s j).isSome → f i≠g j) :
    fits (Sum.elim r s) (Sum.elim f g) := by
  constructor
  · rintro (i|j) (k|l) hi hk e
    · exact congrArg Sum.inl (hr.1 i k hi hk e)
    · exact (disjoint i l hi hk e).elim
    · exact (disjoint k j hk hi e.symm).elim
    · exact congrArg Sum.inr (hs.1 j l hi hk e)
  · rintro (i|j) k h
    · exact hr.2 i k h
    · exact hs.2 j k h

theorem marker_fits [DecidableEq J] (a : J) (d : ℕ) (g : J → Fin 3) : fits (marker a d) g := by
  constructor
  · intro j l hj hl _
    exact ((marker_mem a j d).mp hj).1.trans ((marker_mem a l d).mp hl).1.symm
  · intro i k h
    by_cases e : i=a ∧ d<3 <;> simp [marker,e] at h

variable [Fintype I]
noncomputable def spare (r : I → Cell) (c : I → Fin 3) : Fin 3 :=
  Classical.epsilon fun k => ∀ i,(r i).isSome → c i≠k

theorem spare_free (r : I → Cell) (c : I → Fin 3) (d : deg r<3) :
    ∀ i,(r i).isSome → c i≠spare r c := by
  classical
  unfold spare
  apply Classical.epsilon_spec (p := fun k : Fin 3 => ∀ i,(r i).isSome → c i≠k)
  by_contra! h
  have sub : univ ⊆ (support r).image c := by
    intro k _
    obtain ⟨i,hi,eq⟩ := h k
    exact mem_image.mpr ⟨i,by simpa [support] using hi,eq⟩
  have bound := (card_le_card sub).trans card_image_le
  change (support r).card<3 at d
  exact (Nat.not_le_of_gt d) (by simpa using bound)

theorem fill_disjoint [DecidableEq J] (r : I → Cell) (c : I → Fin 3) (a : J) (g : J → Fin 3)
    (value : g a=spare r c) : ∀ i j, (r i).isSome → (marker a (deg r) j).isSome → c i≠g j := by
  intro i j hi hj
  obtain ⟨rfl,h⟩ := (marker_mem a j _).mp hj
  rw [value]
  exact spare_free r c h i hi

end
end PathExtension.Completion

namespace PathExtension.Completion
open Finset

def flip {A B C : Type} (t : A → B → C) (b : B) (a : A) := t a b

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def diagonal {X : Type} [DecidableEq X] (f : X → Fin 3) (a b : X) := if a=b then f a else 0

theorem diagonal_symm {X : Type} [DecidableEq X] (f : X → Fin 3) (a b : X) :
    diagonal f a b = diagonal f b a := by
  by_cases h : a=b
  · subst b; rfl
  · simp [diagonal,h,Ne.symm h]

noncomputable def liftColor (t : Table I J) (c : I → J → Fin 3) : I ⊕ J → J ⊕ I → Fin 3
  | .inl a,.inl b => c a b
  | .inr b,.inr a => c a b
  | .inl a,.inr j => diagonal (fun z => spare (t z) (c z)) a j
  | .inr b,.inl j => diagonal (fun z => spare (flip t z) (flip c z)) b j

theorem flip_grow (t : Table I J) : flip (grow t) = grow (flip t) := by
  funext x y
  rcases x with b|a <;> rcases y with i|j
  · rfl
  · exact marker_symm j b (fun z => deg (flip t z))
  · exact marker_symm i a (fun z => deg (t z))
  · rfl

omit [Fintype I] [Fintype J] in
theorem flip_lift (t : Table I J) (c : I → J → Fin 3) :
    flip (liftColor t c) = liftColor (flip t) (flip c) := by
  funext x y
  rcases x with b|a <;> rcases y with i|j
  · rfl
  · exact diagonal_symm (fun z => spare (flip t z) (flip c z)) j b
  · exact diagonal_symm (fun z => spare (t z) (c z)) i a
  · rfl

theorem lift_rows (t : Table I J) (c : I → J → Fin 3)
    (rows : ∀ a,fits (t a) (c a)) (cols : ∀ b,fits (flip t b) (flip c b)) (z : I ⊕ J) :
    fits (grow t z) (liftColor t c z) := by
  cases z with
  | inl a =>
    let g := diagonal (fun z => spare (t z) (c z)) a
    have eq : grow t (.inl a) = Sum.elim (t a) (marker a (deg (t a))) := by funext j; cases j <;> rfl
    have e : liftColor t c (.inl a) = Sum.elim (c a) g := by funext j; cases j <;> rfl
    rw [eq,e]
    exact merge_fits _ _ _ _ (rows a) (marker_fits _ _ _)
      (fill_disjoint _ _ a g (by simp [g,diagonal]))
  | inr b =>
    let g := diagonal (fun z => spare (flip t z) (flip c z)) b
    have eq : grow t (.inr b) = Sum.elim (marker b (deg (flip t b))) (flip t b) := by funext j; cases j <;> rfl
    have e : liftColor t c (.inr b) = Sum.elim g (flip c b) := by funext j; cases j <;> rfl
    rw [eq,e]
    exact merge_fits _ _ _ _ (marker_fits _ _ _) (cols b)
      (fun j i hj hi => (fill_disjoint (flip t b) (flip c b) b g (by simp [g,diagonal]) i j hi hj).symm)

theorem grow_feasible (t : Table I J) : feasible (grow t) ↔ feasible t := by
  constructor
  · rintro ⟨c,rows,cols⟩
    have restrict {A B : Type} (p : A ⊕ B → Cell) (f : A ⊕ B → Fin 3) (h : fits p f) :
        fits (fun i : A => p (.inl i)) (fun i : A => f (.inl i)) :=
      ⟨fun i j hi hj e => Sum.inl.inj (h.1 _ _ hi hj e),fun i k hk => h.2 _ k hk⟩
    exact ⟨fun a b => c (.inl a) (.inl b),
      fun a => restrict _ _ (rows (.inl a)),fun b => restrict _ _ (cols (.inl b))⟩
  · rintro ⟨c,rows,cols⟩
    refine ⟨liftColor t c,lift_rows t c rows cols,?_⟩
    intro v
    change fits (flip (grow t) v) (flip (liftColor t c) v)
    rw [flip_grow,flip_lift]
    exact lift_rows (flip t) (flip c) cols rows v
end

def inRange {A B : Type} [Fintype A] [Fintype B] (t : Table A B) (n : ℕ) : Prop :=
  (∀ a, n≤deg (t a) ∧ deg (t a)≤3) ∧ ∀ b, n≤deg (flip t b) ∧ deg (flip t b)≤3

theorem inc_range (n d : ℕ) (h : n≤d ∧ d≤3) : min 3 (n+1) ≤ inc d ∧ inc d≤3 := by
  unfold inc
  split <;> omega

theorem grow_range {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : Table A B) (n : ℕ) (h : inRange t n) : inRange (grow t) (min 3 (n+1)) := by
  constructor
  · intro v
    rw [row_degree]
    cases v with
    | inl a => exact inc_range _ _ (h.1 a)
    | inr b => exact inc_range _ _ (h.2 b)
  · intro v
    change _ ≤ deg (fun x => grow t x v) ∧ deg (fun x => grow t x v) ≤ _
    rw [col_degree]
    cases v with
    | inl b => exact inc_range _ _ (h.2 b)
    | inr a => exact inc_range _ _ (h.1 a)

abbrev completed {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (t : Table A B) :=
  grow (grow (grow t))

theorem completion_cubic {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : Table A B) (h : inRange t 0) : inRange (completed t) 3 :=
  grow_range _ 2 (grow_range _ 1 (grow_range _ 0 h))

theorem completion_extends {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : Table A B) : feasible (completed t) ↔ feasible t :=
  (grow_feasible _).trans ((grow_feasible _).trans (grow_feasible _))

end PathExtension.Completion

namespace PathExtension.Completion
open Finset

def pull {I J A B : Type} (e : A ≃ I) (f : B ≃ J) (t : Table I J) : Table A B :=
  fun a b => t (e a) (f b)

theorem degree_pull {I A : Type} [Fintype I] [Fintype A] (e : A ≃ I) (r : I → Cell) :
    deg (fun a => r (e a)) = deg r := by
  classical
  have s : (support (fun a => r (e a))).map e.toEmbedding = support r := by
    ext i; simp [support]
  rw [deg,deg,←s,card_map]

theorem fits_pull {I A : Type} (e : A ≃ I) (r : I → Cell) (c : I → Fin 3) (h : fits r c) :
    fits (fun a => r (e a)) (fun a => c (e a)) :=
  ⟨fun _ _ ha hb eq => e.injective (h.1 _ _ ha hb eq),fun a => h.2 (e a)⟩

theorem feasible_pull {I J A B : Type} (e : A ≃ I) (f : B ≃ J) (t : Table I J) (h : feasible t) :
    feasible (pull e f t) := by
  obtain ⟨c,r,s⟩ := h
  exact ⟨fun a b => c (e a) (f b),fun a => fits_pull f _ _ (r (e a)),fun b => fits_pull e _ _ (s (f b))⟩

theorem pull_iff {I J A B : Type} (e : A ≃ I) (f : B ≃ J) (t : Table I J) :
    feasible (pull e f t) ↔ feasible t := by
  refine ⟨fun h => ?_,feasible_pull e f t⟩
  have q := feasible_pull e.symm f.symm _ h
  have eq : pull e.symm f.symm (pull e f t) = t := by funext i j; simp [pull]
  rwa [eq] at q

theorem pull_range {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (e : A ≃ I) (f : B ≃ J) (t : Table I J) (k : ℕ) (h : inRange t k) : inRange (pull e f t) k := by
  constructor
  · intro a
    change k≤deg (fun b => t (e a) (f b)) ∧ deg (fun b => t (e a) (f b))≤3
    rw [degree_pull f (t (e a))]
    exact h.1 (e a)
  · intro b
    change k≤deg (fun a => t (e a) (f b)) ∧ deg (fun a => t (e a) (f b))≤3
    rw [degree_pull e (fun i => t i (f b))]
    exact h.2 (f b)

def squareGrow {m n : ℕ} (t : Table (Fin m) (Fin n)) : Table (Fin (m+n)) (Fin (m+n)) :=
  pull finSumFinEquiv.symm ((finCongr (Nat.add_comm m n)).trans finSumFinEquiv.symm) (grow t)

theorem square_iff {m n} (t : Table (Fin m) (Fin n)) : feasible (squareGrow t) ↔ feasible t :=
  (pull_iff _ _ _).trans (grow_feasible t)

theorem square_range {m n} (t : Table (Fin m) (Fin n)) (k : ℕ) (h : inRange t k) :
    inRange (squareGrow t) (min 3 (k+1)) := pull_range _ _ _ _ (grow_range t k h)

def number {m n} (t : Table (Fin m) (Fin n)) := squareGrow (squareGrow (squareGrow t))

theorem number_cubic {m n} (t : Table (Fin m) (Fin n)) (h : inRange t 0) :
    inRange (number t) 3 := square_range _ 2 (square_range _ 1 (square_range _ 0 h))

theorem number_iff {m n} (t : Table (Fin m) (Fin n)) : feasible (number t) ↔ feasible t :=
  (square_iff _).trans ((square_iff _).trans (square_iff _))

end PathExtension.Completion

namespace PathExtension.Completion
open Finset OMA.S_mo_267038

def cells {n} (t : Table (Fin n) (Fin n)) : Edge n → Symbol := fun e => t e.1 e.2

theorem cell_mem {n} (t : Table (Fin n) (Fin n)) (i j : Fin n) :
    (i,j) ∈ sourceBoard (cells t) ↔ (t i j).isSome := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩

theorem row_size {n} (t : Table (Fin n) (Fin n)) (i : Fin n) :
    (row (sourceBoard (cells t)) i).card = deg (t i) := by
  classical
  let emb : Fin n ↪ Edge n := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  have e : (support (t i)).map emb = row (sourceBoard (cells t)) i := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_map.mp h
      change (i,j)=(a,b) at eq
      cases eq
      exact mem_filter.mpr ⟨(cell_mem t _ _).mpr (mem_filter.mp hj).2,rfl⟩
    · intro h
      obtain ⟨he,ei⟩ := mem_filter.mp h
      change a=i at ei
      subst a
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,(cell_mem t _ _).mp he⟩,rfl⟩
  rw [←e,card_map]; rfl

theorem col_size {n} (t : Table (Fin n) (Fin n)) (j : Fin n) :
    (col (sourceBoard (cells t)) j).card = deg (flip t j) := by
  classical
  let emb : Fin n ↪ Edge n := ⟨fun i => (i,j), fun _ _ h => congrArg Prod.fst h⟩
  have e : (support (flip t j)).map emb = col (sourceBoard (cells t)) j := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨i,hi,eq⟩ := mem_map.mp h
      change (i,j)=(a,b) at eq
      cases eq
      exact mem_filter.mpr ⟨(cell_mem t _ _).mpr (mem_filter.mp hi).2,rfl⟩
    · intro h
      obtain ⟨he,ej⟩ := mem_filter.mp h
      change b=j at ej
      subst b
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(cell_mem t _ _).mp he⟩,rfl⟩
  rw [←e,card_map]; rfl

theorem registered_cubic {n} (t : Table (Fin n) (Fin n)) (r : inRange t 3) :
    cubic (sourceBoard (cells t)) :=
  ⟨fun i => (row_size t i).trans (Nat.le_antisymm (r.1 i).2 (r.1 i).1),
   fun j => (col_size t j).trans (Nat.le_antisymm (r.2 j).2 (r.2 j).1)⟩

theorem compatible_iff {n} (t : Table (Fin n) (Fin n)) (r : inRange t 3) :
    compatible (cells t) ↔ feasible t := by
  have reg := registered_cubic t r
  constructor
  · rintro ⟨c,hc,pins⟩
    have good := (proper_iff _ c reg).mpr hc
    refine ⟨fun i j => c (i,j),fun i => ⟨?_,?_⟩,fun j => ⟨?_,?_⟩⟩
    · intro j k hj hk e
      by_contra ne
      exact good (i,j) ((cell_mem t i j).mpr hj) (i,k) ((cell_mem t i k).mpr hk)
        (fun p => ne (congrArg Prod.snd p)) (Or.inl rfl) e
    · exact fun j k hk => pins (i,j) k hk
    · intro a b ha hb e
      by_contra ne
      exact good (a,j) ((cell_mem t a j).mpr ha) (b,j) ((cell_mem t b j).mpr hb)
        (fun p => ne (congrArg Prod.fst p)) (Or.inr rfl) e
    · exact fun i k hk => pins (i,j) k hk
  · rintro ⟨c,rows,cols⟩
    refine ⟨fun e => c e.1 e.2,(proper_iff _ _ reg).mp ?_,fun e k hk => (rows e.1).2 e.2 k hk⟩
    rintro ⟨i,j⟩ he ⟨k,l⟩ hf diff (same|same) e
    · change i=k at same
      subst k
      have jl := (rows i).1 j l ((cell_mem t _ _).mp he) ((cell_mem t _ _).mp hf) e
      exact diff (jl ▸ rfl)
    · change j=l at same
      subst l
      have ik := (cols j).1 i k ((cell_mem t _ _).mp he) ((cell_mem t _ _).mp hf) e
      exact diff (ik ▸ rfl)

/-- A rectangular subcubic table is sent to a promised instance of the actual path problem. -/
def cubeWord {m n} (t : Table (Fin m) (Fin n)) := sourceWord (cells (number t))

theorem source_iff {m n} (t : Table (Fin m) (Fin n)) (h : inRange t 0) :
    sourceLanguage (cubeWord t) ↔ feasible t := by
  have r := number_cubic t h
  rw [reduce_exact,cubeWord,reduce_table _ (registered_cubic _ r),table_correct _ (registered_cubic _ r)]
  exact (compatible_iff _ r).trans (number_iff t)

theorem target_iff {m n} (t : Table (Fin m) (Fin n)) (h : inRange t 0) :
    Recognition (reduceWord (cubeWord t)) ↔ feasible t :=
  (reduce_exact _).symm.trans (source_iff t h)

theorem target_promised {m n} (t : Table (Fin m) (Fin n)) :
    promised (reduceWord (cubeWord t)) := reduce_promised _

theorem source_length {n} (t : Edge n → Symbol) : (sourceWord t).length = n+1+3*n*n := by
  have l := flat_length (pairs n) (fun e => symbolBits (t e)) 3 (fun e => symbol_length _)
  simp only [sourceWord,List.length_append,List.length_replicate,List.length_cons]
  rw [l]
  simp only [pairs,List.length_map,List.length_finRange]
  ring

theorem cube_length {m n} (t : Table (Fin m) (Fin n)) :
    (cubeWord t).length = 4*(m+n)+1+48*(m+n)^2 := by
  unfold cubeWord
  rw [source_length]
  ring

end PathExtension.Completion

namespace PathExtension.PortSearch
open PathExtension.Completion

abbrev Slot (I J : Type) := (I × J) × Option (Fin 3)
abbrev Choice (I J : Type) := (I × J) × Fin 3

def permits (p : Option (Fin 3)) (k : Fin 3) : Bool := p.elim true (fun a => a==k)

section
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def agree (a b : Choice I J) : Bool :=
  if a.1=b.1 then a.2==b.2 else (a.1.1!=b.1.1 && a.1.2!=b.1.2) || a.2!=b.2

theorem agree_self (a : Choice I J) : agree a a=true := by simp [agree]

theorem agree_comm (a b : Choice I J) : agree a b=agree b a := by
  unfold agree
  by_cases h : a.1=b.1
  · rw [if_pos h,if_pos h.symm]
    exact Bool.beq_comm
  · rw [if_neg h,if_neg (Ne.symm h)]
    rw [bne_comm (a := a.1.1) (b := b.1.1),bne_comm (a := a.1.2) (b := b.1.2),bne_comm (a := a.2) (b := b.2)]

def Good (vals : List (Choice I J)) : Prop := ∀ x∈vals,∀ y∈vals,agree x y=true

theorem good_subset {a b : List (Choice I J)} (s : a⊆b) (g : Good b) : Good a :=
  fun x hx y hy => g x (s hx) y (s hy)

theorem good_cons {x : Choice I J} {xs : List (Choice I J)} :
    Good (x::xs) ↔ Good xs ∧ xs.all (agree x)=true := by
  constructor
  · intro h
    exact ⟨good_subset (List.subset_cons_self x xs) h,List.all_eq_true.mpr fun y hy =>
      h x (by simp) y (by simp [hy])⟩
  · rintro ⟨g,ok⟩ a ha b hb
    rcases List.mem_cons.mp ha with eq|ina
    · subst a
      rcases List.mem_cons.mp hb with eq|inb
      · subst b; exact agree_self _
      · exact List.all_eq_true.mp ok _ inb
    · rcases List.mem_cons.mp hb with eq|inb
      · subst b
        rw [agree_comm]
        exact List.all_eq_true.mp ok _ ina
      · exact g _ ina _ inb

def realizes (p : Slot I J) (a : Choice I J) := p.1=a.1 ∧ permits p.2 a.2=true

def search : List (Slot I J) → List (Choice I J) → Bool
  | [],_ => true
  | (e,p)::ps,seen => (List.finRange 3).any fun k =>
      permits p k && seen.all (agree (e,k)) && search ps ((e,k)::seen)

theorem search_exact (ps : List (Slot I J)) (seen : List (Choice I J)) (g : Good seen) :
    search ps seen=true ↔ ∃ vals, List.Forall₂ realizes ps vals ∧ Good (vals.reverse++seen) := by
  induction ps generalizing seen with
  | nil =>
    constructor
    · intro _; exact ⟨[],.nil,g⟩
    · intro _; rfl
  | cons p ps ih =>
    obtain ⟨e,p⟩ := p
    simp only [search,List.any_eq_true,Bool.and_eq_true,List.mem_finRange,true_and]
    constructor
    · rintro ⟨k,⟨allow,ok⟩,rest⟩
      obtain ⟨out,rel,full⟩ := (ih _ (good_cons.mpr ⟨g,ok⟩)).mp rest
      exact ⟨(e,k)::out,.cons ⟨rfl,allow⟩ rel,by simpa [List.append_assoc] using full⟩
    · rintro ⟨out,rel,full⟩
      cases rel with
      | cons matchHead rel =>
        rename_i v vs
        obtain ⟨e',k⟩ := v
        obtain ⟨eq,allow⟩ := matchHead
        change e=e' at eq
        subst e'
        have all : Good (vs.reverse++(e,k)::seen) := by simpa [List.append_assoc] using full
        have g' : Good ((e,k)::seen) := good_subset (by intro z hz; exact List.mem_append_right _ hz) all
        exact ⟨k,⟨allow,(good_cons.mp g').2⟩,(ih _ g').mpr ⟨vs,rel,all⟩⟩

omit [DecidableEq I] [DecidableEq J] in
theorem related_left {ps : List (Slot I J)} {vals : List (Choice I J)} (h : List.Forall₂ realizes ps vals)
    (p : Slot I J) (hp : p∈ps) : ∃ z∈vals,realizes p z := by
  induction h with
  | nil => simp at hp
  | cons hr _ ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,by simp,hr⟩
    · obtain ⟨v,hv,m⟩ := ih hp
      exact ⟨v,by simp [hv],m⟩

def lookup (v : List (Choice I J)) (e : I × J) : Fin 3 :=
  ((v.find? fun z => z.1==e).map Prod.snd).getD 0

theorem lookup_mem (v : List (Choice I J)) (g : Good v) (z : Choice I J) (hz : z∈v) :
    lookup v z.1=z.2 := by
  have someH : (v.find? fun a => a.1==z.1).isSome :=
    List.find?_isSome.mpr ⟨z,hz,by simp⟩
  cases h : v.find? (fun a => a.1==z.1) with
  | none => simp [h] at someH
  | some b =>
    have pred : (b.1==z.1)=true := List.find?_some (p := fun a : Choice I J => a.1==z.1) h
    have eq := beq_iff_eq.mp pred
    have agree := g b (List.mem_of_find?_eq_some h) z hz
    simpa [lookup,h,PathExtension.PortSearch.agree,eq] using agree

def covers (t : Table I J) (ps : List (Slot I J)) : Prop :=
  ∀ i j p, ((i,j),p)∈ps ↔ t i j=some p

theorem feasible_of_search (t : Table I J) (ps : List (Slot I J)) (cov : covers t ps)
    (accepted : search ps []=true) : feasible t := by
  obtain ⟨v,rel,revGood⟩ := (search_exact ps [] (by intro x hx; simp at hx)).mp accepted
  have g : Good v := fun x hx y hy => revGood x (by simpa using hx) y (by simpa using hy)
  let c (i : I) (j : J) := lookup v (i,j)
  have hit (i : I) (j : J) (p : Option (Fin 3)) (h : t i j=some p) :
      ((i,j),c i j)∈v ∧ permits p (c i j)=true := by
    obtain ⟨⟨⟨a,b⟩,k⟩,mem,eq,allow⟩ := related_left rel _ ((cov i j p).mpr h)
    change (i,j)=(a,b) at eq
    cases eq
    have value : c i j=k := lookup_mem v g _ mem
    exact value.symm ▸ ⟨mem,allow⟩
  have member (i : I) (j : J) (h : (t i j).isSome) : ((i,j),c i j)∈v := by
    obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp h
    exact (hit i j p h).1
  have fixed (i : I) (j : J) (k : Fin 3) (h : t i j=some (some k)) : c i j=k :=
    (beq_iff_eq.mp (hit i j _ h).2).symm
  refine ⟨c,fun i => ⟨?_,fixed i⟩,fun j => ⟨?_,fun i => fixed i j⟩⟩
  · intro a b ha hb eq
    by_contra ne
    have yes := g _ (member i a ha) _ (member i b hb)
    simp [agree,ne,eq] at yes
  · intro a b ha hb eq
    by_contra ne
    have yes := g _ (member a j ha) _ (member b j hb)
    simp [agree,ne,eq] at yes

theorem search_of_feasible (t : Table I J) (ps : List (Slot I J)) (cov : covers t ps)
    (ok : feasible t) : search ps []=true := by
  obtain ⟨c,rows,cols⟩ := ok
  let color (p : Slot I J) : Choice I J := (p.1,c p.1.1 p.1.2)
  have rel (q : List (Slot I J)) (hq : q⊆ps) : List.Forall₂ realizes q (q.map color) := by
    induction q with
    | nil => exact .nil
    | cons p q ih =>
      obtain ⟨⟨i,j⟩,_|k⟩ := p
      · exact .cons ⟨rfl,rfl⟩ (ih (fun _ h => hq (by simp [h])))
      · have pin := (rows i).2 j k ((cov i j (some k)).mp (hq (by simp)))
        exact .cons ⟨rfl,by simp [permits,color,pin]⟩ (ih (fun _ h => hq (by simp [h])))
  have g : Good (ps.map color) := by
    rintro _ a _ b
    obtain ⟨⟨⟨i,j⟩,p⟩,ha,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨⟨i',j'⟩,q⟩,hb,rfl⟩ := List.mem_map.mp b
    have ha' : (t i j).isSome := by simp [(cov i j p).mp ha]
    have hb' : (t i' j').isSome := by simp [(cov i' j' q).mp hb]
    by_cases r : i=i' <;> by_cases s : j=j'
    · subst i'; subst j'; exact agree_self _
    · subst i'
      have ne : c i j ≠ c i j' := fun e => s ((rows i).1 _ _ ha' hb' e)
      simp [agree,color,s,ne]
    · subst j'
      have ne : c i j ≠ c i' j := fun e => r ((cols j).1 _ _ ha' hb' e)
      simp [agree,color,r,ne]
    · simp [agree,color,r,s]
  apply (search_exact ps [] (by intro x hx; simp at hx)).mpr
  exact ⟨_,rel ps (fun _ h => h),fun x hx y hy => g x (by simpa using hx) y (by simpa using hy)⟩

theorem search_iff (t : Table I J) (ps : List (Slot I J)) (cov : covers t ps) :
    search ps [] = true ↔ feasible t := ⟨feasible_of_search t ps cov,search_of_feasible t ps cov⟩

end
end PathExtension.PortSearch

namespace PathExtension.Clause
open Completion PortSearch

def table {I J : Type} [DecidableEq I] [DecidableEq J] (ps : List (PortSearch.Slot I J)) (i : I) (j : J) : Cell :=
  ps.lookup (i,j)

theorem list_mem_lookup {K V : Type} [BEq K] [LawfulBEq K] (s : List (K × V)) (h : (s.map Prod.fst).Nodup)
    (k : K) (v : V) : (k,v)∈s ↔ s.lookup k = some v := by
  classical
  induction s with
  | nil => simp
  | cons kv s ih =>
    obtain ⟨a,b⟩ := kv
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    by_cases e : k=a
    · subst a
      have no : (k,v)∉s := fun hv => fresh (List.mem_map.mpr ⟨(k,v),hv,rfl⟩)
      simp [no,eq_comm]
    · simpa [List.lookup_cons,e,show (k==a)=false by simpa using e] using ih nd

theorem list_covers {I J : Type} [DecidableEq I] [DecidableEq J] (s : List (PortSearch.Slot I J))
    (d : (s.map Prod.fst).Nodup) : covers (table s) s := fun i j p => list_mem_lookup s d (i,j) p

/-- Fiala, Figure 3.3: the two fixed diamond spokes, the three terminals, then the internal edges.
The bipartition of the right-hand diamond is reversed across its two attachment edges. -/
def slots (x y z : Fin 3) : List (PortSearch.Slot (Fin 9) (Fin 9)) := [
  ((7,4),some 0),((8,5),some 1),
  ((1,6),some x),((2,7),some y),((3,8),some z),
  ((5,4),none),((6,4),none),((5,5),none),((6,5),none),((5,2),none),((6,1),none),
  ((1,0),none),((1,2),none),((2,0),none),((2,3),none),((3,1),none),((3,3),none),
  ((0,0),none),((0,1),none),((4,2),none),((4,3),none)]

theorem slots_nodup (x y z : Fin 3) : ((slots x y z).map Prod.fst).Nodup := by
  change ((slots 0 0 0).map Prod.fst).Nodup
  decide

def shade (b : Bool) : Fin 3 := if b then 1 else 0
def test (x y z : Bool) : Bool := search (slots (shade x) (shade y) (shade z)) []
def nae (x y z : Bool) : Bool := !((x==y) && (y==z))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem test_nae (x y z : Bool) : test x y z = nae x y z := by
  cases x <;> cases y <;> cases z <;> decide

theorem clause_feasible (x y z : Bool) :
    feasible (table (slots (shade x) (shade y) (shade z))) ↔ nae x y z=true := by
  rw [← test_nae]
  exact (search_iff _ _ (list_covers _ (slots_nodup _ _ _))).symm

end PathExtension.Clause

namespace PathExtension.Variable
open PathExtension.Clause

/-- Three incident edges use all three colors. -/
def tri (a b c : Fin 3) : Prop := a≠b ∧ b≠c ∧ a≠c
instance (a b c : Fin 3) : Decidable (tri a b c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- One red anchor and one green anchor of Fiala's variable cycle.
The positive junction uses the red-side color of the next segment. -/
def segment (a b c d nextA pos neg : Fin 3) : Prop :=
  tri a b 0 ∧ tri c d 1 ∧ tri b c neg ∧ tri d nextA pos
instance (a b c d nextA pos neg : Fin 3) : Decidable (segment a b c d nextA pos neg) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem local_order : ∀ a b c d nextA pos neg : Fin 3,
    segment a b c d nextA pos neg → (nextA=2 → c=2) ∧ (c=2 → a=2) := by decide

theorem local_output : ∀ (a b c d nextA pos neg : Fin 3) (v : Bool),
    segment a b c d nextA pos neg → nextA≠0 →
    decide (a=2)=v → decide (nextA=2)=v → decide (c=2)=v → pos=shade v ∧ neg=shade (!v) := by decide

open Fin.NatCast in
/-- A monotone implication around a finite cycle makes the Boolean signal constant. -/
theorem cycle_constant {k : ℕ} (p : Fin (k+1) → Prop) (step : ∀ i,p (i+1) → p i) (i j : Fin (k+1)) :
    p i ↔ p j := by
  have move (u : Fin (k+1)) (n : ℕ) : p (u+(n : Fin (k+1))) → p u := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact fun h => ih (step (u+(n : Fin (k+1))) (by simpa [Nat.cast_succ,add_assoc] using h))
  have once (a b : Fin (k+1)) : p a → p b := by
    have e : b+((a-b).val : Fin (k+1))=a := by simp
    simpa only [e] using move b (a-b).val
  exact ⟨once i j,once j i⟩

def arrangement {k : ℕ} (pos neg : Fin (k+1) → Fin 3) : Prop :=
  ∃ a b c d : Fin (k+1) → Fin 3, ∀ i,segment (a i) (b i) (c i) (d i) (a (i+1)) (pos (i+1)) (neg i)

theorem signatures {k : ℕ} (pos neg : Fin (k+1) → Fin 3) :
    arrangement pos neg ↔ ∃ v : Bool,∀ i,pos i=shade v ∧ neg i=shade (!v) := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    have ord (i) := local_order _ _ _ _ _ _ _ (h i)
    have eq (i j) := cycle_constant (fun t => a t=2) (fun t => (ord t).2 ∘ (ord t).1) i j
    let v := decide (a 0=2)
    have av (i) : decide (a i=2)=v := by
      apply Bool.eq_iff_iff.mpr
      simpa [v] using eq i 0
    have cv (i) : decide (c i=2)=v := by
      apply Bool.eq_iff_iff.mpr
      simp only [v,decide_eq_true_eq]
      exact ⟨(eq i 0).mp ∘ (ord i).2,(ord i).1 ∘ (eq 0 (i+1)).mp⟩
    have out (i) := local_output _ _ _ _ _ _ _ v (h i) (h (i+1)).1.2.2 (av i) (av (i+1)) (cv i)
    exact ⟨v,fun i => ⟨by simpa using (out (i-1)).1,(out i).2⟩⟩
  · rintro ⟨v,h⟩
    refine ⟨fun _ => if v then 2 else 1,fun _ => if v then 1 else 2,
      fun _ => if v then 2 else 0,fun _ => if v then 0 else 2,fun i => ?_⟩
    rw [(h (i+1)).1,(h i).2]
    cases v <;> dsimp only <;> decide

end PathExtension.Variable

namespace PathExtension.Variable
open Completion
variable {I : Type} [DecidableEq I]

def single (a : I) (k : Fin 3) (i : I) : Cell := if i=a then some (some k) else none
def fork (a b c : I) (k : Fin 3) (i : I) : Cell :=
  if i=a ∨ i=b then some none else single c k i

theorem single_fits (a : I) (k : Fin 3) (f : I → Fin 3) : fits (single a k) f ↔ f a=k := by
  constructor
  · intro h; exact h.2 a k (by simp [single])
  · intro e
    constructor
    · intro i j hi hj _
      have mem (x : I) : (single a k x).isSome=true ↔ x=a := by by_cases h : x=a <;> simp [single,h]
      exact ((mem i).mp hi).trans ((mem j).mp hj).symm
    · intro i l h
      by_cases eq : i=a
      · subst i; simpa [single,e] using h
      · simp [single,eq] at h

theorem fork_fits (a b c : I) (ab : a≠b) (bc : b≠c) (ac : a≠c) (k : Fin 3) (f : I → Fin 3) :
    fits (fork a b c k) f ↔ tri (f a) (f b) (f c) ∧ f c=k := by
  have mem (i : I) : (fork a b c k i).isSome=true ↔ i=a ∨ i=b ∨ i=c := by
    by_cases x : i=a ∨ i=b <;> by_cases y : i=c <;> simp_all [fork,single]
  have pin (i : I) (l : Fin 3) : fork a b c k i=some (some l) ↔ i=c ∧ k=l := by
    by_cases y : i=c
    · subst i; simp [fork,single,Ne.symm ac,Ne.symm bc]
    · by_cases x : i=a ∨ i=b <;> simp [fork,single,y,x]
  constructor
  · intro h
    have distinct (i j : I) (hi : i=a ∨ i=b ∨ i=c) (hj : j=a ∨ j=b ∨ j=c) (ne : i≠j) : f i≠f j :=
      fun e => ne (h.1 _ _ ((mem _).mpr hi) ((mem _).mpr hj) e)
    exact ⟨⟨distinct a b (by simp) (by simp) ab,distinct b c (by simp) (by simp) bc,
      distinct a c (by simp) (by simp) ac⟩,h.2 _ _ ((pin c k).mpr ⟨rfl,rfl⟩)⟩
  · rintro ⟨⟨dab,dbc,dac⟩,hk⟩
    constructor
    · intro i j hi hj eq
      rcases (mem i).mp hi with rfl|rfl|rfl <;> rcases (mem _).mp hj with rfl|rfl|rfl <;> simp_all
    · intro i l h
      obtain ⟨rfl,rfl⟩ := (pin _ _).mp h
      exact hk
end PathExtension.Variable

namespace PathExtension.Variable
open Completion Clause

inductive Tag | red | green | pos | neg deriving DecidableEq
instance : Fintype Tag := ⟨{.red,.green,.pos,.neg},by intro t; cases t <;> decide⟩
open Tag
abbrev Node (k : ℕ) := Tag × Fin (k+1)

def variableTable {k} (p n : Fin (k+1) → Fin 3) : Table (Node k) (Node k)
  | (red,i),(pos,j) | (red,i),(neg,j) | (green,i),(neg,j) => if j=i then some none else none
  | (green,i),(pos,j) => if j=i+1 then some none else none
  | (red,i),(red,j) => single i 0 j
  | (green,i),(green,j) => single i 1 j
  | (pos,i),(pos,j) => single i (p i) j
  | (neg,i),(neg,j) => single i (n i) j
  | _,_ => none

theorem shift_edge {k} (i j : Fin (k+1)) : j=i+1 ↔ i=j-1 := by
  constructor
  · intro h; rw [h,add_sub_cancel_right]
  · intro h; rw [h,sub_add_cancel]

section
variable {k : ℕ} (p n : Fin (k+1) → Fin 3) (i : Fin (k+1))

theorem red_row : variableTable p n (red,i) = fork (pos,i) (neg,i) (red,i) 0 := by
  funext ⟨t,j⟩
  cases t <;> simp [variableTable,fork,single]

theorem green_row : variableTable p n (green,i) = fork (neg,i) (pos,i+1) (green,i) 1 := by
  funext ⟨t,j⟩
  cases t <;> simp [variableTable,fork,single]

theorem pos_row : variableTable p n (pos,i) = single (pos,i) (p i) := by
  funext ⟨t,j⟩
  cases t <;> simp [variableTable,single]

theorem neg_row : variableTable p n (neg,i) = single (neg,i) (n i) := by
  funext ⟨t,j⟩
  cases t <;> simp [variableTable,single]

theorem red_col : _root_.flip (variableTable p n) (red,i) = single (red,i) 0 := by
  funext ⟨t,j⟩
  cases t <;> simp [_root_.flip,variableTable,single,eq_comm]

theorem green_col : _root_.flip (variableTable p n) (green,i) = single (green,i) 1 := by
  funext ⟨t,j⟩
  cases t <;> simp [_root_.flip,variableTable,single,eq_comm]

theorem pos_col : _root_.flip (variableTable p n) (pos,i) = fork (green,i-1) (red,i) (pos,i) (p i) := by
  funext ⟨t,j⟩
  cases t <;> simp [_root_.flip,variableTable,fork,single,shift_edge,eq_comm]
  split <;> rename_i h <;> simp_all

theorem neg_col : _root_.flip (variableTable p n) (neg,i) = fork (red,i) (green,i) (neg,i) (n i) := by
  funext ⟨t,j⟩
  cases t <;> simp [_root_.flip,variableTable,fork,single,eq_comm]
  split <;> rename_i h <;> simp_all
end

def edgeColors {k} (p n a b c d : Fin (k+1) → Fin 3) : Node k → Node k → Fin 3
  | (red,i),(pos,_) => a i
  | (red,i),(neg,_) => b i
  | (green,i),(neg,_) => c i
  | (green,i),(pos,_) => d i
  | (pos,i),_ => p i
  | (neg,i),_ => n i
  | (green,_),_ => 1
  | _,_ => 0

theorem variable_arrangement {k} (p n : Fin (k+1) → Fin 3) :
    feasible (variableTable p n) ↔ arrangement p n := by
  constructor
  · rintro ⟨f,rows,cols⟩
    have poles (i : Fin (k+1)) := rows (red,i)
    have greens (i : Fin (k+1)) := rows (green,i)
    have positives (i : Fin (k+1)) : fits (_root_.flip (variableTable p n) (pos,i)) (_root_.flip f (pos,i)) := cols (pos,i)
    have negatives (i : Fin (k+1)) : fits (_root_.flip (variableTable p n) (neg,i)) (_root_.flip f (neg,i)) := cols (neg,i)
    refine ⟨fun i => f (red,i) (pos,i),fun i => f (red,i) (neg,i),fun i => f (green,i) (neg,i),
      fun i => f (green,i) (pos,i+1),fun i => ?_⟩
    have r := poles i
    have g := greens i
    have ps := positives (i+1)
    have ns := negatives i
    rw [red_row,fork_fits _ _ _ (by simp) (by simp) (by simp)] at r
    rw [green_row,fork_fits _ _ _ (by simp) (by simp) (by simp)] at g
    rw [pos_col,fork_fits _ _ _ (by simp) (by simp) (by simp),add_sub_cancel_right] at ps
    rw [neg_col,fork_fits _ _ _ (by simp) (by simp) (by simp)] at ns
    exact ⟨r.2 ▸ r.1,g.2 ▸ g.1,ns.2 ▸ ns.1,ps.2 ▸ ps.1⟩
  · rintro ⟨a,b,c,d,h⟩
    let f := edgeColors p n a b c d
    refine ⟨f,?_,?_⟩
    · rintro ⟨t,i⟩
      cases t with
      | red =>
        rw [red_row,fork_fits _ _ _ (by simp) (by simp) (by simp)]
        exact ⟨(h i).1,rfl⟩
      | green =>
        rw [green_row,fork_fits _ _ _ (by simp) (by simp) (by simp)]
        exact ⟨(h i).2.1,rfl⟩
      | pos => rw [pos_row,single_fits]; rfl
      | neg => rw [neg_row,single_fits]; rfl
    · rintro ⟨t,i⟩
      change fits (_root_.flip (variableTable p n) (t,i)) (_root_.flip f (t,i))
      cases t with
      | red => rw [red_col,single_fits]; rfl
      | green => rw [green_col,single_fits]; rfl
      | pos =>
        rw [pos_col,fork_fits _ _ _ (by simp) (by simp) (by simp)]
        refine ⟨?_,rfl⟩
        simpa [_root_.flip,f,edgeColors] using (h (i-1)).2.2.2
      | neg =>
        rw [neg_col,fork_fits _ _ _ (by simp) (by simp) (by simp)]
        exact ⟨(h i).2.2.1,rfl⟩

theorem variable_feasible {k} (p n : Fin (k+1) → Fin 3) :
    feasible (variableTable p n) ↔ ∃ v : Bool,∀ i,p i=shade v ∧ n i=shade (!v) :=
  (variable_arrangement p n).trans (signatures p n)

end PathExtension.Variable

namespace PathExtension
open Completion Variable Clause OMA.S_mo_267038

theorem single_degree {I : Type} [Fintype I] [DecidableEq I] (a : I) (k : Fin 3) :
    deg (single a k) = 1 := by
  have eq : support (single a k)={a} := by
    ext i; by_cases h : i=a <;> simp [support,single,h]
  rw [deg,eq,Finset.card_singleton]

theorem fork_degree {I : Type} [Fintype I] [DecidableEq I] (a b c : I) (ab : a≠b) (bc : b≠c) (ac : a≠c) (k : Fin 3) :
    deg (fork a b c k) = 3 := by
  have eq : support (fork a b c k)={a,b,c} := by
    ext i
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    by_cases x : i=a ∨ i=b <;> by_cases y : i=c <;> simp_all [fork,single]
  rw [deg,eq]
  simp [ab,bc,ac]

theorem variable_subcubic {k} (p n : Fin (k+1) → Fin 3) : inRange (variableTable p n) 0 := by
  constructor
  · rintro ⟨t,i⟩
    cases t <;> simp [red_row,green_row,pos_row,neg_row,single_degree,fork_degree]
  · rintro ⟨t,i⟩
    change 0≤deg (_root_.flip (variableTable p n) (t,i)) ∧ deg (_root_.flip (variableTable p n) (t,i))≤3
    cases t <;> simp [red_col,green_col,pos_col,neg_col,single_degree,fork_degree]

theorem clause_subcubic (x y z : Fin 3) : inRange (table (slots x y z)) 0 := by
  have calcRange : inRange (table (slots 0 0 0)) 0 := by
    unfold inRange Completion.flip deg
    decide
  have supp : ∀ i j, ((table (slots x y z)) i j).isSome = ((table (slots 0 0 0)) i j).isSome := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have ds (i) : deg (table (slots x y z) i)=deg (table (slots 0 0 0) i) := by simp only [deg,support,supp]
  have dc (j) : deg (Completion.flip (table (slots x y z)) j)=deg (Completion.flip (table (slots 0 0 0)) j) := by
    apply congrArg Finset.card
    ext i
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(supp i j).symm.trans (Finset.mem_filter.mp h).2⟩
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(supp i j).trans (Finset.mem_filter.mp h).2⟩
  exact ⟨fun i => (ds i).symm ▸ calcRange.1 i,fun j => (dc j).symm ▸ calcRange.2 j⟩

def tagIndex : Tag ≃ Fin 4 where
  toFun
    | .red => 0
    | .green => 1
    | .pos => 2
    | .neg => 3
  invFun := ![.red,.green,.pos,.neg]
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

def nodeIndex (k : ℕ) : Variable.Node k ≃ Fin (4*(k+1)) := (Equiv.prodCongr tagIndex (Equiv.refl _)).trans finProdFinEquiv

def ringWord {k} (p n : Fin (k+1) → Fin 3) :=
  reduceWord (cubeWord (pull (nodeIndex k).symm (nodeIndex k).symm (variableTable p n)))

theorem ring_recognition {k} (p n : Fin (k+1) → Fin 3) :
    Recognition (ringWord p n) ↔ ∃ v : Bool,∀ i,p i=shade v ∧ n i=shade (!v) := by
  unfold ringWord
  rw [target_iff _ (pull_range _ _ _ _ (variable_subcubic p n)),pull_iff,variable_feasible]

def clauseWord (x y z : Bool) :=
  reduceWord (cubeWord (table (slots (shade x) (shade y) (shade z))))

theorem clause_recognition (x y z : Bool) : Recognition (clauseWord x y z) ↔ nae x y z=true :=
  (target_iff _ (clause_subcubic _ _ _)).trans (clause_feasible x y z)

end PathExtension

namespace PathExtension.Splice
open Completion

def cert {R A : Type} (t : Table R A) (f : R → A → Fin 3) := (∀ r,fits (t r) (f r)) ∧
  ∀ a,fits (Completion.flip t a) (Completion.flip f a)

def join {R A B C : Type} (t : R → A → C) (u : R → B → C) : R → A ⊕ B → C :=
  fun r => Sum.elim (t r) (u r)

def separate {R A B : Type} (t : Table R A) (u : Table R B) (f : R → A → Fin 3) (g : R → B → Fin 3) : Prop :=
  ∀ r a b,(t r a).isSome → (u r b).isSome → f r a≠g r b

theorem cert_join {R A B : Type} (t : Table R A) (u : Table R B) (f : R → A → Fin 3) (g : R → B → Fin 3) :
    cert (join t u) (join f g) ↔ cert t f ∧ cert u g ∧ separate t u f g := by
  constructor
  · rintro ⟨rows,cols⟩
    have lr (r) : fits (t r) (f r) :=
      ⟨fun a b ha hb e => Sum.inl.inj ((rows r).1 (.inl a) (.inl b) ha hb e),fun a => (rows r).2 (.inl a)⟩
    have rr (r) : fits (u r) (g r) :=
      ⟨fun a b ha hb e => Sum.inr.inj ((rows r).1 (.inr a) (.inr b) ha hb e),fun a => (rows r).2 (.inr a)⟩
    exact ⟨⟨lr,fun a => cols (.inl a)⟩,⟨rr,fun b => cols (.inr b)⟩,
      fun r a b ha hb e => by cases (rows r).1 (.inl a) (.inr b) ha hb e⟩
  · rintro ⟨ht,hu,dis⟩
    exact ⟨fun r => merge_fits _ _ _ _ (ht.1 r) (hu.1 r) (dis r),
      fun b => Sum.rec (fun a => ht.2 a) (fun j => hu.2 j) b⟩

theorem join_feasible {R A B : Type} (t : Table R A) (u : Table R B) :
    feasible (join t u) ↔ ∃ f g, cert t f ∧ cert u g ∧ separate t u f g := by
  constructor
  · rintro ⟨c,h⟩
    let f (r : R) (a : A) := c r (.inl a)
    let g (r : R) (b : B) := c r (.inr b)
    have eq : join f g = c := by funext r j; cases j <;> rfl
    exact ⟨f,g,(cert_join t u f g).mp (by rwa [eq])⟩
  · rintro ⟨f,g,h⟩
    exact ⟨_,(cert_join t u f g).mpr h⟩

/-- At a shared terminal the left board contributes exactly one edge. All other rows
belong to at most one side. These hypotheses concern only the input graph. -/
def ports {R A B : Type} (t : Table R A) (u : Table R B) (port : R → Option A) : Prop :=
  (∀ r a,port r=some a → ∀ j,(t r j).isSome=true ↔ j=a) ∧
  ∀ r,port r=none → (∀ a,(t r a).isSome=false) ∨ (∀ b,(u r b).isSome=false)

theorem join_signals {R A B : Type} (t : Table R A) (u : Table R B) (port : R → Option A)
    (hp : ports t u port) : feasible (join t u) ↔ ∃ s : R → Fin 3,
      (∃ f, cert t f ∧ ∀ r a,port r=some a → f r a=s r) ∧
      (∃ g, cert u g ∧ ∀ r a,port r=some a → ∀ b,(u r b).isSome → g r b≠s r) := by
  rw [join_feasible]
  constructor
  · rintro ⟨f,g,ht,hu,dis⟩
    let s (r : R) := (port r).elim 0 (f r)
    have val (r a) (h : port r=some a) : f r a=s r := by simp [s,h]
    refine ⟨s,⟨f,ht,val⟩,g,hu,?_⟩
    intro r a h b hb
    rw [← val r a h]
    exact (dis r a b ((hp.1 r a h a).mpr rfl) hb).symm
  · rintro ⟨s,⟨f,ht,left⟩,g,hu,right⟩
    refine ⟨f,g,ht,hu,?_⟩
    intro r a b ha hb e
    cases mark : port r with
    | none =>
      rcases hp.2 r mark with h|h
      · exact Bool.noConfusion (ha.symm.trans (h a))
      · exact Bool.noConfusion (hb.symm.trans (h b))
    | some j =>
      have eq := (hp.1 r j mark a).mp ha
      subst j
      exact right r a mark b hb (e.symm.trans (left r a mark))

theorem join_range {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (t : Table R A) (u : Table R B) (ht : inRange t 0) (hu : inRange u 0)
    (rows : ∀ r,deg (t r)+deg (u r)≤3) : inRange (join t u) 0 := by
  constructor
  · intro r; exact ⟨Nat.zero_le _,(merge_degree (t r) (u r)).trans_le (rows r)⟩
  · rintro (a|b)
    · exact ht.2 a
    · exact hu.2 b

end PathExtension.Splice

namespace PathExtension.Splice
open Completion

/-- Explicit lookup into a larger vertex set, including the rows outside the image. -/
structure Placement (A R : Type) where
  put : A → R
  get : R → Option A
  get_put : ∀ a,get (put a)=some a
  put_get : ∀ r a,get r=some a → put a=r

namespace Placement
variable {A R : Type} (p : Placement A R)

theorem injective : Function.Injective p.put := fun a b h =>
  Option.some.inj ((p.get_put a).symm.trans ((congrArg p.get h).trans (p.get_put b)))

def line (r : A → Cell) (v : R) : Cell := (p.get v).bind r

theorem line_put (r : A → Cell) (a : A) : p.line r (p.put a)=r a := by simp [line,p.get_put]

theorem line_fits (r : A → Cell) (color : R → Fin 3) :
    fits (p.line r) color ↔ fits r (color ∘ p.put) := by
  constructor
  · intro h
    constructor
    · intro a b ha hb eq
      apply p.injective
      exact h.1 _ _ (by simpa [line_put] using ha) (by simpa [line_put] using hb) eq
    · intro a k hpin
      exact h.2 _ _ (by simpa [line_put] using hpin)
  · rintro ⟨inj,pin⟩
    constructor
    · intro x y hx hy eq
      cases ax : p.get x with
      | none => simp [line,ax] at hx
      | some a =>
        cases by' : p.get y with
        | none => simp [line,by'] at hy
        | some b =>
          have ex := p.put_get _ _ ax
          have ey := p.put_get _ _ by'
          subst x; subst y
          exact congrArg p.put (inj _ _ (by simpa [line_put] using hx) (by simpa [line_put] using hy) eq)
    · intro v k h
      cases e : p.get v with
      | none => simp [line,e] at h
      | some a =>
        have q := p.put_get _ _ e
        subst v
        exact pin a k (by simpa [line_put] using h)

theorem line_degree [Fintype A] [Fintype R] (r : A → Cell) : deg (p.line r)=deg r := by
  classical
  let e : A ↪ R := ⟨p.put,p.injective⟩
  have h : support (p.line r) = (support r).map e := by
    ext v
    constructor
    · intro mem
      have ok := (Finset.mem_filter.mp mem).2
      cases q : p.get v with
      | none => simp [line,q] at ok
      | some a => exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [line,q] using ok⟩,p.put_get v a q⟩
    · intro mem
      obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp mem
      subst v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (p.line r (p.put a)).isSome=true; rw [line_put]; exact (Finset.mem_filter.mp ha).2⟩
  rw [deg,h,Finset.card_map]; rfl

def rows {B : Type} (t : Table A B) : Table R B := fun r b => p.line (fun a => t a b) r

theorem rows_at {B : Type} (t : Table A B) (a : A) : p.rows t (p.put a)=t a := by
  funext b; exact p.line_put _ _

theorem cert_rows {B : Type} (t : Table A B) (f : R → B → Fin 3) :
    cert (p.rows t) f ↔ cert t (fun a => f (p.put a)) := by
  constructor
  · rintro ⟨r,c⟩
    exact ⟨fun a => (p.rows_at t a) ▸ r (p.put a),fun b => (p.line_fits _ _).mp (c b)⟩
  · rintro ⟨r,c⟩
    refine ⟨?_,fun b => (p.line_fits _ _).mpr (c b)⟩
    intro v
    cases h : p.get v with
    | none => simp [fits,rows,line,h]
    | some a =>
      have eq := p.put_get _ _ h
      subst v
      rw [rows_at]
      exact r a

def fiber {D B : Type} [DecidableEq D] (i : D) : Placement B (D × B) where
  put b := (i,b)
  get q := if q.1=i then some q.2 else none
  get_put _ := by simp
  put_get := by
    rintro ⟨j,b⟩ a h
    by_cases x : j=i
    · subst j; simpa using h.symm
    · simp [x] at h
end Placement

def blocks {D A B : Type} [DecidableEq D] (t : D → Table A B) : Table (D × A) (D × B) :=
  fun r c => if r.1=c.1 then t r.1 r.2 c.2 else none

theorem block_row {D A B : Type} [DecidableEq D] (t : D → Table A B) (i : D) (a : A) :
    blocks t (i,a) = (Placement.fiber i).line (t i a) := by
  funext ⟨j,b⟩; by_cases e : i=j <;> simp [blocks,Placement.fiber,Placement.line,e,eq_comm]

theorem block_col {D A B : Type} [DecidableEq D] (t : D → Table A B) (i : D) (b : B) :
    Completion.flip (blocks t) (i,b) = (Placement.fiber i).line (Completion.flip (t i) b) := by
  funext ⟨j,a⟩; by_cases e : j=i <;> simp [blocks,Completion.flip,Placement.fiber,Placement.line,e]

theorem cert_blocks {D A B : Type} [DecidableEq D] (t : D → Table A B) (F : D × A → D × B → Fin 3) :
    cert (blocks t) F ↔ ∀ i,cert (t i) (fun a b => F (i,a) (i,b)) := by
  constructor
  · rintro ⟨r,c⟩ i
    constructor
    · intro a
      have h := r (i,a)
      rw [block_row,Placement.line_fits] at h
      exact h
    · intro b
      have h := c (i,b)
      rw [block_col,Placement.line_fits] at h
      exact h
  · intro h
    constructor
    · rintro ⟨i,a⟩; rw [block_row,Placement.line_fits]; exact (h i).1 a
    · rintro ⟨i,b⟩; rw [block_col,Placement.line_fits]; exact (h i).2 b

theorem blocks_range {D A B : Type} [Fintype D] [Fintype A] [Fintype B] [DecidableEq D]
    (t : D → Table A B) (k : ℕ) (h : ∀ i,inRange (t i) k) : inRange (blocks t) k := by
  constructor
  · rintro ⟨i,a⟩; rw [block_row,Placement.line_degree]; exact (h i).1 a
  · rintro ⟨i,b⟩; rw [block_col,Placement.line_degree]; exact (h i).2 b

end PathExtension.Splice

namespace PathExtension.Splice
open Completion

def proper {R A : Type} (t : Table R A) (f : R → A → Fin 3) : Prop :=
  (∀ r i j,(t r i).isSome → (t r j).isSome → f r i=f r j → i=j) ∧
  ∀ a i j,(t i a).isSome → (t j a).isSome → f i a=f j a → i=j

def fixed {R A : Type} (t : Table R A) (f : R → A → Fin 3) : Prop :=
  ∀ r a k,t r a=some (some k) → f r a=k

theorem cert_parts {R A : Type} (t : Table R A) (f : R → A → Fin 3) :
    cert t f ↔ proper t f ∧ fixed t f :=
  ⟨fun h => ⟨⟨fun r => (h.1 r).1,fun a => (h.2 a).1⟩,fun r => (h.1 r).2⟩,
   fun h => ⟨fun r => ⟨h.1.1 r,h.2 r⟩,fun a => ⟨h.1.2 a,fun r => h.2 r a⟩⟩⟩

def paint {R A : Type} [DecidableEq A] (t : Table R A) (port : R → Option A) (s : R → Fin 3) :
    Table R A := fun r a => if port r=some a then some (some (s r)) else t r a

theorem cert_paint {R A : Type} [DecidableEq A] (t : Table R A) (port : R → Option A)
    (s : R → Fin 3) (free : ∀ r a,port r=some a → t r a=some none) (f : R → A → Fin 3) :
    cert (paint t port s) f ↔ cert t f ∧ ∀ r a,port r=some a → f r a=s r := by
  have same (r a) : ((paint t port s) r a).isSome=(t r a).isSome := by
    by_cases h : port r=some a <;> simp [paint,h,free]
  have pr : proper (paint t port s) f ↔ proper t f := by simp only [proper,same]
  rw [cert_parts,cert_parts,pr]
  constructor
  · rintro ⟨h,fix⟩
    refine ⟨⟨h,?_⟩,fun r a eq => fix r a _ (by simp [paint,eq])⟩
    intro r a k eq
    by_cases e : port r=some a
    · rw [free _ _ e] at eq
      cases eq
    · exact fix r a k (by simpa [paint,e] using eq)
  · rintro ⟨⟨h,fix⟩,value⟩
    refine ⟨h,?_⟩
    intro r a k eq
    by_cases e : port r=some a
    · exact (value _ _ e).trans (by simpa [paint,e] using eq)
    · exact fix r a k (by simpa [paint,e] using eq)

def leaves {R A : Type} [DecidableEq A] (port : R → Option A) (s : R → Fin 3) : Table R A :=
  fun r a => if port r=some a then some (some (s r)) else none

theorem leaves_mem {R A : Type} [DecidableEq A] (port : R → Option A) (s : R → Fin 3) (r a) :
    ((leaves port s) r a).isSome=true ↔ port r=some a := by by_cases h : port r=some a <;> simp [leaves,h]

theorem cert_leaves {R A : Type} [DecidableEq A] (port : R → Option A) (s : R → Fin 3)
    (unique : ∀ i j a,port i=some a → port j=some a → i=j) (f : R → A → Fin 3) :
    cert (leaves port s) f ↔ ∀ r a,port r=some a → f r a=s r := by
  rw [cert_parts]
  constructor
  · rintro ⟨_,h⟩ r a eq
    exact h r a _ (by simp [leaves,eq])
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro r i j hi hj _
      exact Option.some.inj (((leaves_mem port s r i).mp hi).symm.trans ((leaves_mem port s r j).mp hj))
    · intro a i j hi hj _
      exact unique i j a ((leaves_mem port s i a).mp hi) ((leaves_mem port s j a).mp hj)
    · intro r a k eq
      by_cases e : port r=some a
      · exact (h _ _ e).trans (by simpa [leaves,e] using eq)
      · simp [leaves,e] at eq

def avoids {R A B : Type} (t : Table R B) (port : R → Option A) (s : R → Fin 3) (g : R → B → Fin 3) :=
  ∀ r a,port r=some a → ∀ b,(t r b).isSome → g r b≠s r

theorem leaves_iff {R A B : Type} [DecidableEq A] (t : Table R B) (port : R → Option A) (s : R → Fin 3)
    (uniq : ∀ i j a,port i=some a → port j=some a → i=j) :
    feasible (join t (leaves port s)) ↔ ∃ g,cert t g ∧ avoids t port s g := by
  rw [join_feasible]
  constructor
  · rintro ⟨g,f,ht,hl,dis⟩
    refine ⟨g,ht,?_⟩
    intro r a h b hb
    rw [← (cert_leaves port s uniq f).mp hl r a h]
    exact dis r b a hb ((leaves_mem port s r a).mpr h)
  · rintro ⟨g,ht,av⟩
    refine ⟨g,fun r _ => s r,ht,(cert_leaves port s uniq _).mpr (fun _ _ _ => rfl),?_⟩
    intro r b a hb ha
    exact av r a ((leaves_mem port s r a).mp ha) b hb
end PathExtension.Splice

namespace PathExtension
open Completion Splice Variable Clause

namespace Clause

def terminal : Fin 9 → Option (Fin 3) := ![none,some 0,some 1,some 2,none,none,none,none,none]
def rowOf : Fin 3 → Fin 9 := ![1,2,3]

theorem terminal_exact (i : Fin 9) (j : Fin 3) : terminal i=some j ↔ i=rowOf j := by
  fin_cases i <;> fin_cases j <;> decide

def core : Table (Fin 9) (Fin 6) := fun r c => table (slots 0 0 0) r (c.castAdd 3)

theorem core_range : inRange core 0 := by unfold inRange Completion.flip deg; decide

theorem core_port_degree (j : Fin 3) : deg (core (rowOf j))=2 := by fin_cases j <;> decide

theorem restored (s : Fin 9 → Fin 3) :
    join core (leaves terminal s) =
    pull (Equiv.refl _) finSumFinEquiv (table (slots (s 1) (s 2) (s 3))) := by
  funext i j
  rcases j with z|z
  · fin_cases i <;> fin_cases z <;> rfl
  · fin_cases i <;> fin_cases z <;> rfl

theorem core_signals (s : Fin 9 → Fin 3) (x y z : Bool)
    (h₁ : s 1=shade x) (h₂ : s 2=shade y) (h₃ : s 3=shade z) :
    (∃ g,cert core g ∧ avoids core terminal s g) ↔ nae x y z=true := by
  have uniq (i j : Fin 9) (a : Fin 3) (hi : terminal i=some a) (hj : terminal j=some a) : i=j :=
    ((terminal_exact _ _).mp hi).trans ((terminal_exact _ _).mp hj).symm
  rw [← leaves_iff core terminal s uniq,restored,pull_iff,h₁,h₂,h₃,clause_feasible]
end Clause

namespace Variable
open Tag

def varPort {k} : Node k → Option (Node k)
  | (pos,i) => some (pos,i)
  | (neg,i) => some (neg,i)
  | _ => none

def raw {k} : Table (Node k) (Node k) := fun r a =>
  if varPort r=some a then some none else variableTable (fun _ => 0) (fun _ => 0) r a

theorem raw_free {k} (r a : Node k) (h : varPort r=some a) : raw r a=some none := by simp [raw,h]

theorem raw_marked {k} (r a : Node k) (h : varPort r=some a) (j : Node k) : (raw r j).isSome=true ↔ j=a := by
  obtain ⟨t,i⟩ := r
  cases t with
  | red | green => cases h
  | pos =>
    change some (pos,i)=some a at h
    cases h
    simp only [raw,varPort,pos_row,single,Option.some.injEq]
    by_cases e : j=(pos,i) <;> simp [e,eq_comm]
  | neg =>
    change some (neg,i)=some a at h
    cases h
    simp only [raw,varPort,neg_row,single,Option.some.injEq]
    by_cases e : j=(neg,i) <;> simp [e,eq_comm]

theorem raw_paint {k} (s : Node k → Fin 3) :
    Splice.paint raw varPort s = variableTable (fun i => s (pos,i)) (fun i => s (neg,i)) := by
  funext ⟨t,i⟩ ⟨u,j⟩
  cases t <;> cases u <;> simp [Splice.paint,raw,varPort,variableTable,single,eq_comm] <;>
    split <;> simp_all

theorem raw_signals {k} (s : Node k → Fin 3) :
    (∃ f,cert raw f ∧ ∀ r a,varPort r=some a → f r a=s r) ↔
      ∃ v : Bool,∀ i,s (pos,i)=shade v ∧ s (neg,i)=shade (!v) := by
  rw [← variable_feasible,← raw_paint s]
  exact exists_congr (fun f => (cert_paint raw varPort s raw_free f).symm)

theorem raw_support {k} (r a : Node k) :
    (raw r a).isSome=(variableTable (fun _ => 0) (fun _ => 0) r a).isSome := by
  obtain ⟨t,i⟩ := r
  obtain ⟨u,j⟩ := a
  cases t <;> cases u <;> simp [raw,varPort,variableTable,single,eq_comm] <;> split <;> simp_all

theorem raw_range (k : ℕ) : inRange (@raw k) 0 := by
  have h := @variable_subcubic k (fun _ => 0) (fun _ => 0)
  have equal {D : Type} [Fintype D] (r u : D → Cell) (same : ∀ i,(r i).isSome=(u i).isSome) : deg r=deg u := by
    apply congrArg Finset.card
    ext i; simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,same]
  exact ⟨fun r => (equal _ _ (raw_support r)).symm ▸ h.1 r,
    fun a => (equal _ _ (fun r => raw_support r a)).symm ▸ h.2 a⟩

theorem raw_port_degree {k} (r a : Node k) (h : varPort r=some a) : deg (raw r)=1 := by
  have eq : support (raw r)={a} := by
    ext j
    simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using raw_marked r a h j
  rw [deg,eq,Finset.card_singleton]
end Variable
end PathExtension

namespace PathExtension.Splice.Placement
open Completion

def enumerated {A R : Type} [DecidableEq R] (put : A → R) (inj : Function.Injective put)
    (xs : List A) (all : ∀ a,a∈xs) : Placement A R where
  put := put
  get r := xs.find? (fun a => decide (put a=r))
  get_put a := by
    have ok : (xs.find? (fun b => decide (put b=put a))).isSome := List.find?_isSome.mpr ⟨a,all a,by simp⟩
    cases e : xs.find? (fun b => decide (put b=put a)) with
    | none => simp [e] at ok
    | some b =>
      have eq : put b=put a := by simpa using List.find?_some e
      rw [inj eq]
  put_get := by intro r a e; simpa using List.find?_some e

def left {A B : Type} : Placement A (A ⊕ B) where
  put := Sum.inl
  get := Sum.elim some (fun _ => none)
  get_put _ := rfl
  put_get := by
    rintro (a|b) c h
    · cases h; rfl
    · cases h

def extend {A R B : Type} (p : Placement A R) (f : A → B → Fin 3) (r : R) (b : B) : Fin 3 :=
  (p.get r).elim 0 (fun a => f a b)

theorem extend_at {A R B : Type} (p : Placement A R) (f : A → B → Fin 3) (a : A) :
    p.extend f (p.put a)=f a := by funext b; simp [extend,p.get_put]

theorem rows_none {A R B : Type} (p : Placement A R) (t : Table A B) (r : R) (h : p.get r=none) :
    p.rows t r = fun _ => none := by funext b; simp [rows,line,h]

theorem range_rows {A R B : Type} [Fintype A] [Fintype R] [Fintype B] (p : Placement A R)
    (t : Table A B) (h : inRange t 0) : inRange (p.rows t) 0 := by
  constructor
  · intro r
    cases q : p.get r with
    | none => rw [p.rows_none t r q]; simp [deg,support]
    | some a => rw [← p.put_get _ _ q,p.rows_at]; exact h.1 a
  · intro b
    change 0 ≤ deg (p.line (Completion.flip t b)) ∧ deg (p.line (Completion.flip t b)) ≤ 3
    rw [line_degree]; exact h.2 b
end PathExtension.Splice.Placement

namespace PathExtension.Formula
open Completion Splice Variable Clause
open Variable.Tag

/-- A signed literal uses the positive port when its second field is true. -/
abbrev Instance (v m : ℕ) := Fin m → Fin 3 → Fin v × Bool
abbrev VRow (v m : ℕ) := Fin v × Variable.Node (m*3)
abbrev CRow (m : ℕ) := Fin m × Fin 9
abbrev Row (v m : ℕ) := VRow v m ⊕ CRow m

def slot {m : ℕ} (c : Fin m) (j : Fin 3) : Fin (m*3+1) := (finProdFinEquiv (c,j)).castSucc

theorem slot_inj {m : ℕ} {c d : Fin m} {i j : Fin 3} (h : slot c i=slot d j) : (c,i)=(d,j) :=
  finProdFinEquiv.injective (Fin.castSucc_injective _ h)

def signTag (b : Bool) : Tag := if b then pos else neg

def occurrence {v m} (φ : Instance v m) (c : Fin m) (j : Fin 3) : VRow v m :=
  ((φ c j).1,signTag (φ c j).2,slot c j)

theorem occurrence_inj {v m} (φ : Instance v m) {c d : Fin m} {i j : Fin 3}
    (eq : occurrence φ c i=occurrence φ d j) : (c,i)=(d,j) :=
  slot_inj (congrArg (fun r : VRow v m => r.2.2) eq)

def placeClause {v m} (φ : Instance v m) (r : CRow m) : Row v m :=
  match terminal r.2 with
  | some j => .inl (occurrence φ r.1 j)
  | none => .inr r

theorem place_port {v m} (φ : Instance v m) (c : Fin m) (j : Fin 3) :
    placeClause φ (c,rowOf j) = .inl (occurrence φ c j) := by
  simp [placeClause,(terminal_exact (rowOf j) j).mpr rfl]

theorem place_inj {v m} (φ : Instance v m) : Function.Injective (placeClause φ) := by
  rintro ⟨c,r⟩ ⟨d,s⟩ h
  cases e : terminal r with
  | none =>
    cases q : terminal s with
    | none => simpa [placeClause,e,q] using h
    | some j => simp [placeClause,e,q] at h
  | some i =>
    cases q : terminal s with
    | none => simp [placeClause,e,q] at h
    | some j =>
      have eq : occurrence φ c i = occurrence φ d j := Sum.inl.inj (by simpa only [placeClause,e,q] using h)
      have same := occurrence_inj φ eq
      cases (Prod.mk.inj same).1
      cases (Prod.mk.inj same).2
      exact Prod.ext rfl (((terminal_exact _ _).mp e).trans ((terminal_exact _ _).mp q).symm)

def cPlace {v m} (φ : Instance v m) : Placement (CRow m) (Row v m) :=
  Placement.enumerated (placeClause φ) (place_inj φ) ((List.finRange m).product (List.finRange 9))
    (fun a => by obtain ⟨i,j⟩ := a; simp)

def leftBoard (v m : ℕ) : Table (Row v m) (VRow v m) :=
  Placement.left.rows (Splice.blocks (fun _ : Fin v => @Variable.raw (m*3)))

def rightBoard {v m} (φ : Instance v m) : Table (Row v m) (Fin m × Fin 6) :=
  (cPlace φ).rows (Splice.blocks (fun _ : Fin m => core))

def board {v m} (φ : Instance v m) := join (leftBoard v m) (rightBoard φ)

def port {v m} : Row v m → Option (VRow v m)
  | .inl (i,a) => (varPort a).map (fun b => (i,b))
  | .inr _ => none

def value (assignment : Fin v → Bool) (literal : Fin v × Bool) : Bool :=
  if literal.2 then assignment literal.1 else !(assignment literal.1)

def satisfies {v m} (φ : Instance v m) (α : Fin v → Bool) : Prop :=
  ∀ c,nae (value α (φ c 0)) (value α (φ c 1)) (value α (φ c 2))=true
end PathExtension.Formula

namespace PathExtension.Formula
open Completion Splice Variable Clause
open Variable.Tag

theorem left_at {v m} (a : VRow v m) : leftBoard v m (.inl a)=Splice.blocks (fun _ => @Variable.raw (m*3)) a :=
  Placement.left.rows_at _ a

theorem left_empty {v m} (a : CRow m) : leftBoard v m (.inr a)=fun _ => none :=
  Placement.left.rows_none _ _ rfl

theorem right_at {v m} (φ : Instance v m) (a : CRow m) :
    rightBoard φ (placeClause φ a)=Splice.blocks (fun _ => core) a := (cPlace φ).rows_at _ a

theorem marked_occurrence {v m} (φ : Instance v m) (c : Fin m) (j : Fin 3) :
    port (.inl (occurrence φ c j))=some (occurrence φ c j) := by
  rcases e : φ c j with ⟨i,b⟩
  cases b <;> simp [occurrence,e,port,signTag,varPort]

theorem no_private {v m} (φ : Instance v m) (a : VRow v m) (h : port (.inl a)=none) :
    (cPlace φ).get (.inl a)=none := by
  cases q : (cPlace φ).get (.inl a) with
  | none => rfl
  | some z =>
    have eq : placeClause φ z = .inl a := (cPlace φ).put_get _ _ q
    cases e : terminal z.2 with
    | none => simp [placeClause,e] at eq
    | some j =>
      have same : occurrence φ z.1 j=a := by simpa [placeClause,e] using eq
      rw [← same,marked_occurrence] at h
      cases h

theorem valid_ports {v m} (φ : Instance v m) : ports (leftBoard v m) (rightBoard φ) port := by
  constructor
  · rintro (⟨i,r⟩|r) a hr ⟨l,j⟩
    · cases e : varPort r with
      | none => simp [port,e] at hr
      | some b =>
        have eq : (i,b)=a := Option.some.inj (by simpa [port,e] using hr)
        subst a
        rw [left_at]
        by_cases il : i=l
        · subst l; simpa [Splice.blocks] using raw_marked r b e j
        · simp [Splice.blocks,il,Ne.symm il]
    · cases hr
  · rintro (r|r) hr
    · right
      have h := (cPlace φ).rows_none (Splice.blocks (fun _ : Fin m => core)) _ (no_private φ r hr)
      intro b; rw [show rightBoard φ (.inl r)=_ from h]
      rfl
    · left; intro a; rw [left_empty]; rfl

def controls {v m} (s : Row v m → Fin 3) : Prop :=
  ∀ i : Fin v,∃ b : Bool,∀ j : Fin (m*3+1),s (.inl (i,pos,j))=shade b ∧ s (.inl (i,neg,j))=shade (!b)

theorem left_cert {v m} (f : Row v m → VRow v m → Fin 3) :
    cert (leftBoard v m) f ↔ ∀ i : Fin v,cert (@Variable.raw (m*3)) (fun a b => f (.inl (i,a)) (i,b)) := by
  rw [leftBoard,Placement.cert_rows,cert_blocks]; rfl

theorem left_signals {v m} (s : Row v m → Fin 3) :
    (∃ f,cert (leftBoard v m) f ∧ ∀ r a,port r=some a → f r a=s r) ↔ controls s := by
  constructor
  · rintro ⟨f,cf,eq⟩ i
    apply (raw_signals (fun a => s (.inl (i,a)))).mp
    exact ⟨_,(left_cert f).mp cf i,fun r a h => eq (.inl (i,r)) (i,a) (by simp [port,h])⟩
  · intro h
    have each (i : Fin v) := (raw_signals (fun a => s (.inl (i,a)))).mpr (h i)
    choose f cf eq using each
    let F : Row v m → VRow v m → Fin 3 := Sum.elim (fun r c => f r.1 r.2 c.2) (fun _ _ => 0)
    refine ⟨F,(left_cert F).mpr cf,?_⟩
    rintro (⟨i,r⟩|r) a hr
    · cases e : varPort r with
      | none => simp [port,e] at hr
      | some b =>
        have same : (i,b)=a := Option.some.inj (by simpa [port,e] using hr)
        subst a; exact eq i r b e
    · cases hr

def permitsClauses {v m} (φ : Instance v m) (s : Row v m → Fin 3) : Prop :=
  ∀ c,∃ g,cert core g ∧ avoids core terminal (fun r => s (placeClause φ (c,r))) g

theorem right_cert {v m} (φ : Instance v m) (f : Row v m → Fin m × Fin 6 → Fin 3) :
    cert (rightBoard φ) f ↔ ∀ c : Fin m,cert core (fun r a => f (placeClause φ (c,r)) (c,a)) := by
  rw [rightBoard,Placement.cert_rows,cert_blocks]; rfl

theorem right_signals {v m} (φ : Instance v m) (s : Row v m → Fin 3) :
    (∃ g,cert (rightBoard φ) g ∧ avoids (rightBoard φ) port s g) ↔ permitsClauses φ s := by
  constructor
  · rintro ⟨f,cf,av⟩ c
    refine ⟨_,(right_cert φ f).mp cf c,?_⟩
    intro r j h b hb
    have eq := (terminal_exact r j).mp h
    subst r
    apply av _ (occurrence φ c j) (by rw [place_port,marked_occurrence]) (c,b)
    rw [right_at]; simpa [Splice.blocks] using hb
  · intro h
    choose f cf av using h
    let F := (cPlace φ).extend (fun (r : CRow m) (a : Fin m × Fin 6) => f r.1 r.2 a.2)
    have atRow (z : CRow m) : F (placeClause φ z)=fun a => f z.1 z.2 a.2 := (cPlace φ).extend_at _ z
    refine ⟨F,(right_cert φ F).mpr (fun c => by simpa only [atRow] using cf c),?_⟩
    intro r a hp ⟨d,b⟩ hb
    cases q : (cPlace φ).get r with
    | none =>
      have empty := (cPlace φ).rows_none (Splice.blocks (fun _ : Fin m => core)) r q
      change ((rightBoard φ r) (d,b)).isSome=true at hb
      rw [show rightBoard φ r=_ from empty] at hb
      cases hb
    | some z =>
      obtain ⟨c,i⟩ := z
      have eq : placeClause φ (c,i)=r := (cPlace φ).put_get _ _ q
      subst r
      rw [right_at] at hb
      by_cases cd : c=d
      · subst d
        have present : (core i b).isSome := by simpa [Splice.blocks] using hb
        cases e : terminal i with
        | none => simp [placeClause,e,port] at hp
        | some j =>
          rw [atRow]
          exact av c i j e b present
      · simp [Splice.blocks,cd] at hb

theorem board_signals {v m} (φ : Instance v m) :
    feasible (board φ) ↔ ∃ s,controls s ∧ permitsClauses φ s := by
  rw [board,join_signals _ _ _ (valid_ports φ)]
  exact exists_congr (fun s => and_congr (left_signals s) (right_signals φ s))
end PathExtension.Formula

namespace PathExtension.Formula
open Completion Splice Variable Clause OMA.S_mo_267038
open Variable.Tag

theorem at_literal {v m} (φ : Instance v m) (s : Row v m → Fin 3) (α : Fin v → Bool)
    (h : ∀ i j,s (.inl (i,pos,j))=shade (α i) ∧ s (.inl (i,neg,j))=shade (!(α i)))
    (c : Fin m) (j : Fin 3) : s (placeClause φ (c,rowOf j))=shade (value α (φ c j)) := by
  rw [place_port]
  rcases e : φ c j with ⟨i,b⟩
  cases b
  · simpa [occurrence,e,signTag,value] using (h i (slot c j)).2
  · simpa [occurrence,e,signTag,value] using (h i (slot c j)).1

theorem clauses_iff {v m} (φ : Instance v m) (s : Row v m → Fin 3) (α : Fin v → Bool)
    (h : ∀ i j,s (.inl (i,pos,j))=shade (α i) ∧ s (.inl (i,neg,j))=shade (!(α i))) :
    permitsClauses φ s ↔ satisfies φ α := by
  apply forall_congr'
  intro c
  exact core_signals _ _ _ _ (at_literal φ s α h c 0) (at_literal φ s α h c 1) (at_literal φ s α h c 2)

def assignmentSignals {v m} (α : Fin v → Bool) : Row v m → Fin 3
  | .inl (i,pos,_) => shade (α i)
  | .inl (i,neg,_) => shade (!(α i))
  | _ => 0

theorem board_iff {v m} (φ : Instance v m) : feasible (board φ) ↔ ∃ α,satisfies φ α := by
  rw [board_signals]
  constructor
  · rintro ⟨s,control,clauses⟩
    choose α vals using control
    exact ⟨α,(clauses_iff φ s α vals).mp clauses⟩
  · rintro ⟨α,h⟩
    let s : Row v m → Fin 3 := assignmentSignals α
    have vals (i : Fin v) (j : Fin (m*3+1)) : s (.inl (i,pos,j))=shade (α i) ∧ s (.inl (i,neg,j))=shade (!(α i)) := ⟨rfl,rfl⟩
    exact ⟨s,fun i => ⟨α i,vals i⟩,(clauses_iff φ s α vals).mpr h⟩

theorem board_range {v m} (φ : Instance v m) : inRange (board φ) 0 := by
  have hl : inRange (leftBoard v m) 0 :=
    Placement.left.range_rows _ (blocks_range _ 0 (fun _ => raw_range _))
  have hr : inRange (rightBoard φ) 0 :=
    (cPlace φ).range_rows _ (blocks_range _ 0 (fun _ => core_range))
  apply join_range _ _ hl hr
  intro r
  cases q : (cPlace φ).get r with
  | none =>
    have empty : rightBoard φ r=fun _ => none := (cPlace φ).rows_none _ _ q
    simpa [empty,deg,support] using (hl.1 r).2
  | some z =>
    obtain ⟨c,i⟩ := z
    have eq : placeClause φ (c,i)=r := (cPlace φ).put_get _ _ q
    subst r
    rw [right_at,block_row,Placement.line_degree]
    cases e : terminal i with
    | none =>
      have p : placeClause φ (c,i)=.inr (c,i) := by simp [placeClause,e]
      rw [p,left_empty]
      simpa [deg,support] using (core_range.1 i).2
    | some j =>
      have same := (terminal_exact _ _).mp e
      subst i
      rw [place_port,left_at,block_row,Placement.line_degree,core_port_degree]
      have mark : varPort (occurrence φ c j).2=some (occurrence φ c j).2 := by
        rcases e : φ c j with ⟨a,b⟩
        cases b <;> simp [occurrence,e,signTag,varPort]
      rw [raw_port_degree _ _ mark]

def varIndex (v m : ℕ) : VRow v m ≃ Fin (v*(4*(m*3+1))) :=
  ((Equiv.refl (Fin v)).prodCongr (nodeIndex (m*3))).trans finProdFinEquiv

def rowIndex (v m : ℕ) : Row v m ≃ Fin (v*(4*(m*3+1))+m*9) :=
  ((varIndex v m).sumCongr finProdFinEquiv).trans finSumFinEquiv

def colIndex (v m : ℕ) : (VRow v m ⊕ (Fin m × Fin 6)) ≃ Fin (v*(4*(m*3+1))+m*6) :=
  ((varIndex v m).sumCongr finProdFinEquiv).trans finSumFinEquiv

def graphWord {v m} (φ : Instance v m) :=
  reduceWord (cubeWord (pull (rowIndex v m).symm (colIndex v m).symm (board φ)))

theorem graph_recognition {v m} (φ : Instance v m) : Recognition (graphWord φ) ↔ ∃ α,satisfies φ α := by
  rw [graphWord,target_iff _ (pull_range _ _ _ _ (board_range φ)),pull_iff,board_iff]

theorem graph_promised {v m} (φ : Instance v m) : promised (graphWord φ) := by
  exact target_promised _
def sideSum (v m : ℕ) := 8*v*(3*m+1)+15*m

theorem graph_length {v m} (φ : Instance v m) :
    (graphWord φ).length ≤ 487+214*(4*sideSum v m+1+48*(sideSum v m)^2) := by
  let t := pull (rowIndex v m).symm (colIndex v m).symm (board φ)
  have result := (reduce_target (cubeWord t)).2
  rw [cube_length] at result
  have eq : v*(4*(m*3+1))+m*9+(v*(4*(m*3+1))+m*6)=sideSum v m := by unfold sideSum; ring
  rw [eq] at result
  exact result
end PathExtension.Formula

namespace PathExtension.Formula
open Clause

/-- The same triples, initially interpreted as disjunctions. -/
def disjunctions {v m} (φ : Instance v m) (α : Fin v → Bool) :=
  ∀ c,value α (φ c 0)=true ∨ value α (φ c 1)=true ∨ value α (φ c 2)=true

/-- One auxiliary variable per clause, plus a shared reference bit at the last index. -/
def orig {v m} (i : Fin v) : Fin (v+(m+1)) := i.castAdd (m+1)
def aux {v m} (c : Fin m) : Fin (v+(m+1)) := (c.castSucc).natAdd v
def refBit (v m : ℕ) : Fin (v+(m+1)) := (Fin.last m).natAdd v

def promote {v m} (l : Fin v × Bool) : Fin (v+(m+1)) × Bool := (orig l.1,l.2)

def splitOr {v m} (φ : Instance v m) : Instance (v+(m+1)) (m+m) := fun d =>
  Sum.elim (fun c => ![promote (φ c 0),promote (φ c 1),(aux c,true)])
    (fun c => ![(aux c,false),promote (φ c 2),(refBit v m,true)]) (finSumFinEquiv.symm d)

theorem split_left {v m} (φ : Instance v m) (c : Fin m) :
    splitOr φ (finSumFinEquiv (.inl c)) = ![promote (φ c 0),promote (φ c 1),(aux c,true)] := by simp only [splitOr,Equiv.symm_apply_apply]; rfl

theorem split_right {v m} (φ : Instance v m) (c : Fin m) :
    splitOr φ (finSumFinEquiv (.inr c)) = ![(aux c,false),promote (φ c 2),(refBit v m,true)] := by simp only [splitOr,Equiv.symm_apply_apply]; rfl

theorem ref_normalize (a b c f : Bool) :
    (∃ t,nae a b t=true ∧ nae (!t) c f=true) ↔ a≠f ∨ b≠f ∨ c≠f := by
  cases a <;> cases b <;> cases c <;> cases f <;> decide

def assignSplit {v m} (α : Fin v → Bool) (t : Fin m → Bool) (f : Bool) : Fin (v+(m+1)) → Bool := fun i =>
  Sum.elim α (Fin.lastCases f t) (finSumFinEquiv.symm i)

theorem assign_orig {v m} (α : Fin v → Bool) (t : Fin m → Bool) (f : Bool) (i : Fin v) :
    assignSplit α t f (orig i)=α i := by
  change Sum.elim α (Fin.lastCases f t) (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))=α i
  simp

theorem assign_aux {v m} (α : Fin v → Bool) (t : Fin m → Bool) (f : Bool) (c : Fin m) :
    assignSplit α t f (aux c)=t c := by
  change Sum.elim α (Fin.lastCases f t) (finSumFinEquiv.symm (finSumFinEquiv (.inr c.castSucc)))=t c
  simp

theorem assign_ref {v m} (α : Fin v → Bool) (t : Fin m → Bool) (f : Bool) :
    assignSplit α t f (refBit v m)=f := by
  change Sum.elim α (Fin.lastCases f t) (finSumFinEquiv.symm (finSumFinEquiv (.inr (Fin.last m))))=f
  simp only [Equiv.symm_apply_apply,Sum.elim_inr,Fin.lastCases_last]

theorem split_sat {v m} (φ : Instance v m) (β : Fin (v+(m+1)) → Bool) :
    satisfies (splitOr φ) β ↔ ∀ c,
      nae (value β (promote (φ c 0))) (value β (promote (φ c 1))) (β (aux c))=true ∧
      nae (!(β (aux c))) (value β (promote (φ c 2))) (β (refBit v m))=true := by
  constructor
  · intro h c
    have l := h (finSumFinEquiv (.inl c))
    have r := h (finSumFinEquiv (.inr c))
    rw [split_left] at l
    rw [split_right] at r
    exact ⟨l,r⟩
  · intro h d
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective d
    cases z with
    | inl c => simp only [split_left]; exact (h c).1
    | inr c => simp only [split_right]; exact (h c).2

theorem promoted_value {v m} (β : Fin (v+(m+1)) → Bool) (f : Bool) (l : Fin v × Bool) :
    value (fun i => decide (β (orig i)≠f)) l=true ↔ value β (promote l)≠f := by
  obtain ⟨i,b⟩ := l
  cases b <;> cases f <;> cases e : β (orig i) <;> simp [value,promote,e]

theorem assigned_value {v m} (α : Fin v → Bool) (t : Fin m → Bool) (f : Bool) (l : Fin v × Bool) :
    value (assignSplit α t f) (promote l)=value α l := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [value,promote,assign_orig]

theorem split_equiv {v m} (φ : Instance v m) :
    (∃ β,satisfies (splitOr φ) β) ↔ ∃ α,disjunctions φ α := by
  constructor
  · rintro ⟨β,sat⟩
    let f := β (refBit v m)
    refine ⟨fun i => decide (β (orig i)≠f),?_⟩
    intro c
    have h := (ref_normalize _ _ _ _).mp ⟨β (aux c),(split_sat φ β).mp sat c⟩
    simpa only [promoted_value] using h
  · rintro ⟨α,dis⟩
    have witnesses (c : Fin m) : ∃ t,nae (value α (φ c 0)) (value α (φ c 1)) t=true ∧
        nae (!t) (value α (φ c 2)) false=true := by
      apply (ref_normalize _ _ _ _).mpr
      simpa only [Bool.not_eq_false] using dis c
    choose t w using witnesses
    refine ⟨assignSplit α t false,(split_sat φ _).mpr (fun c => ?_)⟩
    simpa only [assigned_value,assign_aux,assign_ref] using w c

theorem or_graph {v m} (φ : Instance v m) :
    OMA.S_mo_267038.Recognition (graphWord (splitOr φ)) ↔ ∃ α,disjunctions φ α :=
  (graph_recognition _).trans (split_equiv φ)
end PathExtension.Formula

namespace PathExtension.Formula
open OMA.S_mo_267038

abbrev Lit := ℕ × Bool
abbrev CNF := List (List Lit)
abbrev Triple := Lit × Lit × Lit

def truth (σ : ℕ → Bool) (l : Lit) : Bool := if l.2 then σ l.1 else !(σ l.1)

def language (f : CNF) : Prop :=
  (∀ c∈f,c.length≤3) ∧ ∃ σ : ℕ → Bool,∀ c∈f,∃ l∈c,truth σ l=true

def pad : List Lit → Option Triple
  | [a] => some (a,a,a)
  | [a,b] => some (a,b,b)
  | [a,b,c] => some (a,b,c)
  | _ => none

def tripleHolds (σ : ℕ → Bool) (t : Triple) := truth σ t.1=true ∨ truth σ t.2.1=true ∨ truth σ t.2.2=true

theorem pad_exact (c : List Lit) (σ : ℕ → Bool) :
    (∃ t,pad c=some t ∧ tripleHolds σ t) ↔ c.length≤3 ∧ ∃ l∈c,truth σ l=true := by
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩ <;>
    simp [pad,tripleHolds]

def padded (f : CNF) := f.mapM pad

theorem padded_exact (f : CNF) (σ : ℕ → Bool) :
    (∃ ts,padded f=some ts ∧ ∀ t∈ts,tripleHolds σ t) ↔
      ∀ c∈f,c.length≤3 ∧ ∃ l∈c,truth σ l=true := by
  induction f with
  | nil => simp [padded]
  | cons c cs ih =>
    rw [List.forall_mem_cons,← ih,← pad_exact c σ]
    cases e : pad c with
    | none => simp [padded,List.mapM_cons,e]
    | some t =>
      cases q : padded cs with
      | none => simp [padded] at q; simp [padded,List.mapM_cons,e,q]
      | some ts =>
        have hc : padded (c::cs)=some (t::ts) := by
          change List.mapM pad cs=some ts at q
          simp [padded,List.mapM_cons,e,q]
        simp only [hc,Option.some.injEq,exists_eq_left',List.forall_mem_cons]

def largest (ts : List Triple) : ℕ := ts.foldr (fun t n => max t.1.1 (max t.2.1.1 (max t.2.2.1 n))) 0

theorem bounds {ts : List Triple} {t : Triple} (h : t∈ts) :
    t.1.1≤largest ts ∧ t.2.1.1≤largest ts ∧ t.2.2.1≤largest ts := by
  induction ts with
  | nil => cases h
  | cons a ts ih =>
    change _ ≤ max _ (max _ (max _ _)) ∧ _ ≤ max _ (max _ (max _ _)) ∧ _ ≤ max _ (max _ (max _ _))
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · obtain ⟨h₁,h₂,h₃⟩ := ih mem
      unfold largest at h₁ h₂ h₃
      omega

def fromTriples (ts : List Triple) : Instance (largest ts+1) ts.length := fun c =>
  let q := ts.get c
  let make (l : Lit) : Fin (largest ts+1) × Bool := (Fin.ofNat _ l.1,l.2)
  ![make q.1,make q.2.1,make q.2.2]

theorem get_truth (σ : ℕ → Bool) (n : ℕ) (l : Lit) (h : l.1≤n) :
    value (fun i : Fin (n+1) => σ i.val) (Fin.ofNat (n+1) l.1,l.2)=truth σ l := by
  simp [value,truth,Fin.ofNat,Nat.mod_eq_of_lt (by omega : l.1<n+1)]

theorem compiled_triples (ts : List Triple) (σ : ℕ → Bool) :
    disjunctions (fromTriples ts) (fun i => σ i.val) ↔ ∀ t∈ts,tripleHolds σ t := by
  have atIndex (c : Fin ts.length) :
      (value (fun i => σ i.val) (fromTriples ts c 0)=true ∨ value (fun i => σ i.val) (fromTriples ts c 1)=true ∨ value (fun i => σ i.val) (fromTriples ts c 2)=true) ↔ tripleHolds σ (ts.get c) := by
    obtain ⟨h₁,h₂,h₃⟩ := bounds (ts.get_mem c)
    let q := ts.get c
    let l (a : Lit) := value (fun i : Fin (largest ts+1) => σ i.val) (Fin.ofNat _ a.1,a.2)
    change (l q.1=true ∨ l q.2.1=true ∨ l q.2.2=true) ↔ _
    rw [show l q.1=truth σ q.1 from get_truth _ _ _ h₁,show l q.2.1=truth σ q.2.1 from get_truth _ _ _ h₂,
      show l q.2.2=truth σ q.2.2 from get_truth _ _ _ h₃]
    rfl
  constructor
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact (atIndex i).mp (h i)
  · intro h c; exact (atIndex c).mpr (h _ (ts.get_mem c))

theorem finite_assignment (ts : List Triple) :
    (∃ α,disjunctions (fromTriples ts) α) ↔ ∃ σ,∀ t∈ts,tripleHolds σ t := by
  constructor
  · rintro ⟨α,h⟩
    let σ (i : ℕ) := α (Fin.ofNat _ i)
    have eq : (fun i : Fin (largest ts+1) => σ i.val)=α := by funext i; simp [σ,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
    exact ⟨σ,(compiled_triples ts σ).mp (eq ▸ h)⟩
  · rintro ⟨σ,h⟩; exact ⟨_,(compiled_triples ts σ).mpr h⟩

def cnfWord (f : CNF) := match padded f with
  | none => compileTable conflict
  | some ts => graphWord (splitOr (fromTriples ts))

theorem cnf_recognition (f : CNF) : Recognition (cnfWord f) ↔ language f := by
  have general : language f ↔ ∃ σ ts,padded f=some ts ∧ ∀ t∈ts,tripleHolds σ t := by
    constructor
    · rintro ⟨width,σ,holds⟩
      exact ⟨σ,(padded_exact f σ).mpr (fun c hc => ⟨width c hc,holds c hc⟩)⟩
    · rintro ⟨σ,ts,eq,holds⟩
      have h := (padded_exact f σ).mp ⟨ts,eq,holds⟩
      exact ⟨fun c hc => (h c hc).1,σ,fun c hc => (h c hc).2⟩
  rw [general,cnfWord]
  cases h : padded f with
  | none => simp [conflict_rejected]
  | some ts =>
    simp only [Option.some.injEq,exists_eq_left']
    exact (or_graph _).trans (finite_assignment ts)

theorem cnf_promised (f : CNF) : promised (cnfWord f) := by
  unfold cnfWord
  split
  · exact table_promised _ conflict_cubic
  · exact graph_promised _
end PathExtension.Formula

namespace PathExtension.Formula

theorem pad_bound {c : List Lit} {t : Triple} (ok : pad c=some t) (n : ℕ) (h : ∀ l∈c,l.1≤n) :
    t.1.1≤n ∧ t.2.1.1≤n ∧ t.2.2.1≤n := by
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩ <;> simp [pad] at ok <;> subst t <;>
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at h <;> tauto

theorem padded_size {f : CNF} {ts : List Triple} (ok : padded f=some ts) (n : ℕ)
    (h : ∀ c∈f,∀ l∈c,l.1≤n) : ts.length=f.length ∧ largest ts≤n := by
  induction f generalizing ts with
  | nil => change some []=some ts at ok; cases ok; exact ⟨rfl,Nat.zero_le _⟩
  | cons c cs ih =>
    cases e : pad c with
    | none => simp [padded,List.mapM_cons,e] at ok
    | some t =>
      cases q : padded cs with
      | none =>
        change List.mapM pad cs=none at q
        simp [padded,List.mapM_cons,e,q] at ok
      | some tail =>
        have e' : ts=t::tail := by
          change List.mapM pad cs=some tail at q
          simpa [padded,List.mapM_cons,e,q] using ok.symm
        subst ts
        obtain ⟨eq,bound⟩ := ih q (fun d hd => h d (List.mem_cons_of_mem _ hd))
        obtain ⟨a,b,d⟩ := pad_bound e n (h c (List.mem_cons_self ..))
        refine ⟨by simp [eq],?_⟩
        change max t.1.1 (max t.2.1.1 (max t.2.2.1 (largest tail)))≤n
        exact max_le a (max_le b (max_le d bound))

def outputBound (n : ℕ) :=
  let s := sideSum (2*n+2) (2*n)
  487+214*(4*s+1+48*s^2)

theorem cnf_length (f : CNF) (n : ℕ) (num : f.length≤n) (vars : ∀ c∈f,∀ l∈c,l.1≤n) :
    (cnfWord f).length≤outputBound n := by
  unfold cnfWord
  split
  · rw [conflict_size]; simp [outputBound]
  · next ts eq =>
    obtain ⟨count,highest⟩ := padded_size eq n vars
    have v : largest ts+1+(ts.length+1)≤2*n+2 := by omega
    have m : ts.length+ts.length≤2*n := by omega
    apply (graph_length (splitOr (fromTriples ts))).trans
    unfold outputBound sideSum
    dsimp only
    gcongr

end PathExtension.Formula

namespace PathExtension.Formula
open OMA.S_mo_267038

/-- An arbitrary list of signed triples is interpreted directly as NAE constraints. -/
def localNae (σ : ℕ → Bool) (u : Triple) :=
  Clause.nae (truth σ u.1) (truth σ u.2.1) (truth σ u.2.2)=true

def naeGraph (us : List Triple) := graphWord (fromTriples us)

theorem typed_nae (us : List Triple) (σ : ℕ → Bool) :
    satisfies (fromTriples us) (fun i => σ i.val) ↔ ∀ u∈us,localNae σ u := by
  have atIndex (c : Fin us.length) :
      Clause.nae (value (fun i => σ i.val) (fromTriples us c 0))
        (value (fun i => σ i.val) (fromTriples us c 1))
        (value (fun i => σ i.val) (fromTriples us c 2))=true ↔ localNae σ (us.get c) := by
    obtain ⟨h₁,h₂,h₃⟩ := bounds (us.get_mem c)
    let u := us.get c
    let v (l : Lit) := value (fun i : Fin (largest us+1) => σ i.val) (Fin.ofNat _ l.1,l.2)
    change Clause.nae (v u.1) (v u.2.1) (v u.2.2)=true ↔ _
    rw [show v u.1=truth σ u.1 from get_truth _ _ _ h₁,
      show v u.2.1=truth σ u.2.1 from get_truth _ _ _ h₂,
      show v u.2.2=truth σ u.2.2 from get_truth _ _ _ h₃]
    rfl
  constructor
  · intro h u hu
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hu
    exact (atIndex c).mp (h c)
  · exact fun h c => (atIndex c).mpr (h _ (us.get_mem c))

theorem nae_recognition (us : List Triple) :
    Recognition (naeGraph us) ↔ ∃ σ,∀ u∈us,localNae σ u := by
  rw [naeGraph,graph_recognition]
  constructor
  · rintro ⟨α,h⟩
    let σ (i : ℕ) := α (Fin.ofNat _ i)
    have e : (fun i : Fin (largest us+1) => σ i.val)=α := by
      funext i
      apply congrArg α
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact ⟨σ,(typed_nae us σ).mp (e ▸ h)⟩
  · rintro ⟨σ,h⟩
    exact ⟨_,(typed_nae us σ).mpr h⟩

theorem nae_promised (us : List Triple) : promised (naeGraph us) := graph_promised _

end PathExtension.Formula


namespace PathExtension.RectGrid
open Completion (Table squareGrow)

structure Grid (D : Type) where
  height : D → ℕ
  width : D → ℕ
  cell : D → ℕ → ℕ → Symbol

def Grid.table {D : Type} (g : Grid D) (d : D) : Table (Fin (g.height d)) (Fin (g.width d)) :=
  fun i j => g.cell d i.val j.val

def rowDegree {D} (g : Grid D) (d : D) (i : ℕ) :=
  (List.finRange (g.width d)).countP (fun j => (g.cell d i j.val).isSome)

def colDegree {D} (g : Grid D) (d : D) (j : ℕ) :=
  (List.finRange (g.height d)).countP (fun i => (g.cell d i.val j).isSome)

theorem counted_degree {n : ℕ} (r : Fin n → Symbol) :
    (List.finRange n).countP (fun i => (r i).isSome)=Completion.deg r := by
  classical
  rw [List.countP_eq_length_filter]
  let xs := (List.finRange n).filter fun i => (r i).isSome
  have nd : xs.Nodup := (List.nodup_finRange n).filter _
  have seen : xs.toFinset=Completion.support r := by ext i; simp [xs,Completion.support]
  change xs.length=(Completion.support r).card
  rw [←seen,List.toFinset_card_of_nodup nd]

def diagonal (a b deg : ℕ) : Symbol := if b=a ∧ deg<3 then some none else none

def grown {D : Type} (g : Grid D) : Grid D where
  height d := g.height d+g.width d
  width d := g.height d+g.width d
  cell d u v :=
    if u<g.height d then
      if v<g.width d then g.cell d u v else diagonal u (v-g.width d) (rowDegree g d u)
    else if v<g.width d then diagonal (u-g.height d) v (colDegree g d (u-g.height d))
      else g.cell d (v-g.width d) (u-g.height d)

theorem diag_marker {n : ℕ} (a b : Fin n) (k : ℕ) : diagonal a.val b.val k=Completion.marker a k b := by
  simp only [diagonal,Completion.marker,Fin.ext_iff]

theorem grow_table {D : Type} (g : Grid D) (d : D) :
    (grown g).table d=squareGrow (g.table d) := by
  let m := g.height d
  let n := g.width d
  let col : (Fin n ⊕ Fin m) ≃ Fin (m+n) := finSumFinEquiv.trans (finCongr (Nat.add_comm m n)).symm
  have atPair (a : Fin m ⊕ Fin n) (b : Fin n ⊕ Fin m) :
      squareGrow (g.table d) (finSumFinEquiv a) (col b)=Completion.grow (g.table d) a b := by
    simp only [squareGrow,Completion.pull,Equiv.symm_apply_apply,col,Equiv.trans_apply,Equiv.apply_symm_apply]
  funext i j
  obtain ⟨a,rfl⟩ := (finSumFinEquiv : (Fin m ⊕ Fin n) ≃ _).surjective i
  obtain ⟨b,rfl⟩ := col.surjective j
  rw [atPair]
  cases a with
  | inl a => cases b with
    | inl b =>
      change (if a.val < m then (if b.val < n then _ else _) else _)=_
      rw [if_pos a.isLt,if_pos b.isLt]
      rfl
    | inr b =>
      change (if a.val < m then (if n+b.val < n then _ else _) else _)=_
      rw [if_pos a.isLt,if_neg (by omega : ¬n+b.val < n)]
      change diagonal a.val (n+b.val-n) (rowDegree g d a.val)=Completion.marker a (Completion.deg (g.table d a)) b
      rw [Nat.add_sub_cancel_left,show rowDegree g d a.val=Completion.deg (g.table d a) from counted_degree _,diag_marker]
  | inr a => cases b with
    | inl b =>
      change (if m+a.val < m then _ else (if b.val < n then _ else _))=_
      rw [if_neg (by omega : ¬m+a.val < m),if_pos b.isLt]
      change diagonal (m+a.val-m) b.val (colDegree g d (m+a.val-m))=Completion.marker a (Completion.deg fun i => g.table d i a) b
      rw [Nat.add_sub_cancel_left,show colDegree g d a.val=Completion.deg (fun i => g.table d i a) from counted_degree _,diag_marker]
    | inr b =>
      change (if m+a.val < m then _ else (if n+b.val < n then _ else _))=_
      rw [if_neg (by omega : ¬m+a.val < m),if_neg (by omega : ¬n+b.val < n)]
      change g.cell d (n+b.val-n) (m+a.val-m)=g.cell d b.val a.val
      simp

def completed {D : Type} (g : Grid D) := grown (grown (grown g))

theorem completed_table {D : Type} (g : Grid D) (d : D) :
    (completed g).table d=Completion.number (g.table d) := by
  unfold completed
  rw [grow_table,grow_table,grow_table]
  rfl

end PathExtension.RectGrid


/-- Once machine hardness for the explicit source and the cost of postcomposition are
provided, the checked finite reduction satisfies every field of the original hardness child. -/
theorem PathExtension.lift_source
    (hard : OMA.S_mo_267038.NPHard PathExtension.sourceLanguage)
    (implement : ∀ f : List Bool → List Bool, OMA.S_mo_267038.PolyTime id id f →
      OMA.S_mo_267038.PolyTime id id (PathExtension.reduceWord ∘ f)) : OMA.R_mo_267038_R2.H2 := by
  intro A hp
  obtain ⟨f,cost,equiv⟩ := hard A hp
  refine ⟨_,implement f cost,?_⟩
  intro x
  obtain ⟨N,E,qs,reg,word,meaning⟩ := PathExtension.reduce_colored (f x)
  exact ⟨N,E,qs,fun v => ⟨reg.1 v,reg.2 v⟩,word,(equiv x).trans meaning⟩

/-! A planar version uses a cube with one edge removed. Marx proved that edge precoloring extension is NP-complete on planar cubic bipartite graphs (J. Graph Theory 49, 2005, 313–324). The replacement below keeps the terminals on one face and forces the requested edge color with a vertex-disjoint three-edge path. -/

namespace PathExtension.PlanarCube

abbrev Spin := Fin 3
abbrev Face := Fin 4 → Fin 4 → Spin

/-- The cube is K(4,4) with the diagonal matching removed. Its two terminals
are the ends of the additional deleted edge (0,1). -/
def adjacent (i j : Fin 4) := i≠j
def hole (i j : Fin 4) : Bool := i==0 && j==1
def inside (i j : Fin 4) := adjacent i j ∧ hole i j=false

def nbr (i : Fin 4) : Fin 3 → Fin 4 :=
  ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] i

def rank (i j : Fin 4) : Fin 3 :=
  ![![0,0,1,2],![0,0,1,2],![0,1,0,2],![0,1,2,0]] i j

theorem nbr_rank : ∀ i j : Fin 4,i≠j → nbr i (rank i j)=j := by decide +kernel
theorem rank_nbr : ∀ (i : Fin 4) (t : Fin 3),rank i (nbr i t)=t := by decide +kernel
theorem nbr_ne : ∀ (i : Fin 4) (t : Fin 3), i≠nbr i t := by decide +kernel

def fill (p : Face) (c : Spin) (i j : Fin 4) := if hole i j then c else p i j

def cols (p : Face) (r : Spin) : Prop :=
  ∀ j,distinct (fun s => fill p r (nbr j s) j)

def legal (p : Face) (l r : Spin) :=
  (∀ i,distinct (fun s => fill p l i (nbr i s))) ∧ cols p r

def pin (k : Spin) : Tile 4 :=
  ![⟨1,0,2,3⟩,⟨1,2,0,3⟩,⟨0,2,1,3⟩] k

def marked (p : Face) (k : Spin) := ∀ s : Fin 3,p (leg (pin k) s).1 (leg (pin k) s).2=s

theorem pin_inside : ∀ k s : Fin 3, inside (leg (pin k) s).1 (leg (pin k) s).2 := by
  unfold inside adjacent; decide +kernel

theorem pin_vertices : ∀ k : Spin,(pin k).left≠(pin k).leftEnd ∧ (pin k).right≠(pin k).rightEnd := by
  decide +kernel

def matrix (a b c d : Fin 6) : Face := fun i j => permRow (![a,b,c,d] i) (rank i j)

def codes (k : Spin) : Fin 4 → Fin 6 := ![![0,1,5,3],![3,4,2,1],![4,3,0,4]] k

def sample (k : Spin) : Face := matrix (codes k 0) (codes k 1) (codes k 2) (codes k 3)

instance (p : Face) (r : Spin) : Decidable (cols p r) := by unfold cols; infer_instance
instance (p : Face) (k : Spin) : Decidable (marked p k) := by unfold marked; infer_instance
instance (p : Face) (l r : Spin) : Decidable (legal p l r) := by unfold legal; infer_instance

theorem construct : ∀ k : Spin,legal (sample k) k k ∧ marked (sample k) k := by decide +kernel

/- The finite certificate classifies four row permutations. Testing the right port separately
also establishes that every coloring of the open cube gives the two terminals the same color. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem certificate : ∀ (a b c d : Fin 6) (r : Spin),cols (matrix a b c d) r →
    r=matrix a b c d 0 1 ∧ ∀ k : Spin, marked (matrix a b c d) k →
      r=k ∧ a=codes k 0 ∧ b=codes k 1 ∧ c=codes k 2 ∧ d=codes k 3 := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem classify {p : Face} {l r : Spin} (h : legal p l r) :
    ∃ a b c d : Fin 6, ∀ i j, i≠j → fill p l i j=matrix a b c d i j := by
  obtain ⟨a,ha⟩ := classify_row _ (h.1 0)
  obtain ⟨b,hb⟩ := classify_row _ (h.1 1)
  obtain ⟨c,hc⟩ := classify_row _ (h.1 2)
  obtain ⟨d,hd⟩ := classify_row _ (h.1 3)
  refine ⟨a,b,c,d,?_⟩
  intro i j ne
  rw [←nbr_rank i j ne]
  unfold matrix
  rw [rank_nbr]
  fin_cases i
  · exact congrFun ha _
  · exact congrFun hb _
  · exact congrFun hc _
  · exact congrFun hd _

theorem recover {p : Face} {l r : Spin} (h : legal p l r) :
    l=r ∧ ∀ k, marked p k → l=k ∧ ∀ i j,inside i j → p i j=sample k i j := by
  obtain ⟨a,b,c,d,eq⟩ := classify h
  have eqIn (i j) (hi : inside i j) : p i j=matrix a b c d i j := by
    simpa [fill,hi.2] using eq i j hi.1
  have ports : l=matrix a b c d 0 1 := eq 0 1 (by decide)
  have col : cols (matrix a b c d) r := by
    intro j
    have aligned (s : Fin 3) : fill (matrix a b c d) r (nbr j s) j=fill p r (nbr j s) j := by
      cases e : hole (nbr j s) j with
      | true => simp [fill,e]
      | false => simp [fill,e,eqIn _ _ ⟨(nbr_ne j s).symm,e⟩]
    simpa only [aligned] using h.2 j
  obtain ⟨right,each⟩ := certificate a b c d r col
  refine ⟨ports.trans right.symm,?_⟩
  intro k mark
  have holds : marked (matrix a b c d) k := by
    intro s
    rw [←eqIn _ _ (pin_inside k s)]
    exact mark s
  obtain ⟨rk,aa,bb,cc,dd⟩ := each k holds
  refine ⟨ports.trans (right.symm.trans rk),?_⟩
  intro i j hi
  simpa only [aa,bb,cc,dd,sample] using eqIn i j hi

end PathExtension.PlanarCube

namespace PathExtension.PlanarCube
open Finset
abbrev Vertex {n} (M : Board n) := Fin n ⊕ (M × Fin 4)
abbrev Socket {n} {M : Board n} : Vertex M → Type
  | .inl _ => Fin n
  | .inr _ => Fin 4

def joined {n} (G M : Board n) : Vertex M → Vertex M → Prop
  | .inl i,.inl j => (i,j)∈G ∧ (i,j)∉M
  | .inl i,.inr (s,j) => i=s.val.1 ∧ j=1
  | .inr (s,i),.inl j => j=s.val.2 ∧ i=0
  | .inr (s,i),.inr (t,j) => s=t ∧ inside i j

def wireTo {n} (M : Board n) (right : Bool) (v : Vertex M) : Socket v → Vertex M :=
  match v with
  | .inl i => fun j =>
    let e : Edge n := if right then (j,i) else (i,j)
    if h : e∈M then .inr (⟨e,h⟩,if right then 0 else 1) else .inl j
  | .inr (s,i) => fun j =>
    if (if right then hole j i else hole i j) then .inl (if right then s.val.1 else s.val.2) else .inr (s,j)

def available {n} {M : Board n} (G : Board n) (right : Bool) (v : Vertex M) : Socket v → Prop :=
  match v with
  | .inl i => fun j => (if right then (j,i) else (i,j))∈G
  | .inr (_,i) => fun j => i≠j

theorem wire_inj {n} (M : Board n) (right : Bool) (v : Vertex M) : Function.Injective (wireTo M right v) := by
  cases v with
  | inl i =>
    intro j k eq
    cases right <;> simp only [wireTo,Bool.false_eq_true,if_false,if_true] at eq <;>
      split at eq <;> split at eq <;> simp_all
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    intro j k eq
    cases right <;> simp only [wireTo,Bool.false_eq_true,if_false,if_true] at eq <;>
      split at eq <;> split at eq <;> simp_all [hole]

theorem neighbors {n} (G M : Board n) (sub : M⊆G) (right : Bool) (v w : Vertex M) :
    (if right then joined G M w v else joined G M v w) ↔ ∃ j,available G right v j ∧ wireTo M right v j=w := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨edge,off⟩
          exact ⟨j,edge,by simp [off]⟩
        · rintro ⟨k,edge,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨edge,by assumption⟩
    | inr pair =>
      obtain ⟨⟨⟨u,z⟩,mem⟩,k⟩ := pair
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      all_goals
        constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,sub mem,by simp [mem]⟩
        · rintro ⟨j,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,rfl⟩
          · contradiction
  | inr pair =>
    obtain ⟨s,i⟩ := pair
    cases w with
    | inl j =>
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      · constructor
        · rintro ⟨rfl,rfl⟩; exact ⟨1,(by decide : (0 : Fin 4)≠1),rfl⟩
        · rintro ⟨k,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,(by simpa [hole] using ‹hole i k=true› : i=0 ∧ k=1).1⟩
          · contradiction
      · constructor
        · rintro ⟨rfl,rfl⟩; exact ⟨0,(by decide : (1 : Fin 4)≠0),rfl⟩
        · rintro ⟨k,_,eq⟩
          split at eq
          · cases eq; exact ⟨rfl,(by simpa [hole] using ‹hole k i=true› : k=0 ∧ i=1).2⟩
          · contradiction
    | inr pair =>
      obtain ⟨t,j⟩ := pair
      cases right <;> simp only [joined,available,wireTo,Bool.false_eq_true,if_false,if_true]
      · constructor
        · rintro ⟨rfl,ne,off⟩; exact ⟨j,ne,by simp [off]⟩
        · rintro ⟨k,ne,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨rfl,ne,by simpa using ‹¬hole i j=true›⟩
      · constructor
        · rintro ⟨rfl,ne,off⟩; exact ⟨j,ne.symm,by simp [off]⟩
        · rintro ⟨k,ne,eq⟩
          split at eq
          · contradiction
          · cases eq; exact ⟨rfl,ne.symm,by simpa using ‹¬hole j i=true›⟩

theorem slotLaw {n} (G M : Board n) (sub : M⊆G) (C : Vertex M → Vertex M → Spin) :
    legalPaint (joined G M) C ↔
      (∀ v,onceOn (available G false v) (fun j => C v (wireTo M false v j))) ∧
      ∀ v,onceOn (available G true v) (fun i => C (wireTo M true v i) v) := by
  apply and_congr <;> apply forall_congr' <;> intro v
  · exact once_transport _ (wire_inj M false v) _ _ (neighbors G M sub false v) _
  · exact once_transport _ (wire_inj M true v) _ _ (neighbors G M sub true v) _

theorem cubeRow (i : Fin 4) (f : Fin 4 → Spin) :
    onceOn (i≠·) f ↔ distinct (fun t => f (nbr i t)) := by
  have inj : Function.Injective (nbr i) := fun a b h => by simpa only [rank_nbr] using congrArg (rank i) h
  have ran (j : Fin 4) : i≠j ↔ ∃ t,True ∧ nbr i t=j :=
    ⟨fun ne => ⟨rank i j,trivial,nbr_rank i j ne⟩,fun ⟨t,_,eq⟩ => eq ▸ nbr_ne i t⟩
  exact (once_transport (nbr i) inj (fun _ => True) _ ran f).trans (perm3_iff _)

def face {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) : Face :=
  fun i j => C (.inr (s,i)) (.inr (s,j))

def leftPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) := C (.inr (s,0)) (.inl s.val.2)
def rightPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) := C (.inl s.val.1) (.inr (s,1))

theorem rowPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) (i j : Fin 4) :
    C (.inr (s,i)) (wireTo M false (.inr (s,i)) j)=fill (face C s) (leftPort C s) i j := by
  by_cases e : hole i j=true
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=1 := by simpa [hole] using e
    rfl
  · simp [wireTo,fill,e,face]

theorem colPort {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (s : M) (i j : Fin 4) :
    C (wireTo M true (.inr (s,j)) i) (.inr (s,j))=fill (face C s) (rightPort C s) i j := by
  by_cases e : hole i j=true
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=1 := by simpa [hole] using e
    rfl
  · simp [wireTo,fill,e,face]

theorem legalFace {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (s : M) : legal (face C s) (leftPort C s) (rightPort C s) := by
  obtain ⟨rows,cols⟩ := (slotLaw G M sub C).mp law
  constructor
  · intro i
    simpa only [rowPort] using (cubeRow i _).mp (rows (.inr (s,i)))
  · intro j
    simpa only [colPort] using (cubeRow j _).mp (cols (.inr (s,j)))

def original {n} {M : Board n} (C : Vertex M → Vertex M → Spin) (e : Edge n) :=
  C (.inl e.1) (wireTo M false (.inl e.1) e.2)

theorem readColumn {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (i j : Fin n) :
    original C (i,j)=C (wireTo M true (.inl j) i) (.inl j) := by
  by_cases h : (i,j)∈M
  · have eq := (recover (legalFace sub law (⟨(i,j),h⟩:M))).1.symm
    simpa [leftPort,rightPort,original,wireTo,h] using eq
  · simp [original,wireTo,h]

def color {n} (M : Board n) (c : Edge n → Spin) : Vertex M → Vertex M → Spin
  | .inl i,.inl j => c (i,j)
  | .inl _,.inr (s,_) => c s.val
  | .inr (s,_),.inl _ => c s.val
  | .inr (s,i),.inr (_,j) => sample (c s.val) i j

theorem colorOld {n} (M : Board n) (c : Edge n → Spin) (i j : Fin n) :
    original (color M c) (i,j)=c (i,j) ∧ color M c (wireTo M true (.inl j) i) (.inl j)=c (i,j) := by
  by_cases h : (i,j)∈M <;> simp [original,color,wireTo,h]

theorem colorLegal {n} {G M : Board n} (sub : M⊆G) {c : Edge n → Spin} (hc : latin G c) :
    legalPaint (joined G M) (color M c) := by
  have base := (base_legal G c).mp hc
  apply (slotLaw G M sub _).mpr
  constructor
  · intro v
    cases v with
    | inl i =>
      change onceOn (fun j => (i,j)∈G) (fun j => original (color M c) (i,j))
      simpa only [fun j => (colorOld M c i j).1] using base.1 i
    | inr p =>
      obtain ⟨s,i⟩ := p
      apply (cubeRow i _).mpr
      simp only [rowPort]
      exact (construct (c s.val)).1.1 i
  · intro v
    cases v with
    | inl j =>
      change onceOn (fun i => (i,j)∈G) (fun i => color M c (wireTo M true (.inl j) i) (.inl j))
      simpa only [fun i => (colorOld M c i j).2] using base.2 j
    | inr p =>
      obtain ⟨s,j⟩ := p
      apply (cubeRow j _).mpr
      simp only [colPort]
      exact (construct (c s.val)).1.2 j

/-- Every precolored source edge is simulated by one wholly internal P4 in its own cube. -/
theorem equivalence {n} (G M : Board n) (sub : M⊆G) (wanted : M → Spin) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
    ∃ C,legalPaint (joined G M) C ∧ ∀ s : M,marked (face C s) (wanted s) := by
  constructor
  · rintro ⟨c,lc,pre⟩
    exact ⟨color M c,colorLegal sub lc,fun s => by
      change marked (sample (c s.val)) (wanted s)
      rw [pre]
      exact (construct (wanted s)).2⟩
  · rintro ⟨C,lc,marks⟩
    obtain ⟨rows,cols⟩ := (slotLaw G M sub C).mp lc
    refine ⟨original C,(base_legal ..).mpr ⟨fun i => rows (.inl i),fun j => ?_⟩,?_⟩
    · simp only [readColumn sub lc]
      exact cols (.inl j)
    · intro s
      have h := recover (legalFace sub lc s)
      have forced := h.1.symm.trans ((h.2 _ (marks s)).1)
      obtain ⟨⟨i,j⟩,mem⟩ := s
      simpa [original,wireTo,rightPort,mem] using forced

end PathExtension.PlanarCube

namespace PathExtension.PlanarCube
open Finset OMA.S_mo_267038
noncomputable section
instance socketFintype {n} {M : Board n} (v : Vertex M) : Fintype (Socket v) :=
  match v with
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr _ => inferInstanceAs (Fintype (Fin 4))

theorem degree_three {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N)
    (right : Bool) (v : Vertex M) : (sideSet (indexed f (joined G M)) right (f v)).card=3 := by
  classical
  rw [side_card]
  let S := (univ : Finset (Fin N)).filter (fun w => direction right (f v) w∈indexed f (joined G M))
  let T := (univ : Finset (Socket v)).filter (available G right v)
  have edge (w : Fin N) : w∈S ↔ ∃ k,available G right v k ∧ f (wireTo M right v k)=w := by
    have h := neighbors G M sub right v (f.symm w)
    cases right <;> simpa [S,direction,←f.eq_symm_apply] using h
  have sizes : T.card=S.card := by
    apply card_bij (fun k _ => f (wireTo M right v k))
    · intro k hk
      exact (edge _).mpr ⟨k,(mem_filter.mp hk).2,rfl⟩
    · exact fun i _ j _ eq => wire_inj M right v (f.injective eq)
    · intro w hw
      obtain ⟨k,hk,eq⟩ := (edge w).mp hw
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,eq⟩
  change S.card=3
  rw [←sizes]
  cases v with
  | inl i =>
    cases right
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction false i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G false i).symm.trans (hg.1 i)
    · calc
        T.card = ((univ : Finset (Fin n)).filter (fun w => direction true i w∈G)).card := by
          congr 1
          ext w
          exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
            fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
        _ = _ := (side_card G true i).symm.trans (hg.2 i)
  | inr p =>
    obtain ⟨s,i⟩ := p
    have three : ∀ a : Fin 4, ((univ : Finset (Fin 4)).filter (fun b => a≠b)).card=3 := by decide +kernel
    calc
      T.card = ((univ : Finset (Fin 4)).filter (fun b => i≠b)).card := by
        congr 1
        ext w
        exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
          fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
      _ = 3 := three i

theorem cube_cubic {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N) :
    cubic (indexed f (joined G M)) := by
  constructor
  · intro v; simpa [sideSet] using degree_three G M sub hg f false (f.symm v)
  · intro v; simpa [sideSet] using degree_three G M sub hg f true (f.symm v)

def markTile {n N} {M : Board n} (f : Vertex M ≃ Fin N) (s : M) (k : Fin 3) : Tile N :=
  ⟨f (.inr (s,(pin k).left)),f (.inr (s,(pin k).right)),f (.inr (s,(pin k).leftEnd)),f (.inr (s,(pin k).rightEnd))⟩

theorem mark_leg {n N} {M : Board n} (f : Vertex M ≃ Fin N) (s : M) (k i : Fin 3) :
    leg (markTile f s k) i=(f (.inr (s,(leg (pin k) i).1)),f (.inr (s,(leg (pin k) i).2))) := by fin_cases i <;> rfl

theorem mark_good {n N} (G M : Board n) (f : Vertex M ≃ Fin N) (s : M) (k : Spin) :
    valid (indexed f (joined G M)) (markTile f s k) := by
  obtain ⟨left,right⟩ := pin_vertices k
  refine ⟨fun e => left (by simpa [markTile] using f.injective e),
    fun e => right (by simpa [markTile] using f.injective e),?_⟩
  intro i
  rw [mark_leg,indexed_mem]
  simpa only [Equiv.symm_apply_apply,joined,true_and] using pin_inside k i

def requests {n N} {M : Board n} (f : Vertex M ≃ Fin N) (wanted : M → Fin 3) :=
  (univ : Finset M).toList.map (fun s => markTile f s (wanted s))

/-- Correctness of the complete graph construction against the project's actual path language. -/
theorem extends_iff {n N m} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3)
    (f : Vertex M ≃ Fin N) (d : Labels N m) :
    (∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s) ↔
      Extends (graph d (indexed f (joined G M))) ((requests f wanted).map (vertices d)) := by
  rw [equivalence G M sub wanted,original_coloring d _ _ (cube_cubic G M sub hg f)]
  constructor
  · rintro ⟨C,hc,pins⟩
    let c (e : Edge N) := C (f.symm e.1) (f.symm e.2)
    refine ⟨c,(indexed_latin f _ c).mpr (by simpa [c] using hc),?_⟩
    intro t ht
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    refine ⟨mark_good ..,?_⟩
    intro i
    simpa [c,mark_leg,face] using (show (face C s) _ _=i from pins s i)
  · rintro ⟨c,hc,pins⟩
    refine ⟨_,(indexed_latin f _ c).mp hc,?_⟩
    intro s i
    have mem : markTile f s (wanted s)∈requests f wanted := List.mem_map.mpr ⟨s,by simp,rfl⟩
    simpa only [mark_leg,face] using (pins _ mem).2 i
def word {n N} (G M : Board n) (wanted : M → Fin 3) (f : Vertex M ≃ Fin N) :=
  encode (graph (halves N) (indexed f (joined G M))) ((requests f wanted).map (vertices (halves N)))

/-- The explicit gadget produces a yes word for the registered language exactly on the extendible precolorings. -/
theorem word_iff {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Fin 3) (f : Vertex M ≃ Fin N) :
    Recognition (word G M wanted f) ↔ ∃ c,latin G c ∧ ∀ s : M,c s.val=wanted s := by
  rw [word,recognition_encode,←extends_iff G M sub hg wanted f]
  have reg := cube_cubic G M sub hg f
  exact ⟨fun h => h.2.2,fun h => ⟨graph_degree _ _ reg (labels_cover N),no_bridges _ _ reg,h⟩⟩
theorem separate_blocks {n N m} {M : Board n} (f : Vertex M ≃ Fin N) (d : Labels N m)
    {s t : M} (ne : s≠t) (c k : Fin 3) (i j : Fin 4) :
    vertices d (markTile f s c) i≠vertices d (markTile f t k) j := by
  have diff (a b : Fin 4) : f (.inr (s,a))≠f (.inr (t,b)) :=
    fun h => ne (congrArg Prod.fst (Sum.inr.inj (f.injective h)))
  fin_cases i <;> fin_cases j <;> intro h
  all_goals first
    | exact diff _ _ (d.li h)
    | exact diff _ _ (d.ri h)
    | exact d.apart _ _ h
    | exact d.apart _ _ h.symm

theorem order {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (f : Vertex M ≃ Fin N) :
    N=n+4*M.card ∧ N≤13*n := by
  have h := Fintype.card_congr f
  have size : N=n+M.card*4 := by simpa [Vertex] using h.symm
  have card := (card_le_card sub).trans_eq (cubic_card hg)
  exact ⟨by omega,by omega⟩

theorem promise {n N} (G M : Board n) (sub : M⊆G) (hg : cubic G) (wanted : M → Spin) (f : Vertex M ≃ Fin N) :
    promised (word G M wanted f) := by
  let E := indexed f (joined G M)
  let d := halves N
  have reg := cube_cubic G M sub hg f
  let ps := (requests f wanted).map (vertices d)
  refine ⟨_,graph d E,ps,rfl,graph_degree _ _ reg (labels_cover _),no_bridges _ _ reg,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    exact path_valid _ (mark_good _ _ _ s _)
  · change (((univ : Finset M).toList.map (fun s => markTile f s (wanted s))).map (vertices d)).Pairwise _
    rw [List.map_map,List.pairwise_map]
    exact (Finset.nodup_toList _).imp (fun h i j => separate_blocks f d h _ _ i j)

end
end PathExtension.PlanarCube

namespace PathExtension.PlanarCube.Drawing

abbrev V := Fin 10
abbrev E := Fin 13
abbrev D := Fin 6
abbrev Pt := ℝ × ℝ

def xy : V → ℤ × ℤ := ![(3,0),(1,-4),(-3,-6),(-1,-2),(-1,-4),(-3,0),(1,-2),(3,-6),(-5,0),(5,0)]
def edge : E → V × V := ![(0,6),(0,7),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(8,5),(0,9)]
def normal : D → ℤ × ℤ := ![(-2,-1),(1,-2),(2,-1),(0,1),(2,0),(1,2)]

theorem cube_edges : ∀ i j : Fin 4,(∃ e,edge e=(Fin.castLE (by decide : 4≤10) i,⟨j.val+4,by omega⟩)) ↔ inside i j := by
  unfold inside adjacent
  decide +kernel

theorem boundary_wires : edge 11=(8,5) ∧ edge 12=(0,9) := by decide +kernel

def projectZ (d : D) (v : V) := (normal d).1*(xy v).1+(normal d).2*(xy v).2
def point (v : V) : Pt := ((xy v).1,(xy v).2)
def project (d : D) (p : Pt) := (normal d).1*p.1+(normal d).2*p.2
def mix (a b t : ℝ) := (1-t)*a+t*b
def along (e : E) (t : ℝ) : Pt := (mix (point (edge e).1).1 (point (edge e).2).1 t,
  mix (point (edge e).1).2 (point (edge e).2).2 t)

theorem projected_vertex (d : D) (v : V) : project d (point v)=(projectZ d v : ℝ) := by
  push_cast [project,point,projectZ]
  rfl

theorem projected_edge (d : D) (e : E) (t : ℝ) :
    project d (along e t)=mix (projectZ d (edge e).1) (projectZ d (edge e).2) t := by
  simp [along,point,project,projectZ,mix]
  ring

def before (d : D) (e f : E) :=
  max (projectZ d (edge e).1) (projectZ d (edge e).2)≤ min (projectZ d (edge f).1) (projectZ d (edge f).2) ∧
  projectZ d (edge e).1≠ projectZ d (edge e).2

instance (d : D) (e f : E) : Decidable (before d e f) := by unfold before; infer_instance

theorem edge_axes : ∀ e f : E,e≠f → ∃ d : D,before d e f ∨ before d f e := by decide +kernel

theorem vertex_axes : ∀ (e : E) (v : V), v≠(edge e).1 → v≠(edge e).2 → ∃ d : D,
    projectZ d v< min (projectZ d (edge e).1) (projectZ d (edge e).2) ∨
    max (projectZ d (edge e).1) (projectZ d (edge e).2)< projectZ d v := by decide +kernel

theorem bounds (a b t : ℝ) (lo : 0≤t) (hi : t≤1) : min a b≤ mix a b t ∧ mix a b t≤ max a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    unfold mix
    constructor <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h]
    unfold mix
    constructor <;> nlinarith [mul_nonneg lo (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]

theorem strict_max {a b t : ℝ} (ne : a≠b) (lo : 0<t) (hi : t<1) : mix a b t< max a b := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [max_eq_right h.le]
    unfold mix
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr h)]
  · rw [max_eq_left h.le]
    unfold mix
    nlinarith [mul_pos lo (sub_pos.mpr h)]

theorem before_lt {d : D} {e f : E} (h : before d e f) {t u : ℝ} (lo : 0<t) (hi : t<1) (lu : 0≤u) (hu : u≤1) :
    project d (along e t)<project d (along f u) := by
  rw [projected_edge,projected_edge]
  have gap : max (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2)≤
      min (projectZ d (edge f).1 : ℝ) (projectZ d (edge f).2) := by exact_mod_cast h.1
  exact (strict_max (by exact_mod_cast h.2) lo hi).trans_le (gap.trans (bounds _ _ u lu hu).1)

theorem no_crossing {e f : E} (ne : e≠f) {t u : ℝ} (lt : 0<t) (ht : t<1) (lu : 0<u) (hu : u<1) :
    along e t≠along f u := by
  obtain ⟨d,h|h⟩ := edge_axes e f ne
  · exact fun eq => (before_lt h lt ht lu.le hu.le).ne (congrArg (project d) eq)
  · exact fun eq => (before_lt h lu hu lt.le ht.le).ne (congrArg (project d) eq.symm)

theorem no_foreign_vertex {e : E} {v : V} (a : v≠(edge e).1) (b : v≠(edge e).2) {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    point v≠along e t := by
  obtain ⟨d,h⟩ := vertex_axes e v a b
  intro eq
  have proj := congrArg (project d) eq
  rw [projected_vertex,projected_edge] at proj
  have range := bounds (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2) t lo hi
  rcases h with h|h
  · have low : (projectZ d v : ℝ)< min (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2) := by exact_mod_cast h
    exact (low.trans_le range.1).ne proj
  · have high : max (projectZ d (edge e).1 : ℝ) (projectZ d (edge e).2)< projectZ d v := by exact_mod_cast h
    exact (range.2.trans_lt high).ne proj.symm

theorem vertices_injective : Function.Injective point := by
  intro v w h
  have eq : xy v = xy w := by
    apply Prod.ext
    · have := congrArg Prod.fst h
      change ((xy v).1 : ℝ)=((xy w).1 : ℝ) at this
      exact_mod_cast this
    · have := congrArg Prod.snd h
      change ((xy v).2 : ℝ)=((xy w).2 : ℝ) at this
      exact_mod_cast this
  exact (show ∀ v w : V,xy v=xy w → v=w from by decide +kernel) v w eq

/-- The two external attachment sites are at the ends of one line, and the rest of
the cube lies strictly inside the corresponding vertical strip. -/
theorem ports_on_boundary : xy 8=(-5,0) ∧ xy 9=(5,0) ∧
    ∀ v : V,v≠8 → v≠9 → -5<(xy v).1 ∧ (xy v).1<5 ∧ -6≤(xy v).2 ∧ (xy v).2≤0 := by decide +kernel

end PathExtension.PlanarCube.Drawing

namespace PathExtension.PlanarCube.Counting
open Finset
noncomputable section

def Tables {n} (G : Board n) (pre : (Edge n → Spin) → Prop) :=
  {c : Edge n → Spin // latin G c ∧ pre c ∧ ∀ e,e∉G → c e=0}

def Parts {N} (E : Board N) (xs : List (Tile N)) :=
  {B : Finset (Tile N) // tiling E B ∧ xs.toFinset⊆B}

def bounded {n} (G : Board n) (c : Edge n → Spin) (e : Edge n) : Spin := if e∈G then c e else 0

theorem once_congr {α : Type} {ok : α → Prop} {c d : α → Spin} (eq : ∀ a,ok a → c a=d a) :
    onceOn ok c ↔ onceOn ok d := by
  unfold onceOn
  apply forall_congr' fun k => existsUnique_congr fun a => and_congr_right fun ha => by rw [eq a ha]

theorem latin_congr {n} (G : Board n) {c d : Edge n → Spin} (eq : ∀ e,e∈G → c e=d e) :
    latin G c ↔ latin G d := by
  rw [base_legal,base_legal]
  apply and_congr <;> apply forall_congr' <;> intro i
  · exact once_congr (fun j hj => eq _ hj)
  · exact once_congr (fun j hj => eq _ hj)

def fromColor {n} {E : Board n} {xs : List (Tile n)}
    (c : Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t)) : Parts E xs := by
  classical
  let B := univ.filter (fun t => valid E t ∧ colored c.val t)
  refine ⟨B,⟨fun t h => (mem_filter.mp h).2.1,?_⟩,?_⟩
  · intro e he
    obtain ⟨t,vt,ct,k,tk⟩ := colored_cover c.prop.1 e he
    refine ⟨t,⟨mem_filter.mpr ⟨mem_univ _,vt,ct⟩,k,tk⟩,?_⟩
    rintro s ⟨sm,j,sj⟩
    have sc := (mem_filter.mp sm).2
    exact tiles_share c.prop.1 sc.1 vt sc.2 ct (sj.trans tk.symm)
  · exact fun t ht => mem_filter.mpr ⟨mem_univ _,c.prop.2.1 t (List.mem_toFinset.mp ht)⟩

theorem fromColor_iff {n} {E : Board n} {xs : List (Tile n)}
    (c : Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t)) (t : Tile n) :
    t∈(fromColor c).val ↔ valid E t ∧ colored c.val t := by classical simp [fromColor]

def toColor {n} {E : Board n} {xs : List (Tile n)} (reg : cubic E) (B : Parts E xs) :
    Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t) := by
  let raw := tileColor B.val
  have same (e) (he : e∈E) : raw e=bounded E raw e := by simp [bounded,he]
  refine ⟨bounded E raw,(latin_congr E same).mp (color_of_tiling B.prop.1 reg),?_,?_⟩
  · intro t ht
    have mem := B.prop.2 (List.mem_toFinset.mpr ht)
    have valid := B.prop.1.1 t mem
    exact ⟨valid,fun i => (same _ (valid.2.2 i)).symm.trans (tileColor_leg B.prop.1 mem i)⟩
  · intro e off; simp [bounded,off]

/-- Every unordered path partition on this fixed bipartition corresponds to one
named 3-edge-coloring. Values away from the edge set are canonically zero. -/
def pathEquiv {n} (E : Board n) (xs : List (Tile n)) (reg : cubic E) :
    Tables E (fun c => ∀ t∈xs,valid E t ∧ colored c t) ≃ Parts E xs where
  toFun := fromColor
  invFun := toColor reg
  left_inv c := by
    apply Subtype.ext
    funext e
    by_cases he : e∈E
    · change bounded E (tileColor (fromColor c).val) e=c.val e
      rw [bounded,if_pos he]
      exact (coloring_forced (fromColor c).prop.1 (fun t ht => ((fromColor_iff c t).mp ht).2) e he).symm
    · exact ((toColor reg (fromColor c)).prop.2.2 e he).trans (c.prop.2.2 e he).symm
  right_inv B := by
    apply Subtype.ext
    ext t
    rw [fromColor_iff]
    apply (tiling_forced (toColor reg B).prop.1 B.prop.1 (fun u hu i => ?_) t).symm
    have inside := (B.prop.1.1 u hu).2.2 i
    change bounded E (tileColor B.val) (leg u i)=i
    simpa [bounded,inside] using tileColor_leg B.prop.1 hu i

theorem original_forced {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (wanted : M → Spin) (pins : ∀ s,marked (face C s) (wanted s)) :
    ∀ s : M,original C s.val=wanted s := by
  intro s
  have h := recover (legalFace sub law s)
  have eq := h.1.symm.trans ((h.2 _ (pins s)).1)
  obtain ⟨⟨i,j⟩,mem⟩ := s
  simpa [original,wireTo,rightPort,mem] using eq

theorem repaint_edges {n} {G M : Board n} (sub : M⊆G) {C : Vertex M → Vertex M → Spin}
    (law : legalPaint (joined G M) C) (wanted : M → Spin) (pins : ∀ s,marked (face C s) (wanted s)) :
    ∀ v w, joined G M v w → C v w=color M (original C) v w := by
  intro v w edge
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      obtain ⟨_,off⟩ := edge
      simp [color,original,wireTo,off]
    | inr p =>
      obtain ⟨s,j⟩ := p
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨a,b⟩,mem⟩ := s
      simp [color,original,wireTo,mem]
  | inr p =>
    obtain ⟨s,i⟩ := p
    cases w with
    | inl j =>
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨⟨a,b⟩,mem⟩ := s
      simpa [color,wireTo,mem] using (readColumn sub law a b).symm
    | inr p =>
      obtain ⟨t,j⟩ := p
      obtain ⟨rfl,inside⟩ := edge
      have fixed := original_forced sub law wanted pins s
      have unique := ((recover (legalFace sub law s)).2 _ (pins s)).2 i j inside
      simpa only [face,color,fixed] using unique

end
end PathExtension.PlanarCube.Counting

namespace PathExtension.PlanarCube.Counting
open Finset
noncomputable section

abbrev Source {n} (G M : Board n) (wanted : M → Spin) := Tables G (fun c => ∀ s : M, c s.val=wanted s)
abbrev Target {n N} (G M : Board n) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :=
  Tables (indexed f (joined G M)) (fun C => ∀ t∈requests f wanted,valid (indexed f (joined G M)) t ∧ colored C t)

def lift {n N} {M : Board n} (f : Vertex M ≃ Fin N) (c : Edge n → Spin) (e : Edge N) :=
  color M c (f.symm e.1) (f.symm e.2)
def pull {n N} {M : Board n} (f : Vertex M ≃ Fin N) (C : Edge N → Spin) (u v : Vertex M) := C (f u,f v)

theorem socketEdge {n} (G M : Board n) (sub : M⊆G) {i j : Fin n} (he : (i,j)∈G) :
    joined G M (.inl i) (wireTo M false (.inl i) j) :=
  (neighbors G M sub false _ _).mpr ⟨j,he,rfl⟩

theorem encode_edge {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {u v : Vertex M} (h : joined G M u v) :
    (f u,f v)∈indexed f (joined G M) := by simpa using h

def lift_table {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin)
    (c : Source G M wanted) : Target G M f wanted := by
  let E := indexed f (joined G M)
  let raw := lift f c.val
  have on (e) (he : e∈E) : raw e=bounded E raw e := by simp [bounded,he]
  have lc : latin E raw := (indexed_latin f _ raw).mpr (by simpa [raw,lift] using colorLegal sub c.prop.1)
  refine ⟨bounded E raw,(latin_congr E on).mp lc,?_,fun e he => by simp [bounded,E,he]⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  have good := mark_good G M f s (wanted s)
  refine ⟨good,fun i => (on _ (good.2.2 i)).symm.trans ?_⟩
  have fixed := ((construct (wanted s)).2 i)
  simpa only [raw,lift,mark_leg,Equiv.symm_apply_apply,color,c.prop.2.1] using fixed

theorem pull_law {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {wanted : M → Spin} (C : Target G M f wanted) :
    legalPaint (joined G M) (pull f C.val) := (indexed_latin f _ _).mp C.prop.1

theorem pull_marks {n N} {G M : Board n} (f : Vertex M ≃ Fin N) {wanted : M → Spin} (C : Target G M f wanted) :
    ∀ s,marked (face (pull f C.val) s) (wanted s) := by
  intro s i
  have mem : markTile f s (wanted s)∈requests f wanted := List.mem_map.mpr ⟨s,by simp,rfl⟩
  simpa only [mark_leg,face,pull] using (C.prop.2.1 _ mem).2 i

def read_table {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin)
    (C : Target G M f wanted) : Source G M wanted := by
  let raw := original (pull f C.val)
  have law := pull_law f C
  have slots := (slotLaw G M sub _).mp law
  have lr : latin G raw := by
    apply (base_legal ..).mpr
    refine ⟨fun i => slots.1 (.inl i),fun j => ?_⟩
    simp only [raw,readColumn sub law]
    exact slots.2 (.inl j)
  refine ⟨bounded G raw,(latin_congr G (fun e he => by simp [bounded,he])).mp lr,?_,fun e off => by simp [bounded,off]⟩
  intro s
  rw [bounded,if_pos (sub s.prop)]
  exact original_forced sub law wanted (pull_marks f C) s

theorem same_color {n} {G M : Board n} (sub : M⊆G) (a b : Edge n → Spin) (eq : ∀ e,e∈G → a e=b e)
    (u v : Vertex M) (edge : joined G M u v) : color M a u v=color M b u v := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact eq _ edge.1
    | inr p => exact eq _ (sub p.1.prop)
  | inr p =>
    cases v with
    | inl j => exact eq _ (sub p.1.prop)
    | inr q => exact congrArg (fun k => sample k p.2 q.2) (eq _ (sub p.1.prop))

/-- The reduction preserves the number of solutions, with colors named and the
bipartition fixed. The equivalence counts each unused matrix entry exactly once. -/
def tableEquiv {n N} (G M : Board n) (sub : M⊆G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Source G M wanted ≃ Target G M f wanted where
  toFun := lift_table G M sub f wanted
  invFun := read_table G M sub f wanted
  left_inv c := by
    apply Subtype.ext
    funext e
    by_cases he : e∈G
    · obtain ⟨i,j⟩ := e
      let v := wireTo M false (.inl i) j
      have hit : (f (.inl i),f v)∈indexed f (joined G M) := encode_edge f (socketEdge G M sub he)
      change bounded G _ (i,j)=_
      rw [bounded,if_pos he]
      change bounded (indexed f (joined G M)) (lift f c.val) (f (.inl i),f v)=_
      rw [bounded,if_pos hit]
      simpa only [lift,Equiv.symm_apply_apply,original,v] using (colorOld M c.val i j).1
    · exact ((read_table G M sub f wanted (lift_table G M sub f wanted c)).prop.2.2 e he).trans (c.prop.2.2 e he).symm
  right_inv C := by
    apply Subtype.ext
    funext e
    by_cases he : e∈indexed f (joined G M)
    · let u := f.symm e.1
      let v := f.symm e.2
      have edge : joined G M u v := (indexed_mem f _ _ _).mp he
      let p := pull f C.val
      change bounded (indexed f (joined G M)) _ e=_
      rw [bounded,if_pos he]
      change color M (bounded G (original p)) u v=C.val e
      rw [same_color sub _ (original p) (fun a ha => by simp [bounded,ha]) u v edge]
      have fixed := repaint_edges sub (pull_law f C) wanted (pull_marks f C) u v edge
      simpa only [p,pull,u,v,Equiv.apply_symm_apply] using fixed.symm
    · exact ((lift_table G M sub f wanted (read_table G M sub f wanted C)).prop.2.2 e he).trans (C.prop.2.2 e he).symm

def partitionEquiv {n N} (G M : Board n) (sub : M⊆G) (reg : cubic G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Source G M wanted ≃ Parts (indexed f (joined G M)) (requests f wanted) :=
  (tableEquiv G M sub f wanted).trans (pathEquiv _ _ (cube_cubic G M sub reg f))

theorem equal_counts {n N} (G M : Board n) (sub : M⊆G) (reg : cubic G) (f : Vertex M ≃ Fin N) (wanted : M → Spin) :
    Nat.card (Source G M wanted)=Nat.card (Parts (indexed f (joined G M)) (requests f wanted)) :=
  Nat.card_congr (partitionEquiv G M sub reg f wanted)

end
end PathExtension.PlanarCube.Counting

theorem OMA.solution : OMA.R_mo_267038_R2.H3 := by
  intro n E xs hg
  exact PathExtension.canonical E xs ⟨fun v => (hg v).1,fun v => (hg v).2⟩
