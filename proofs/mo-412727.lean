import OMAStatements.S_mo_412727
import Mathlib.Data.List.Sort

/-!
# A weight-preserving bijection on permutations

The canonical source cycles give a word marked at the start of each cycle.
Read its right-to-left minima to get coloured cycles, including the initial
singleton. Its block lengths are precisely the Dyck ascents. Retain the odd
cycles and pair consecutive letters of every remaining even cycle. The colour
specifies the orientation of its first pair. Cutting a word of pairs after
its right-to-left minima inverts their concatenation, comparing pairs by
their smaller member. Insert the resulting even word after the initial label
in a single odd cycle. All maps and both inverse laws are proved below.

Source: https://mathoverflow.net/questions/412727
Credit: @koganei
-/

namespace OMA.P_mo_412727
variable {α β : Type*}
abbrev Block (α : Type*) := α × List α

def lastWord (bs : List (Block α)) : List α := bs.flatMap (fun b => b.2 ++ [b.1])

def blocks [LinearOrder β] (key : α → β) : List α → List (Block α)
  | [] => []
  | x :: xs => match blocks key xs with
    | [] => [(x, [])]
    | (m, ts) :: bs => if key x < key m then (x, []) :: (m, ts) :: bs else (m, x :: ts) :: bs

lemma lastWord_blocks [LinearOrder β] (key : α → β) (w : List α) :
    lastWord (blocks key w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases he : blocks key xs with
    | nil => simpa [blocks, lastWord, he] using congrArg (List.cons x) ih
    | cons b bs =>
      rcases b with ⟨m,ts⟩
      by_cases h : key x < key m <;> simpa [blocks, lastWord, he, h] using congrArg (List.cons x) ih

/-- A block's distinguished letter has minimal key; those keys increase across blocks. -/
def ordered [LT β] (key : α → β) (bs : List (Block α)) : Prop :=
  (∀ b ∈ bs, ∀ a ∈ b.2, key b.1 < key a) ∧ bs.Pairwise (fun b c => key b.1 < key c.1)

lemma push_before [LinearOrder β] (key : α → β) (xs : List α) (m : α) (ts rest : List α)
    (bs : List (Block α)) (hx : ∀ a ∈ xs, key m < key a)
    (h : blocks key rest = (m,ts) :: bs) :
    blocks key (xs ++ rest) = (m,xs ++ ts) :: bs := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    have hi := ih (fun a ha => hx a (List.mem_cons_of_mem x ha))
    simp only [List.cons_append, blocks, hi]
    simp [not_lt_of_gt (hx x (List.mem_cons_self ..))]

lemma blocks_lastWord [LinearOrder β] (key : α → β) (bs : List (Block α))
    (h : ordered key bs) : blocks key (lastWord bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨m,ts⟩ := b
    have hb := h.1 (m,ts) (List.mem_cons_self ..)
    have hp := List.pairwise_cons.mp h.2
    have hi := ih ⟨fun c hc => h.1 c (List.mem_cons_of_mem _ hc), hp.2⟩
    have hm : blocks key (m :: lastWord bs) = (m,[]) :: bs := by
      rw [blocks,hi]
      cases bs with
      | nil => rfl
      | cons c cs => rcases c with ⟨k,l⟩; simp [hp.1 _ (List.mem_cons_self ..)]
    change blocks key ((ts ++ [m]) ++ lastWord bs) = (m,ts)::bs
    simpa [List.append_assoc] using push_before key ts m [] (m :: lastWord bs) bs hb hm


lemma head_mem [LinearOrder β] (key : α → β) {w : List α} {m : α} {ts : List α} {bs : List (Block α)}
    (h : blocks key w = (m,ts)::bs) : m ∈ w := by
  rw [← lastWord_blocks key w, h]
  simp [lastWord]

lemma head_le [LinearOrder β] (key : α → β) (w : List α) {m : α} {ts : List α} {bs : List (Block α)}
    (h : blocks key w = (m,ts)::bs) : ∀ a ∈ w, key m ≤ key a := by
  induction w generalizing m ts bs with
  | nil => simp [blocks] at h
  | cons x xs ih =>
    cases he : blocks key xs with
    | nil =>
      have hz : xs = [] := by simpa [he,lastWord] using (lastWord_blocks key xs).symm
      simp [blocks,he] at h
      obtain ⟨⟨rfl,_⟩,_⟩ := h
      simp [hz]
    | cons b rest =>
      obtain ⟨k,l⟩ := b
      have hi := ih he
      by_cases hx : key x < key k
      · simp [blocks,he,hx] at h
        obtain ⟨⟨rfl,_⟩,_⟩ := h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · rfl
        · exact le_trans hx.le (hi a ha)
      · simp [blocks,he,hx] at h
        obtain ⟨⟨rfl,_⟩,_⟩ := h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_of_not_gt hx
        · exact hi a ha

lemma ordered_blocks [LinearOrder β] (key : α → β) (w : List α) (hn : (w.map key).Nodup) :
    ordered key (blocks key w) := by
  induction w with
  | nil => simp [blocks,ordered]
  | cons x xs ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp (show (key x :: xs.map key).Nodup from hn)
    cases he : blocks key xs with
    | nil => simp [blocks,he,ordered]
    | cons b bs =>
      obtain ⟨m,ts⟩ := b
      have hi := ih hn
      rw [he] at hi
      have hm : m ∈ xs := head_mem key he
      have hne' : key m ≠ key x := fun eq => hne (List.mem_map.mpr ⟨m,hm,eq⟩)
      obtain ⟨hmin,hpairs⟩ := hi
      obtain ⟨hbetween,htail⟩ := List.pairwise_cons.mp hpairs
      by_cases h : key x < key m
      · simp only [blocks,he,if_pos h]
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hpairs⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp
          · exact hmin _ hc
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h
          · exact lt_trans h (hbetween _ hc)
      · simp only [blocks,he,if_neg h]
        refine ⟨?_, List.pairwise_cons.mpr ⟨hbetween,htail⟩⟩
        intro c hc a ha
        rcases List.mem_cons.mp hc with rfl | hc
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact lt_of_le_of_ne (le_of_not_gt h) hne'
          · exact hmin _ (List.mem_cons_self ..) _ ha
        · exact hmin _ (List.mem_cons_of_mem _ hc) _ ha

/-- The number of odd runs, allowing an incomplete first run of `r` letters. -/
def countFrom (r : ℕ) : List (Block α) → ℕ
  | [] => 0
  | b :: bs => (r + b.2.length + 1) % 2 + countFrom 0 bs

lemma count_blocks (n : ℕ) (w : List (Fin n)) (r : ℕ) :
    OMA.S_mo_412727.oddAscents r w = countFrom r (blocks id w) := by
  induction w generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases he : blocks id xs with
    | nil =>
      have hz : xs = [] := by simpa [he,lastWord] using (lastWord_blocks id xs).symm
      subst xs
      simp [OMA.S_mo_412727.oddAscents,blocks,countFrom]
    | cons b bs =>
      obtain ⟨m,ts⟩ := b
      have hm : m ∈ xs := head_mem id he
      have hiff : (∀ a ∈ xs, x < a) ↔ x < m :=
        ⟨fun h => h m hm, fun h a ha => lt_of_lt_of_le h (head_le id xs he a ha)⟩
      by_cases hx : x < m
      · simp [OMA.S_mo_412727.oddAscents,blocks,he,List.all_eq_true,hiff,hx,countFrom,ih]
      · simp [OMA.S_mo_412727.oddAscents,blocks,he,List.all_eq_true,hiff,hx,countFrom,ih,
          Nat.add_comm, Nat.add_left_comm]

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α β : Type*}

def startWord (cs : List (Block α)) : List (α × Bool) :=
  cs.flatMap fun c => (c.1,true) :: c.2.map (fun x => (x,false))

def readStarts : List (α × Bool) → List α × List (Block α)
  | [] => ([],[])
  | (x,flag) :: w =>
    let (pre,cs) := readStarts w
    if flag then ([],(x,pre) :: cs) else (x::pre,cs)

lemma read_unmarked (u : List α) (w : List (α × Bool)) :
    readStarts (u.map (fun x => (x,false)) ++ w) = (u ++ (readStarts w).1, (readStarts w).2) := by
  induction u with
  | nil => simp
  | cons x u ih => simp [readStarts,ih]

lemma read_startWord (cs : List (Block α)) : readStarts (startWord cs) = ([],cs) := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    obtain ⟨a,t⟩ := b
    change readStarts ((a,true) :: (t.map (fun x => (x,false)) ++ startWord cs)) = _
    simp [readStarts,read_unmarked,ih]

lemma write_readStarts (w : List (α × Bool)) :
    (readStarts w).1.map (fun x => (x,false)) ++ startWord (readStarts w).2 = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨a,flag⟩ := p
    cases hr : readStarts w with | mk u cs =>
      cases flag with
      | false => simpa [readStarts,hr,startWord] using congrArg (List.cons (a, false)) ih
      | true => simpa [readStarts,hr,startWord] using congrArg (List.cons (a, true)) ih

/-- A flag is permitted only at a strict right-to-left minimum. -/
def validMarks [LT β] (key : α → β) (w : List (α × Bool)) : Prop :=
  w.Pairwise fun a b => a.2 = true → key a.1 < key b.1

lemma min_before_later [LinearOrder β] (key : α → β) {m : α} {cs : List (Block α)}
    (h : ordered key cs) (hm : ∀ c ∈ cs, key m < key c.1) :
    ∀ z ∈ startWord cs, key m < key z.1 := by
  intro z hz
  obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hm c hc
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact lt_trans (hm c hc) (h.1 c hc x hx)

lemma mark_head_mem {c : Block α} {cs : List (Block α)} (hc : c ∈ cs) :
    (c.1,true) ∈ startWord cs := List.mem_flatMap.mpr ⟨c,hc,List.mem_cons_self ..⟩

lemma valid_unmarked [LT β] (key : α → β) (u : List α) (w : List (α × Bool)) :
    validMarks key (u.map (fun x => (x,false)) ++ w) ↔ validMarks key w := by
  induction u with
  | nil => simp
  | cons x u ih => simpa [validMarks,List.pairwise_cons] using ih

lemma valid_startWord [LinearOrder β] (key : α → β) (cs : List (Block α)) :
    validMarks key (startWord cs) ↔ ordered key cs := by
  induction cs with
  | nil => simp [validMarks,startWord,ordered]
  | cons b cs ih =>
    obtain ⟨m,ts⟩ := b
    change validMarks key ((m,true) :: (ts.map (fun x => (x,false)) ++ startWord cs)) ↔ _
    change ((_ :: _).Pairwise _) ↔ _
    rw [List.pairwise_cons]
    change (_ ∧ validMarks key _) ↔ _
    rw [valid_unmarked,ih]
    constructor
    · intro ⟨hall,htail⟩
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,htail.2⟩⟩
      · intro b hb a ha
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hall (a,false) (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) rfl
        · exact htail.1 b hb a ha
      · exact fun b hb => hall (b.1,true) (List.mem_append_right _ (mark_head_mem hb)) rfl
    · intro h
      obtain ⟨hm,hp⟩ := List.pairwise_cons.mp h.2
      have ht : ordered key cs := ⟨fun _ hb => h.1 _ (List.mem_cons_of_mem _ hb),hp⟩
      refine ⟨?_,ht⟩
      intro z hz _
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact h.1 _ (List.mem_cons_self ..) _ hx
      · exact min_before_later key ht hm _ hz

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α β : Type*}
abbrev Paint (α : Type*) := Block α × Bool

def putFlags (p : Paint α) : Block (α × Bool) :=
  ((p.1.1,p.2),p.1.2.map (fun x => (x,false)))

def getFlags (b : Block (α × Bool)) : Paint α :=
  ((b.1.1,b.2.map Prod.fst),b.1.2)

lemma get_put (p : Paint α) : getFlags (putFlags p) = p := by
  obtain ⟨⟨a,ts⟩,f⟩ := p
  simp [putFlags,getFlags,List.map_map,Function.comp_def]

lemma put_get (b : Block (α × Bool)) (h : ∀ z ∈ b.2, z.2 = false) : putFlags (getFlags b) = b := by
  obtain ⟨⟨a,f⟩,ts⟩ := b
  simp only [putFlags,getFlags,List.map_map,Prod.mk.injEq,true_and]
  conv_rhs => rw [← List.map_id ts]
  apply List.map_congr_left
  intro z hz
  exact Prod.ext rfl (h z hz).symm

lemma smaller_lastWord [LinearOrder β] (key : α → β) {m : α} {cs : List (Block α)}
    (h : ordered key cs) (hm : ∀ c ∈ cs, key m < key c.1) :
    ∀ z ∈ lastWord cs, key m < key z := by
  intro z hz
  obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
  rcases List.mem_append.mp hz with hz | hz
  · exact lt_trans (hm _ hc) (h.1 _ hc _ hz)
  · simp only [List.mem_singleton] at hz
    simpa only [hz] using hm c hc

lemma valid_lastWord [LinearOrder β] (key : α → β) (bs : List (Block (α × Bool)))
    (h : ordered (fun z : α × Bool => key z.1) bs) :
    validMarks key (lastWord bs) ↔ ∀ b ∈ bs, ∀ a ∈ b.2, a.2 = false := by
  induction bs with
  | nil => simp [lastWord,validMarks]
  | cons b bs ih =>
    obtain ⟨m,ts⟩ := b
    obtain ⟨hm,hp⟩ := List.pairwise_cons.mp h.2
    have ht : ordered (fun z : α × Bool => key z.1) bs :=
      ⟨fun _ hc => h.1 _ (List.mem_cons_of_mem _ hc),hp⟩
    have hword : lastWord ((m,ts)::bs) = ts ++ m :: lastWord bs := by simp [lastWord]
    rw [hword]
    unfold validMarks
    rw [List.pairwise_append,List.pairwise_cons]
    constructor
    · rintro ⟨_,⟨_,htail⟩,hcross⟩ c hc a ha
      rcases List.mem_cons.mp hc with rfl | hc
      · cases hf : a.2 with
        | false => rfl
        | true =>
          have h1 := hcross a ha m (List.mem_cons_self ..) hf
          exact (lt_asymm h1 (h.1 _ (List.mem_cons_self ..) _ ha)).elim
      · exact (ih ht).mp htail _ hc _ ha
    · intro hn
      have hfalse := hn (m,ts) (List.mem_cons_self ..)
      have hpw : ts.Pairwise (fun a b => a.2 = true → key a.1 < key b.1) := by
        apply List.pairwise_of_forall_mem_list
        intro a ha b _ htrue
        simp [hfalse a ha] at htrue
      refine ⟨hpw, ⟨?_, (ih ht).mpr (fun c hc => hn c (List.mem_cons_of_mem _ hc))⟩, ?_⟩
      · intro z hz _; exact smaller_lastWord (fun z : α × Bool => key z.1) ht hm z hz
      · intro z hz _ _ htrue; simp [hfalse z hz] at htrue

lemma ordered_put [LinearOrder β] (key : α → β) (ps : List (Paint α)) :
    ordered (fun z : α × Bool => key z.1) (ps.map putFlags) ↔ ordered key (ps.map Prod.fst) := by
  unfold ordered
  rw [List.pairwise_map,List.pairwise_map]
  apply and_congr_left
  intro _
  constructor
  · intro h c hc x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact h (putFlags p) (List.mem_map.mpr ⟨p,hp,rfl⟩) (x,false) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  · intro h b hb z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact h p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩) x hx

lemma allFalse_put (ps : List (Paint α)) : ∀ b ∈ ps.map putFlags, ∀ a ∈ b.2, a.2 = false := by
  intro b hb z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  rfl

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α β γ : Type*}

def mapBlock (f : α → β) (b : Block α) : Block β := (f b.1, b.2.map f)

def firstWord (cs : List (Block α)) : List α := cs.flatMap (fun c => c.1::c.2)

lemma first_perm_last (bs : List (Block α)) : (firstWord bs).Perm (lastWord bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((b.1 :: b.2) ++ firstWord bs).Perm ((b.2 ++ [b.1]) ++ lastWord bs)
    exact (List.perm_append_comm (l₁ := [b.1]) (l₂ := b.2)).append ih

lemma fst_startWord (cs : List (Block α)) : (startWord cs).map Prod.fst = firstWord cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ((c.1,true)::(c.2.map (fun x => (x,false)) ++ startWord cs)).map Prod.fst =
      (c.1 :: c.2) ++ firstWord cs
    simp [ih,List.map_map,Function.comp_def]

lemma map_lastWord (f : α → β) (cs : List (Block α)) :
    (lastWord cs).map f = lastWord (cs.map (mapBlock f)) := by
  induction cs with
  | nil => rfl
  | cons b bs ih =>
    change ((b.2 ++ [b.1]) ++ lastWord bs).map f =
      ((b.2.map f ++ [f b.1]) ++ lastWord (bs.map (mapBlock f)))
    simp [ih]

lemma map_blocks [LinearOrder γ] (key : β → γ) (f : α → β) (w : List α) :
    blocks key (w.map f) = (blocks (fun x => key (f x)) w).map (mapBlock f) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases he : blocks (fun z => key (f z)) xs with
    | nil => simp [blocks,he,ih,mapBlock]
    | cons b bs =>
      obtain ⟨m,ts⟩ := b
      by_cases h : key (f x) < key (f m) <;> simp [blocks,he,ih,mapBlock,h]

def toPaint [LinearOrder α] (cs : List (Block α)) : List (Paint α) :=
  (blocks Prod.fst (startWord cs)).map getFlags

def fromPaint (ps : List (Paint α)) : List (Block α) :=
  (readStarts (lastWord (ps.map putFlags))).2

def rooted : List (Paint α) → Prop
  | [] => True
  | p :: _ => p.1.2 = [] ∧ p.2 = true

lemma put_toPaint [LinearOrder α] (cs : List (Block α)) (ho : ordered id cs)
    (hn : (firstWord cs).Nodup) : (toPaint cs).map putFlags = blocks Prod.fst (startWord cs) := by
  have hb := ordered_blocks Prod.fst (startWord cs) (by simpa [fst_startWord] using hn)
  have hv : validMarks id (lastWord (blocks Prod.fst (startWord cs))) := by
    rw [lastWord_blocks]
    exact (valid_startWord id cs).mpr ho
  have hfalse := (valid_lastWord id _ hb).mp hv
  unfold toPaint
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (blocks Prod.fst (startWord cs))]
  apply List.map_congr_left
  exact fun b hb => put_get b (hfalse _ hb)

lemma from_to [LinearOrder α] (cs : List (Block α)) (ho : ordered id cs) (hn : (firstWord cs).Nodup) :
    fromPaint (toPaint cs) = cs := by
  simp [fromPaint,put_toPaint cs ho hn,lastWord_blocks,read_startWord]

lemma rooted_to [LinearOrder α] (cs : List (Block α)) (ho : ordered id cs) : rooted (toPaint cs) := by
  cases cs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨a,ts⟩ := c
    let w := ts.map (fun x => (x,false)) ++ startWord cs
    have hw : validMarks id ((a,true) :: w) := (valid_startWord id _).mpr ho
    change rooted ((blocks Prod.fst ((a,true)::w)).map getFlags)
    cases he : blocks Prod.fst w with
    | nil => simp [blocks,he,getFlags,rooted]
    | cons b bs =>
      obtain ⟨m,l⟩ := b
      have hx : a < m.1 := List.pairwise_cons.mp hw |>.1 m (head_mem Prod.fst he) rfl
      simp [blocks,he,getFlags,rooted,hx]

lemma read_rooted (ps : List (Paint α)) (hr : rooted ps) :
    (readStarts (lastWord (ps.map putFlags))).1 = [] := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨⟨a,t⟩,f⟩ := p
    obtain ⟨ht,hf⟩ := hr
    change t = [] at ht
    change f = true at hf
    subst t; subst f
    simp [lastWord,putFlags,readStarts]

lemma start_from (ps : List (Paint α)) (hr : rooted ps) :
    startWord (fromPaint ps) = lastWord (ps.map putFlags) := by
  simpa [read_rooted ps hr,fromPaint] using write_readStarts (lastWord (ps.map putFlags))

lemma to_from [LinearOrder α] (ps : List (Paint α)) (ho : ordered id (ps.map Prod.fst))
    (hr : rooted ps) : toPaint (fromPaint ps) = ps := by
  rw [toPaint,start_from ps hr,blocks_lastWord Prod.fst _ ((ordered_put id ps).mpr ho)]
  simp [List.map_map,Function.comp_def,get_put]

lemma ordered_to [LinearOrder α] (cs : List (Block α)) (ho : ordered id cs) (hn : (firstWord cs).Nodup) :
    ordered id ((toPaint cs).map Prod.fst) := by
  apply (ordered_put id _).mp
  rw [put_toPaint cs ho hn]
  exact ordered_blocks Prod.fst _ (by simpa [fst_startWord] using hn)

lemma ordered_from [LinearOrder α] (ps : List (Paint α)) (ho : ordered id (ps.map Prod.fst)) (hr : rooted ps) :
    ordered id (fromPaint ps) := by
  apply (valid_startWord id _).mp
  rw [start_from ps hr]
  exact (valid_lastWord id _ ((ordered_put id ps).mpr ho)).mpr (allFalse_put ps)

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α : Type*}

lemma fst_paintedLast (ps : List (Paint α)) :
    (lastWord (ps.map putFlags)).map Prod.fst = lastWord (ps.map Prod.fst) := by
  rw [map_lastWord,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Function.comp_def,putFlags,mapBlock,List.map_map]

lemma words_from (ps : List (Paint α)) (hr : rooted ps) :
    firstWord (fromPaint ps) = lastWord (ps.map Prod.fst) := by
  rw [← fst_startWord,start_from ps hr,fst_paintedLast]

lemma words_to [LinearOrder α] (cs : List (Block α)) (ho : ordered id cs) (hn : (firstWord cs).Nodup) :
    lastWord ((toPaint cs).map Prod.fst) = firstWord cs := by
  rw [← fst_paintedLast,put_toPaint cs ho hn,lastWord_blocks,fst_startWord]

lemma weight_to {n : ℕ} (cs : List (Block (Fin n))) :
    OMA.S_mo_412727.oddAscents 0 (firstWord cs) = countFrom 0 ((toPaint cs).map Prod.fst) := by
  rw [count_blocks,← fst_startWord, map_blocks]
  simp only [toPaint,List.map_map]
  rfl

abbrev Mid (n : ℕ) := {ps : List (Paint (Fin n)) //
    (lastWord (ps.map Prod.fst)).Perm (List.finRange n) ∧ ordered id (ps.map Prod.fst) ∧ rooted ps}

def firstEquiv (n : ℕ) : OMA.S_mo_412727.Permutations n ≃ Mid n where
  toFun := fun ⟨cs,h⟩ => by
    have ho : ordered id cs := h.2
    have hn : (firstWord cs).Nodup := h.1.nodup_iff.mpr (List.nodup_finRange n)
    exact ⟨toPaint cs, (words_to cs ho hn) ▸ h.1, ordered_to cs ho hn, rooted_to cs ho⟩
  invFun := fun ⟨ps,h⟩ => ⟨fromPaint ps,by
    change (firstWord (fromPaint ps)).Perm _
    simpa only [words_from ps h.2.2] using h.1, ordered_from ps h.2.1 h.2.2⟩
  left_inv := by
    intro ⟨cs,h⟩
    exact Subtype.ext (from_to cs h.2 (h.1.nodup_iff.mpr (List.nodup_finRange n)))
  right_inv := by
    intro ⟨ps,h⟩
    exact Subtype.ext (to_from ps h.2.1 h.2.2)

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α : Type*}

/-- Group successive entries into directed pairs. Used on even-length words. -/
def pairs : List α → List (α × α)
  | a :: b :: xs => (a,b) :: pairs xs
  | _ => []

def unpairs (ds : List (α × α)) : List α := ds.flatMap (fun d => [d.1,d.2])

lemma pairs_unpairs (ds : List (α × α)) : pairs (unpairs ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simpa [unpairs,pairs] using congrArg (List.cons (d.1,d.2)) ih

lemma unpairs_pairs : ∀ w : List α, w.length % 2 = 0 → unpairs (pairs w) = w
  | [],_ => rfl
  | [_],h => by simp at h
  | a::b::w,h => by
    change a :: b :: unpairs (pairs w) = a :: b :: w
    simp only [List.length_cons] at h
    rw [unpairs_pairs w (by omega)]

lemma unpairs_length (ds : List (α × α)) : (unpairs ds).length = ds.length * 2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => change (d.1::d.2::unpairs ds).length = _; simp [ih,Nat.succ_mul,Nat.add_assoc]

lemma endpoints_mem {ds : List (α × α)} {p : α × α} (hp : p ∈ ds) :
    p.1 ∈ unpairs ds ∧ p.2 ∈ unpairs ds := by
  exact ⟨List.mem_flatMap.mpr ⟨p,hp,by simp⟩, List.mem_flatMap.mpr ⟨p,hp,by simp⟩⟩

def low [LinearOrder α] (d : α × α) := min d.1 d.2

lemma low_sublist [LinearOrder α] (ds : List (α × α)) : (ds.map low).Sublist (unpairs ds) := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    change (min p.1 p.2 :: ds.map low).Sublist (p.1::p.2::unpairs ds)
    rcases le_total p.1 p.2 with h | h
    · rw [min_eq_left h]; exact (ih.cons p.2).cons_cons p.1
    · rw [min_eq_right h]; exact (ih.cons_cons p.2).cons p.1

lemma endpoints_ne {ds : List (α × α)} (hn : (unpairs ds).Nodup) :
    ∀ d ∈ ds, d.1 ≠ d.2 := by
  induction ds with
  | nil => simp
  | cons p ds ih =>
    change (p.1::p.2::unpairs ds).Nodup at hn
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self ..)
    · exact ih (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 _ hd

def initialPair (a b : α) (colour : Bool) : α × α := if colour then (b,a) else (a,b)

def pairCycle (p : Paint α) : Block (α × α) :=
  (initialPair p.1.1 (p.1.2.headD p.1.1) p.2, pairs p.1.2.tail)

def readCycle [LinearOrder α] (b : Block (α × α)) : Paint α :=
  if b.1.1 ≤ b.1.2 then ((b.1.1, b.1.2 :: unpairs b.2),false)
  else ((b.1.2, b.1.1 :: unpairs b.2),true)

lemma pair_read [LinearOrder α] (b : Block (α × α)) : pairCycle (readCycle b) = b := by
  obtain ⟨⟨a,b⟩,ts⟩ := b
  by_cases h : a ≤ b <;> simp [readCycle,pairCycle,h,initialPair,pairs_unpairs]

lemma read_pair [LinearOrder α] (p : Paint α) (he : p.1.2.length % 2 = 1)
    (hm : ∀ a ∈ p.1.2, p.1.1 < a) : readCycle (pairCycle p) = p := by
  obtain ⟨⟨a,t⟩,f⟩ := p
  cases t with
  | nil => simp at he
  | cons b t =>
    have hab : a < b := hm _ (List.mem_cons_self ..)
    have ht : t.length % 2 = 0 := by change (t.length+1)%2=1 at he; omega
    cases f <;> simp [pairCycle,readCycle,initialPair,hab.le,not_le.mpr hab,unpairs_pairs t ht]

lemma read_low [LinearOrder α] (b : Block (α × α)) : (readCycle b).1.1 = low b.1 := by
  unfold readCycle low
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

lemma read_even [LinearOrder α] (b : Block (α × α)) : (readCycle b).1.2.length % 2 = 1 := by
  unfold readCycle; split <;> simp [unpairs_length,Nat.add_mod]

lemma pair_low [LinearOrder α] (p : Paint α) (h : ∀ a ∈ p.1.2, p.1.1 < a) :
    low (pairCycle p).1 = p.1.1 := by
  obtain ⟨⟨a,t⟩,f⟩ := p
  cases t with
  | nil => cases f <;> simp [pairCycle,low,initialPair]
  | cons b t => have hle := (h b (List.mem_cons_self ..)).le; cases f <;> simp [pairCycle,low,initialPair,min_eq_left hle,min_eq_right hle]

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α : Type*}

lemma pairs_endpoints (t : List α) : ∀ d ∈ pairs t, d.1 ∈ t ∧ d.2 ∈ t := by
  induction t using pairs.induct with
  | case1 a b l ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · obtain ⟨h1,h2⟩ := ih d hd; simp [h1,h2]
  | case2 => simp [pairs]

def packEven (ps : List (Paint α)) : List α := unpairs (lastWord (ps.map pairCycle))

lemma pack_length (ps : List (Paint α)) : (packEven ps).length % 2 = 0 := by
  simp [packEven,unpairs_length]

variable [LinearOrder α]

lemma paint_order (ps : List (Paint α)) : ordered id (ps.map Prod.fst) ↔
    (∀ p ∈ ps, ∀ a ∈ p.1.2, p.1.1 < a) ∧ ps.Pairwise (fun p q => p.1.1 < q.1.1) := by
  unfold ordered
  rw [List.pairwise_map]
  apply and_congr_left
  intro _
  constructor
  · intro h p hp; exact h p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h b hb; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb; exact h p hp

lemma pair_order (ps : List (Paint α)) (ho : ordered id (ps.map Prod.fst)) :
    ordered low (ps.map pairCycle) := by
  obtain ⟨hc,hp⟩ := (paint_order ps).mp ho
  refine ⟨?_,List.pairwise_map.mpr (hp.imp_of_mem ?_)⟩
  · intro b hb d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    rw [pair_low p (hc p hp)]
    obtain ⟨h1,h2⟩ := pairs_endpoints p.1.2.tail d hd
    exact lt_min (hc p hp _ (List.tail_sublist _ |>.subset h1))
      (hc p hp _ (List.tail_sublist _ |>.subset h2))
  · intro p q hp hq h
    simpa [pair_low p (hc p hp),pair_low q (hc q hq)] using h

def unpackEven (w : List α) : List (Paint α) := (blocks low (pairs w)).map readCycle

lemma unpack_pack (ps : List (Paint α)) (ho : ordered id (ps.map Prod.fst))
    (he : ∀ p ∈ ps, p.1.2.length % 2 = 1) : unpackEven (packEven ps) = ps := by
  rw [unpackEven,packEven,pairs_unpairs,blocks_lastWord _ _ (pair_order ps ho),List.map_map]
  conv_rhs => rw [← List.map_id ps]
  apply List.map_congr_left
  exact fun p hp => read_pair p (he p hp) ((paint_order ps).mp ho |>.1 p hp)

lemma pack_unpack (w : List α) (hw : w.length % 2 = 0) : packEven (unpackEven w) = w := by
  simp [unpackEven,packEven,List.map_map,Function.comp_def,pair_read,lastWord_blocks,unpairs_pairs w hw]

lemma unpack_lengths (w : List α) : ∀ p ∈ unpackEven w, p.1.2.length % 2 = 1 := by
  intro p hp; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp; exact read_even b

lemma read_letters (b : Block (α × α)) :
    ((readCycle b).1.1 :: (readCycle b).1.2).Perm (unpairs (b.2 ++ [b.1])) := by
  obtain ⟨⟨a,b⟩,t⟩ := b
  have h : ([a,b] ++ unpairs t).Perm (unpairs t ++ [a,b]) := List.perm_append_comm
  by_cases hle : a ≤ b
  · simpa [readCycle,hle,unpairs] using h
  · simpa [readCycle,hle,unpairs] using (List.Perm.swap a b (unpairs t)).trans h

lemma read_all_letters (bs : List (Block (α × α))) :
    (firstWord ((bs.map readCycle).map Prod.fst)).Perm (unpairs (lastWord bs)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [firstWord,lastWord,unpairs] using (read_letters b).append ih

lemma unpack_letters (w : List α) (he : w.length % 2 = 0) :
    (firstWord ((unpackEven w).map Prod.fst)).Perm w := by
  simpa [unpackEven,lastWord_blocks,unpairs_pairs w he] using read_all_letters (blocks low (pairs w))

lemma pack_letters (ps : List (Paint α)) (ho : ordered id (ps.map Prod.fst))
    (he : ∀ p ∈ ps, p.1.2.length % 2 = 1) : (packEven ps).Perm (firstWord (ps.map Prod.fst)) := by
  simpa [unpack_pack ps ho he] using (unpack_letters (packEven ps) (pack_length ps)).symm

lemma unpack_order (w : List α) (he : w.length % 2 = 0) (hn : w.Nodup) :
    ordered id ((unpackEven w).map Prod.fst) := by
  have hd : (unpairs (pairs w)).Nodup := by simpa only [unpairs_pairs w he] using hn
  have hb := ordered_blocks low (pairs w) (hd.sublist (low_sublist _))
  have hne := endpoints_ne hd
  apply (paint_order _).mpr
  refine ⟨?_, List.pairwise_map.mpr ?_⟩
  · intro p hp a ha
    obtain ⟨b,hbmem,rfl⟩ := List.mem_map.mp hp
    have hhead : b.1 ∈ pairs w := by
      rw [← lastWord_blocks low (pairs w)]
      exact List.mem_flatMap.mpr ⟨b,hbmem,List.mem_append_right _ (List.mem_singleton_self _)⟩
    have htail : ∀ x ∈ unpairs b.2, low b.1 < x := by
      intro x hx; obtain ⟨d,hd,hx⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl | rfl
      · exact lt_of_lt_of_le (hb.1 b hbmem d hd) (min_le_left ..)
      · exact lt_of_lt_of_le (hb.1 b hbmem d hd) (min_le_right ..)
    rw [read_low]
    by_cases h : b.1.1 ≤ b.1.2
    · rw [readCycle,if_pos h] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [low,min_eq_left h] using lt_of_le_of_ne h (hne _ hhead)
      · exact htail _ ha
    · rw [readCycle,if_neg h] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [low,min_eq_right (le_of_not_ge h)] using lt_of_not_ge h
      · exact htail _ ha
  · simpa only [read_low] using hb.2

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α : Type*}

def letters (ps : List (Paint α)) : List α := firstWord (ps.map Prod.fst)

def root (p : Paint α) := p.1.1

def isEvenCycle (p : Paint α) : Bool := decide (p.1.2.length % 2 = 1)

def evens (ps : List (Paint α)) := ps.filter isEvenCycle

def odds (ps : List (Paint α)) := ps.filter (fun p => !isEvenCycle p)

lemma split_perm (ps : List (Paint α)) : (evens ps ++ odds ps).Perm ps :=
  List.filter_append_perm isEvenCycle ps

lemma evens_spec (ps : List (Paint α)) : ∀ p ∈ evens ps, p.1.2.length % 2 = 1 := by
  intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2

lemma odds_spec (ps : List (Paint α)) : ∀ p ∈ odds ps, Odd (1+p.1.2.length) := by
  intro p hp
  have h := (List.mem_filter.mp hp).2
  simp [isEvenCycle] at h
  rw [Nat.odd_iff]; omega

lemma letter_append (ls rs : List (Paint α)) : letters (ls ++ rs) = letters ls ++ letters rs := by
  simp [letters,firstWord]

lemma letter_perm {ls rs : List (Paint α)} (h : ls.Perm rs) : (letters ls).Perm (letters rs) :=
  (h.map Prod.fst).flatMap_right _

lemma roots_sublist (ps : List (Paint α)) : (ps.map root).Sublist (letters ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (_::_).Sublist (p.1.1::(p.1.2 ++ letters ps))
    exact (ih.trans (List.sublist_append_right ..)).cons_cons _

def sortPaint [LinearOrder α] (ps : List (Paint α)) :=
  ps.mergeSort (fun p q => decide (root p ≤ root q))

lemma sorted_perm [LinearOrder α] (ps : List (Paint α)) : (sortPaint ps).Perm ps := List.mergeSort_perm ..

def increasing [LT α] (ps : List (Paint α)) := ps.Pairwise (fun p q => root p < root q)

lemma sorted_increasing [LinearOrder α] (ps : List (Paint α)) (hn : (letters ps).Nodup) :
    increasing (sortPaint ps) := by
  let cmp := fun (p q : Paint α) => decide (root p ≤ root q)
  have hle : (sortPaint ps).Pairwise (fun p q => root p ≤ root q) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simpa [cmp] using (le_trans : root a ≤ root b → root b ≤ root c → root a ≤ root c))
      (by intro a b; simpa [cmp] using le_total (root a) (root b)) ps
    simpa [sortPaint,cmp] using h
  have hnd : ((sortPaint ps).map root).Nodup := ((sorted_perm ps).map root).nodup_iff.mpr
    (hn.sublist (roots_sublist ps))
  have hne := List.pairwise_map.mp (show ((sortPaint ps).map root).Pairwise (· ≠ ·) from hnd)
  exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma increasing_unique [LinearOrder α] {ps qs : List (Paint α)} (hp : increasing ps)
    (hq : increasing qs) (h : ps.Perm qs) : ps = qs :=
  h.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) hp hq

lemma filter_order [LinearOrder α] (f : Paint α → Bool) (ps : List (Paint α))
    (ho : ordered id (ps.map Prod.fst)) : ordered id ((ps.filter f).map Prod.fst) := by
  obtain ⟨hm,hp⟩ := (paint_order ps).mp ho
  exact (paint_order _).mpr ⟨fun p h => hm p (List.mem_filter.mp h).1, hp.sublist (List.filter_sublist ..)⟩

lemma sort_split [LinearOrder α] (ps : List (Paint α)) (hi : increasing ps) (hn : (letters ps).Nodup) :
    sortPaint (odds ps ++ evens ps) = ps := by
  have h := List.perm_append_comm.trans (split_perm ps)
  apply increasing_unique (sorted_increasing _ ((letter_perm h).nodup_iff.mpr hn)) hi
  exact (sorted_perm _).trans h

lemma unpack_isEven [LinearOrder α] (w : List α) : ∀ p ∈ unpackEven w, isEvenCycle p = true := by
  intro p hp; simpa [isEvenCycle] using unpack_lengths w p hp

lemma odd_isEven {p : Paint α} (h : Odd (1 + p.1.2.length)) : isEvenCycle p = false := by
  rw [Nat.odd_iff] at h
  simp [isEvenCycle]; omega

lemma split_sorted [LinearOrder α] (os es : List (Paint α))
    (ho : ∀ p ∈ os, isEvenCycle p = false) (he : ∀ p ∈ es, isEvenCycle p = true)
    (hio : increasing os) (hie : increasing es) (hn : (letters (os ++ es)).Nodup) :
    odds (sortPaint (os ++ es)) = os ∧ evens (sortPaint (os ++ es)) = es := by
  have hi := sorted_increasing (os ++ es) hn
  have hperm := sorted_perm (os ++ es)
  have hoe : (os.filter isEvenCycle) = [] := List.filter_eq_nil_iff.mpr (by simpa using ho)
  have hee : (es.filter isEvenCycle) = es := List.filter_eq_self.mpr he
  have hoo : (os.filter (fun p => !isEvenCycle p)) = os := List.filter_eq_self.mpr (by simpa using ho)
  have heo : (es.filter (fun p => !isEvenCycle p)) = [] := List.filter_eq_nil_iff.mpr (by simpa using he)
  constructor
  · apply increasing_unique (hi.sublist (List.filter_sublist ..)) hio
    simpa [odds,List.filter_append,hoo,heo] using hperm.filter (fun p => !isEvenCycle p)
  · apply increasing_unique (hi.sublist (List.filter_sublist ..)) hie
    simpa [evens,List.filter_append,hoe,hee] using hperm.filter isEvenCycle

lemma count_odds (ps : List (Paint α)) : countFrom 0 (ps.map Prod.fst) = (odds ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1.2.length % 2 = 1 <;>
      simp [countFrom,odds,isEvenCycle,h] at ih ⊢ <;> omega

end OMA.P_mo_412727

namespace OMA.P_mo_412727
variable {α : Type*} [LinearOrder α]
abbrev orderP (ps : List (Paint α)) := ordered id (ps.map Prod.fst)

def packAll : List (Paint α) → List (Paint α)
  | [] => []
  | p :: ps => ((p.1.1, packEven (evens ps)),false) :: odds ps

def unpackAll : List (Paint α) → List (Paint α)
  | [] => []
  | p :: ps => ((p.1.1,[]),true) :: sortPaint (ps ++ unpackEven p.1.2)

lemma orderP_cons (a : α) (t : List α) (f : Bool) (ps : List (Paint α)) :
    orderP (((a,t),f)::ps) ↔ (∀ x ∈ t, a < x) ∧ (∀ x ∈ letters ps, a < x) ∧ orderP ps := by
  unfold orderP
  rw [paint_order,paint_order]
  simp only [List.forall_mem_cons,List.pairwise_cons]
  constructor
  · rintro ⟨⟨ht,hi⟩,hb,hp⟩
    refine ⟨ht,?_,hi,hp⟩
    intro x hx
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hb p hp
    · exact lt_trans (hb p hp) (hi p hp x hm)
  · rintro ⟨ht,hall,hi,hp⟩
    refine ⟨⟨ht,hi⟩,?_,hp⟩
    intro p hp
    exact hall p.1.1 (List.mem_flatMap.mpr ⟨p.1,List.mem_map.mpr ⟨p,hp,rfl⟩,List.mem_cons_self ..⟩)

lemma keep_rest (ps : List (Paint α)) (ho : orderP ps) :
    (packEven (evens ps) ++ letters (odds ps)).Perm (letters ps) := by
  have h1 := (pack_letters (evens ps) (filter_order _ _ ho) (evens_spec ps)).append_right (letters (odds ps))
  have hs := letter_perm (split_perm ps)
  rw [letter_append] at hs
  exact h1.trans hs

lemma restore_rest (w : List α) (os : List (Paint α)) (he : w.length % 2 = 0) :
    (letters (os ++ unpackEven w)).Perm (w ++ letters os) := by
  rw [letter_append]
  exact ((unpack_letters w he).append_left (letters os)).trans List.perm_append_comm

lemma order_sorted (ps : List (Paint α)) (hmin : ∀ p ∈ ps, ∀ x ∈ p.1.2, p.1.1 < x) (hn : (letters ps).Nodup) :
    orderP (sortPaint ps) := (paint_order _).mpr
      ⟨fun p hp => hmin p ((sorted_perm ps).subset hp),sorted_increasing ps hn⟩

lemma unpack_sorted (w : List α) (ps : List (Paint α)) (ho : orderP ps)
    (he : w.length % 2 = 0) (hn : (w ++ letters ps).Nodup) :
    orderP (sortPaint (ps ++ unpackEven w)) := by
  have hw : w.Nodup := hn.sublist (List.sublist_append_left ..)
  refine order_sorted _ ?_ ((restore_rest w ps he).nodup_iff.mpr hn)
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (paint_order _).mp ho |>.1 p hp
  · exact (paint_order _).mp (unpack_order w he hw) |>.1 p hp

lemma to_second (ps : List (Paint α)) (ho : orderP ps) (hr : rooted ps) :
    (letters (packAll ps)).Perm (letters ps) ∧ orderP (packAll ps) ∧
    (∀ p ∈ packAll ps, Odd (1 + p.1.2.length)) ∧ ((packAll ps).head?.map Prod.snd).getD false = false := by
  cases ps with
  | nil => simp [packAll,letters,firstWord,orderP,ordered]
  | cons p ps =>
    obtain ⟨⟨a,t⟩,f⟩ := p
    obtain ⟨ht,hf⟩ := hr
    change t = [] at ht
    subst t
    obtain ⟨_,ha,hs⟩ := (orderP_cons ..).mp ho
    have hrest := keep_rest ps hs
    refine ⟨hrest.cons a, (orderP_cons ..).mpr ⟨?_,?_,filter_order _ _ hs⟩, ?_,rfl⟩
    · intro x hx; exact ha _ (hrest.subset (List.mem_append_left _ hx))
    · intro x hx; exact ha _ (hrest.subset (List.mem_append_right _ hx))
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [Nat.odd_iff]; have h := pack_length (evens ps)
        change (1 + (packEven (evens ps)).length) % 2 = 1; omega
      · exact odds_spec ps q hq

lemma from_second (ps : List (Paint α)) (ho : orderP ps) (hn : (letters ps).Nodup)
    (hod : ∀ p ∈ ps, Odd (1+p.1.2.length)) :
    (letters (unpackAll ps)).Perm (letters ps) ∧ orderP (unpackAll ps) ∧ rooted (unpackAll ps) := by
  cases ps with
  | nil => simp [unpackAll,letters,firstWord,orderP,ordered,rooted]
  | cons p ps =>
    obtain ⟨⟨a,w⟩,f⟩ := p
    obtain ⟨hw,ha,hs⟩ := (orderP_cons ..).mp ho
    have hh := hod ((a,w),f) (List.mem_cons_self ..)
    change Odd (1+w.length) at hh
    rw [Nat.odd_iff] at hh
    have he : w.length % 2 = 0 := by omega
    change (a::(w ++ letters ps)).Nodup at hn
    have hrest := (letter_perm (sorted_perm _)).trans (restore_rest w ps he)
    refine ⟨hrest.cons a,(orderP_cons ..).mpr ⟨by simp,?_,unpack_sorted w ps hs he hn.of_cons⟩, ⟨rfl,rfl⟩⟩
    intro x hx
    rcases List.mem_append.mp (hrest.subset hx) with hx | hx
    · exact hw _ hx
    · exact ha _ hx

lemma second_left (ps : List (Paint α)) (ho : orderP ps) (hn : (letters ps).Nodup) (hr : rooted ps) :
    unpackAll (packAll ps) = ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨⟨a,t⟩,f⟩ := p
    obtain ⟨ht,hf⟩ := hr
    change t = [] at ht; change f = true at hf
    subst t; subst f
    have hs := (orderP_cons ..).mp ho |>.2.2
    change (a::letters ps).Nodup at hn
    have hu : unpackEven (packEven (evens ps)) = evens ps := unpack_pack (evens ps) (filter_order isEvenCycle ps hs) (evens_spec ps)
    change ((a,[]),true)::sortPaint (odds ps ++ unpackEven (packEven (evens ps))) = _
    rw [hu,sort_split ps ((paint_order ps).mp hs).2 hn.of_cons]

lemma second_right (ps : List (Paint α)) (ho : orderP ps) (hn : (letters ps).Nodup)
    (hod : ∀ p ∈ ps, Odd (1+p.1.2.length)) (hf : (ps.head?.map Prod.snd).getD false = false) :
    packAll (unpackAll ps) = ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨⟨a,w⟩,f⟩ := p
    change f = false at hf; subst f
    have hs := (orderP_cons ..).mp ho |>.2.2
    have hh := hod ((a,w),false) (List.mem_cons_self ..)
    change Odd (1+w.length) at hh
    rw [Nat.odd_iff] at hh
    have he : w.length % 2 = 0 := by omega
    change (a::(w++letters ps)).Nodup at hn
    have hw : w.Nodup := hn.of_cons.sublist (List.sublist_append_left ..)
    obtain ⟨ho',he'⟩ := split_sorted ps (unpackEven w)
      (fun p hp => odd_isEven (hod p (List.mem_cons_of_mem _ hp))) (unpack_isEven w)
      ((paint_order ps).mp hs).2 ((paint_order _).mp (unpack_order w he hw)).2
      ((restore_rest w ps he).nodup_iff.mpr hn.of_cons)
    simp [packAll,unpackAll,he',ho',pack_unpack w he]

lemma count_packAll (ps : List (Paint α)) (hr : rooted ps) :
    countFrom 0 (ps.map Prod.fst) = (packAll ps).length := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨ht,_⟩ := hr
    simp [packAll,countFrom,ht,count_odds,Nat.add_comm]

end OMA.P_mo_412727

namespace OMA.P_mo_412727

/-- Attach the interleaved even cycles as one ordered word after the smallest label. -/
def secondEquiv (n : ℕ) : Mid n ≃ OMA.S_mo_412727.OddColoured n where
  toFun := fun p => ⟨packAll p.val, by
    obtain ⟨hl,ho,hod,hf⟩ := to_second p.val p.property.2.1 p.property.2.2
    have hletters : (letters p.val).Perm (List.finRange n) := (first_perm_last _).trans p.property.1
    exact ⟨⟨hl.trans hletters,ho⟩,hod,hf⟩⟩
  invFun := fun y => ⟨unpackAll y.val, by
    have hletters : (letters y.val).Perm (List.finRange n) := y.property.1.1
    have hn := hletters.nodup_iff.mpr (List.nodup_finRange _)
    obtain ⟨hl,ho,hr⟩ := from_second y.val y.property.1.2 hn y.property.2.1
    exact ⟨(first_perm_last _).symm.trans (hl.trans hletters),ho,hr⟩⟩
  left_inv := by
    intro ⟨ps,h⟩
    have hletters : (letters ps).Perm (List.finRange n) := (first_perm_last _).trans h.1
    exact Subtype.ext (second_left ps h.2.1 (hletters.nodup_iff.mpr (List.nodup_finRange _)) h.2.2)
  right_inv := by
    intro ⟨ys,h⟩
    exact Subtype.ext (second_right ys h.1.2 (h.1.1.nodup_iff.mpr (List.nodup_finRange _)) h.2.1 h.2.2)

end OMA.P_mo_412727

open OMA.P_mo_412727 in
theorem OMA.solution : type_of% @OMA.S_mo_412727.main := by
  intro n
  refine ⟨(firstEquiv n).trans (secondEquiv n), ?_⟩
  intro p
  exact (weight_to p.val).trans (count_packAll (toPaint p.val) (rooted_to p.val p.property.2))
