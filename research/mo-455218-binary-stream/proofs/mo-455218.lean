import OMAStatements.S_mo_455218

/- The last-exit Euler rule and universal cycles on binary weight ranges are
classical; see Sawada, Williams and Wong, Universal cycles for weight-range
binary strings. The application here schedules the exceptional words across
orders and proves the exact prefix deadlines and infinitely many failed full
de Bruijn blocks. -/

namespace OMA.BinaryTrail
open Finset Function

variable {E V : Type} [LinearOrder E] [DecidableEq V]
variable (src dst : E → V) (last : V → E)

lemma choose_mem (A : Finset E) (u : V) (h) : choose src last A u h ∈ outgoing src A u := by
  simp only [choose]
  split
  · exact mem_of_mem_erase (min'_mem _ _)
  · exact min'_mem _ _

lemma choose_last (A : Finset E) (u : V) (h) (he : choose src last A u h=last u) :
    ((outgoing src A u).erase (last u)) = ∅ := by
  by_contra! hn
  have h' := hn
  have m := min'_mem _ h'
  have hh : choose src last A u h = ((outgoing src A u).erase (last u)).min' h' := by simp [choose,h']
  rw [←hh,he] at m
  simp at m

lemma last_only (A : Finset E) (u : V) (h) (he : choose src last A u h=last u)
    (f : E) (hf : f∈A) (hs : src f=u) : f=last u := by
  by_contra hn
  exact (eq_empty_iff_forall_notMem.mp (choose_last src last A u h he)) f
    (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hf,hs⟩⟩)

inductive Follows (src dst : E → V) : V → List E → V → Prop
  | nil (u) : Follows src dst u [] u
  | cons {u t : V} {e : E} {l : List E} :
      src e=u → Follows src dst (dst e) l t → Follows src dst u (e::l) t

lemma erase_degree (A : Finset E) (e : E) (he : e∈A) (v : V) :
    (outgoing src (A.erase e) v).card + indicator v (src e) = (outgoing src A v).card := by
  have eq : outgoing src (A.erase e) v = (outgoing src A v).erase e := by
    ext t; simp [outgoing,and_comm,and_left_comm]
  rw [eq]
  by_cases h : src e=v
  · subst v
    simpa [indicator] using card_erase_add_one (s:=outgoing src A (src e)) (a:=e) (by simp [outgoing,he])
  · have h' : e ∉ outgoing src A v := by simp [outgoing,h]
    simp [indicator,Ne.symm h,erase_eq_of_notMem h']

lemma balance_erase (A : Finset E) (e : E) (he : e∈A) (root : V)
    (bal : balance src dst A root (src e)) : balance src dst (A.erase e) root (dst e) := by
  intro v
  have h := bal v
  have o := erase_degree src A e he v
  have i := erase_degree dst A e he v
  change (incoming dst (A.erase e) v).card + indicator v (dst e) = (incoming dst A v).card at i
  omega

lemma reserved_erase (A : Finset E) (u : V) (h : (outgoing src A u).Nonempty) (r : reserved src last A) :
    reserved src last (A.erase (choose src last A u h)) := by
  let e := choose src last A u h
  have em := mem_filter.mp (choose_mem src last A u h)
  intro v hv
  obtain ⟨f,hf⟩ := hv
  obtain ⟨fm,fv⟩ := mem_filter.mp hf
  obtain ⟨fe,fa⟩ := mem_erase.mp fm
  have rm := r v ⟨f,mem_filter.mpr ⟨fa,fv⟩⟩
  obtain ⟨ra,rv⟩ := mem_filter.mp rm
  apply mem_filter.mpr
  refine ⟨mem_erase.mpr ⟨?_,ra⟩,rv⟩
  intro ne
  have eu : src e=u := em.2
  have ve : v=u := (rv.symm.trans (congrArg src ne)).trans eu
  have same : last u = e := ve ▸ ne
  have eq := choose_last src last A u h same.symm
  have bad : f ∈ (outgoing src A u).erase (last u) :=
    mem_erase.mpr ⟨by simpa only [same] using fe,mem_filter.mpr ⟨fa,fv.trans ve⟩⟩
  rw [eq] at bad
  exact notMem_empty _ bad

omit [LinearOrder E] in

lemma terminal (A : Finset E) (u root : V) (bal : balance src dst A root u)
    (res : reserved src last A) (reach : reaches src dst last A root)
    (stop : ¬(outgoing src A u).Nonempty) : u=root ∧ A=∅ := by
  have z : (outgoing src A u).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp stop)
  have ur : u=root := by
    by_contra hn
    have h := bal u
    simp [indicator,hn,z] at h
  subst u
  refine ⟨rfl,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  let F := fun v => dst (last v)
  have next (v) (hv : (outgoing src A v).Nonempty) : (outgoing src A (F v)).Nonempty := by
    have rm := (mem_filter.mp (res v hv)).1
    have inc : (incoming dst A (F v)).Nonempty := ⟨last v,mem_filter.mpr ⟨rm,rfl⟩⟩
    have be := bal (F v)
    have hh := card_pos.mpr inc
    apply card_pos.mp
    omega
  have atN (n : ℕ) : (outgoing src A (F^[n] (src e))).Nonempty := by
    induction n with
    | zero => exact ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    | succ n ih => simpa only [Function.iterate_succ_apply'] using next _ ih
  obtain ⟨n,hn⟩ := reach e he
  exact stop (by simpa only [show F^[n] (src e)=root from hn] using atN n)

lemma walk_correct (fuel : ℕ) (A : Finset E) (u root : V)
    (hf : A.card ≤ fuel) (bal : balance src dst A root u) (res : reserved src last A)
    (reach : reaches src dst last A root) :
    Follows src dst u (walk src dst last fuel A u) root ∧
    (walk src dst last fuel A u).Nodup ∧ (walk src dst last fuel A u).toFinset=A := by
  induction fuel generalizing A u with
  | zero =>
    have eq : A=∅ := card_eq_zero.mp (by omega)
    subst A
    have st : ¬(outgoing src ∅ u).Nonempty := by simp [outgoing]
    have ur := (terminal src dst last ∅ u root bal res reach st).1
    subst u
    exact ⟨.nil _,by simp [walk]⟩
  | succ fuel ih =>
    by_cases h : (outgoing src A u).Nonempty
    · let e := choose src last A u h
      have em := mem_filter.mp (choose_mem src last A u h)
      have he : e∈A := em.1
      have eu : src e=u := em.2
      have hf' : (A.erase e).card ≤ fuel := by rw [card_erase_of_mem he]; omega
      have bal' := balance_erase src dst A e he root (eu ▸ bal)
      obtain ⟨tr,nd,ct⟩ := ih (A.erase e) (dst e) hf' bal' (reserved_erase src last A u h res)
        (fun f h => reach f (mem_of_mem_erase h))
      have en : e ∉ walk src dst last fuel (A.erase e) (dst e) := by
        intro m
        have mm := List.mem_toFinset.mpr m
        rw [ct] at mm
        exact notMem_erase _ _ mm
      simp only [walk,dif_pos h]
      exact ⟨.cons eu tr,List.nodup_cons.mpr ⟨en,nd⟩,by
        rw [List.toFinset_cons]
        change insert e (walk src dst last fuel (A.erase e) (dst e)).toFinset=A
        rw [ct,insert_erase he]⟩
    · obtain ⟨ur,eq⟩ := terminal src dst last A u root bal res reach h
      subst u
      simp only [walk,dif_neg h]
      exact ⟨.nil _,by simp [eq]⟩

end OMA.BinaryTrail

namespace OMA.BinaryWindows
open Finset Function OMA.BinaryTrail

lemma mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length=n := by
  simp only [words,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨f,rfl⟩; simp
  · rintro rfl
    exact ⟨w.get,w.ofFn_get⟩

lemma card_words (n : ℕ) : (words n).card=2^n := by
  unfold words
  rw [card_image_of_injective _ List.ofFn_injective]
  simp

lemma mem_heavy {n : ℕ} {w : Word} : w∈heavy n ↔ w.length=n ∧ 2 ≤ w.count true := by
  simp [heavy,mem_words]

lemma count_nonzero {v : Word} (e : Bool) (h : 2 ≤ (v++[e]).count true) : 1 ≤ v.count true := by
  rw [List.count_append] at h
  have h1 : ([e] : Word).count true ≤ 1 := by cases e <;> decide
  omega

lemma out_eq (m : ℕ) (v : Word) :
    outgoing src (heavy (m+1)) v =
    ((univ : Finset Bool).filter (fun b => v.length=m ∧ 2≤(v++[b]).count true)).image (fun b => v++[b]) := by
  ext w
  simp only [outgoing,mem_filter,mem_heavy,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨hl,hc⟩,hs⟩
    have hn : w≠[] := fun he => by simp [he] at hl
    let b := w.getLast hn
    have eq : v++[b]=w := by rw [←hs]; exact w.dropLast_append_getLast hn
    exact ⟨b,⟨by have := congrArg List.length eq; simp at this; omega,eq ▸ hc⟩,eq⟩
  · rintro ⟨b,⟨hl,hc⟩,rfl⟩
    exact ⟨⟨by simp [hl],hc⟩,by simp [src]⟩

lemma in_eq (m : ℕ) (v : Word) :
    incoming dst (heavy (m+1)) v =
    ((univ : Finset Bool).filter (fun b => v.length=m ∧ 2≤(v++[b]).count true)).image (fun b => b::v) := by
  ext w
  simp only [incoming,mem_filter,mem_heavy,mem_image,mem_univ,true_and]
  cases w with
  | nil => simp
  | cons b t =>
    simp only [dst,List.tail_cons,List.cons.injEq]
    constructor
    · rintro ⟨⟨hl,hc⟩,rfl⟩
      refine ⟨b,⟨by simpa using hl,?_⟩,rfl,rfl⟩
      cases b <;> simpa [List.count_append,Nat.add_comm] using hc
    · rintro ⟨e,⟨hl,hc⟩,rfl,rfl⟩
      exact ⟨⟨by simp [hl],by cases e <;> simpa [List.count_append,Nat.add_comm] using hc⟩,rfl⟩

lemma balanced (m : ℕ) (v : Word) : (outgoing src (heavy (m+1)) v).card=(incoming dst (heavy (m+1)) v).card := by
  rw [out_eq,in_eq,card_image_of_injective,card_image_of_injective]
  · intro x y h; simpa using h
  · intro x y h; simpa using h

lemma keep_last (m : ℕ) : reserved src last (heavy (m+1)) := by
  intro v hv
  rw [out_eq] at hv ⊢
  obtain ⟨w,hw⟩ := hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  obtain ⟨hl,hc⟩ := (mem_filter.mp he).2
  refine mem_image.mpr ⟨true,mem_filter.mpr ⟨mem_univ _,hl,?_⟩,rfl⟩
  have := count_nonzero e hc
  rw [List.count_append,show ([true] : Word).count true=1 by decide]
  omega

lemma shift_append (b : Bool) (t : Word) (n : ℕ) :
    (fun v => dst (last v))^[n+1] (b::t) =
      (fun v => dst (last v))^[n] (t++[true]) := by
  rw [Function.iterate_succ_apply]
  rfl

lemma shift_prefix (v t : Word) : (fun w => dst (last w))^[v.length] (v++t) = t ++ root v.length := by
  induction v generalizing t with
  | nil => simp [root]
  | cons b v ih =>
    simp only [List.length_cons,List.cons_append,shift_append,List.append_assoc,ih]
    simp [root,List.replicate_succ]

lemma reaches_root (m : ℕ) : reaches src dst last (heavy (m+1)) (root m) := by
  intro e he
  have hl := (mem_heavy.mp he).1
  have sl : (src e).length=m := by simp [src,hl]
  exact ⟨m,by simpa only [List.append_nil,List.nil_append,sl] using shift_prefix (src e) []⟩

lemma tour_spec (m : ℕ) : Follows src dst (root m) (tour m) (root m) ∧ (tour m).Nodup ∧ (tour m).toFinset=heavy (m+1) := by
  obtain ⟨tr,nd,cover⟩ := walk_correct src dst last (heavy (m+1)).card (heavy (m+1))
    (root m) (root m) le_rfl (fun v => by rw [balanced]) (keep_last m) (reaches_root m)
  refine ⟨tr,nd,?_⟩
  ext e
  rw [←cover]
  simp [tour]

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset OMA.BinaryTrail

lemma no_one {w : Word} (h : w.count true = 0) : w = zeros w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have e : w.count true=0 := by simpa using h
      simpa [zeros,List.replicate_succ] using congrArg (List.cons false) (ih e)
    · simp at h

lemma mem_light {w : Word} {n : ℕ} : w∈light n ↔ w.length=n ∧ w.count true≤1 := by
  simp [light,mem_words]

lemma light_next (n : ℕ) :
    light (n+1) = insert (true :: zeros n) ((light n).image (List.cons false)) := by
  ext w
  cases w with
  | nil => simp [mem_light]
  | cons b w =>
    cases b
    · simp [mem_light]
    · simp only [mem_light,List.length_cons,Nat.add_left_inj,List.count_cons_self,mem_insert,
        List.cons.injEq,true_and,mem_image]
      constructor
      · rintro ⟨hl,h⟩
        left
        rw [←hl]
        exact no_one (by omega)
      · rintro (h | ⟨l,_,e⟩)
        · subst w; simp [zeros,List.count_replicate]
        · exact Bool.noConfusion e.1

lemma card_light (n : ℕ) : (light n).card=n+1 := by
  induction n with
  | zero =>
    have e : light 0 = {[]} := by ext w; cases w <;> simp [mem_light]
    simp [e]
  | succ n ih =>
    rw [light_next,card_insert_of_notMem,card_image_of_injective,ih]
    · intro x y; simp
    · simp

lemma heavy_card (n : ℕ) : (heavy n).card + (n+1)=2^n := by
  have h := card_filter_add_card_filter_not (s:=words n) (fun w => 2 ≤ w.count true)
  have e : (words n).filter (fun w => ¬2 ≤ w.count true)=light n := by
    ext w; simp only [light,mem_filter,not_le,Nat.lt_succ_iff]
  rw [e,card_light,card_words] at h
  exact h

lemma light_forms {w : Word} (h : w.count true≤1) :
    w=zeros w.length ∨ ∃ i j, i+j+1=w.length ∧ w=zeros i ++ true::zeros j := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    cases b
    · have e : w.count true≤1 := by simpa using h
      obtain le | ⟨i,j,hl,he⟩ := ih e
      · left; simpa [zeros,List.replicate_succ] using congrArg (List.cons false) le
      · right; exact ⟨i+1,j,by simp; omega,by rw [he]; simp [zeros,List.replicate_succ]⟩
    · have e : w.count true=0 := by simp only [List.count_cons_self] at h; omega
      exact Or.inr ⟨0,w.length,by simp,congrArg (List.cons true) (no_one e)⟩

lemma blanket_contains {w : Word} (h : w.count true≤1) (m : ℕ) (hl : w.length ≤ m) : w <:+: blanket m := by
  obtain he | ⟨i,j,eq,he⟩ := light_forms h
  · refine ⟨[],zeros (m-w.length) ++ true :: zeros m,?_⟩
    conv_lhs => rw [he]
    simp [blanket,zeros,←List.append_assoc,List.replicate_append_replicate,hl]
  · refine ⟨zeros (m-i),zeros (m-j),?_⟩
    rw [he]
    have h1 : m-i+i=m := by omega
    have h2 : j+(m-j)=m := by omega
    simp only [blanket,zeros,List.append_assoc,List.cons_append,List.replicate_append_replicate,h2]
    rw [←List.append_assoc,List.replicate_append_replicate,h1]

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset OMA.BinaryTrail List

lemma edge_decomp {e : Word} (h : e≠[]) : src e ++ [e.getLastD false]=e := by
  obtain e0 | ⟨l,b,rfl⟩ := List.eq_nil_or_concat e
  · exact False.elim (h e0)
  · simp [src,List.concat_eq_append]

lemma suffix_extend {u v : Word} (h : u <:+ v) (s : Word) : u++s <:+ v++s := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p, by simp [List.append_assoc]⟩

lemma render {u v : Word} {es : List Word} (tr : Follows src dst u es v)
    (nz : ∀ e∈es,e≠[]) :
    v <:+ u++emit es ∧ ∀ e∈es, e <:+: u++emit es := by
  induction tr with
  | nil => simp [emit]
  | @cons u t e es se tr ih =>
    have ne := nz e (by simp)
    have cut : u ++ [e.getLastD false] = e := se ▸ edge_decomp ne
    have eq : u++emit (e::es) = e++emit es := by
      change u ++ ([e.getLastD false] ++ emit es) = _
      rw [←List.append_assoc,cut]
    rw [eq]
    have sub := suffix_extend (List.tail_suffix e) (emit es)
    obtain ⟨s,all⟩ := ih (fun a h => nz a (mem_cons_of_mem _ h))
    refine ⟨s.trans sub,?_⟩
    intro f hf
    rcases mem_cons.mp hf with rfl | hf
    · exact infix_append_left
    · exact (all f hf).trans sub.isInfix

lemma tour_render (m : ℕ) : root m <:+ root m++emit (tour m) ∧
    ∀ w∈heavy (m+1), w <:+: root m++emit (tour m) := by
  obtain ⟨tr,nd,ct⟩ := tour_spec m
  have mem (w) : w∈tour m ↔ w∈heavy (m+1) := by rw [←ct]; simp
  obtain ⟨s,h⟩ := render tr (fun w hw he => by have := (mem_heavy.mp ((mem w).mp hw)).1; simp [he] at this)
  exact ⟨s,fun w hw => h w ((mem w).mpr hw)⟩

lemma emit_len (m : ℕ) : (emit (tour m)).length + (m+2)=2^(m+1) := by
  obtain ⟨_,nd,ct⟩ := tour_spec m
  have c := congrArg Finset.card ct
  rw [List.toFinset_card_of_nodup nd] at c
  simpa [emit,c,Nat.add_assoc] using heavy_card (m+1)

lemma before_suffix (t : ℕ) (prev : t≠0 → root (t+4) <:+ buffer t) :
    root (t+5) <:+ buffer t++frame t := by
  by_cases h : t%5=0
  · exact ⟨buffer t++blanket (t+10),by simp [frame,h,List.append_assoc]⟩
  · have he := suffix_extend (prev (by intro e; simp [e] at h)) [true]
    have rr : root (t+4) ++ [true] =root (t+5) := by
      change replicate (t+4) true ++ replicate 1 true = _
      rw [replicate_append_replicate]; rfl
    rw [rr] at he
    simpa [frame,h] using he

lemma before (t : ℕ) : root (t+5) <:+ buffer t++frame t := by
  induction t with
  | zero => exact before_suffix 0 (by simp)
  | succ t ih =>
    apply before_suffix
    intro _
    exact (tour_render (t+5)).1.trans (suffix_extend ih _)

lemma heavy_seen (t : ℕ) {w : Word} (hw : w∈heavy (t+6)) : w <:+: buffer (t+1) :=
  ((tour_render (t+5)).2 w hw).trans (suffix_extend (before t) _).isInfix

lemma buffer_prefix {s t : ℕ} (h : s ≤ t) : buffer s <+: buffer t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => simp
  | succ r ih =>
    exact (ih (by omega)).trans (show buffer (s+r) <+: buffer (s+r+1) from
      ⟨frame (s+r)++emit (tour (s+r+5)),by simp [buffer,List.append_assoc]⟩)

lemma light_seen (t : ℕ) {w : Word} (hl : w.length=t+6) (hc : w.count true≤1) :
    w <:+: buffer (t+1) := by
  let i := t-t%5
  have h1 : i%5=0 := by dsimp [i]; omega
  have h2 : w.length ≤ i+10 := by dsimp [i]; omega
  have inside : blanket (i+10) <:+: buffer (i+1) := by
    refine ⟨buffer i,root (i+5)++emit (tour (i+5)),?_⟩
    simp [buffer,frame,h1,List.append_assoc]
  exact (blanket_contains hc _ h2).trans (inside.trans (buffer_prefix (show i+1≤t+1 by dsimp [i]; omega)).isInfix)

lemma seen (t : ℕ) {w : Word} (hw : w.length=t+6) : w <:+: buffer (t+1) := by
  by_cases h : 2≤w.count true
  · exact heavy_seen t (mem_heavy.mpr ⟨hw,h⟩)
  · exact light_seen t hw (by omega)

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open List

lemma frame_len (t : ℕ) : (frame t).length = if t%5=0 then 3*t+26 else 1 := by
  by_cases h : t%5=0
  · simp [frame,h,blanket,zeros,root]; omega
  · simp [frame,h]

lemma step_budget (t : ℕ) : (frame t).length + reserve (t+1) ≤ reserve t + (t+7) := by
  rw [frame_len]
  unfold reserve
  have choices : t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
  rcases choices with h|h|h|h|h
  all_goals
    simp [h,Nat.add_mod (a:=t) (b:=1) (n:=5)]
    omega

lemma budget (t : ℕ) : (buffer t).length + reserve t ≤ 2^(t+6) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have he : (emit (tour (t+5))).length + (t+7) = 2^(t+6) := emit_len (t+5)
    have h := step_budget t
    simp only [buffer,length_append]
    rw [show t+1+6=t+6+1 by omega,pow_succ]
    omega

lemma order_size (t : ℕ) : t+7 ≤ 2^(t+5) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+5=t+5+1 by omega,pow_succ]; omega

lemma buffer_lower (t : ℕ) : 2^(t+5) ≤ (buffer (t+1)).length := by
  have h := emit_len (t+5)
  rw [pow_succ] at h
  have := order_size t
  simp only [buffer,length_append]
  omega

lemma cutoff_enough (m : ℕ) : m ≤ (buffer (cutoff m)).length := by
  by_cases h : m≤36
  · simpa only [cutoff,if_pos h,show (buffer 0).length=36 by decide] using h
  · have hl : 5 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    have hu : m+1 < 2^((m+1).log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have e : cutoff m=((m+1).log2-4)+1 := by simp [cutoff,h]; omega
    rw [e]
    have hh := buffer_lower ((m+1).log2-4)
    rw [show (m+1).log2-4+5=(m+1).log2+1 by omega] at hh
    omega

lemma cutoff_size (m : ℕ) : (buffer (cutoff m)).length ≤ 36+8*(m+1) := by
  by_cases h : m≤36
  · simp only [cutoff,if_pos h,show (buffer 0).length=36 by decide]; omega
  · have hl : 5 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    have hu : 2^((m+1).log2) ≤ m+1 := (Nat.le_log2 (by omega)).mp le_rfl
    have eq : cutoff m+6=(m+1).log2+3 := by simp [cutoff,h]; omega
    have hh := budget (cutoff m)
    rw [eq,pow_add] at hh
    norm_num at hh
    omega

lemma stable {s t i : ℕ} (hs : i < (buffer s).length) (ht : i < (buffer t).length) :
    (buffer s)[i]? = (buffer t)[i]? := by
  rcases le_total s t with h | h
  · exact (getElem?_eq_getElem hs).trans ((prefix_iff_getElem?.mp (buffer_prefix h)) _ hs).symm
  · exact ((prefix_iff_getElem?.mp (buffer_prefix h)) _ ht).trans (getElem?_eq_getElem ht).symm

lemma first_spec (m : ℕ) : first m = List.ofFn (fun i : Fin m => sequence i.val) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < m
  · have hv : i < (buffer (cutoff m)).length := lt_of_lt_of_le h (cutoff_enough _)
    have hw : i < (buffer (cutoff (i+1))).length := cutoff_enough _
    simp only [first,getElem?_take,List.getElem?_ofFn,h,dif_pos,sequence]
    rw [stable hv hw]
    simp [getElem?_eq_getElem hw]
  · simp [first,h]

lemma buffer_inside (t m : ℕ) (hm : (buffer t).length ≤ m) : buffer t <+: first m := by
  apply prefix_iff_getElem?.mpr
  intro i hi
  have h : i < m := lt_of_lt_of_le hi hm
  simp only [first,getElem?_take,if_pos h]
  exact (stable hi (lt_of_lt_of_le h (cutoff_enough _))).symm.trans (getElem?_eq_getElem hi)

lemma small (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 5) (w : Word) (hw : w.length=n) :
    w <:+: seed.take (2^(n+1)) := by
  have checked : ∀ n : Fin 6, 1≤n.val → ∀ w∈words n.val, w <:+: seed.take (2^(n.val+1)) := by decide +kernel
  exact checked ⟨n,by omega⟩ hn w (mem_words.mpr hw)

lemma coverage (n : ℕ) (hn : 1≤n) (w : Word) (hw : w.length=n) :
    w <:+: first (2^(n+1)) := by
  by_cases hs : n ≤ 5
  · have cover := small n hn hs w hw
    have sub : seed.take (2^(n+1)) <+: first (2^(n+1)) := by
      apply prefix_iff_getElem?.mpr
      intro i hi
      have h := length_take_le (2^(n+1)) seed
      have h' := length_take_le' (2^(n+1)) seed
      have hj : i < 2^(n+1) := by omega
      have s : i < (buffer 0).length := by change i < seed.length; omega
      simp only [first,getElem?_take,if_pos hj]
      rw [←stable s (lt_of_lt_of_le hj (cutoff_enough _)),getElem?_eq_getElem s]
      simp [buffer]
    exact cover.trans sub.isInfix
  · let t := n-6
    have en : t+6=n := by dsimp [t]; omega
    have h := seen t (hw.trans en.symm)
    have b := budget (t+1)
    have e : t+1+6=n+1 := by omega
    rw [e] at b
    exact h.trans (buffer_inside (t+1) (2^(n+1)) (by omega)).isInfix

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open List OMA.BinaryTrail Finset

lemma buffer_min (t : ℕ) : 36+t ≤ (buffer t).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    have f := frame_len t
    simp only [buffer,length_append]
    split at f <;> omega

lemma buffer_start (t : ℕ) : 2^(t+5)-2 ≤ (buffer t).length := by
  cases t with
  | zero => decide
  | succ t =>
    have he : (emit (tour (t+5))).length + (t+7) = 2^(t+6) := emit_len (t+5)
    have := buffer_min t
    change 2^(t+6)-2 ≤ (buffer (t+1)).length
    simp only [buffer,length_append]
    omega

lemma join_at (a b c : Word) (i : ℕ) (h : i < b.length) :
    ((a++b)++c)[a.length+i]? = b[i]? := by
  rw [List.append_assoc,getElem?_append_right (by omega),Nat.add_sub_cancel_left,getElem?_append_left h]

lemma point {i t : ℕ} (h : (buffer t)[i]?=some false) : sequence i=false := by
  have hi : i < (buffer t).length := by
    by_contra! hn
    rw [getElem?_eq_none hn] at h; cases h
  unfold sequence
  rw [stable (cutoff_enough (i+1)) hi,h]
  rfl

lemma anchor_zero (t : ℕ) (ha : t%5=0) {r : ℕ} (hr : r<t+10) :
    sequence ((buffer t).length+r)=false := by
  apply point (t:=t+1)
  have e : buffer (t+1) = ((buffer t)++zeros (t+10))++
        ((true :: zeros (t+10))++root (t+5)++emit (tour (t+5))) := by
    simp [buffer,frame,ha,blanket,List.append_assoc]
  rw [e,join_at]
  · simp [zeros,hr]
  · simpa [zeros] using hr

lemma block_fails (j : ℕ) : ¬CyclicBlock sequence (5*j+5) := by
  let t := 5*j
  let p := t+5
  let L := (buffer t).length
  let S := 2^p-2
  have anchor : t%5=0 := by simp [t]
  have lower : S ≤ L := buffer_start t
  have upper : L+p+1 ≤ 2^(p+1)-2 := by
    have h := budget t
    simp only [reserve,anchor,if_true] at h
    change (buffer t).length+(t+5)+1 ≤ 2^(t+6)-2
    omega
  have size : 2 ≤ 2^p := by
    change 2 ≤ 2^(t+5)
    rw [pow_add]; have h : 0 < (2:ℕ)^t := by positivity
    norm_num; omega
  have rge : L-S+p+1 ≤ 2^p := by
    rw [pow_succ] at upper
    dsimp [S]; omega
  intro ok
  have dup := ok (L-S) (by change L-S < 2^p; omega) (L-S+1) (by change L-S+1 < 2^p; dsimp [p] at rge ⊢; omega)
  have he : L-S=L-S+1 := dup (by
    intro r hr
    change r < p at hr
    change sequence (S+(L-S+r)%2^p) = sequence (S+(L-S+1+r)%2^p)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [show S+(L-S+r)=L+r by omega,show S+(L-S+1+r)=L+(r+1) by omega]
    change sequence ((buffer t).length+r)=sequence ((buffer t).length+(r+1))
    rw [anchor_zero t anchor (by dsimp [p] at hr; omega),anchor_zero t anchor (by dsimp [p] at hr; omega)])
  omega

/-- On a nonempty residual set with fixed positive word length, the general Euler rule
is exactly the generator's bit test: try a still unused zero edge before the one edge. -/
lemma next_bit (m : ℕ) {A : Finset Word} (hA : A⊆heavy (m+1)) (v : Word)
    (h : (outgoing src A v).Nonempty) :
    choose src last A v h = if v++[false]∈A then v++[false] else v++[true] := by
  let e := choose src last A v h
  have em := mem_filter.mp (choose_mem src last A v h)
  have hn : e≠[] := fun he => by
    have hh := (mem_heavy.mp (hA em.1)).1
    change e.length=m+1 at hh
    simp [he] at hh
  have eq : v++[e.getLastD false]=e := em.2 ▸ edge_decomp hn
  change e = _
  cases bit : e.getLastD false with
  | false =>
    rw [bit] at eq
    have mem : v++[false]∈A := eq ▸ em.1
    rw [if_pos mem]; exact eq.symm
  | true =>
    rw [bit] at eq
    by_cases z : v++[false]∈A
    · have impossible := last_only src last A v h eq.symm (v++[false]) z (by simp [src])
      simp [last] at impossible
    · simpa [z] using eq.symm

end OMA.BinaryWindows

namespace OMA.BinaryWindows
open Finset

lemma slots_formula (t : ℕ) : slots t+64=2^(t+6) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change (∑ r ∈ range (t+1), 2^(r+6))+64=2^(t+1+6)
    rw [sum_range_succ,show t+1+6=t+6+1 by omega,pow_succ]
    change slots t+2^(t+6)+64=2^(t+6)*2
    omega

lemma work_bound (m : ℕ) : slots (cutoff m) ≤ 8*(m+1) := by
  by_cases h : m≤36
  · simp [cutoff,h,slots]
  · have hl : 5 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    have hu : 2^((m+1).log2) ≤ m+1 := (Nat.le_log2 (by omega)).mp le_rfl
    have eq : cutoff m+6=(m+1).log2+3 := by simp [cutoff,h]; omega
    have e := slots_formula (cutoff m)
    rw [eq,pow_add] at e
    norm_num at e
    omega

end OMA.BinaryWindows

open OMA.BinaryWindows in
theorem OMA.solution : type_of% @OMA.S_mo_455218.main :=
  ⟨first_spec,coverage,by decide +kernel,by decide +kernel,block_fails,work_bound⟩
