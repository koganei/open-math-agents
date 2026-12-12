import OMAStatements.S_mo_250290
import Mathlib

/-!
# A period test and a bounded-letter algorithm for iterated word overlaps

Source https://mathoverflow.net/questions/250290
Credit: @koganei. The exact finite-window and computability lemmas in
WordCuts.Truncation come from KishanBagaria's pending PR 218859, with
the source at each lemma. This file changes their namespace to avoid
a collision when both are built and exposes four of their helpers.
The upstream statement and imported results are independent of that PR.

The growing case here uses a pair of complementary cuts. If the length
vector after s+p steps is a positive integral multiple of that at s, we
get an explicit bound for both independent depths via geometric and
the finite-window test. Theorem certified makes this a primitive-recursive test with all three
parameters (s,p,b) supplied as inputs. Erasures are allowed.
See accorneroluca's address method and bounded-width work at
https://github.com/lefttosolve2/open-math-agents/pull/218859#issuecomment-7650650853
and yuka30240's proposed general paper argument, desk 2493852 onward.
Neither paper algorithm is an assumption of the Lean proof.

A separate construction colors positions in a word made entirely of
letters whose own orbits are bounded. Splicing two copies of a color
on each side removes a nonempty interval. The argument permits both
seeds to grow without bound and allows arbitrary erasing rules. The
theorem quiet_decision proves primitive recursiveness of the resulting
existence question, including the test for which letters are bounded.

What remains for shortest overlaps with growing letters, outside the
period test, is to bound how many growing letters occur and how long
a contiguous run of bounded letters can be. These are H1 and H2.
-/

namespace WordCuts.Truncation

/-- Every state of a deterministic finite orbit occurs before its cardinality. -/
-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem earlier_state {α : Type*} [Fintype α] (S : ℕ → α)
    (step : ∀ i j, S i = S j → S (i+1) = S (j+1)) (n : ℕ) :
    ∃ i < Fintype.card α, S i = S n := by
  let C := Fintype.card α
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C+1) => S t.val) (by simp [C])
  have rep : ∃ i j : ℕ, i < j ∧ j ≤ C ∧ S i = S j := by
    by_cases h : a.val < b.val
    · exact ⟨a.val,b.val,h,by omega,eq⟩
    · exact ⟨b.val,a.val,by have := Fin.val_ne_of_ne ne; omega,by omega,eq.symm⟩
  obtain ⟨i,j,ij,jc,hij⟩ := rep
  have shift (k : ℕ) : S (i+k) = S (j+k) := by
    induction k with
    | zero => simpa using hij
    | succ k ih => exact step _ _ ih
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < C
    · exact ⟨n,h,rfl⟩
    · have hs := shift (n-j)
      rw [show j+(n-j)=n by omega] at hs
      obtain ⟨t,ht,he⟩ := ih (i+(n-j)) (by omega)
      exact ⟨t,ht,he.trans hs⟩

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
private theorem take_clip {α : Type*} (K : ℕ) (l r : List α) :
    ((l.take K)++(r.take K)).take K = (l++r).take K := by
  rw [List.take_append, List.take_append, List.take_take, List.take_take, List.length_take]
  simp only [Nat.min_self]
  congr 1
  congr 1
  omega

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem take_flat_congr {α β : Type*} (K : ℕ) (w : List α) (f g : α → List β)
    (h : ∀ a ∈ w, (f a).take K = (g a).take K) :
    (w.flatMap f).take K = (w.flatMap g).take K := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons]
    rw [← take_clip, ← take_clip K (g a) (w.flatMap g),h a (by simp),ih (by
      intro x hx; exact h x (by simp [hx]))]

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
private theorem word_letters (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (N : ℕ)
    (closed : ∀ a < N, ∀ x ∈ σ a, x < N) (t a : ℕ) (ha : a < N) :
    ∀ x ∈ W t a, x < N := by
  induction t generalizing a with
  | zero => simpa [initial] using ha
  | succ t ih =>
    intro x hx
    rw [expand] at hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact ih b (closed a ha b hb) x hx

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem take_pigeon (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (N L : ℕ)
    (closed : ∀ a < N, ∀ x ∈ σ a, x < N) (n : ℕ) :
    ∃ i < ((N+1)^L)^N, ∀ a < N, (W i a).take L =
        (W n a).take L := by
  let cut (x : ℕ) := if hx : x < N then some (⟨x,hx⟩ : Fin N) else none
  let S (t : ℕ) (a : Fin N) (j : Fin L) := ((W t a.val)[j.val]?).bind cut
  have restore (t : ℕ) (a : Fin N) (j : Fin L) :
      (S t a j).map Fin.val = (W t a.val)[j.val]? := by
    dsimp [S]
    cases hx : (W t a.val)[j.val]? with
    | none => rfl
    | some x =>
      have hlt := word_letters σ W initial expand N closed t a.val a.isLt x (List.mem_of_getElem? hx)
      simp [cut,hlt]
  have decode {i j : ℕ} (h : S i = S j) (a : Fin N) :
      (W i a.val).take L = (W j a.val).take L := by
    apply List.ext_getElem?
    intro n
    simp only [List.getElem?_take]
    split
    · rename_i hlt
      rw [← restore i a ⟨n,hlt⟩, ← restore j a ⟨n,hlt⟩,h]
    · rfl
  have step : ∀ i j, S i = S j → S (i+1) = S (j+1) := by
    intro i j h
    funext a b
    have hw : (W (i+1) a.val).take L = (W (j+1) a.val).take L := by
      rw [expand,expand]
      exact take_flat_congr L (σ a.val) _ _ fun x hx => decode h ⟨x,closed _ a.isLt x hx⟩
    have he := congrArg (fun w : List ℕ => w[b.val]?) hw
    simp only [List.getElem?_take, if_pos b.isLt] at he
    exact congrArg (fun v => v.bind cut) he
  obtain ⟨i,hi,h⟩ := earlier_state S step n
  refine ⟨i,?_,fun a ha => decode h ⟨a,ha⟩⟩
  simpa using hi

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem bounded_prefix {N L : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (closed : ∀ a < N, ∀ x ∈ σ a, x < N)
    (w : List ℕ) (hw : w.length ≤ L) (a : ℕ) (ha : a < N) (n : ℕ)
    (h : w.IsPrefix (W n a)) :
    ∃ i < ((N+1)^L)^N, w.IsPrefix (W i a) := by
  obtain ⟨i,hi,eq⟩ := take_pigeon σ W initial expand N L closed n
  refine ⟨i,hi,List.prefix_iff_eq_take.mpr ?_⟩
  have ee := congrArg (fun v : List ℕ => v.take w.length) (eq a ha)
  simp only [List.take_take, Nat.min_eq_left hw] at ee
  exact (List.prefix_iff_eq_take.mp h).trans ee.symm

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem bounded_suffix {N L : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (closed : ∀ a < N, ∀ x ∈ σ a, x < N)
    (w : List ℕ) (hw : w.length ≤ L) (a : ℕ) (ha : a < N) (n : ℕ)
    (h : w.IsSuffix (W n a)) :
    ∃ i < ((N+1)^L)^N, w.IsSuffix (W i a) := by
  have ht := List.reverse_prefix.mpr h
  obtain ⟨i,hi,h⟩ := bounded_prefix (L := L) (fun x => (σ x).reverse)
    (fun t b => (W t b).reverse) (fun b => by simp [initial])
    (fun t b => by simp only [expand,List.reverse_flatMap,Function.comp_def])
    (fun a ha x hx => closed a ha x (List.mem_reverse.mp hx)) w.reverse (by simpa using hw) a ha n ht
  exact ⟨i,hi,List.reverse_prefix.mp h⟩

end WordCuts.Truncation

namespace WordCuts.Truncation
open OMA.S_mo_250290

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem iterate_flat (rules : List (List ℕ)) (n : ℕ) (v : List ℕ) :
    (substitute rules)^[n] v = v.flatMap (fun a => (substitute rules)^[n] [a]) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih v]
    simp only [substitute,List.flatMap_assoc]

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem iterate_expand (r : List (List ℕ)) (n a : ℕ) :
    (substitute r)^[n+1] [a] = (r[a]?.getD []).flatMap (fun b => (substitute r)^[n] [b]) := by
  rw [Function.iterate_succ_apply]
  simpa [substitute] using iterate_flat r n (r[a]?.getD [])

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem entry_closed (rules : List (List ℕ))
    (closed : ∀ v ∈ rules, ∀ i ∈ v, i < rules.length) :
    ∀ a < rules.length, ∀ x ∈ rules[a]?.getD [], x < rules.length := by
  intro a ha
  simp only [List.getElem?_eq_getElem ha, Option.getD_some]
  exact closed _ (List.getElem_mem ha)

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem local_iff_test (rules : List (List ℕ)) (L : ℕ) (N2 : 2 ≤ rules.length)
    (closed : ∀ v ∈ rules, ∀ i ∈ v, i < rules.length) :
    (∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧ w.length ≤ L ∧
    w.IsPrefix ((substitute rules)^[m] [0]) ∧ w.IsSuffix ((substitute rules)^[k] [1])) ↔ (∃ m < ((rules.length+1)^L)^rules.length, ∃ k < ((rules.length+1)^L)^rules.length,
   ∃ j < L, let v := (substitute rules)^[m] [0]; let u := (substitute rules)^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse) := by
  constructor
  · rintro ⟨m,k,w,wn,wl,p,s⟩
    obtain ⟨m',hm,hp⟩ := bounded_prefix _ (fun n a => (substitute rules)^[n] [a]) (fun _ => rfl) (iterate_expand rules) (entry_closed rules closed) w wl 0 (by omega) m p
    obtain ⟨k',hk,hs⟩ := bounded_suffix _ (fun n a => (substitute rules)^[n] [a]) (fun _ => rfl) (iterate_expand rules) (entry_closed rules closed) w wl 1 (by omega) k s
    have wp := List.length_pos_iff.mpr wn
    refine ⟨m',hm,k',hk,w.length-1,by omega,?_⟩
    have e : w.length-1+1 = w.length := by have := List.length_pos_iff.mpr wn; omega
    dsimp
    rw [e]
    refine ⟨hp.length_le,hs.length_le,?_⟩
    have a := List.prefix_iff_eq_take.mp hp
    have b := List.prefix_iff_eq_take.mp (List.reverse_prefix.mpr hs)
    rw [List.length_reverse] at b
    rw [← a,← b, List.reverse_reverse]
  · rintro ⟨m,_,k,_,j,hj,hv,hu,he⟩
    let v := (substitute rules)^[m] [0]
    let u := (substitute rules)^[k] [1]
    change j+1 ≤ v.length at hv
    change j+1 ≤ u.length at hu
    change v.take (j+1) = (u.reverse.take (j+1)).reverse at he
    have le : (v.take (j+1)).length = j+1 := by simp [List.length_take, Nat.min_eq_left hv]
    refine ⟨m,k,v.take (j+1),?_,by omega,List.take_prefix _ _,?_⟩
    · intro hn
      simp [hn] at le
    · apply List.reverse_prefix.mp
      rw [he, List.reverse_reverse]
      exact List.take_prefix _ _

end WordCuts.Truncation

namespace WordCuts.Truncation
open OMA.S_mo_250290

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem prim_substitute : Primrec₂ substitute := by
  apply Primrec.list_flatMap Primrec.snd
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const [])

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem prim_power : Primrec₂ (fun x n : ℕ => x^n) := by
  have h : Primrec (fun v : ℕ × ℕ => (fun z => z*v.1)^[v.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  apply h.of_eq
  rintro ⟨x,n⟩
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, pow_succ]

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem prim_ex_lt {α : Type} [Primcodable α] {b : α → ℕ} {R : ℕ → α → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) : PrimrecPred (fun z => ∃ x < b z, R x z) :=
  (hR.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem prim_valid₂ {α : Type} [Primcodable α] (r : α → List (List ℕ)) (hr : Primrec r) :
    PrimrecPred (fun x => 2 ≤ (r x).length ∧ ∀ rhs ∈ r x, ∀ i ∈ rhs, i < (r x).length) := by
  apply (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp hr)).and
  have h1 : PrimrecRel (fun i : ℕ => fun v : List (List ℕ) => i < v.length) :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)
  exact (h1.forall_mem_list.forall_mem_list.comp hr hr)

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem prim_test {α : Type} [Primcodable α] (r : α → List (List ℕ)) (L : α → ℕ)
    (hr : Primrec r) (hL : Primrec L) : PrimrecPred (fun x => (∃ m < (((r x).length+1)^(L x))^(r x).length, ∃ k < (((r x).length+1)^(L x))^(r x).length,
   ∃ j < (L x), let v := (substitute (r x))^[m] [0]; let u := (substitute (r x))^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse)) := by
  have cut : Primrec (fun x => ((((r x).length+1)^(L x))^(r x).length)) :=
    prim_power.comp (prim_power.comp (Primrec.succ.comp (Primrec.list_length.comp hr)) hL)
      (Primrec.list_length.comp hr)
  have test3 {β : Type} [Primcodable β] (R : β → List (List ℕ)) (M K J : β → ℕ)
      (hR : Primrec R) (hM : Primrec M) (hK : Primrec K) (hJ : Primrec J) :
      PrimrecPred (fun z => let v := (substitute (R z))^[M z] [0]; let u := (substitute (R z))^[K z] [1]
        J z+1 ≤ v.length ∧ J z+1 ≤ u.length ∧ v.take (J z+1) = (u.reverse.take (J z+1)).reverse) := by
    have it : Primrec₂ (fun z w => substitute (R z) w) :=
      prim_substitute.comp (hR.comp Primrec.fst) Primrec.snd
    have v := Primrec.nat_iterate hM (Primrec.const [0]) it
    have u := Primrec.nat_iterate hK (Primrec.const [1]) it
    have j := Primrec.succ.comp hJ
    exact (Primrec.nat_le.comp j (Primrec.list_length.comp v)).and
      ((Primrec.nat_le.comp j (Primrec.list_length.comp u)).and
       (Primrec.eq.comp (Primrec.list_take.comp j v)
         (Primrec.list_reverse.comp (Primrec.list_take.comp j (Primrec.list_reverse.comp u)))))
  apply prim_ex_lt cut
  apply prim_ex_lt (cut.comp Primrec.snd)
  apply prim_ex_lt ((hL.comp Primrec.snd).comp Primrec.snd)
  exact test3 (β := ℕ × ℕ × ℕ × α) (fun z => r z.2.2.2) (fun z => z.2.2.1) (fun z => z.2.1) (fun z => z.1) (((hr.comp Primrec.snd).comp Primrec.snd).comp Primrec.snd)
    ((Primrec.fst.comp Primrec.snd).comp Primrec.snd) (Primrec.fst.comp Primrec.snd) Primrec.fst

end WordCuts.Truncation

namespace WordCuts.Truncation
open OMA.S_mo_250290

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem pullback {α β : Type} [Primcodable α] [Primcodable β] (P : β → Prop)
    (f : α → β) (hp : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun x => P (f x)) := by
  classical
  apply Computable.computablePred
  exact hp.decide.comp hf

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
private theorem and_comp {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun x => p x ∧ q x) := by
  classical
  apply Computable.computablePred
  apply (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
  intro x
  simp

-- Source: https://github.com/KishanBagaria/open-math-agents/blob/e24c77cdab48b0e00044035fcd05c3676d41f164/reductions/mo-250290.R1.lean
theorem bounded_computable (F : List (List ℕ) → ℕ) (hf : Computable F) :
    ComputablePred (fun r : List (List ℕ) =>
      (2 ≤ r.length ∧ ∀ v ∈ r, ∀ i ∈ v, i < r.length) ∧ (∃ m < ((r.length+1)^(F r))^r.length, ∃ k < ((r.length+1)^(F r))^r.length,
   ∃ j < (F r), let v := (substitute r)^[m] [0]; let u := (substitute r)^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse)) := by
  apply and_comp (prim_valid₂ id Primrec.id).computablePred
  exact pullback _ (fun r => (r,F r))
    (prim_test (α := List (List ℕ) × ℕ) Prod.fst Prod.snd Primrec.fst Primrec.snd).computablePred
    (Computable.id.pair hf)

end WordCuts.Truncation

namespace WordCuts

/-- A window of length qK+d is split at all left and right block boundaries.
Both orientations are needed even when the initial partition comes from the left. -/
theorem windows {K d h q : ℕ} (pos : 0<K) (small : d≤K) (fit : q<h)
    (x y : ℕ → ℕ) :
    (∀ i < q*K+d, x i = y (h*K-(q*K+d)+i)) ↔
      (∀ a ≤ q, ∀ i < d, x (a*K+i) = y (((h-1-q)+a)*K+(K-d+i))) ∧
      (∀ a < q, ∀ i < K-d, y (((h-q)+a)*K+i) = x (a*K+(K-(K-d)+i))) := by
  have e : h*K = (h-1-q)*K + q*K + K := by
    rw [← Nat.add_mul, ← Nat.succ_mul,show (h-1-q+q).succ=h by omega]
  have f : h*K = (h-q)*K + q*K := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  constructor
  · intro all
    constructor
    · intro a aq i id
      have := Nat.mul_le_mul_right K aq
      rw [all _ (by omega),Nat.add_mul]
      congr 1
      omega
    · intro a aq i id
      have more := Nat.mul_le_mul_right K aq
      rw [Nat.succ_mul] at more
      rw [all _ (by omega),Nat.add_mul]
      congr 1
      omega
  rintro ⟨first,second⟩ i bound
  obtain ⟨a,j,lt,rfl⟩ : ∃ a j, j<K ∧ i=a*K+j :=
    ⟨i/K,i%K,Nat.mod_lt i pos,by rw [Nat.mul_comm, Nat.div_add_mod]⟩
  have aq : a≤q := by
    by_contra! bad
    have more := Nat.mul_le_mul_right K bad
    rw [Nat.succ_mul] at more
    omega
  by_cases jd : j<d
  · rw [first a aq j jd,Nat.add_mul]
    congr 1
    omega
  have l : a<q := by
    by_contra! bad
    have := Nat.mul_le_mul_right K bad
    omega
  have slice := second a l (j-d) (by omega)
  rw [Nat.add_mul,show K-(K-d)+(j-d)=j by omega] at slice
  rw [← slice]
  congr 1
  omega

/-- The first appearance of a reachable state occurs below the number of
states. The choices at a step are left nondeterministic. -/
theorem pump {S : Type} [Fintype S] {b : ℕ} (pb : 0<b)
    (F : ℕ → ℕ → S)
    (step : ∀ n m d e q : ℕ, 0<d → d≤b^n → 0<e → e≤b^m → q<b →
      F n d = F m e → F (n+1) (q*b^n+d) = F (m+1) (q*b^m+e))
    (n d : ℕ) (pd : 0<d) (dn : d≤b^n) :
    ∃ m < Fintype.card S, ∃ e, 0<e ∧ e≤b^m ∧ F n d = F m e := by
  classical
  have exists_min : ∃ m, ∃ e, 0<e ∧ e≤b^m ∧ F n d = F m e := ⟨n,d,pd,dn,rfl⟩
  let m := Nat.find exists_min
  obtain ⟨e,pe,em,orig⟩ := Nat.find_spec exists_min
  refine ⟨m,?_,e,pe,em,orig⟩
  have first : ∀ r a, 0<a → a≤b^r → F m e = F r a → m≤r :=
    fun r a pa ar eq => Nat.find_min' exists_min ⟨a,pa,ar,orig.trans eq⟩
  have chain : ∀ k ≤ m, ∃ u, 0<u ∧ u≤b^k ∧
      ∀ r a, 0<a → a≤b^r → F k u = F r a → k≤r := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨e,pe,em,first⟩
    | of_succ k _ ih =>
      obtain ⟨u,pu,uk,fu⟩ := ih
      let q := (u-1)/b^k
      let t := (u-1)%b^k+1
      have pk : 0<b^k := pow_pos pb _
      have tl : t≤b^k := Nat.mod_lt (u-1) pk
      have qb : q<b := by
        rw [pow_succ'] at uk
        exact (Nat.div_lt_iff_lt_mul pk).mpr (by omega)
      have eq : q*b^k+t=u := by
        dsimp [q,t]
        rw [Nat.mul_comm, ← Nat.add_assoc,Nat.div_add_mod]
        omega
      refine ⟨t,Nat.succ_pos _,tl,?_⟩
      intro r a pa ar eqr
      have sf := step k r t a q (Nat.succ_pos _) tl pa ar qb eqr
      rw [eq] at sf
      have top : q*b^r+a ≤ b^(r+1) := by
        rw [pow_succ']
        have l := Nat.mul_le_mul_right (b^r) qb
        rw [Nat.succ_mul] at l
        omega
      exact Nat.le_of_succ_le_succ (fu _ _ (by omega) top sf)
  choose g prop using fun i : Fin (m+1) => chain i.val (by omega)
  suffices Function.Injective (fun i : Fin (m+1) => F i.val (g i)) by
    simpa using Fintype.card_le_of_injective _ this
  intro i j eq
  exact Fin.ext (le_antisymm
    ((prop i).2.2 _ _ (prop j).1 (prop j).2.1 eq)
    ((prop j).2.2 _ _ (prop i).1 (prop i).2.1 eq.symm))
end WordCuts

namespace WordCuts
variable {T : Type} {b : ℕ} (pb : 0<b) (tile : ℕ → T → ℕ → ℕ)
variable (F : ℕ → ℕ → T → T → Prop × Prop)
variable (front : ∀ n d x y, (F n d x y).1 ↔
    ∀ i < d, tile n x i = tile n y (b^n-d+i))
variable (back : ∀ n d x y, (F n d x y).2 ↔
    ∀ i < b^n-d, tile n x i = tile n y (d+i))

include pb front back in
theorem lift {n m d e q h : ℕ} (dn : d≤b^n) (em : e≤b^m)
    (eq : F n d = F m e) (fit : q<h) (x y : ℕ → ℕ → ℕ)
    (coverX : ∀ a ≤ q, ∃ t, ∀ z i, i<b^z → x z (a*b^z+i) = tile z t i)
    (coverY : ∀ a < h, ∃ t, ∀ z i, i<b^z → y z (a*b^z+i) = tile z t i) :
    (∀ i < q*b^n+d, x n i = y n (h*b^n-(q*b^n+d)+i)) ↔
    (∀ i < q*b^m+e, x m i = y m (h*b^m-(q*b^m+e)+i)) := by
  rw [windows (pow_pos pb n) dn fit,windows (pow_pos pb m) em fit]
  apply and_congr
  · apply forall_congr'
    intro a
    apply forall_congr'
    intro aq
    obtain ⟨u,hu⟩ := coverX a aq
    obtain ⟨v,hv⟩ := coverY (h-1-q+a) (by omega)
    have cut (z l : ℕ) (on : l≤b^z) :
        (∀ i < l, x z (a*b^z+i) = y z ((h-1-q+a)*b^z+(b^z-l+i))) ↔ (F z l u v).1 := by
      rw [front]
      apply forall_congr'
      intro i
      apply forall_congr'
      intro il
      rw [hu z i (by omega), hv z _ (by omega)]
    rw [cut n d dn,cut m e em,eq]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro aq
  obtain ⟨u,hu⟩ := coverX a (by omega)
  obtain ⟨v,hv⟩ := coverY (h-q+a) (by omega)
  have cut (z l : ℕ) (on : l≤b^z) :
      (∀ i < b^z-l, y z ((h-q+a)*b^z+i) = x z (a*b^z+(b^z-(b^z-l)+i))) ↔ (F z l v u).2 := by
    rw [back]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro il
    rw [Nat.sub_sub_self on, hu z _ (by omega), hv z i (by omega)]
  rw [cut n d dn,cut m e em,eq]

include pb front back in
theorem step (child : ∀ t a, a < b → ∃ u, ∀ n i, i < b^n →
    tile (n+1) t (a*b^n+i) = tile n u i)
    (n m d e q : ℕ) (_pd : 0<d) (dn : d≤b^n) (_pe : 0<e) (em : e≤b^m)
    (qb : q<b) (eq : F n d = F m e) :
    F (n+1) (q*b^n+d) = F (m+1) (q*b^m+e) := by
  funext x y
  apply Prod.ext
  · apply propext
    rw [front,front,pow_succ',pow_succ' b m]
    exact lift pb tile F front back dn em eq qb (fun z => tile (z+1) x) (fun z => tile (z+1) y)
      (fun a aq => child x a (by omega)) (child y)
  apply propext
  rw [back,back,pow_succ' b n,pow_succ' b m]
  have dn' : b^n-d ≤ b^n := Nat.sub_le _ _
  have em' : b^m-e ≤ b^m := Nat.sub_le _ _
  have conv (z l : ℕ) (small : l≤b^z) : b*b^z-(q*b^z+l)=(b-1-q)*b^z+(b^z-l) := by
    have : b*b^z = (b-1-q)*b^z+q*b^z+b^z := by
      rw [←Nat.add_mul,←Nat.succ_mul,show (b-1-q+q).succ=b by omega]
    omega
  have mir (z l : ℕ) (sm : l≤b^z) :
      b*b^z-((b-1-q)*b^z+(b^z-l))=q*b^z+l := by
    have bd := Nat.mul_le_mul_right (b^z) qb
    rw [Nat.succ_mul] at bd
    rw [←conv z l sm,Nat.sub_sub_self (by omega)]
  have realEq : F n (b^n-d)=F m (b^m-e) := by
    funext u v
    apply Prod.ext
    · apply propext
      rw [front,front,Nat.sub_sub_self dn,Nat.sub_sub_self em,←back,←back,eq]
    apply propext
    rw [back,back,Nat.sub_sub_self dn,Nat.sub_sub_self em,←front,←front,eq]
  have aux := lift pb tile F front back dn' em' realEq (show b-1-q<b by omega)
    (fun z => tile (z+1) x) (fun z => tile (z+1) y)
    (fun a aq => child x a (by omega)) (child y)
  rw [mir n d dn,mir m e em] at aux
  rw [conv n d dn,conv m e em]
  exact aux
end WordCuts

namespace WordCuts
theorem overlap (x y : List ℕ) (l : ℕ) :
    (∃ w : List ℕ, w.length=l ∧ w.IsPrefix x ∧ w.IsSuffix y) ↔
    l ≤ x.length ∧ l ≤ y.length ∧
    (∀ i < l, x.getD i 0 = y.getD (y.length-l+i) 0) := by
  constructor
  · rintro ⟨w,rfl,⟨a,rfl⟩,⟨c,rfl⟩⟩
    simp only [List.length_append]
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    rw [Nat.add_sub_cancel, List.getD_append_right c w _ _ (by omega),Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getD_eq_getElem?_getD]
  rintro ⟨lx,ly,e⟩
  refine ⟨x.take l,by simp [lx], List.take_prefix _ _,?_⟩
  suffices x.take l = y.drop (y.length-l) by
    rw [this]
    exact List.drop_suffix _ _
  apply List.ext_getElem
  · simp [lx, Nat.sub_sub_self ly]
  intro i hx hy
  have il : i<l := by simpa [lx] using hx
  have v := e i il
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at v
  rw [List.getElem_take,List.getElem_drop]
  exact v

theorem short {T : Type} [Fintype T] {b : ℕ} (pb : 0<b) (tile : ℕ → T → ℕ → ℕ)
    (child : ∀ t a, a < b → ∃ u, ∀ n i, i < b^n →
      tile (n+1) t (a*b^n+i) = tile n u i)
    (x y : ℕ → List ℕ) (g h : ℕ)
    (lx : ∀ z, (x z).length = g*b^z)
    (ly : ∀ z, (y z).length = h*b^z)
    (cx : ∀ a < g, ∃ t, ∀ z i, i<b^z → (x z).getD (a*b^z+i) 0 = tile z t i)
    (cy : ∀ a < h, ∃ t, ∀ z i, i<b^z → (y z).getD (a*b^z+i) 0 = tile z t i)
    {n : ℕ} {w : List ℕ} (nw : w≠[]) (px : w.IsPrefix (x n)) (sy : w.IsSuffix (y n)) :
    ∃ m u, u ≠ ([] : List ℕ) ∧
      u.length ≤ min g h * b^(4^(Fintype.card T * Fintype.card T)) ∧
      u.IsPrefix (x m) ∧ u.IsSuffix (y m) := by
  classical
  let F := fun (z l : ℕ) (a c : T) =>
    ((∀ i < l, tile z a i = tile z c (b^z-l+i)),
     (∀ i < b^z-l, tile z a i = tile z c (l+i)))
  have cur := (overlap _ _ _).mp ⟨w,rfl,px,sy⟩
  rw [lx,ly] at cur
  obtain ⟨gx,hy,good⟩ := cur
  have pw := List.length_pos_iff.mpr nw
  have pk : 0<b^n := pow_pos pb _
  let q := (w.length-1)/b^n
  let d := (w.length-1)%b^n+1
  have qg : q<g := (Nat.div_lt_iff_lt_mul pk).mpr (by omega)
  have qh : q<h := (Nat.div_lt_iff_lt_mul pk).mpr (by omega)
  have dn : d≤b^n := Nat.mod_lt _ pk
  have split : q*b^n+d=w.length := by
    dsimp [q,d]
    rw [Nat.mul_comm,←Nat.add_assoc,Nat.div_add_mod]
    omega
  rw [←split] at good
  obtain ⟨m,mc,e,pe,em,eq⟩ := pump pb F (step pb tile F (by intros; rfl) (by intros; rfl) child)
    n d (Nat.succ_pos _) dn
  have mt : m < 4^(Fintype.card T * Fintype.card T) := by
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_prop, ←pow_mul] using mc
  have cut := lift pb tile F (by intros; rfl) (by intros; rfl) dn em eq qh
    (fun z i => (x z).getD i 0) (fun z i => (y z).getD i 0)
    (fun a aq => cx a (by omega)) cy
  have bd : q*b^m+e ≤ min g h * b^m := by
    have v := Nat.mul_le_mul_right (b^m) (show q+1≤ min g h by omega)
    rw [Nat.succ_mul] at v
    omega
  have sat : ∃ u : List ℕ, u.length=q*b^m+e ∧ u.IsPrefix (x m) ∧ u.IsSuffix (y m) := by
    rw [overlap,lx,ly]
    exact ⟨bd.trans (Nat.mul_le_mul_right _ (min_le_left _ _)),
      bd.trans (Nat.mul_le_mul_right _ (min_le_right _ _)), cut.mp good⟩
  obtain ⟨u,le,p,s⟩ := sat
  refine ⟨m,u,List.length_pos_iff.mp (by omega),?_,p,s⟩
  rw [le]
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb mt.le))
end WordCuts

namespace WordCuts
variable {b : ℕ} (pb : 0<b)
variable (W : ℕ → List ℕ → List ℕ)
variable (empty : ∀ z, W z [] = [])
variable (add : ∀ z a w, W z (a::w) = W z [a] ++ W z w)
variable (grow : ∀ w, (W 1 w).length = (W 0 w).length * b)
variable (σ : List ℕ → List ℕ)
variable (recW : ∀ z w, W (z+1) w = W z (σ w))

include recW grow in
theorem length (z : ℕ) (w : List ℕ) :
    (W z w).length=(W 0 w).length*b^z := by
  induction z generalizing w with
  | zero => simp
  | succ z ih =>
    rw [recW,ih,← recW 0 w,grow,pow_succ',Nat.mul_assoc]

include empty add recW grow in
theorem slot {T : Type} (tile : ℕ → T → ℕ → ℕ)
    (base : ∀ a j, j<(W 0 [a]).length → ∃ t, ∀ z i, i<b^z →
      (W z [a]).getD (j*b^z+i) 0 = tile z t i)
    (w : List ℕ) (j : ℕ) (small : j<(W 0 w).length) :
    ∃ t, ∀ z i, i<b^z → (W z w).getD (j*b^z+i) 0 = tile z t i := by
  induction w generalizing j with
  | nil => simp [empty] at small
  | cons a w ih =>
    rw [add,List.length_append] at small
    by_cases first : j<(W 0 [a]).length
    · obtain ⟨t,ht⟩ := base a j first
      refine ⟨t,?_⟩
      intro z i ib
      have low : j*b^z+i < (W z [a]).length := by
        rw [length W grow σ recW]
        have big := Nat.mul_le_mul_right (b^z) first
        rw [Nat.succ_mul] at big
        omega
      rw [add,←ht z i ib,List.getD_eq_getElem?_getD,List.getElem?_append_left low,
        List.getD_eq_getElem?_getD]
    obtain ⟨t,ht⟩ := ih (j-(W 0 [a]).length) (by omega)
    refine ⟨t,?_⟩
    intro z i ib
    have big := Nat.mul_le_mul_right (b^z) (not_lt.mp first)
    have low := length W grow σ recW z [a]
    rw [add,List.getD_append_right _ _ _ _ (by omega),low,←ht z i ib,Nat.sub_mul]
    congr 1
    omega

include pb empty add recW grow in
theorem scale {N M : ℕ}
    (letters : ∀ a, 0<(W 0 [a]).length → a<N)
    (bound : ∀ a, (W 0 [a]).length ≤ M)
    (x y : List ℕ) {z : ℕ} {w : List ℕ}
    (nw : w≠[]) (px : w.IsPrefix (W z x)) (sy : w.IsSuffix (W z y)) :
    ∃ m u, u ≠ ([] : List ℕ) ∧
      u.length ≤ min (W 0 x).length (W 0 y).length * b^(4^((N*M)*(N*M))) ∧
      u.IsPrefix (W m x) ∧ u.IsSuffix (W m y) := by
  classical
  let T := (a : Fin N) × Fin (W 0 [a.val]).length
  let tile := fun (n : ℕ) (t : T) (i : ℕ) =>
    (W n [t.1.val]).getD (t.2.val*b^n+i) 0
  have base : ∀ a j, j<(W 0 [a]).length → ∃ t, ∀ n i, i<b^n →
      (W n [a]).getD (j*b^n+i) 0 = tile n t i :=
    fun a j ja => ⟨⟨⟨a,letters a (by omega)⟩,⟨j,ja⟩⟩,fun _ _ _ => rfl⟩
  have cover := slot W empty add grow σ recW tile base
  have child : ∀ t a, a < b → ∃ u, ∀ n i, i < b^n →
      tile (n+1) t (a*b^n+i) = tile n u i := by
    intro t a ab
    have fit : t.2.val*b+a < (W 0 (σ [t.1.val])).length := by
      rw [←recW 0,grow]
      have big := Nat.mul_le_mul_right b t.2.isLt
      rw [Nat.succ_mul] at big
      omega
    obtain ⟨u,eq⟩ := cover _ _ fit
    refine ⟨u,?_⟩
    intro n i ib
    rw [←eq n i ib]
    dsimp only [tile]
    rw [recW,pow_succ',Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  obtain ⟨m,u,ne,le,p,s⟩ := short pb tile child (fun n => W n x) (fun n => W n y)
    (W 0 x).length (W 0 y).length (fun n => length W grow σ recW n x)
    (fun n => length W grow σ recW n y) (cover x) (cover y) nw px sy
  have count : Fintype.card T ≤ N*M := by
    dsimp [T]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin N, M := Finset.sum_le_sum fun i _ => by simp [bound]
      _ = _ := by simp
  refine ⟨m,u,ne,le.trans ?_,p,s⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul count count)))
end WordCuts

namespace WordCuts
open OMA.S_mo_250290
variable (r : List (List ℕ))

theorem word_append (k : ℕ) (v w : List ℕ) :
    (substitute r)^[k] (v++w) = (substitute r)^[k] v ++ (substitute r)^[k] w := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply',ih,substitute,List.flatMap_append]

theorem word_nil (k : ℕ) : (substitute r)^[k] [] = [] := by
  induction k <;> simp_all [Function.iterate_succ_apply,substitute]

theorem word_step (k a : ℕ) (w : List ℕ) :
    (substitute r)^[k] (a::w) =
    (substitute r)^[k] [a] ++ (substitute r)^[k] w := word_append r k [a] w

theorem gone {s a : ℕ} (hs : 0< s) (ha : r.length≤ a) :
    (substitute r)^[s] [a] = [] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Function.iterate_succ_apply,show substitute r [a]=[] by
    simp [substitute,List.getElem?_eq_none ha],word_nil]

theorem width (w : List ℕ) :
    (substitute r w).length ≤ w.length * (r.flatten.length+1) := by
  induction w with
  | nil => simp [substitute]
  | cons a w ih =>
    have h : (r[a]?.getD []).length ≤ r.flatten.length+1 := by
      by_cases ar : a< r.length
      · rw [List.getElem?_eq_getElem ar, Option.getD_some]
        obtain ⟨x,y,e⟩ := List.append_of_mem (List.getElem_mem ar)
        generalize r[a] = v at e ⊢
        rw [e,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
        omega
      simp [List.getElem?_eq_none (by omega : r.length ≤ a)]
    rw [List.length_cons,Nat.succ_mul]
    simp only [substitute,List.flatMap_cons,List.length_append] at ih ⊢
    omega

theorem depth (k a : ℕ) :
    ((substitute r)^[k] [a]).length ≤ (r.flatten.length+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    exact (width r _).trans (Nat.mul_le_mul_right _ ih)

theorem common {s p b : ℕ} (hs : 0< s)
    (growth : ∀ a< r.length,
      ((substitute r)^[s+p] [a]).length = ((substitute r)^[s] [a]).length*b)
    (w : List ℕ) :
    ((substitute r)^[s+p] w).length = ((substitute r)^[s] w).length*b := by
  induction w with
  | nil => simp [word_nil]
  | cons a w ih =>
    have hatom : ((substitute r)^[s+p] [a]).length = ((substitute r)^[s] [a]).length*b := by
      by_cases ar : a< r.length
      · exact growth _ ar
      rw [gone r (by omega) (by omega),gone r hs (by omega)]
      simp
    rw [word_step,word_step r s,List.length_append,List.length_append,Nat.add_mul,hatom,ih]

/-- A single scalar equality of two length vectors suffices. Neither the
two starting depths nor their residues modulo the period need agree. -/
theorem geometric {s p b : ℕ} (hs : 0< s) (hp : 0< p) (pb : 0< b)
    (growth : ∀ a< r.length,
      ((substitute r)^[s+p] [a]).length = ((substitute r)^[s] [a]).length*b)
    {m k : ℕ} {w : List ℕ} (ne : w≠[])
    (px : w.IsPrefix ((substitute r)^[m] [0])) (sy : w.IsSuffix ((substitute r)^[k] [1])) :
    let M := (r.flatten.length+1)^(s+p)
    ∃ i j u, u ≠ ([] : List ℕ) ∧ u.length ≤ M * b^(4^((r.length*M)*(r.length*M))) ∧
      u.IsPrefix ((substitute r)^[i] [0]) ∧ u.IsSuffix ((substitute r)^[j] [1]) := by
  let B := r.flatten.length+1
  let M := B^(s+p)
  let C := 4^((r.length*M)*(r.length*M))
  have small (a n : ℕ) (hn : n≤ s+p) : ((substitute r)^[n] [a]).length ≤ M :=
    (depth _ _ _).trans (Nat.pow_le_pow_right (by omega) hn)
  have basic : M ≤ M*b^C := Nat.le_mul_of_pos_right _ (pow_pos pb _)
  by_cases fit : s ≤ min m k
  · let n := (min m k-s)/p
    let t := s+n*p
    have le : t ≤ min m k := by
      have bound := Nat.div_mul_le_self (min m k-s) p
      dsimp [t,n]
      omega
    have lt : min m k < t+p := by
      have mod := Nat.mod_lt (min m k-s) hp
      have eq := Nat.div_add_mod (min m k-s) p
      rw [Nat.mul_comm] at eq
      dsimp [t,n]
      omega
    let W := fun (z : ℕ) (v : List ℕ) => (substitute r)^[s+z*p] v
    let f := fun i : ℕ => (substitute r)^[i-t]
    let x := f m [0]
    let y := f k [1]
    have join (z i a : ℕ) :
        W z (f i [a]) = (substitute r)^[s+z*p+(i-t)] [a] := (Function.iterate_add_apply _ _ _ _).symm
    have xx : W n x = (substitute r)^[m] [0] := by
      dsimp only [x]
      rw [join,show s+n*p+(m-t)=m by change t+(m-t)=m; omega]
    have yy : W n y = (substitute r)^[k] [1] := by
      dsimp only [y]
      rw [join,show s+n*p+(k-t)=k by change t+(k-t)=k; omega]
    have lim : min (W 0 x).length (W 0 y).length ≤ M := by
      dsimp only [x,y]
      rw [join,join,zero_mul]
      rcases le_total m k with mk|km
      · exact (min_le_left _ _).trans (small _ _ (by omega))
      exact (min_le_right _ _).trans (small _ _ (by omega))
    have recW : ∀ z v, W (z+1) v = W z ((substitute r)^[p] v) := by
      intro z v
      dsimp only [W]
      rw [Nat.succ_mul,← Nat.add_assoc, Function.iterate_add_apply]
    have growthW : ∀ v, (W 1 v).length=(W 0 v).length*b := by
      simpa [W] using common r hs growth
    have letters : ∀ a, 0<(W 0 [a]).length → a< r.length := by
      intro a ha
      by_contra! bad
      simp [W,gone r hs bad] at ha
    have bound : ∀ a, (W 0 [a]).length ≤ M := by
      simpa [W] using fun a => small a s (Nat.le_add_right _ p)
    rw [←xx] at px
    rw [←yy] at sy
    obtain ⟨z,u,nu,lu,pu,su⟩ := scale pb W (fun _ => word_nil r _)
      (fun _ => word_step r _) growthW _ recW letters bound x y ne px sy
    rw [show W z x = _ from join z m 0] at pu
    rw [show W z y = _ from join z k 1] at su
    exact ⟨_,_,u,nu,lu.trans (Nat.mul_le_mul_right _ lim),pu,su⟩
  refine ⟨m,k,w,ne,?_,px,sy⟩
  by_cases mm : m < s
  · exact (px.length_le.trans (small _ _ (by omega))).trans basic
  exact (sy.length_le.trans (small _ _ (by omega))).trans basic
end WordCuts

namespace WordCuts
open OMA.S_mo_250290
/-- Last changes in a finite alphabet. -/
theorem ladder {N : ℕ} (P : ℕ → ℕ → Prop)
    (peel : ∀ k a, a<N → P (k+1) a → ∃ c<N, P k c)
    (unique : ∀ i j a, P i a → P j a → i=j)
    {k a : ℕ} (ha : a<N) (h : P k a) : k<N := by
  classical
  have chain : ∀ i ≤ k, ∃ c<N, P i c := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨a,ha,h⟩
    | of_succ i _ ih =>
      obtain ⟨b,bn,hb⟩ := ih
      exact peel _ _ bn hb
  choose g hg hit using fun i : Fin (k+1) => chain i.val (by omega)
  let f := fun i : Fin (k+1) => (⟨g i,hg i⟩ : Fin N)
  have inj : Function.Injective f := by
    intro i j eq
    have same : g i = g j := congrArg Fin.val eq
    exact Fin.ext (unique _ _ _ (same ▸ hit i : P i.val (g j)) (hit j))
  simpa using Fintype.card_le_of_injective f inj

variable (r : List (List ℕ))
theorem extinct (w : List ℕ) {i j : ℕ} (ij : i≤j) (hi : (substitute r)^[i] w = []) :
    (substitute r)^[j] w = [] := by
  rw [←Nat.sub_add_cancel ij,Function.iterate_add_apply,hi,word_nil]

theorem lives (w : List ℕ) (n : ℕ) :
    (substitute r)^[n] w ≠ [] ↔ ∃ a ∈ w, (substitute r)^[n] [a] ≠ [] := by
  induction w with
  | nil => simp [word_nil]
  | cons a w ih =>
    rw [word_step]
    simp only [ne_eq,List.append_eq_nil_iff,List.mem_cons]
    push Not
    grind

theorem survives (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (a : ℕ) (ar : a<r.length) (live : (substitute r)^[r.length] [a] ≠ []) :
    (substitute r)^[r.length+1] [a] ≠ [] := by
  intro bad
  let P := fun k c => (substitute r)^[k] [c] ≠ [] ∧ (substitute r)^[k+1] [c]=[]
  have peel : ∀ k c, c<r.length → P (k+1) c → ∃ d<r.length, P k d := by
    intro k c cr drop
    obtain ⟨yes,no⟩ := drop
    rw [Function.iterate_succ_apply] at yes no
    obtain ⟨d,hd,good⟩ := (lives r _ k).mp yes
    have dr : d<r.length := by
      simp [substitute,List.getElem?_eq_getElem cr] at hd
      exact closed _ (List.getElem_mem cr) _ hd
    exact ⟨d,dr,good,by
      by_contra e
      exact ((lives r _ (k+1)).mpr ⟨d,hd,e⟩) no⟩
  have un : ∀ i j c, P i c → P j c → i=j := by
    intro i j c u v
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (v.1 (extinct _ _ lt u.2)).elim
    · exact eq
    exact (u.1 (extinct _ _ gt v.2)).elim
  exact lt_irrefl _ (ladder P peel un ar ⟨live,bad⟩)

theorem persistence (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (size : 2 ≤ r.length) (a : ℕ)
    (live : (substitute r)^[r.length] [a] ≠ []) :
    ∃ d ∈ substitute r [a], (substitute r)^[r.length] [d] ≠ [] := by
  have ar : a<r.length := by
    by_contra! bad
    exact live (gone r (by omega) bad)
  have next := survives r closed a ar live
  rw [Function.iterate_succ_apply] at next
  exact (lives r _ _).mp next
end WordCuts

namespace WordCuts
open OMA.S_mo_250290

theorem final_rise {f : ℕ → ℕ} (m : Monotone f) (cap : ∃ B, ∀ n, f n≤ B)
    {N z : ℕ} (h : f N < f z) :
    ∃ k, N≤ k ∧ f k < f (k+1) ∧ ∀ i>k, ¬ f i < f (i+1) := by
  classical
  let B := Nat.find cap
  have upper : ∀ n, f n ≤ B := Nat.find_spec cap
  have lt : f N < B := h.trans_le (upper z)
  have hit : ∃ n, f n = B := by
    by_contra! bad
    have le : B ≤ B-1 := Nat.find_min' cap fun n => by
      have := upper n
      have := bad n
      omega
    omega
  let t := Nat.find hit
  have high : f t=B := Nat.find_spec hit
  have nt : N<t := lt_of_not_ge fun lo => (not_le_of_gt lt) (high ▸ m lo : B≤ f N)
  refine ⟨t-1,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1≤ t)]
    exact lt_of_le_of_ne (m (Nat.sub_le _ _)) (fun eq =>
      Nat.find_min hit (show t-1<t by omega) (eq.trans high))
  intro i hi
  exact not_lt_of_ge ((upper _).trans (high ▸ m (by omega : t ≤ i) : B≤ f i))

variable (r : List (List ℕ))
variable (V : ℕ → List ℕ → ℕ) (empty : ∀ n, V n []=0)
  (add : ∀ n a w, V n (a::w) = V n [a] + V n w)
  (growth : ∀ w, Monotone (fun i => V i w))

include empty add growth in
theorem rise (k : ℕ) (w : List ℕ) :
    V k w < V (k+1) w ↔ ∃ a ∈ w, V k [a] < V (k+1) [a] := by
  induction w with
  | nil => simp [empty]
  | cons a w ih =>
    rw [add k a w,add (k+1) a w]
    have h1 : V k [a] ≤ V (k+1) [a] := growth [a] (Nat.le_succ k)
    have h2 : V k w ≤ V (k+1) w := growth w (Nat.le_succ k)
    simp only [List.mem_cons]
    grind

include empty add growth in
theorem late (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (next : ∀ n w, V (n+1) w = V n (substitute r w))
    {a : ℕ} (ar : a<r.length) (cap : ∃ B, ∀ n, V n [a]≤ B) (z : ℕ) :
    V z [a] ≤ V r.length [a] := by
  let P := fun k c => V k [c] < V (k+1) [c] ∧ ∀ i>k, ¬ V i [c] < V (i+1) [c]
  have peel : ∀ k c, c<r.length → P (k+1) c → ∃ d<r.length, P k d := by
    intro k c cr hit
    have step (i : ℕ) : V (i+1) [c] < V (i+1+1) [c] ↔
        ∃ d ∈ substitute r [c], V i [d] < V (i+1) [d] := by
      rw [next (i+1),next i]
      exact rise V empty add growth i _
    obtain ⟨d,hd,good⟩ := (step k).mp hit.1
    have dr : d<r.length := by
      simp [substitute,List.getElem?_eq_getElem cr] at hd
      exact closed _ (List.getElem_mem cr) _ hd
    exact ⟨d,dr,good,fun i ki ri => hit.2 (i+1) (by omega) ((step i).mpr ⟨d,hd,ri⟩)⟩
  have un : ∀ i j c, P i c → P j c → i=j := by
    intro i j c u v
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (u.2 j lt v.1).elim
    · exact eq
    exact (v.2 i gt u.1).elim
  by_contra! bad
  obtain ⟨k,hk,l,last⟩ := final_rise (growth [a]) cap bad
  exact (not_lt_of_ge hk) (ladder P peel un ar ⟨l,last⟩)
end WordCuts

namespace WordCuts
open OMA.S_mo_250290

/-- Count letters whose descendants survive N more levels. This count
is nondecreasing and a bounded count can only rise in its first N steps.
The resulting width bound was obtained earlier by accorneroluca. -/
theorem bounded (r : List (List ℕ)) (size : 2 ≤ r.length)
    (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    {a : ℕ} (ar : a<r.length) (cap : ∃ B, ∀ n, ((substitute r)^[n] [a]).length≤ B)
    (z : ℕ) : ((substitute r)^[z] [a]).length ≤ (r.flatten.length+1)^(r.length+r.length) := by
  let wt := fun c : ℕ => if (substitute r)^[r.length] [c] = [] then 0 else 1
  let C := fun w : List ℕ => (w.map wt).sum
  let V := fun (n : ℕ) (w : List ℕ) => C ((substitute r)^[n] w)
  let B := r.flatten.length+1
  have app (v w) : C (v++w) = C v + C w := by simp [C]
  have add (c w) : C (c::w) = wt c + C w := by simp [C]
  have nil : C [] = 0 := rfl
  have member (v : List ℕ) (c : ℕ) (hc : c ∈ v) : wt c ≤ C v := by
    obtain ⟨u,w,rfl⟩ := List.append_of_mem hc
    rw [app,add]
    omega
  have up (w) : C w ≤ C (substitute r w) := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons c w ih =>
      rw [add,show substitute r (c::w)=substitute r [c] ++ substitute r w from word_step r 1 c w,app]
      apply Nat.add_le_add _ ih
      by_cases bad : (substitute r)^[r.length] [c]=[]
      · simp [wt,bad]
      obtain ⟨d,hd,good⟩ := persistence r closed size c bad
      exact le_trans (by simp [wt,bad,good] : wt c ≤ wt d) (member _ _ hd)
  have cl (w) : C w ≤ w.length := by
    induction w with
    | nil => exact le_rfl
    | cons c w ih =>
      rw [add,List.length_cons]
      have h : wt c ≤ 1 := by dsimp only [wt]; split <;> omega
      omega
  have hi (w) : ((substitute r)^[r.length] w).length ≤ C w * B^r.length := by
    induction w with
    | nil => simp [word_nil]
    | cons c w ih =>
      rw [word_step,List.length_append,add,Nat.add_mul]
      apply Nat.add_le_add _ ih
      by_cases bad : (substitute r)^[r.length] [c]=[]
      · simp [bad]
      simpa [wt,bad,B] using depth r r.length c
  have growth : ∀ w, Monotone (fun n => V n w) := by
    intro w
    apply monotone_nat_of_le_succ
    intro n
    dsimp only [V]
    rw [Function.iterate_succ_apply']
    exact up _
  obtain ⟨D,bd⟩ := cap
  have vc : ∃ d, ∀ n, V n [a] ≤ d := ⟨D, fun n => (cl _).trans (bd n)⟩
  have top (n : ℕ) : V n [a] ≤ V r.length [a] :=
    late r V (by simp [V,word_nil,nil]) (fun i c w => by dsimp only [V]; rw [word_step,app])
      growth closed (fun i w => by dsimp only [V]; rw [Function.iterate_succ_apply]) ar vc n
  by_cases small : z<r.length
  · exact (depth _ _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  let n := z-r.length
  rw [show z=r.length+n by dsimp [n]; omega, Function.iterate_add_apply, pow_add]
  exact (hi _).trans (Nat.mul_le_mul_right _ ((top n).trans ((cl _).trans (depth _ _ _))))
end WordCuts

namespace WordCuts

theorem first_outside {P : ℕ → Prop} {v : List ℕ}
    (bad : ¬ ∀ x ∈ v, P x) :
    ∃ p a q, v=p++a::q ∧ (∀ x ∈ p, P x) ∧ ¬P a := by
  induction v with
  | nil => simp at bad
  | cons a v ih =>
    by_cases pa : P a
    · obtain ⟨p,b,q,eq,good,out⟩ := ih fun h => bad (by simp [pa]; exact h)
      exact ⟨a::p,b,q,by simp [eq],by simp [pa]; exact good,out⟩
    exact ⟨[],a,v,rfl,by simp,pa⟩

theorem flat_same {p : List ℕ} {f g : ℕ → List ℕ}
    (he : ∀ x ∈ p, f x = g x) : p.flatMap f = p.flatMap g := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.flatMap_cons,List.flatMap_cons,he a (by simp),ih (fun x hx => he x (by simp [hx]))]

theorem flat_width {K : ℕ} {p : List ℕ} {g : ℕ → List ℕ}
    (bound : ∀ x ∈ p, (g x).length ≤ K) : (p.flatMap g).length ≤ p.length*K := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := ih fun x hx => bound x (by simp [hx])
    have := bound a (by simp)
    omega

variable {N B K : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ) (P : ℕ → Prop)
    (init : ∀ a, W 0 a = [a])
    (exp : ∀ n a, W (n+1) a = (σ a).flatMap (W n))
    (cl : ∀ a<N, ∀ d ∈ σ a, d<N)
    (wide : ∀ a<N, (σ a).length ≤ B)
    (small : ∀ a<N, P a → ∀ n, (W n a).length ≤ K)
    (parent : ∀ a<N, (∀ d ∈ σ a, P d) → P a)

include init exp cl parent in
theorem remains (a : ℕ) (ha : a<N) (big : ¬P a) (n : ℕ) :
    ¬∀ x ∈ W n a, P x := by
  induction n generalizing a with
  | zero => simp [init,big]
  | succ n ih =>
    intro good
    apply big
    apply parent _ ha
    intro c hc
    by_contra out
    apply ih c (cl _ ha _ hc) out
    intro x hx
    apply good
    rw [exp]
    exact List.mem_flatMap.mpr ⟨c,hc,hx⟩

include init exp cl wide small parent in
/-- A cut inside a prefix of bounded letters can be carried down the
first unbounded branch. The bounded siblings have total width at most
BK. Keeping the length-BK prefixes of all images lets us splice in any
continuation with the same truncated state, even at another depth. -/
theorem carry (pos : 0<B) (n a : ℕ) (ha : a<N)
    (u v : List ℕ) (pref : (u++v).IsPrefix (W n a)) (ok : ∀ d ∈ u++v, P d) :
    ∃ c<N, ∃ j, ∃ r : List ℕ, r.length ≤ B*K ∧ (r++v).IsPrefix (W j c) ∧
      ∀ m, (∀ x<N, (W j x).take (B*K)=(W m x).take (B*K)) →
        ∀ t : List ℕ, (r++t).IsPrefix (W m c) →
        ∃ k, (∀ x<N, (W n x).take (B*K)=(W k x).take (B*K)) ∧
          (u++t).IsPrefix (W k a) := by
  induction n generalizing a u with
  | zero =>
    have h := pref.length_le
    rw [init,List.length_singleton,List.length_append] at h
    have l : u.length ≤ B*K := by
      by_cases pa : P a
      · have e := small _ ha pa 0
        rw [init,List.length_singleton] at e
        exact le_trans (by omega : u.length ≤ K) (Nat.le_mul_of_pos_left K pos)
      by_contra! bad
      have ax : [a] = u++v := by
        rw [init] at pref
        have e := List.prefix_iff_eq_take.mp pref
        rw [List.take_of_length_le (by simp; omega)] at e
        exact e.symm
      exact pa (ok a (by rw [←ax];simp))
    exact ⟨a,ha,0,u,l,pref,fun m eq t ht => ⟨m,eq,ht⟩⟩
  | succ n ih =>
    by_cases short : u.length ≤ B*K
    · exact ⟨a,ha,n+1,u,short,pref,fun m eq t ht => ⟨m,eq,ht⟩⟩
    have ga : ¬ P a := by
      intro pa
      have e := pref.length_le
      rw [List.length_append] at e
      have l := small _ ha pa (n+1)
      have h : K ≤ B*K := Nat.le_mul_of_pos_left K pos
      omega
    obtain ⟨p,b,q,eq,bp,gb⟩ := first_outside (mt (parent a ha) ga)
    have hb : b<N := cl _ ha _ (by rw [eq]; simp)
    have lp : p.length≤ B := by
      have h := wide a ha
      rw [eq,List.length_append] at h
      omega
    have lpc : ∀ c ∈ p, c<N := fun c hc => cl _ ha _ (by rw [eq]; simp [hc])
    have lpre := (flat_width (p:=p) (g:=W n) (K:=K)
      (fun c hc => small _ (lpc _ hc) (bp _ hc) n)).trans (Nat.mul_le_mul_right _ lp)
    have form (i) : W (i+1) a = p.flatMap (W i) ++ (W i b ++ q.flatMap (W i)) := by
      rw [exp,eq,List.flatMap_append,List.flatMap_cons]
    rw [form] at pref
    have beg : (p.flatMap (W n)).IsPrefix u := by
      have uv := (List.prefix_append u v).trans pref
      rcases List.prefix_or_prefix_of_prefix uv (List.prefix_append _ _) with early|good
      · have := early.length_le
        omega
      exact good
    obtain ⟨z,rfl⟩ := beg
    rw [List.append_assoc,List.prefix_append_right_inj] at pref
    have good : ∀ x ∈ z++v, P x := by
      intro x hx
      apply ok
      rw [List.append_assoc]
      exact List.mem_append_right _ hx
    have mid : (z++v).IsPrefix (W n b) := by
      rcases List.prefix_or_prefix_of_prefix pref (List.prefix_append _ _) with good'|bad
      · exact good'
      exact (remains σ W P init exp cl parent b hb gb n (fun x hx => good _ (bad.mem hx))).elim
    obtain ⟨c,hc,j,r,rl,rp,more⟩ := ih b hb z mid good
    refine ⟨c,hc,j,r,rl,rp,?_⟩
    intro m same t ht
    obtain ⟨k,s,kt⟩ := more m same t ht
    refine ⟨k+1,?_,?_⟩
    · intro x hx
      rw [exp,exp]
      exact Truncation.take_flat_congr _ _ _ _ (fun d hd => s _ (cl _ hx d hd))
    have same_p : p.flatMap (W n)=p.flatMap (W k) := by
      apply flat_same
      intro x hx
      have s' := s x (lpc x hx)
      have lx (i) : (W i x).length ≤ B*K :=
        (small _ (lpc _ hx) (bp _ hx) i).trans (Nat.le_mul_of_pos_left K pos)
      rwa [List.take_of_length_le (lx n),List.take_of_length_le (lx k)] at s'
    rw [List.append_assoc,form,same_p,List.prefix_append_right_inj]
    exact kt.trans (List.prefix_append _ _)
end WordCuts

namespace WordCuts

theorem color {N B K : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ) (P : ℕ → Prop)
    (init : ∀ a, W 0 a = [a])
    (exp : ∀ n a, W (n+1) a = (σ a).flatMap (W n))
    (cl : ∀ a<N, ∀ d ∈ σ a, d<N)
    (wide : ∀ a<N, (σ a).length ≤ B)
    (small : ∀ a<N, P a → ∀ n, (W n a).length ≤ K)
    (parent : ∀ a<N, (∀ d ∈ σ a, P d) → P a)
    (pos : 0<B) (n a : ℕ) (ha : a<N)
    (w : List ℕ) (pref : w.IsPrefix (W n a)) (ok : ∀ d ∈ w, P d) :
    ∃ f : ℕ → Fin N × Fin (((N+1)^(B*K))^N) × Fin (B*K+1),
      ∀ i j, f i = f j → ∃ k, (w.take i ++ w.drop j).IsPrefix (W k a) := by
  classical
  choose c hc d r hr pre useTail using fun i : ℕ =>
    carry σ W P init exp cl wide small parent pos n a ha (w.take i) (w.drop i)
      (by simpa using pref) (by simpa using ok)
  choose t ht tr using fun i => Truncation.take_pigeon σ W init exp N (B*K) cl (d i)
  let f := fun i => ((⟨c i,hc i⟩ : Fin N),(⟨t i,ht i⟩ : Fin (((N+1)^(B*K))^N)),
    (⟨(r i).length,Nat.lt_succ_of_le (hr i)⟩ : Fin (B*K+1)))
  refine ⟨f,?_⟩
  intro i j same
  have ce : c i = c j := congrArg (fun v => v.1.val) same
  have te : t i = t j := congrArg (fun v => v.2.1.val) same
  have le : (r i).length = (r j).length := congrArg (fun v => v.2.2.val) same
  have eq (x : ℕ) (hx : x<N) : (W (d i) x).take (B*K)=(W (d j) x).take (B*K) := by
    rw [←tr i x hx,←tr j x hx,te]
  have own (v : ℕ) : r v = ((W (d v) (c v)).take (B*K)).take (r v).length := by
    rw [List.take_take,min_eq_left (hr v)]
    exact List.prefix_iff_eq_take.mp ((List.prefix_append (r v) (w.drop v)).trans (pre v))
  have re : r i = r j := by
    calc
      r i = _ := own i
      _ = r j := by rw [eq _ (hc i),ce,le]; exact (own j).symm
  obtain ⟨k,_,p⟩ := useTail i (d j) eq (w.drop j) (by rw [re,ce]; exact pre j)
  exact ⟨k,p⟩

theorem splice {S : Type} [Fintype S] (w : List ℕ)
    (X Y : List ℕ → Prop) (f g : ℕ → S)
    (left : ∀ i j, f i = f j → X (w.take i ++ w.drop j))
    (right : ∀ i j, g i = g j → Y (w.reverse.take i ++ w.reverse.drop j).reverse)
    (long : Fintype.card S * Fintype.card S < w.length) :
    ∃ u : List ℕ, u≠[] ∧ u.length < w.length ∧ (∀ x ∈ u, x ∈ w) ∧ X u ∧ Y u := by
  let p := fun i : Fin w.length => (f (i.val+1),g (w.length-(i.val+1)))
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simpa using long)
  have exist : ∃ i j, 0 < i ∧ i < j ∧ j≤ w.length ∧ f i=f j ∧ g (w.length-j)=g (w.length-i) := by
    have x : a.val≠b.val := Fin.val_ne_of_ne ne
    have e := Prod.mk.inj eq
    rcases lt_or_gt_of_ne x with lt|gt
    · exact ⟨a.val+1,b.val+1,by omega,by omega,by omega,e.1,e.2.symm⟩
    exact ⟨b.val+1,a.val+1,by omega,by omega,by omega,e.1.symm,e.2⟩
  obtain ⟨i,j,pi,ij,jl,li,rj⟩ := exist
  have y := right _ _ rj
  rw [List.reverse_append,List.reverse_drop,List.reverse_take,List.reverse_reverse,
    List.length_reverse,Nat.sub_sub_self (by omega : i≤ w.length),Nat.sub_sub_self jl] at y
  refine ⟨_,List.length_pos_iff.mp ?_,?_,?_,left i j li,y⟩
  · simp only [List.length_append,List.length_take,List.length_drop]
    omega
  · simp only [List.length_append,List.length_take,List.length_drop]
    omega
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact List.mem_of_mem_take m
  exact List.mem_of_mem_drop m
end WordCuts

namespace WordCuts
open OMA.S_mo_250290

theorem bounded_word (r : List (List ℕ)) (size : 2 ≤ r.length)
    (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    {m k : ℕ} {w : List ℕ}
    (px : w.IsPrefix ((substitute r)^[m] [0])) (sy : w.IsSuffix ((substitute r)^[k] [1]))
    (all : ∀ c ∈ w, ∃ M, ∀ n, ((substitute r)^[n] [c]).length ≤ M)
    (least : ∀ i j, ∀ u : List ℕ, u≠[] → u.IsPrefix ((substitute r)^[i] [0]) →
      u.IsSuffix ((substitute r)^[j] [1]) → (∀ c ∈ u, ∃ M, ∀ n, ((substitute r)^[n] [c]).length ≤ M) → w.length ≤ u.length) :
    let N := r.length
    let B := r.flatten.length+1
    let L := B * B^(N+N)
    let S := N * (((N+1)^L)^N * (L+1))
    w.length ≤ S*S := by
  let W := fun (n a : ℕ) => (substitute r)^[n] [a]
  let σ := fun a : ℕ => r[a]?.getD []
  let B := r.flatten.length+1
  let K := B^(r.length+r.length)
  let P := fun c => ∃ M, ∀ n, (W n c).length ≤ M
  have init (a) : W 0 a = [a] := rfl
  have exp (n a) : W (n+1) a = (σ a).flatMap (W n) :=
    Truncation.iterate_expand r n a
  have cl := Truncation.entry_closed r closed
  have wide (a : ℕ) (_ha : a<r.length) : (σ a).length ≤ B := by
    simpa [σ,substitute,B] using width r [a]
  have cap : ∀ a<r.length, P a → ∀ n, (W n a).length ≤ K :=
    fun _ ha pa n => bounded r size closed ha pa n
  have parent : ∀ a<r.length, (∀ d ∈ σ a, P d) → P a := by
    intro a ha h
    refine ⟨B*K+1,?_⟩
    rintro (_|i)
    · simp [init]
    rw [exp]
    exact (flat_width (fun c hc => cap _ (cl a ha c hc) (h c hc) i)).trans
      ((Nat.mul_le_mul_right _ (wide a ha)).trans (Nat.le_succ _))
  obtain ⟨f,left⟩ := color σ W P init exp cl wide cap parent (Nat.succ_pos _) m 0
    (by omega) w px all
  obtain ⟨g,right⟩ := color (fun a => (σ a).reverse) (fun n a => (W n a).reverse)
    P (fun a => by simp [init]) (fun n a => by simp [exp,List.reverse_flatMap,Function.comp_def])
    (fun a ha d hd => cl a ha d (List.mem_reverse.mp hd)) (B:=B)
    (fun a ha => by simpa using wide a ha) (K:=K)
    (fun a ha pa n => by simpa using cap a ha pa n)
    (fun a ha h => parent a ha (fun c hc => h _ (List.mem_reverse.mpr hc)))
    (Nat.succ_pos _) k 1 (by omega) w.reverse (List.reverse_prefix.mpr sy)
    (fun d hd => all _ (List.mem_reverse.mp hd))
  dsimp only
  by_contra! long
  obtain ⟨u,nu,lt,sub,⟨i,pre⟩,⟨j,suf⟩⟩ := splice w
    (fun v => ∃ i, v.IsPrefix (W i 0)) (fun v => ∃ j, v.IsSuffix (W j 1)) f g left
    (fun i j h => by
      obtain ⟨n,p⟩ := right i j h
      exact ⟨n, List.reverse_prefix.mp (by simpa using p)⟩)
    (by simpa [B,K] using long)
  exact (not_lt_of_ge (least i j u nu pre suf (fun x hx => all _ (sub x hx)))) lt
end WordCuts

namespace WordCuts
open OMA.S_mo_250290

/-- Price one occurrence of an unbounded letter for each interruption
of a bounded run. The leading and trailing runs are included. -/
theorem assemble (P : ℕ → Prop) [DecidablePred P] (D : ℕ)
    (w : List ℕ)
    (blocks : ∀ x y z : List ℕ, w = x++y++z → (∀ c ∈ y, ¬P c) → y.length ≤ D) :
    w.length ≤ (((w.filter P).length+1)*(D+1)) := by
  generalize hw : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    subst n
    by_cases h : ∀ c ∈ w, ¬P c
    · have l := blocks [] w [] (by simp) h
      exact (l.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    obtain ⟨p,a,q,rfl,hp,ha⟩ := first_outside h
    have pw := blocks [] p (a::q) (by simp) hp
    have qw := ih q.length (by simp; omega) q (fun x y z eq h => blocks (p++a::x) y z
      (by simp [eq]) h) rfl
    have pa := not_not.mp ha
    simp only [List.length_append,List.length_cons,List.filter_append,List.filter_cons,decide_eq_true pa,ite_true]
    rw [Nat.succ_mul]
    have le : ((q.filter P).length+1)*(D+1) ≤
        ((p.filter P).length + ((q.filter P).length+1))*(D+1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    omega

theorem shortest (r : List (List ℕ)) (h : HasOverlap r) :
    ∃ m k, ∃ w : List ℕ, w≠[] ∧ w.IsPrefix ((substitute r)^[m] [0]) ∧
      w.IsSuffix ((substitute r)^[k] [1]) ∧
      ∀ i j, ∀ u : List ℕ, u≠[] → u.IsPrefix ((substitute r)^[i] [0]) →
        u.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ u.length := by
  classical
  have hw : ∃ l : ℕ, ∃ m k, ∃ w : List ℕ, w.length=l ∧ w≠[] ∧
      w.IsPrefix ((substitute r)^[m] [0]) ∧ w.IsSuffix ((substitute r)^[k] [1]) := by
    obtain ⟨_,_,m,k,w,ne,p,s⟩ := h
    exact ⟨_,m,k,w,rfl,ne,p,s⟩
  obtain ⟨m,k,w,eq,ne,p,s⟩ := Nat.find_spec hw
  exact ⟨m,k,w,ne,p,s,fun i j u nu pu su => eq.trans_le (Nat.find_min' hw
    ⟨i,j,u,rfl,nu,pu,su⟩)⟩

theorem scalar_cap (r : List (List ℕ)) (size : 2 ≤ r.length)
    (T : ℕ)
    (cert : ∃ p, 0 < p ∧ p≤ T ∧ ∃ b, 0 < b ∧ b ≤ (r.flatten.length+1)^(r.length+T) ∧
      ∀ a<r.length, ((substitute r)^[r.length+p] [a]).length =
        ((substitute r)^[r.length] [a]).length * b)
    {m k : ℕ} {w : List ℕ} (ne : w≠[])
    (px : w.IsPrefix ((substitute r)^[m] [0])) (sy : w.IsSuffix ((substitute r)^[k] [1]))
    (least : ∀ i j, ∀ u : List ℕ, u≠[] → u.IsPrefix ((substitute r)^[i] [0]) →
      u.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ u.length) :
    let M := (r.flatten.length+1)^(r.length+T)
    w.length ≤ M * M^(4^((r.length*M)*(r.length*M))) := by
  obtain ⟨p,pp,lp,b,pb,lb,grow⟩ := cert
  obtain ⟨i,j,u,nu,lu,pu,su⟩ := geometric r (s:=r.length) (by omega) pp pb grow ne px sy
  refine (least i j u nu pu su).trans (lu.trans ?_)
  have lm := Nat.pow_le_pow_right (Nat.succ_pos r.flatten.length) (Nat.add_le_add_left lp r.length)
  have l := Nat.mul_le_mul_left r.length lm
  exact Nat.mul_le_mul lm ((Nat.pow_le_pow_left lb _).trans
    (Nat.pow_le_pow_right (pb.trans_le lb) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul l l))))

theorem decide_of_bound (F : List (List ℕ) → ℕ) (hf : Computable F)
    (bound : ∀ r, HasOverlap r → ∃ i j, ∃ u : List ℕ, u≠[] ∧ u.length ≤ F r ∧
      u.IsPrefix ((substitute r)^[i] [0]) ∧ u.IsSuffix ((substitute r)^[j] [1])) :
    ComputablePred HasOverlap := by
  apply (Truncation.bounded_computable F hf).of_eq
  intro r
  constructor
  · rintro ⟨⟨N,closed⟩,t⟩
    obtain ⟨m,k,w,ne,_,p,s⟩ := (Truncation.local_iff_test r _ N closed).mpr t
    exact ⟨N,closed,m,k,w,ne,p,s⟩
  · intro h
    exact ⟨⟨h.1,h.2.1⟩,(Truncation.local_iff_test r _ h.1 h.2.1).mp (bound r h)⟩
end WordCuts

namespace WordCuts
open OMA.S_mo_250290 Truncation
theorem prim_all_lt {α : Type} [Primcodable α] {b : α → ℕ} {R : ℕ → α → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) : PrimrecPred (fun z => ∀ x < b z, R x z) :=
  (hR.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

theorem prim_len {α : Type} [Primcodable α] {r : α → List (List ℕ)} {n a : α → ℕ}
    (hr : Primrec r) (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun z => ((substitute (r z))^[n z] [a z]).length) := by
  have it : Primrec₂ (fun z w => substitute (r z) w) :=
    prim_substitute.comp (hr.comp Primrec.fst) Primrec.snd
  exact Primrec.list_length.comp
    (Primrec.nat_iterate hn (Primrec.list_cons.comp ha (Primrec.const [])) it)

/-- Uniform primitive-recursive decision including verification of a
supplied certificate (s,p,b). All three numbers are inputs. -/
theorem certified :
    PrimrecPred (fun z : List (List ℕ) × ℕ × ℕ × ℕ =>
      let r := z.1
      let s := z.2.1
      let p := z.2.2.1
      let b := z.2.2.2
      0 < s ∧ 0<p ∧ 0<b ∧
        (∀ a<r.length, ((substitute r)^[s+p] [a]).length =
          ((substitute r)^[s] [a]).length * b) ∧ HasOverlap r) := by
  let Z := List (List ℕ) × ℕ × ℕ × ℕ
  let r := fun z : Z => z.1
  let s := fun z : Z => z.2.1
  let p := fun z : Z => z.2.2.1
  let b := fun z : Z => z.2.2.2
  let M := fun z => ((r z).flatten.length+1)^(s z+p z)
  let Q := fun z => (r z).length * M z
  let F := fun z => M z * b z ^ (4^(Q z*Q z))
  have R : Primrec r := Primrec.fst
  have S : Primrec s := Primrec.fst.comp Primrec.snd
  have P : Primrec p := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have B : Primrec b := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have N := Primrec.list_length.comp R
  have SP := Primrec.nat_add.comp S P
  have hm : Primrec M := prim_power.comp
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.list_flatten.comp R))) SP
  have hq : Primrec Q := Primrec.nat_mul.comp N hm
  have hf : Primrec F := Primrec.nat_mul.comp hm (prim_power.comp B
    (prim_power.comp (Primrec.const 4) (Primrec.nat_mul.comp hq hq)))
  have scalar : PrimrecPred (fun z => ∀ a<(r z).length,
      ((substitute (r z))^[s z+p z] [a]).length = ((substitute (r z))^[s z] [a]).length * b z) := by
    apply prim_all_lt N
    exact Primrec.eq.comp (prim_len (R.comp Primrec.snd) (SP.comp Primrec.snd) Primrec.fst)
      (Primrec.nat_mul.comp (prim_len (R.comp Primrec.snd) (S.comp Primrec.snd) Primrec.fst)
        (B.comp Primrec.snd))
  have check := (Primrec.nat_lt.comp (Primrec.const 0) S).and
    ((Primrec.nat_lt.comp (Primrec.const 0) P).and
    ((Primrec.nat_lt.comp (Primrec.const 0) B).and
    (scalar.and ((prim_valid₂ r R).and (prim_test r F R hf)))))
  apply check.of_eq
  intro z
  constructor
  · rintro ⟨ps,pp,pb,hs,⟨sz,cl⟩,test⟩
    obtain ⟨m,k,w,ne,_,px,sy⟩ := (local_iff_test _ _ sz cl).mpr test
    exact ⟨ps,pp,pb,hs,sz,cl,m,k,w,ne,px,sy⟩
  rintro ⟨ps,pp,pb,hs,sz,cl,m,k,w,ne,px,sy⟩
  refine ⟨ps,pp,pb,hs,⟨sz,cl⟩,(local_iff_test _ _ sz cl).mp ?_⟩
  exact geometric (r z) (s:=s z) (p:=p z) (b:=b z) ps pp pb hs ne px sy
end WordCuts

namespace WordCuts
open OMA.S_mo_250290 Truncation

theorem bounded_test (r : List (List ℕ)) (size : 2 ≤ r.length)
    (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length) (a : ℕ) :
    let K := (r.flatten.length+1)^(r.length+r.length)
    (∃ M, ∀ n, ((substitute r)^[n] [a]).length ≤ M) ↔
    ∀ n < ((r.length+1)^(K+1))^r.length, ((substitute r)^[n] [a]).length ≤ K := by
  let K := (r.flatten.length+1)^(r.length+r.length)
  have invalid (h : r.length ≤ a) (i : ℕ) : ((substitute r)^[i] [a]).length ≤ K := by
    cases i with
    | zero => exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
    | succ i => simp [gone r (Nat.succ_pos _) h]
  constructor
  · intro cap n _
    rcases lt_or_ge a r.length with ha|ha
    · exact bounded r size closed ha cap n
    exact invalid ha n
  intro small
  refine ⟨K,?_⟩
  intro n
  rcases lt_or_ge a r.length with ha|ha
  swap
  · exact invalid ha n
  obtain ⟨i,hi,same⟩ := take_pigeon _ (fun j c => (substitute r)^[j] [c]) (fun _ => rfl)
    (iterate_expand r) r.length (K+1) (entry_closed r closed) n
  have eq := congrArg List.length (same a ha)
  simp only [List.length_take] at eq
  have : ((substitute r)^[i] [a]).length ≤ K := small i hi
  omega

theorem quiet_iff (r : List (List ℕ)) (size : 2 ≤ r.length)
    (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length) :
    let N := r.length
    let B := r.flatten.length+1
    let K := B^(N+N)
    let L := B*K
    let S := N * (((N+1)^L)^N * (L+1))
    let C := ((N+1)^(S*S))^N
    (∃ m k, ∃ w : List ℕ, w≠[] ∧ w.IsPrefix ((substitute r)^[m] [0]) ∧
      w.IsSuffix ((substitute r)^[k] [1]) ∧
      (∀ a ∈ w, ∃ M, ∀ n, ((substitute r)^[n] [a]).length ≤ M)) ↔
    ∃ m < C, ∃ k < C, ∃ j < S*S,
      let v := (substitute r)^[m] [0]
      let u := (substitute r)^[k] [1]
      j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse ∧
        ∀ a ∈ v.take (j+1), ∀ n < ((N+1)^(K+1))^N, ((substitute r)^[n] [a]).length ≤ K := by
  classical
  let N := r.length
  let B := r.flatten.length+1
  let K := B^(N+N)
  let L := B*K
  let S := N * (((N+1)^L)^N * (L+1))
  let C := ((N+1)^(S*S))^N
  constructor
  · intro sat
    have occ : ∃ d, ∃ m k, ∃ w : List ℕ, w.length=d ∧ w≠[] ∧ w.IsPrefix ((substitute r)^[m] [0]) ∧
        w.IsSuffix ((substitute r)^[k] [1]) ∧
        (∀ a ∈ w, ∃ M, ∀ n, ((substitute r)^[n] [a]).length ≤ M) := by
      obtain ⟨i,j,u,ne,p,s,all⟩ := sat
      exact ⟨_,i,j,u,rfl,ne,p,s,all⟩
    obtain ⟨m,k,w,eq,ne,p,s,all⟩ := Nat.find_spec occ
    have dl : w.length ≤ S*S := bounded_word r size closed p s all (fun i j u nu pu su bu =>
      eq.trans_le (Nat.find_min' occ ⟨i,j,u,rfl,nu,pu,su,bu⟩))
    obtain ⟨i,hi,px⟩ := bounded_prefix _ (fun z a => (substitute r)^[z] [a]) (fun _ => rfl)
      (iterate_expand r) (entry_closed r closed) w dl 0 (by omega) m p
    obtain ⟨j,hj,sy⟩ := bounded_suffix _ (fun z a => (substitute r)^[z] [a]) (fun _ => rfl)
      (iterate_expand r) (entry_closed r closed) w dl 1 (by omega) k s
    have pos := List.length_pos_iff.mpr ne
    refine ⟨i,hi,j,hj,w.length-1,by change w.length-1 < S*S; omega,?_⟩
    dsimp only
    rw [Nat.sub_add_cancel pos]
    refine ⟨px.length_le,sy.length_le,?_⟩
    have a := List.prefix_iff_eq_take.mp px
    have b := List.prefix_iff_eq_take.mp (List.reverse_prefix.mpr sy)
    rw [List.length_reverse] at b
    rw [←a,←b,List.reverse_reverse]
    exact ⟨rfl,fun a ha => (bounded_test r size closed a).mp (all a ha)⟩
  rintro ⟨i,_,j,_,k,_,hv,_,eq,all⟩
  let w := ((substitute r)^[i] [0]).take (k+1)
  have wl : w.length = k+1 := by dsimp [w]; exact List.length_take_of_le hv
  refine ⟨i,j,w,List.length_pos_iff.mp (by omega),List.take_prefix _ _,?_,
    fun a ha => (bounded_test r size closed a).mpr (all a ha)⟩
  apply List.reverse_prefix.mp
  dsimp only [w]
  rw [eq,List.reverse_reverse]
  exact List.take_prefix _ _
end WordCuts

namespace WordCuts
open OMA.S_mo_250290 Truncation

/-- Decide whether there is any nonempty overlap consisting entirely
of letters with bounded orbits. No growth assumptions on either seed. -/
theorem quiet_decision :
    PrimrecPred (fun r : List (List ℕ) =>
      (2 ≤ r.length ∧ ∀ v ∈ r, ∀ i ∈ v, i < r.length) ∧
      ∃ m k, ∃ w : List ℕ, w≠[] ∧ w.IsPrefix ((substitute r)^[m] [0]) ∧
       w.IsSuffix ((substitute r)^[k] [1]) ∧
       ∀ a ∈ w, ∃ M, ∀ n, ((substitute r)^[n] [a]).length ≤ M) := by
  let R := List (List ℕ)
  let N := fun r : R => r.length
  let B := fun r : R => r.flatten.length+1
  let K := fun r => B r^(N r + N r)
  let L := fun r => B r*K r
  let S := fun r => N r * (((N r+1)^L r)^N r * (L r+1))
  let C := fun r => ((N r+1)^(S r*S r))^N r
  let A := fun r => ((N r+1)^(K r+1))^N r
  have pn : Primrec N := Primrec.list_length
  have pb : Primrec B := Primrec.succ.comp (Primrec.list_length.comp Primrec.list_flatten)
  have pk : Primrec K := prim_power.comp pb (Primrec.nat_add.comp pn pn)
  have pl : Primrec L := Primrec.nat_mul.comp pb pk
  have ps : Primrec S := Primrec.nat_mul.comp pn (Primrec.nat_mul.comp
    (prim_power.comp (prim_power.comp (Primrec.succ.comp pn) pl) pn) (Primrec.succ.comp pl))
  have pc : Primrec C := prim_power.comp
    (prim_power.comp (Primrec.succ.comp pn) (Primrec.nat_mul.comp ps ps)) pn
  have pa : Primrec A := prim_power.comp
    (prim_power.comp (Primrec.succ.comp pn) (Primrec.succ.comp pk)) pn
  have good : PrimrecRel (fun a : ℕ => fun r : R => ∀ n < A r,
      ((substitute r)^[n] [a]).length ≤ K r) := by
    apply prim_all_lt (pa.comp Primrec.snd)
    exact Primrec.nat_le.comp
      (prim_len (Primrec.snd.comp Primrec.snd) Primrec.fst (Primrec.fst.comp Primrec.snd))
      ((pk.comp Primrec.snd).comp Primrec.snd)
  have body {Z : Type} [Primcodable Z] (r : Z → R) (m k j : Z → ℕ)
      (hr : Primrec r) (hm : Primrec m) (hk : Primrec k) (hj : Primrec j) :
      PrimrecPred (fun z =>
        let v := (substitute (r z))^[m z] [0]
        let u := (substitute (r z))^[k z] [1]
        j z+1 ≤ v.length ∧ j z+1 ≤ u.length ∧
        v.take (j z+1) = (u.reverse.take (j z+1)).reverse ∧
          ∀ a ∈ v.take (j z+1), ∀ n < A (r z), ((substitute (r z))^[n] [a]).length ≤ K (r z)) := by
    have it : Primrec₂ (fun z w => substitute (r z) w) :=
      prim_substitute.comp (hr.comp Primrec.fst) Primrec.snd
    have v := Primrec.nat_iterate hm (Primrec.const [0]) it
    have u := Primrec.nat_iterate hk (Primrec.const [1]) it
    have l := Primrec.succ.comp hj
    have t := Primrec.list_take.comp l v
    exact (Primrec.nat_le.comp l (Primrec.list_length.comp v)).and
      ((Primrec.nat_le.comp l (Primrec.list_length.comp u)).and
       ((Primrec.eq.comp t
         (Primrec.list_reverse.comp (Primrec.list_take.comp l (Primrec.list_reverse.comp u)))).and
           (good.forall_mem_list.comp t hr)))
  have test : PrimrecPred (fun r : R =>
      ∃ m < C r, ∃ k < C r, ∃ j < S r*S r,
      let v := (substitute r)^[m] [0]
      let u := (substitute r)^[k] [1]
      j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse ∧
        ∀ a ∈ v.take (j+1), ∀ n < A r, ((substitute r)^[n] [a]).length ≤ K r) := by
    apply prim_ex_lt pc
    apply prim_ex_lt (pc.comp Primrec.snd)
    apply prim_ex_lt (((Primrec.nat_mul.comp ps ps).comp Primrec.snd).comp Primrec.snd)
    exact body (Z:=ℕ × ℕ × ℕ × R) (fun z => z.2.2.2) (fun z => z.2.2.1)
      (fun z => z.2.1) Prod.fst ((Primrec.snd.comp Primrec.snd).comp Primrec.snd)
      ((Primrec.fst.comp Primrec.snd).comp Primrec.snd) (Primrec.fst.comp Primrec.snd) Primrec.fst
  apply ((prim_valid₂ id Primrec.id).and test).of_eq
  intro r
  exact and_congr_right fun h => (quiet_iff r h.1 h.2).symm
end WordCuts

namespace OMA.R_mo_250290_R2
open OMA.S_mo_250290 WordCuts WordCuts.Truncation

/-- Bound how often growing letters occur, counting repetitions. -/
def H1 : Prop :=
  ∃ F : List (List ℕ) → ℕ, Computable F ∧
    ∀ r : List (List ℕ), 2 ≤ r.length → (∀ v ∈ r, ∀ i ∈ v, i < r.length) →
    let N := r.length
    let T := 2^(N*N)
    let M := (r.flatten.length+1)^(N+T)
    ¬ (∃ p, 0 < p ∧ p ≤ T ∧ ∃ b, 0 < b ∧ b ≤ M ∧
      ∀ a < N, ((substitute r)^[N+p] [a]).length =
        ((substitute r)^[N] [a]).length * b) →
    let G := fun c : ℕ => ∀ B : ℕ, ∃ n : ℕ, B < ((substitute r)^[n] [c]).length
    G 0 → G 1 →
    ∀ m k, ∀ w : List ℕ, w ≠ [] → w.IsPrefix ((substitute r)^[m] [0]) →
      w.IsSuffix ((substitute r)^[k] [1]) →
      (∀ i j, ∀ u : List ℕ, u≠[] → u.IsPrefix ((substitute r)^[i] [0]) →
       u.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ u.length) →
      (∃ c ∈ w, G c) →
      ∀ (_inst : DecidablePred G), (w.filter G).length ≤ F r

/-- Bound a contiguous stretch of bounded letters, including either end. -/
def H2 : Prop :=
  ∃ F : List (List ℕ) → ℕ, Computable F ∧
    ∀ r : List (List ℕ), 2 ≤ r.length → (∀ v ∈ r, ∀ i ∈ v, i < r.length) →
    let N := r.length
    let T := 2^(N*N)
    let M := (r.flatten.length+1)^(N+T)
    ¬ (∃ p, 0 < p ∧ p ≤ T ∧ ∃ b, 0 < b ∧ b ≤ M ∧
      ∀ a < N, ((substitute r)^[N+p] [a]).length =
        ((substitute r)^[N] [a]).length * b) →
    let G := fun c : ℕ => ∀ B : ℕ, ∃ n : ℕ, B < ((substitute r)^[n] [c]).length
    G 0 → G 1 →
    ∀ m k, ∀ w : List ℕ, w ≠ [] → w.IsPrefix ((substitute r)^[m] [0]) →
      w.IsSuffix ((substitute r)^[k] [1]) →
      (∀ i j, ∀ u : List ℕ, u≠[] → u.IsPrefix ((substitute r)^[i] [0]) →
       u.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ u.length) →
      (∃ c ∈ w, G c) →
      ∀ x y z : List ℕ, w = x++y++z → (∀ c ∈ y, ¬G c) → y.length ≤ F r

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_250290.main := by
  classical
  rintro ⟨A,hA,number⟩ ⟨D,hD,run⟩
  let R := List (List ℕ)
  let N := fun r : R => r.length
  let B := fun r : R => r.flatten.length+1
  let T := fun r => 2^(N r*N r)
  let M := fun r => B r^(N r + T r)
  let L := fun r => B r * B r^(N r + N r)
  let S := fun r => N r * (((N r+1)^L r)^N r * (L r+1))
  let H := fun r => M r * M r^(4^((N r*M r)*(N r*M r)))
  let F := fun r => H r + S r*S r + (A r+1)*(D r+1)
  have cf : Computable F := by
    have pn : Primrec N := Primrec.list_length
    have pb : Primrec B := Primrec.succ.comp (Primrec.list_length.comp Primrec.list_flatten)
    have pt : Primrec T := prim_power.comp (Primrec.const 2) (Primrec.nat_mul.comp pn pn)
    have pm : Primrec M := prim_power.comp pb (Primrec.nat_add.comp pn pt)
    have pl : Primrec L := Primrec.nat_mul.comp pb (prim_power.comp pb (Primrec.nat_add.comp pn pn))
    have ps : Primrec S := Primrec.nat_mul.comp pn (Primrec.nat_mul.comp
      (prim_power.comp (prim_power.comp (Primrec.succ.comp pn) pl) pn) (Primrec.succ.comp pl))
    have pnm := Primrec.nat_mul.comp pn pm
    have ph : Primrec H := Primrec.nat_mul.comp pm (prim_power.comp pm
      (prim_power.comp (Primrec.const 4) (Primrec.nat_mul.comp pnm pnm)))
    exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.comp ph (Primrec.nat_mul.comp ps ps)).to_comp
      (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp hA) (Primrec.succ.to_comp.comp hD))
  apply decide_of_bound F cf
  intro r h
  obtain ⟨m,k,w,ne,px,sy,least⟩ := shortest r h
  refine ⟨m,k,w,ne,?_,px,sy⟩
  have size := h.1
  have closed := h.2.1
  have pay : H r ≤ F r := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have pay2 : S r*S r ≤ F r := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have pay3 : (A r+1)*(D r+1) ≤ F r := Nat.le_add_left _ _
  by_cases cert : ∃ p, 0 < p ∧ p ≤ T r ∧ ∃ b, 0 < b ∧ b ≤ M r ∧
      ∀ a < r.length, ((substitute r)^[r.length+p] [a]).length =
        ((substitute r)^[r.length] [a]).length * b
  · exact (scalar_cap r size (T r) cert ne px sy least).trans pay
  let G := fun c : ℕ => ∀ d : ℕ, ∃ n : ℕ, d < ((substitute r)^[n] [c]).length
  have un (c : ℕ) (gc : ¬G c) : ∃ d, ∀ n, ((substitute r)^[n] [c]).length ≤ d := by
    dsimp [G] at gc
    push Not at gc
    exact gc
  have small : (r.flatten.length+1)^(r.length+r.length) ≤ F r := by
    have lim : N r ≤ T r := by
      have big : N r ≤ N r * N r := Nat.le_mul_of_pos_right _ (by dsimp [N]; omega)
      exact big.trans (Nat.lt_two_pow_self).le
    have le : (r.flatten.length+1)^(r.length+r.length) ≤ M r :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left lim _)
    have hm : 0 < M r := pow_pos (Nat.succ_pos _) _
    exact le.trans ((Nat.le_mul_of_pos_right _ (pow_pos hm _)).trans pay)
  by_cases g0 : G 0
  swap
  · exact px.length_le.trans ((bounded r size closed (by omega) (un 0 g0) m).trans small)
  by_cases g1 : G 1
  swap
  · exact sy.length_le.trans ((bounded r size closed (by omega) (un 1 g1) k).trans small)
  by_cases c : ∃ a ∈ w, G a
  · have na := number r size closed cert g0 g1 m k w ne px sy least c (inferInstanceAs (DecidablePred G))
    have rd := run r size closed cert g0 g1 m k w ne px sy least c
    exact (assemble G _ w rd).trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ na)).trans pay3)
  exact (bounded_word r size closed px sy (fun x hx => un x (fun gx => c ⟨x,hx,gx⟩)) (fun i j u nu p s _ => least i j u nu p s)).trans pay2
end OMA.R_mo_250290_R2
