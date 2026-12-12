import OMAReductions.R_mo_464686_R1_H2_R1
import Mathlib

/-! Route a cubic bipartite precoloring through three fixed lists of optional
transpositions. Each wire corresponds to a cell, including unused cells.
The three lists permute free cells inside left vertices, occupied cells inside
right vertices, and finally all slots of each destination color. The last list
removes token identities within colors, leaving a single full target.
Credit: @koganei for the routing construction and correctness proofs. Finite
machine combinators are adapted from @jonradoff and Google DeepMind PaperLib.
-/

section
/-!
Generic finite-stack and polynomial-time combinators reused from @jonradoff’s
MO 156324 development, Git blob 724300db3f54f2828fe3ad8960f5034375f26ef2,
and Google DeepMind formal-papers PaperLib, commit e40841e338, Apache-2.0.
This excerpt keeps arithmetic, bounded iteration, word builders and alphabet
restriction. No source hardness or instance-specific theorem is assumed.
-/
section PLM32

section

namespace Polynomial

theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

@[simp]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

@[simp]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

@[simp]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, List.reverse_reverse]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := CompK h₁.tm.K h₂.tm.K
  let Γ' := compΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.length_output_le a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.monotone_eval_nat hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := ProdK h₁.tm.K h₂.tm.K
  let Γ' := prodΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  let B₁ := h₁.outputBoundPoly
  let B₂ := h₂.outputBoundPoly
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [encodeProdList_apply]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans
      (exists_iterate_trans
        (exists_iterate_trans
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans
                (exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.length_output_le a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.length_output_le a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInPolyTime ea eb f₁) (hf₂ : ComputableInPolyTime ea ec f₂) :
    ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

section PLM35

section

namespace Computability

open Turing

def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

@[simp]
lemma inNP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

def PolyTimeManyOneReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp]
lemma polyTimeManyOneReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    PolyTimeManyOneReducible ea eb L₁ L₂ ↔
      ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

noncomputable def unaryBoolComputableInPolyTime (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def notComputableInPolyTime :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  unaryBoolComputableInPolyTime Bool.not

abbrev binBoolΓ : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def binaryBoolComputableInPolyTime (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := binBoolΓ, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (cfg_ext rfl rfl fun k ↦ by
          simp only [encodeProdList_apply, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  binaryBoolComputableInPolyTime Bool.and

noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  binaryBoolComputableInPolyTime Bool.or

def unaryUnit_PL35 (n : ℕ) : List Unit := List.replicate n ()

noncomputable def lengthUnaryComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ (ea a).length) := by
  let M := filterMapListComputableInPolyTime αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = unaryUnit_PL35 (ea a).length := by
    dsimp only [unaryUnit_PL35]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def addUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 + p.2) :=
  let M := lengthUnaryComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [unaryUnit_PL35] using M.outputsFun (m, n) }

abbrev mulΓ : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def mulProg : Fin 5 → TM2.Stmt mulΓ (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def mulCfg (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg mulΓ (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def mulUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := mulΓ, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := mulProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)
    let instΓ0 : Fintype (mulΓ 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (unaryUnit_PL35 (m * n)) =
        unaryUnit_PL35 (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) u a b 0 0)) =
          some (mulCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 2) [] a b c out)) =
          some (mulCfg (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 3) [] a b c out)) =
          some (mulCfg (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 1) [] a b 0 out)) =
          some (mulCfg (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step mulProg (mulCfg (some 1) [] (a + 1) b 0 out) =
            some (mulCfg (some 2) [] a b 0 out) :=
          congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases exists_iterate_step hstep0 (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 4) [] 0 b 0 out)) =
          some (mulCfg none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ (ih out)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) L 0 0 0 0)) =
          some (mulCfg none [] 0 0 0 (m * n)) := by
      rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, unaryUnit_PL35]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 5) _ _ 0 4 mulΓ instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none mulProg (L : List (mulΓ 0))
        (List.replicate (m * n) () : List (mulΓ 4))
        ((L.length + 2) * (2 * L.length + 4))
        (mulCfg (some 0) L 0 0 0 0) (mulCfg none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

noncomputable def evalMonomialUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit_PL35 c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := evalMonomialUnary ea c n
    let hmul := (h.prodMk (lengthUnaryComputableInPolyTime ea)).comp mulUnaryComputableInPolyTime
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }

noncomputable def evalPartialPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea unaryUnit_PL35
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit_PL35 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := evalPartialPolyUnary ea q d
    let h₂ := evalMonomialUnary ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp addUnaryComputableInPolyTime
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }

noncomputable def evalPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ q.eval (ea a).length) :=
  let h := evalPartialPolyUnary ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

abbrev cmpΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def cmpProg : Fin 4 → TM2.Stmt cmpΓ (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def cmpCfg (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg cmpΓ (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def unaryLeCompareComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := cmpΓ, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := cmpProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)
    let instΓ0 : Fintype (cmpΓ 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) u a b [])) =
          some (cmpCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 2) [] 0 b [])) =
          some (cmpCfg none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 3) [] a 0 [])) =
          some (cmpCfg none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 1) [] a b [])) =
          some (cmpCfg none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine exists_iterate_step ?_ (hclearT b)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) 0 []) =
              some (cmpCfg (some 3) [] a 0 []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) (b + 1) []) =
              some (cmpCfg (some 1) [] a b []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) L 0 0 [])) =
          some (cmpCfg none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases exists_iterate_trans hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, unaryUnit_PL35]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 4) _ _ 0 3 cmpΓ instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none cmpProg (L : List (cmpΓ 0))
        ([decide (w.length ≤ B)] : List (cmpΓ 3))
        (2 * L.length + 3)
        (cmpCfg (some 0) L 0 0 []) (cmpCfg none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

theorem PolyTimeManyOneReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    PolyTimeManyOneReducible ea ea L L :=
  ⟨id, computableInPolyTime_id ea, fun _ ↦ Iff.rfl⟩

theorem PolyTimeManyOneReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂₃ : PolyTimeManyOneReducible eb ec L₂ L₃) :
    PolyTimeManyOneReducible ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def unaryUnit (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma length_unaryUnit (n : ℕ) : (unaryUnit n).length = n := by simp [unaryUnit]

@[simp] lemma unaryUnit_zero : unaryUnit 0 = [] := by rfl

@[simp] lemma unaryUnit_succ (n : ℕ) : unaryUnit (n + 1) = () :: unaryUnit n := by rfl

def iterUnary {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), iterUnary step init x k)

@[simp] lemma iterUnary_zero {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : iterUnary step init x 0 = init x := by rfl

@[simp] lemma iterUnary_succ {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary step init x (k + 1) = step ((x, k), iterUnary step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

lemma stepTrans {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  exists_iterate_step h ht

abbrev selectΓ (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def pickBranch {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pickBranch s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pickBranch s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => transferStmt 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def selectCfg (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def selectListComputableInPolyTime (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (encodeProdList encodeBool (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := selectΓ βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (sampleOpt βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := sampleOpt βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : encodeProdList encodeBool (encodeProdList id id) (b, (y₁, y₂)) = L := by
      simp [encodeProdList_apply, encodeBool, L, rest]
    have hstep0 : TM2.step prog (selectCfg βΓ (some 0) false L [] []) =
        some (selectCfg βΓ (some 1) b rest [] []) :=
      congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pickBranch b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        pickBranch, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 0) false L [] [])) =
          some (selectCfg βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := sampleOpt_isSome x
            rw [show sampleOpt βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) fl u [] [])) =
              some (selectCfg βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine stepOne ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine stepTrans (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases exists_iterate_step hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) b u acc [])) =
              some (selectCfg βΓ (some 2) false []
                ((u.filterMap (pickBranch b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine stepOne ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : pickBranch b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine stepTrans (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine stepTrans (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (selectΓ βΓ k) := fun _ ↦ []
        rw [show selectCfg βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt sampleOpt_isSome rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            selectCfg βΓ none false [] [] (if b then y₁ else y₂)
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases exists_iterate_step hstep0 (exists_iterate_trans h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (pickBranch b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (selectΓ βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (selectΓ βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (selectCfg βΓ (some 0) false L [] [])
      (selectCfg βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def mkBoolTM2 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def headDBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def headDBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  mkBoolTM2 false headDBoolProg 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step headDBoolProg))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step headDBoolProg (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases exists_iterate_step h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def revBoolProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => transferStmt false true id id id none () none (some false)

noncomputable def reverseBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  mkBoolTM2 () revBoolProg 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := exists_iterate_transferStmt revBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def revTailBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => transferStmt false true id id id none true none (some false)

noncomputable def revTailBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  mkBoolTM2 false revTailBoolProg 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step revTailBoolProg ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := exists_iterate_transferStmt revTailBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases exists_iterate_step h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev IterK (K : Type) := K ⊕ Fin 8

abbrev IterΛ (Λ : Type) := Λ ⊕ Fin 11

abbrev iterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : IterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev IterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def iterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : IterK K, List (iterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def iterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (IterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), iterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def iterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    IterΛ Λ → TM2.Stmt (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀))
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma iterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (IterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact stepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact exists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma iterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (iterCfg k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact stepTrans (ih (inA.symm (.inr b) :: acc)) (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
      | .inr j => by fin_cases j <;> rfl))

lemma iterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact stepTrans hrec (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact stepTrans (ih (i + 1)) (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact stepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma iterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (a :: xr)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma iterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine stepTrans (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)

lemma iterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (IterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, iterProg, iterCfg, iterStk, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (b :: acc)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases exists_iterate_trans (exists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma iterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hp2 := iterProg_push_state k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := iterProg_dup_idx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := iterProg_rest_idx k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := iterProg_dup_x k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := iterProg_rest_x k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases exists_iterate_step hs1 (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
    (exists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def iterCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ encodeProdList (encodeProdList ea Computability.unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := iterProg k₀ k₁ main v₀ pm αΓ inA outA (sampleOpt αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := IterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := iterΓ Mstep.tm.Γ αΓ,
              Λ := IterΛ Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea Computability.unaryUnit)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := iterProg_split k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ) W [] 0 [] sampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := iterProg_prep_step k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      sampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, Computability.unaryUnit, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (iterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ iterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show iterCfg k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, initM, initList, iterCfg, iterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, iterStk]
            · rw [Function.update_of_ne (a := (Sum.inl j' : IterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, iterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ iterΓ Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        iterCfg k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, haltM, haltList, iterCfg, iterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := iterProg_collect_out k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases exists_iterate_trans (exists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea Computability.unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, Computability.length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases exists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := iterProg_cleanup k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    rcases exists_iterate_trans (exists_iterate_trans hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (iterΓ Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (iterUnary step init x B) =
      iterUnary step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @outputsInTimeOfExists (IterK Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (iterΓ Mstep.tm.Γ αΓ) instΓ0 (IterΛ Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (iterUnary step init x B) (pTime.eval W.length)
    (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma pfst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

theorem ComputableInPolyTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : ComputableInPolyTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolyTime ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem ComputableInPolyTime.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem computableInPolyTime_filterMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.filterMapListComputableInPolyTime αΓ βΓ p⟩

theorem computableInPolyTime_map {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (computableInPolyTime_filterMap (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem ComputableInPolyTime.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.notComputableInPolyTime⟩

theorem ComputableInPolyTime.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.andComputableInPolyTime⟩

theorem ComputableInPolyTime.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.orComputableInPolyTime⟩

theorem ComputableInPolyTime.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases computableInPolyTime_iff.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.selectListComputableInPolyTime βΓ
  let Msel : Turing.TM2ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact computableInPolyTime_iff.mpr ⟨Mp.comp Msel⟩

theorem computableInPolyTime_length {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.lengthUnaryComputableInPolyTime ea⟩

theorem computableInPolyTime_add_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 + p.2) :=
  ⟨Turing.addUnaryComputableInPolyTime⟩

theorem computableInPolyTime_mul_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 * p.2) :=
  ⟨Turing.mulUnaryComputableInPolyTime⟩

theorem computableInPolyTime_succ_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.succ :=
  (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL36 1)).comp
    computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

theorem computableInPolyTime_evalPoly_unary {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : ComputableInPolyTime ea unaryUnit (fun x ↦ q.eval (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.evalPolyUnary ea q⟩

lemma replicate_const (b : Bool) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (computableInPolyTime_map (fun _ : Unit ↦ b)).reencode fun n ↦ by simp [unaryUnit]

theorem computableInPolyTime_le_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((pfst_PL36.comp (replicate_const true)).prodMk psnd_PL36).comp
    ⟨Turing.unaryLeCompareComputableInPolyTime⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem computableInPolyTime_lt_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst_PL36.comp computableInPolyTime_succ_unary).prodMk psnd_PL36).comp
    computableInPolyTime_le_unary).of_eq fun ⟨_, _⟩ ↦ rfl

theorem computableInPolyTime_eq_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_unary.and
    ((psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_le_unary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem computableInPolyTime_list_encodeBool_to_list :
    ComputableInPolyTime encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

theorem computableInPolyTime_list_append :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, Function.comp_def]

theorem computableInPolyTime_list_cons :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, encodeBool, Function.comp_def]

theorem computableInPolyTime_list_headD :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.headDBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_reverse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.reverseBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_tail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.revTailBoolComputableInPolyTime⟩
  exact (hrt.comp computableInPolyTime_list_reverse).of_eq fun L ↦ by simp

theorem computableInPolyTime_list_replicate :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBool) (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1 p.2) :=
  (ComputableInPolyTime.ite psnd_PL36 (pfst_PL36.comp (replicate_const true))
    (pfst_PL36.comp (replicate_const false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem ComputableInPolyTime.iterate_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases computableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : ComputableInPolyTime ea ea' id := by
    rcases computableInPolyTime_iff.mp
      (((computableInPolyTime_id ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact computableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.iterCoreComputableInPolyTime bound init Mstep S hS⟩

theorem ComputableInPolyTime.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) (step := step)
    (((psnd_PL36.comp computableInPolyTime_list_headD).or (pfst_PL36.comp hP)).comp
      computableInPolyTime_list_encodeBool_to_list)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem ComputableInPolyTime.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem ComputableInPolyTime.count_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterUnary_succ]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (ComputableInPolyTime.ite (pfst_PL36.comp hP)
      (((pconst_PL36 true).prodMk psnd_PL36).comp computableInPolyTime_list_cons) psnd_PL36) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [length_unaryUnit] using hB x))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem ComputableInPolyTime.build_bool_list {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (((pfst_PL36.comp hf).prodMk psnd_PL36).comp computableInPolyTime_list_cons) B fun x j hj ↦ by
    rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
    exact hj.trans (by simpa [length_unaryUnit] using hB x)
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]

theorem ComputableInPolyTime.build_flatMap_bool {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      rw [Nat.add_one_mul]; omega
  exact (hbound.iterate_unary (pconst_PL36 []) (step := step)
    ((psnd_PL36.prodMk (pfst_PL36.comp hf)).comp computableInPolyTime_list_append) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_mul]
      exact (hlen x j hj).trans (Nat.mul_le_mul_right _
        (hj.trans (by simpa [length_unaryUnit] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

theorem computableInPolyTime_sub_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := psnd_PL36.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst_PL36.comp (replicate_const true)) (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem computableInPolyTime_list_getD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := psnd_PL36.iterate_unary (ea := enc) (step := step) pfst_PL36
    (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]; omega
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

theorem computableInPolyTime_div_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst_PL36.comp pfst_PL36
  have hb : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst_PL36.comp psnd_PL36
  have hpos : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((pconst_PL36 0).prodMk hb).comp computableInPolyTime_lt_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((psnd_PL36.comp computableInPolyTime_succ_unary).prodMk hb).comp
      computableInPolyTime_mul_unary).prodMk ha).comp computableInPolyTime_le_unary
  refine (pfst_PL36.count_lt (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact count_range_lt_eq a (a / b) (Nat.div_le_self a b)

theorem computableInPolyTime_mod_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 % p.2) :=
  ((pfst_PL36.prodMk ((psnd_PL36.prodMk computableInPolyTime_div_unary).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

end Computability

end

end PLM36

section PLM56

section

open Computability

namespace PaperLib.Computability

theorem polyTime_list_append {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

theorem polyTime_list_replicate {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp computableInPolyTime_list_replicate

end PaperLib.Computability

end

end PLM56

namespace TM2Fin

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushSig : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSig q
  | .peek _ _ q => pushSig q
  | .pop _ _ q => pushSig q
  | .load _ q => pushSig q
  | .branch _ q₁ q₂ => pushSig q₁ ∪ pushSig q₂
  | .goto _ => ∅
  | .halt => ∅

theorem pushSig_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSig q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

abbrev RΓ (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

def trStmt (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ pushSig q, P s.1 s.2) → TM2.Stmt (RΓ P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (trStmt P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .load a q, h => .load a (trStmt P q h)
  | .branch c q₁ q₂, h => .branch c (trStmt P q₁ (fun s hs => h s (Or.inl hs)))
      (trStmt P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

def projCfg (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (RΓ P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem projCfg_injective (P : ∀ k, Γ k → Prop) : Function.Injective (projCfg (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [projCfg, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

theorem stepAux_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ pushSig q, P s.1 s.2) (v : σ) (S : ∀ k, List (RΓ P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      projCfg P (TM2.stepAux (trStmt P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [← ih]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map, ← ih h _ (Function.update S k (S k).tail)]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, trStmt]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, trStmt]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

theorem step_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (c : TM2.Cfg (RΓ P) Λ σ) :
    TM2.step m (projCfg P c) = (TM2.step (fun l => trStmt P (m l) (hm l)) c).map (projCfg P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, projCfg, Option.map_some]
    exact congrArg some (stepAux_tr P (m l) (hm l) v S)

theorem iterate_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (RΓ P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n] (some c)).map (projCfg P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step m))^[n] (TM2.step m (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n]
        (TM2.step (fun l => trStmt P (m l) (hm l)) c)).map (projCfg P)
    rw [step_tr P m hm c]
    rcases TM2.step (fun l => trStmt P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · exact ih c'

end Restrict

def reach (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, pushSig (tm.m l)

theorem reach_push (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ pushSig (tm.m l), reach tm s.1 s.2 :=
  fun _ hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

noncomputable abbrev restrictTM (tm : FinTM2) : FinTM2 :=
  let := tm.kDecidableEq
  letI := tm.kFin
  let := tm.ΛFin
  let := tm.σFin
  letI : Fintype (RΓ (reach tm) tm.k₀) := by let := tm.Γk₀Fin; exact Fintype.ofFinite _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := RΓ (reach tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => trStmt (reach tm) (tm.m l) (reach_push tm l) }

theorem restrictTM_finite (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((restrictTM tm).Γ k) := by
  let := tm.σFin
  let := tm.ΛFin
  change Finite {x : tm.Γ k // reach tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    let := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, pushSig (tm.m l)).Finite := Set.finite_iUnion fun l => pushSig_finite _
  have : Finite (⋃ l, pushSig (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // reach tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, pushSig (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, pushSig (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

theorem projCfg_initList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₀)) :
    projCfg (reach tm) (initList (restrictTM tm) L) = initList tm (L.map Subtype.val) := by
  let := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem projCfg_haltList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₁)) :
    projCfg (reach tm) (haltList (restrictTM tm) L) = haltList tm (L.map Subtype.val) := by
  let := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem finitize {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  have : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (restrictTM tm).Γ (restrictTM tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (restrictTM tm).Γ (restrictTM tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨restrictTM tm, inA, outA⟩, M.time, fun a => ?_⟩, restrictTM_finite tm⟩
  have hM := M.outputsFun a
  have hin : (List.map inA.invFun (ea a)).map Subtype.val = List.map M.inputAlphabet.invFun (ea a) := by
    simp only [List.map_map]; rfl
  have hout : (List.map outA.invFun (eb (f a))).map Subtype.val =
      List.map M.outputAlphabet.invFun (eb (f a)) := by
    simp only [List.map_map]; rfl
  let := tm.kDecidableEq
  have hiter := iterate_tr (reach tm) tm.m (reach_push tm) hM.steps (initList (restrictTM tm) (List.map inA.invFun (ea a)))
  rw [projCfg_initList, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => trStmt (reach tm) (tm.m l) (reach_push tm l))))^[hM.steps]
    (some (initList (restrictTM tm) (List.map inA.invFun (ea a)))) =
    some (haltList (restrictTM tm) (List.map outA.invFun (eb (f a))))
  have hh : Option.map (haltList tm) (some (List.map M.outputAlphabet.invFun (eb (f a)))) =
      Option.map (projCfg (reach tm)) (some (haltList (restrictTM tm) (List.map outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (projCfg (reach tm) (haltList (restrictTM tm) _))
    rw [projCfg_haltList, hout]
    rfl
  exact Option.map_injective (projCfg_injective (reach tm)) (hev.trans hh)

end TM2Fin

namespace P156

open Computability Turing

section Comb

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem qfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

theorem qsnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

theorem qconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ => b) := computableInPolyTime_const ea eb b

theorem qadd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

theorem qmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

theorem qsub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

theorem qdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

theorem qmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

theorem qle {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

theorem qlt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

theorem qeq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

end Comb

section Leq

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

end Leq

end P156
end

section
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686
open P156
open PaperLib.Computability (polyTime_list_append polyTime_list_replicate)

abbrev Bin {D A : Type} (e : D → List A) (f : D → Word) :=
  ComputableInPolyTime e (id : Word → Word) f
abbrev U {D A : Type} (e : D → List A) (f : D → ℕ) := ComputableInPolyTime e unaryUnit f
abbrev B {D A : Type} (e : D → List A) (f : D → Bool) := ComputableInPolyTime e encodeBool f
abbrev withIndex {D A : Type} (e : D → List A) := encodeProdList e unaryUnit

variable {D A : Type} {e : D → List A}
theorem sizeOfWord {w : D → Word} (W : Bin e w) : U e (fun d => (w d).length) :=
  W.comp (computableInPolyTime_length (id : Word → Word))
theorem atBit {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    B e (fun d => (w d).getD (i d) false) := (W.prodMk I).comp computableInPolyTime_list_getD
theorem bitWord {b : D → Bool} (h : B e b) : Bin e (fun x => [b x]) :=
  h.comp computableInPolyTime_list_encodeBool_to_list

def halve (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => halve n k / 2

theorem halve_le (n j : ℕ) : halve n j ≤ n := by
  induction j with
  | zero => rfl
  | succ k ih => exact (Nat.div_le_self _ 2).trans ih

theorem halve_shift (n j : ℕ) : halve n (j+1)=halve (n/2) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (·/2) ih

variable [Finite A]

theorem quotient {v k : D → ℕ} (V : U e v) (K : U e k) : U e (fun d => halve (v d) (k d)) := by
  let init := fun d => List.replicate (v d) true
  let step := fun p : (D × ℕ) × Word => List.replicate (p.2.length/2) true
  have inv (d : D) (j : ℕ) : iterUnary step init d j = List.replicate (halve (v d) j) true := by
    induction j with
    | zero => rfl
    | succ j ih => simp [iterUnary_succ,step,ih,halve]
  obtain ⟨p,hp⟩ := V.exists_output_length_poly
  have st : Bin (encodeProdList (withIndex e) (id : Word → Word)) step :=
    polyTime_list_replicate (qdiv (sizeOfWord qsnd) (qconst 2)) (qconst true)
  have iter := K.iterate_unary (init:=init) (polyTime_list_replicate V (qconst true)) st p (fun d j _ => by
    rw [inv,List.length_replicate]; exact (halve_le _ _).trans (by simpa using hp d))
  exact (sizeOfWord iter).of_eq (fun d => by simp [inv])

def digit (n : ℕ) : Word := if n=0 then [] else [decide (n%2=1)]

theorem digits (n fuel : ℕ) (bound : n≤fuel) :
    (List.range fuel).flatMap (fun j => digit (halve n j))=n.bits := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change digit n++(List.range k).flatMap (fun j => digit (halve n (j+1)))=n.bits
    simp only [halve_shift]
    rw [ih _ (by omega)]
    by_cases z:n=0
    · subst n; rfl
    by_cases odd:n%2=1
    · rw [show n.bits=(2*(n/2)+1).bits from congrArg Nat.bits (by omega : n=2*(n/2)+1), Nat.bit1_bits]
      simp [digit,z,odd]
    · rw [show n.bits=(2*(n/2)).bits from congrArg Nat.bits (by omega : n=2*(n/2)),Nat.bit0_bits _ (by omega)]
      simp [digit,z,odd]

theorem positiveBits (v : PosNum) : Computability.encodePosNum v=(v : ℕ).bits := by
  induction v with
  | one => rfl
  | bit0 v ih =>
    change false :: Computability.encodePosNum v=(↑v+↑v : ℕ).bits
    rw [←two_mul,Nat.bit0_bits _ (Nat.ne_of_gt (PosNum.to_nat_pos _)),ih]
  | bit1 v ih =>
    change true :: Computability.encodePosNum v=(↑v+↑v+1 : ℕ).bits
    rw [←two_mul,Nat.bit1_bits,ih]

theorem natBits (n : ℕ) : Computability.encodeNat n=n.bits := by
  generalize h : (n : Num)=v
  have cast : (v : ℕ)=n := by rw [←h,Num.to_of_nat]
  unfold Computability.encodeNat
  rw [h,←cast]
  cases v with
  | zero => rfl
  | pos v => exact positiveBits v

theorem binary {v : D → ℕ} (V : U e v) : Bin e (fun d => Computability.encodeNat (v d)) := by
  let divs := quotient (qfst.comp V) (qsnd (ea:=e) (eb:=unaryUnit))
  have hDigit : Bin (withIndex e) (fun p : D × ℕ => digit (halve (v p.1) p.2)) :=
    ((qeq divs (qconst 0)).ite (qconst []) (bitWord (qeq (qmod divs (qconst 2)) (qconst 1)))).of_eq (by intro p; simp [digit])
  exact (V.build_flatMap_bool hDigit).of_eq (fun d => (digits (v d) (v d) le_rfl).trans (natBits (v d)).symm)

end OrderedSwaps.Cost
end

section
namespace OrderedSwaps.Frames
open OMA.S_mo_464686

def complete (w : Word) (j : ℕ) := (List.range (j+1)).all (fun i => w.getD (2*i) false)
def width (w : Word) := ((List.range w.length).filter (complete w)).length
def first (w : Word) := (List.range (width w)).map (fun i => w.getD (2*i+1) false)
def rest (w : Word) := w.drop (2*width w+1)

theorem bodyLen (w : Word) : (delimit w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (delimit w).length+1+1=2*(w.length+1)+1
    omega

theorem flag (w r : Word) (j : ℕ) (h : j ≤ w.length) :
    (delimit w++r).getD (2*j) false = decide (j<w.length) := by
  induction w generalizing j with
  | nil =>
    obtain rfl : j=0 := by simpa using h
    rfl
  | cons b w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)=2*j+2 by omega]
      change (delimit w++r).getD (2*j) false=decide (j+1<w.length+1)
      simpa using ih j (by simpa using h)

theorem value (w r : Word) (j : ℕ) (h : j < w.length) :
    (delimit w++r).getD (2*j+1) false=w.getD j false := by
  induction w generalizing j with
  | nil => simp at h
  | cons b w ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega]
      exact ih j (by simpa using h)

theorem complete_correct (w r : Word) (j : ℕ) : complete (delimit w++r) j=decide (j<w.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [complete,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    by_contra hn
    have z := h w.length (by omega)
    rw [flag w r w.length le_rfl] at z
    simp at z
  · intro h i hi
    rw [flag w r i (by omega)]
    exact decide_eq_true (by omega)

theorem count_initial (n k : ℕ) (le : k≤n) :
    ((List.range n).filter (fun i => decide (i<k))).length=k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    rfl
  | succ n ih =>
    by_cases p:k≤n
    · simp [List.range_succ,show ¬n<k by omega,ih k p]
    · obtain rfl : k=n+1 := by omega
      rw [List.filter_eq_self.mpr (by intro i hi; simpa using List.mem_range.mp hi),List.length_range]

@[simp] theorem width_correct (w r : Word) : width (delimit w++r)=w.length := by
  unfold width
  rw [show complete (delimit w++r)=(fun j => decide (j<w.length)) from funext (complete_correct w r)]
  apply count_initial
  rw [List.length_append,bodyLen]; omega

@[simp] theorem first_correct (w r : Word) : first (delimit w++r)=w := by
  apply List.ext_getElem
  · simp [first]
  · intro j h _
    simp only [first,width_correct,List.getElem_map,List.getElem_range]
    rw [value w r j (by simpa [first] using h),List.getD_eq_getElem?_getD]
    simp_all

@[simp] theorem rest_correct (w r : Word) : rest (delimit w++r)=r := by
  simp only [rest,width_correct,←bodyLen w,List.drop_left]

def after (w : Word) : ℕ → Word
  | 0 => w
  | j+1 => rest (after w j)

theorem after_shift (w : Word) (j : ℕ) : after w (j+1)=after (rest w) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg rest ih

theorem after_size (w : Word) (j : ℕ) : (after w j).length ≤ w.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((after w j).drop _).length≤w.length
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans ih

def records (ws : List Word) := ws.flatMap delimit

theorem after_records (ws : List Word) (j : ℕ) : after (records ws) j=records (ws.drop j) := by
  induction j generalizing ws with
  | zero => simp [after]
  | succ j ih =>
    rw [after_shift]
    cases ws with
    | nil => simpa [records,rest,after] using ih []
    | cons w ws =>
      change after (rest (delimit w++records ws)) j=records (ws.drop j)
      rw [rest_correct,ih]

def fields (w : Word) := ((List.range w.length).filter (fun j => !(after w j).isEmpty)).length
def field (w : Word) (j : ℕ) := first (after w j)

theorem records_empty (ws : List Word) : (records ws).isEmpty=ws.isEmpty := by
  cases ws with
  | nil => rfl
  | cons w ws => cases w <;> rfl

theorem records_size (ws : List Word) : ws.length≤(records ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ws.length+1≤(delimit w++records ws).length
    rw [List.length_append,bodyLen]; omega

@[simp] theorem fields_correct (ws : List Word) : fields (records ws)=ws.length := by
  unfold fields
  simp only [after_records,records_empty]
  have f : (fun j => !(ws.drop j).isEmpty) = (fun j => decide (j<ws.length)) := by
    funext j
    cases h:ws.drop j with
    | nil =>
      have eq := congrArg List.length h
      simp only [List.length_drop,List.length_nil] at eq
      simp [show ¬j<ws.length by omega]
    | cons a l =>
      have eq := congrArg List.length h
      simp only [List.length_drop,List.length_cons] at eq
      simp [show j<ws.length by omega]
  rw [f]
  exact count_initial _ _ (records_size ws)

@[simp] theorem field_correct (ws : List Word) (j : ℕ) :
    field (records ws) j=ws[j]?.getD [] := by
  rw [field,after_records]
  cases h:ws.drop j with
  | nil =>
    have h' := congrArg List.head? h
    change []=ws[j]?.getD []
    simpa [List.head?_drop] using congrArg (fun v : Option Word => v.getD []) h'
  | cons w rest =>
    have h' := congrArg List.head? h
    rw [show records (w::rest)=delimit w++records rest from rfl,first_correct]
    simpa [List.head?_drop] using congrArg (fun v : Option Word => v.getD []) h'.symm

end OrderedSwaps.Frames
end

section
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686 P156 OrderedSwaps.Frames
open PaperLib.Computability (polyTime_list_append)

variable {D A : Type} [Finite A] {e : D → List A}
theorem frameWidth {w : D → Word} (W : Bin e w) : U e (fun x => width (w x)) := by
  let enc := withIndex e
  have good : B enc (fun p : D × ℕ => complete (w p.1) p.2) :=
    (qadd (qsnd (ea:=e) (eb:=unaryUnit)) (qconst 1)).forall_lt
      (atBit (qfst.comp (qfst.comp W)) (qmul (qconst 2) qsnd))
  exact (sizeOfWord W).count_lt good

theorem firstPart {w : D → Word} (W : Bin e w) : Bin e (fun x => first (w x)) :=
  (frameWidth W).build_bool_list (atBit (qfst.comp W) (qadd (qmul (qconst 2) qsnd) (qconst 1)))

theorem dropBits {w : D → Word} {k : D → ℕ} (W : Bin e w) (K : U e k) :
    Bin e (fun d => (w d).drop (k d)) := by
  apply ((qsub (sizeOfWord W) K).build_bool_list (atBit (qfst.comp W) (qadd (qfst.comp K) qsnd))).of_eq
  intro d
  apply List.ext_getElem
  · simp
  · intro j _ hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_drop,List.getD_eq_getElem?_getD]
    have h : k d+j<(w d).length := by simp only [List.length_drop] at hj; omega
    simp [h]

theorem restPart {w : D → Word} (W : Bin e w) : Bin e (fun d => rest (w d)) :=
  dropBits W (qadd (qmul (qconst 2) (frameWidth W)) (qconst 1))

theorem skipFields {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    Bin e (fun d => after (w d) (i d)) := by
  let step := fun p : (D × ℕ) × Word => rest p.2
  have st : Bin (encodeProdList (withIndex e) (id : Word → Word)) step := restPart qsnd
  have inv (d : D) (j : ℕ) : iterUnary step w d j=after (w d) j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg rest ih
  obtain ⟨p,hp⟩ := W.exists_output_length_poly
  exact (I.iterate_unary W st p (fun d j _ => by rw [inv]; exact (after_size _ _).trans (hp d))).of_eq (fun d => inv d (i d))

theorem readField {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    Bin e (fun d => field (w d) (i d)) := firstPart (skipFields W I)

theorem countFields {w : D → Word} (W : Bin e w) : U e (fun d => fields (w d)) := by
  let size := sizeOfWord (skipFields (qfst.comp W) (qsnd (ea:=e) (eb:=unaryUnit)))
  have test := qlt (qconst 0) size
  apply ((sizeOfWord W).count_lt test).of_eq
  intro d
  unfold fields
  congr 1
  apply List.filter_congr
  intro j _
  change decide (0 < (after (w d) j).length)= !(after (w d) j).isEmpty
  cases after (w d) j <;> rfl

theorem putDelimit {w : D → Word} (W : Bin e w) : Bin e (fun d => delimit (w d)) := by
  let each := polyTime_list_append (qconst [true]) (bitWord (atBit (qfst.comp W) (qsnd (ea:=e) (eb:=unaryUnit))))
  apply (polyTime_list_append ((sizeOfWord W).build_flatMap_bool each) (qconst [false])).of_eq
  intro d
  unfold delimit
  congr 1
  have indexed (v : Word) : (List.range v.length).map (fun j => v.getD j false)=v := by
    apply List.ext_getElem
    · simp
    · intro j _ hj; simp [List.getD_eq_getElem?_getD,hj]
  simpa only [List.flatMap_map,Function.comp_def,List.singleton_append] using
    congrArg (List.flatMap (fun bit : Bool => [true,bit])) (indexed (w d))

end OrderedSwaps.Cost
end

section
namespace OrderedSwaps.Blocks
variable {V G : Type} [DecidableEq V] [DecidableEq G]
abbrev Move (V : Type) := V × V

def action : List (Move V) → Equiv.Perm V
  | [] => Equiv.refl _
  | p::ps => (action ps).trans (Equiv.swap p.1 p.2)

theorem act_append (xs ys : List (Move V)) (v : V) :
    action (xs++ys) v=action xs (action ys v) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => exact congrArg (Equiv.swap p.1 p.2) ih

def row (all : List V) (g : V → G) (x : V) :=
  (all.filter (fun y => decide (x≠y ∧ g x=g y))).map (fun y => (x,y))
def network (all : List V) (g : V → G) (rows : List V) := rows.flatMap (row all g)
def keeps (g : V → G) (p : Equiv.Perm V) := ∀ x,g (p x)=g x

theorem row_mem (all : List V) (g : V → G) (x y : V) (hy : y∈all) (ne : x≠y) (same : g x=g y) :
    (x,y)∈row all g x := by simp [row,hy,ne,same]

theorem permitted (all rows : List V) (g : V → G) (p : Move V) (hp : p∈network all g rows) :
    p.1≠p.2 ∧ g p.1=g p.2 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.mem_filter.mp hy).2

omit [DecidableEq G] in
theorem swap_keeps (g : V → G) (a b : V) (h : g a=g b) : keeps g (Equiv.swap a b) := by
  intro x
  by_cases ha:x=a
  · subst x; simpa using h.symm
  by_cases hb:x=b
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq G] in
theorem action_keeps (g : V → G) (xs : List (Move V)) (ok : ∀ p∈xs,g p.1=g p.2) : keeps g (action xs) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons p xs ih =>
    intro v
    exact (swap_keeps g _ _ (ok p (by simp)) (action xs v)).trans
      (ih (fun q h => ok q (List.mem_cons_of_mem _ h)) v)

theorem realize (all : List V) (full : ∀ z,z∈all) (g : V → G) (rows : List V) (p : Equiv.Perm V)
    (hp : keeps g p) (fixed : ∀ z,z∉rows → p z=z) :
    ∃ xs : List (Move V),xs.Sublist (network all g rows) ∧ action xs=p := by
  induction rows generalizing p with
  | nil => exact ⟨[],List.Sublist.refl _,Equiv.ext fun z => (fixed z (by simp)).symm⟩
  | cons x tail ih =>
    by_cases hx:p x=x
    · have prev : ∀ z,z∉tail → p z=z := by
        intro z hz
        by_cases eq:z=x
        · simpa [eq] using hx
        exact fixed z (by simp [eq,hz])
      obtain ⟨xs,sub,act⟩ := ih p hp prev
      exact ⟨xs,List.sublist_append_of_sublist_right sub,act⟩
    let s := Equiv.swap x (p x)
    let q := p.trans s
    have stable := swap_keeps g x (p x) (hp x).symm
    have pres : keeps g q := fun z => (stable (p z)).trans (hp z)
    have prev : ∀ z,z∉tail → q z=z := by
      intro z hz
      by_cases eq:z=x
      · subst z; simp [q,s]
      have unchanged := fixed z (by simp [eq,hz])
      have other : z≠p x := fun same => eq (p.injective (unchanged.trans same))
      simp [q,s,unchanged,Equiv.swap_apply_of_ne_of_ne eq other]
    obtain ⟨xs,sub,act⟩ := ih q pres prev
    have first : [(x,p x)].Sublist (row all g x) :=
      List.singleton_sublist.mpr (row_mem all g x (p x) (full _) (Ne.symm hx) (hp x).symm)
    refine ⟨(x,p x)::xs,first.append sub,?_⟩
    apply Equiv.ext
    intro z
    change s (action xs z)=p z
    rw [act]
    exact Equiv.swap_apply_self _ _ _

theorem complete_network (all : List V) (full : ∀ z,z∈all) (g : V → G) (p : Equiv.Perm V) :
    (∃ xs : List (Move V),xs.Sublist (network all g all) ∧ action xs=p) ↔ keeps g p := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact action_keeps g xs (fun q hq => (permitted _ _ _ _ (h.subset hq)).2)
  · intro hp
    exact realize all full g all p hp (fun v missing => False.elim (missing (full v)))

end OrderedSwaps.Blocks
end

section
namespace OrderedSwaps.Blocks
variable {V L R C : Type} [DecidableEq V] [DecidableEq L] [DecidableEq R] [DecidableEq C]
def program (all : List V) (left : V → L) (right : V → R) (color : V → C) :=
  (network all left all ++ network all right all) ++ network all color all

theorem factors (all : List V) (full : ∀ z,z∈all) (l : V → L) (r : V → R) (start finish : V → C)
    (target : Equiv.Perm V) (aligned : ∀ x,start (target x)=finish x) :
    (∃ xs : List (Move V),xs.Sublist (program all l r finish) ∧ action xs=target) ↔
      ∃ A B : Equiv.Perm V,keeps l A ∧ keeps r B ∧ ∀ x,start (A (B x))=finish x := by
  constructor
  · rintro ⟨xs,sub,done_⟩
    obtain ⟨ab,z,rfl,sab,sz⟩ := List.sublist_append_iff.mp sub
    obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.mp sab
    have K := (complete_network all full finish (action z)).mp ⟨z,sz,rfl⟩
    refine ⟨action a,action b,(complete_network all full l _).mp ⟨a,sa,rfl⟩,
      (complete_network all full r _).mp ⟨b,sb,rfl⟩,?_⟩
    intro x
    obtain ⟨v,rfl⟩ := (action z).surjective x
    have eq := congrArg (fun p : Equiv.Perm V => p v) done_
    change action ((a++b)++z) v=target v at eq
    rw [act_append,act_append] at eq
    rw [eq,aligned,K]
  · rintro ⟨A,B,ha,hb,eq⟩
    let mix := B.trans A
    let adjust := target.trans mix.symm
    have undoes (x : V) : A (B (adjust x))=target x := mix.apply_symm_apply _
    have same : keeps finish adjust := fun x => (eq (adjust x)).symm.trans ((congrArg start (undoes x)).trans (aligned x))
    obtain ⟨a,sa,aa⟩ := (complete_network all full l A).mpr ha
    obtain ⟨b,sb,bb⟩ := (complete_network all full r B).mpr hb
    obtain ⟨z,sz,zz⟩ := (complete_network all full finish adjust).mpr same
    refine ⟨(a++b)++z,(sa.append sb).append sz,?_⟩
    apply Equiv.ext
    intro x
    rw [act_append,act_append,aa,bb,zz]
    exact undoes x

end OrderedSwaps.Blocks
end

section
namespace OrderedSwaps.Ports
open OrderedSwaps.Blocks
variable {V I : Type} {live : V → Bool}

structure Family (I : Type) (live : V → Bool) where
  key : V → I
  place : I → Fin 3 → V
  color : V → Fin 3
  used : ∀ i c,live (place i c)=true
  owner : ∀ i c,key (place i c)=i
  code : ∀ i c,color (place i c)=c
  inverse : ∀ x,live x=true → place (key x) (color x)=x
  unused : ∀ x,live x=false → color x=2

def route (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :=
  if live x then p.place (q.key x) (σ (q.key x) (q.color x)) else x

theorem route_inverse (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :
    route q p (fun i => (σ i).symm) (route p q σ x)=x := by
  cases h:live x with
  | false => simp [route,h]
  | true => simp [route,h,p.used,p.owner,p.code,q.inverse x h]

def wirePerm (p q : Family I live) (σ : I → Equiv.Perm (Fin 3)) : Equiv.Perm V where
  toFun := route p q σ
  invFun := route q p (fun i => (σ i).symm)
  left_inv := route_inverse p q σ
  right_inv := route_inverse q p (fun i => (σ i).symm)

theorem aligned (p q : Family I live) (x : V) :
    p.color (wirePerm p q (fun _ => Equiv.refl _) x)=q.color x := by
  cases h:live x with
  | false => simp [wirePerm,route,h,p.unused x h,q.unused x h]
  | true => simp [wirePerm,route,h,p.code]

def groupKey (gate : V → Bool) (owner : V → I) (x : V) : I ⊕ V :=
  if gate x then Sum.inl (owner x) else Sum.inr x

theorem group_same (gate : V → Bool) (owner : V → I) (x y : V)
    (eq : groupKey gate owner x=groupKey gate owner y) :
    x=y ∨ gate x=true ∧ gate y=true ∧ owner x=owner y := by
  cases hx:gate x <;> cases hy:gate y <;> simp_all [groupKey]

theorem group_preserved (gate : V → Bool) (owner : V → I) (p : Equiv.Perm V)
    (key : ∀ x,owner (p x)=owner x) (fixed : ∀ x,gate x=false → p x=x) : keeps (groupKey gate owner) p := by
  intro x
  cases hx:gate x with
  | false => rw [fixed x hx]
  | true =>
    cases hy:gate (p x) with
    | true => simp [groupKey,hx,hy,key]
    | false =>
      have same := p.injective (fixed (p x) hy)
      rw [same]

def proper (p : Family I live) (f : V → Fin 3) := ∀ i,Function.Injective (fun c => f (p.place i c))
def honors (pins : V → Option (Fin 3)) (f : V → Fin 3) := ∀ x c,pins x=some c → f x=c
def movable (live : V → Bool) (pins : V → Option (Fin 3)) (x : V) := live x && (pins x).isNone

theorem color_unique (p : Family I live) {x y : V} (hx : live x=true) (hy : live y=true)
    (key : p.key x=p.key y) (same : p.color x=p.color y) : x=y := by
  rw [←p.inverse x hx,←p.inverse y hy,key,same]

theorem color_proper (p : Family I live) : proper p p.color := by
  intro i c k h
  simpa only [p.code] using h

noncomputable def liftColors (p : Family I live) (f : V → Fin 3) (ok : proper p f) (i : I) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun c => f (p.place i c)) (Finite.injective_iff_bijective.mp (ok i))

theorem lift_color (p : Family I live) (f : V → Fin 3) (ok : proper p f) (x : V) (hx : live x=true) :
    p.color (wirePerm p p (liftColors p f ok) x)=f x := by
  simp only [wirePerm,Equiv.coe_fn_mk,route,hx,if_true,p.code,liftColors,Equiv.ofBijective_apply,p.inverse x hx]

end OrderedSwaps.Ports
end

section
namespace OrderedSwaps.Ports
open OrderedSwaps.Blocks
variable {V I : Type} {live : V → Bool}

def Family.bucket (p : Family I live) (free : V → Bool) := groupKey (fun x => live x && free x) p.key
theorem preserves {p : Family I live} {free : V → Bool} {π : Equiv.Perm V} (ok : keeps (p.bucket free) π) (x : V) :
    live (π x)=live x ∧ p.key (π x)=p.key x ∧ (free x=false → π x=x) := by
  rcases group_same _ _ _ _ (ok x) with same|⟨a,b,key⟩
  · simp [same]
  · change (live (π x) && free (π x))=true at a
    change (live x && free x)=true at b
    simp only [Bool.and_eq_true] at a b
    obtain ⟨a,_⟩ := a
    obtain ⟨b,yes⟩ := b
    exact ⟨a.trans b.symm,key,fun no => by simp [yes] at no⟩

theorem inv_keeps {G : Type} (g : V → G) (π : Equiv.Perm V) (h : keeps g π) : keeps g π.symm := by
  intro x
  simpa only [Equiv.apply_symm_apply] using (h (π.symm x)).symm

theorem proper_after (p : Family I live) (free : V → Bool) (π : Equiv.Perm V) (ok : keeps (p.bucket free) π) :
    proper p (fun x => p.color (π x)) := by
  intro i a b eq
  have ha := preserves ok (p.place i a)
  have hb := preserves ok (p.place i b)
  have key := ha.2.1.trans ((p.owner i a).trans ((p.owner i b).symm.trans hb.2.1.symm))
  have same := π.injective (color_unique p (ha.1.trans (p.used _ _)) (hb.1.trans (p.used _ _)) key eq)
  simpa only [p.code] using congrArg p.color same

theorem route_keys (p : Family I live) (σ : I → Equiv.Perm (Fin 3)) (x : V) :
    p.key (wirePerm p p σ x)=p.key x := by
  cases hx:live x <;> simp [wirePerm,route,hx,p.owner]

theorem routes_iff (p q : Family I live) (pins : V → Option (Fin 3)) (seed : honors pins p.color) :
    (∃ A B : Equiv.Perm V,keeps (p.bucket (fun x => (pins x).isNone)) A ∧
      keeps (q.bucket (fun _ => true)) B ∧ ∀ x,p.color (A (B x))=q.color x) ↔
    ∃ f : V → Fin 3,proper p f ∧ proper q f ∧ honors pins f := by
  constructor
  · rintro ⟨A,B,a,b,agree⟩
    let f := fun x => p.color (A x)
    refine ⟨f,proper_after _ _ _ a,?_,?_⟩
    · have eq : f=(fun x => q.color (B.symm x)) := funext fun x => by
        simpa only [f,Equiv.apply_symm_apply] using agree (B.symm x)
      rw [eq]
      exact proper_after _ _ _ (inv_keeps _ B b)
    · intro x c hx
      have fixed := (preserves a x).2.2 (by simp [hx])
      exact (congrArg p.color fixed).trans (seed x c hx)
  · rintro ⟨f,hp,hq,pinsOk⟩
    let A := wirePerm p p (liftColors p f hp)
    let B := wirePerm q q (fun i => (liftColors q f hq i).symm)
    refine ⟨A,B,group_preserved _ _ _ (route_keys _ _) ?_,group_preserved _ _ _ (route_keys _ _) ?_,?_⟩
    · intro x asleep
      cases hx:live x with
      | false => simp [A,wirePerm,route,hx]
      | true =>
        cases pin:pins x with
        | none => simp [hx,pin] at asleep
        | some k =>
          have col : f x=p.color x := (pinsOk x k pin).trans (seed x k pin).symm
          simp [A,wirePerm,route,hx,liftColors,p.inverse x hx,col]
    · intro x inactive
      have h : live x=false := by simpa using inactive
      simp [B,wirePerm,route,h]
    · intro x
      cases hx:live x with
      | false => simp [A,B,wirePerm,route,hx,p.unused x hx,q.unused x hx]
      | true =>
        have hB : live (B x)=true := by simp [B,wirePerm,route,hx,q.used]
        rw [show p.color (A (B x))=f (B x) from lift_color p f hp (B x) hB]
        let τ := liftColors q f hq (q.key x)
        have loc : B x=q.place (q.key x) (τ.symm (q.color x)) := by simp [B,wirePerm,route,hx,τ]
        rw [loc]
        exact τ.apply_symm_apply _

theorem program_iff [DecidableEq I] [DecidableEq V] (all : List V) (full : ∀ x,x∈all)
    (p q : Family I live) (pins : V → Option (Fin 3)) (seed : honors pins p.color) :
    (∃ xs : List (Move V),xs.Sublist (program all (p.bucket fun x => (pins x).isNone)
      (q.bucket fun _ => true) q.color) ∧ action xs=wirePerm p q (fun _ => Equiv.refl _)) ↔
    ∃ f : V → Fin 3,proper p f ∧ proper q f ∧ honors pins f :=
  (factors all full _ _ _ _ _ (aligned p q)).trans (routes_iff p q pins seed)
end OrderedSwaps.Ports
end

section
namespace OrderedSwaps.Search
open OMA.S_mo_464686 Computability OrderedSwaps.Cost P156

def passesUntil (test : ℕ → Bool) (j : ℕ) := (List.range (j+1)).all fun i => !(test i)
def counted (n : ℕ) (test : ℕ → Bool) := ((List.range n).filter (passesUntil test)).length
def pick (n : ℕ) (test : ℕ → Bool) := (List.range n).findIdx test

theorem pick_le (n : ℕ) (test : ℕ → Bool) : pick n test≤n :=
  List.findIdx_le_length.trans List.length_range.le

theorem filterCount (n k : ℕ) (h : k≤n) : ((List.range n).filter (fun i => decide (i<k))).length=k := by
  exact count_range_lt_eq n k h

theorem counted_eq (n : ℕ) (test : ℕ → Bool) : counted n test=pick n test := by
  unfold counted
  rw [←filterCount n (pick n test) (pick_le _ _)]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  simp only [passesUntil,List.all_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
  have bound : j<n := List.mem_range.mp hj
  constructor
  · intro zeros
    by_contra later
    have h : (List.range n).findIdx test < (List.range n).length := by
      change pick n test<_ ; rw [List.length_range]; omega
    have yes : test (pick n test)=true := by simpa only [pick,List.getElem_range] using List.findIdx_getElem (w:=h)
    have no := zeros (pick n test) (by omega)
    rw [yes] at no
    contradiction
  · intro early i hi
    have less : i<(List.range n).findIdx test := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hi) early
    simpa only [List.getElem_range] using List.not_of_lt_findIdx (p:=test) less

theorem pick_at (n k : ℕ) (test : ℕ → Bool) (atK : k<n ∧ test k=true)
    (minK : ∀ q,q<k → ¬(q<n ∧ test q=true)) : pick n test=k := by
  rw [←counted_eq]
  unfold counted
  rw [←filterCount n k atK.1.le]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  simp only [passesUntil,List.all_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro empty
    by_contra notSmall
    have fail := empty k (by omega)
    simp [atK.2] at fail
  · intro lt i hi
    cases good:test i with
    | false => rfl
    | true => exact False.elim (minK i (by omega) ⟨by omega,good⟩)

theorem pick_spec (n : ℕ) (test : ℕ → Bool) (h : ∃ j,j<n ∧ test j=true) :
    pick n test<n ∧ test (pick n test)=true := by
  classical
  have eq := pick_at n (Nat.find h) test (Nat.find_spec h) (fun _ lt => Nat.find_min h lt)
  rw [eq]
  exact Nat.find_spec h

theorem pick_none (n : ℕ) (test : ℕ → Bool) (h : ¬∃ j,j<n ∧ test j=true) : pick n test=n := by
  rw [←counted_eq]
  unfold counted
  rw [List.filter_eq_self.mpr ?_,List.length_range]
  intro j hj
  apply List.all_eq_true.mpr
  intro i hi
  have a := List.mem_range.mp hj
  have b := List.mem_range.mp hi
  cases eq:test i with
  | false => rfl
  | true => exact False.elim (h ⟨i,by omega,eq⟩)

theorem pick_iff (n : ℕ) (test : ℕ → Bool) : pick n test<n ↔ ∃ i,i<n ∧ test i=true := by
  constructor
  · intro yes
    by_contra none
    simp only [pick_none n test none,lt_self_iff_false] at yes
  · intro yes; exact (pick_spec _ _ yes).1

variable {D A : Type} [Finite A] {e : D → List A} {n : D → ℕ} {test : D → ℕ → Bool}
theorem pickM (N : U e n) (P : B (withIndex e) (fun p : D × ℕ => test p.1 p.2)) :
    U e (fun d => pick (n d) (test d)) := by
  let enc := withIndex e
  let index := qsnd (ea:=e) (eb:=unaryUnit)
  let nested := ((qfst (eb:=unaryUnit)).comp (qfst (ea:=e) (eb:=unaryUnit))).prodMk (qsnd (ea:=enc) (eb:=unaryUnit))
  let seen := (qadd index (qconst 1)).forall_lt ((nested.comp P).not)
  exact (N.count_lt seen).of_eq (fun d => counted_eq (n d) (test d))
end OrderedSwaps.Search
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Search
abbrev Cell := Option (Option (Fin 3))
abbrev Grid (n : ℕ) := Fin n → Fin n → Cell
def bits : Cell → Word
  | none => [false,false,false]
  | some none => [true,false,false]
  | some (some k) => [true,decide (k≠0),decide (k≠1)]
def payload (n : ℕ) (T : Grid n) := (List.finRange (n*n)).flatMap fun p =>
  let e : Fin n × Fin n := finProdFinEquiv.symm p
  bits (T e.1 e.2)
def encode (n : ℕ) (T : Grid n) := List.replicate n true ++ false::payload n T
def dimension (w : Word) := pick w.length (fun i => !(w.getD i false))
def value (w : Word) (a b s : ℕ) := w.getD (dimension w+1+3*(a*dimension w+b)+s) false
def pinNumber (w : Word) (a b : ℕ) :=
  if value w a b 1 then (if value w a b 2 then 3 else 2)
  else if value w a b 2 then 1 else 0

@[simp] theorem bits_size (c : Cell) : (bits c).length=3 := by rcases c with _|(_|k) <;> rfl

theorem right_get {A : Type} (a b : List A) (k : ℕ) (d : A) :
    (a++b).getD (a.length+k) d=b.getD k d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : a.length≤a.length+k),Nat.add_sub_cancel_left]

theorem dimension_eq (n : ℕ) (T : Grid n) : dimension (encode n T)=n := by
  apply pick_at
  · refine ⟨by simp [encode],?_⟩
    have sep : (List.replicate n true++false::payload n T).getD ((List.replicate n true).length+0) false=false := right_get _ _ 0 false
    have atEnd : (encode n T).getD n false=false := by simpa only [encode,List.length_replicate,Nat.add_zero] using sep
    rw [atEnd]; rfl
  · intro j hj eq
    have early : (encode n T).getD j false=true := by
      simp [encode,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj : j<(List.replicate n true).length),hj]
    have no := eq.2
    rw [early] at no
    contradiction

theorem chunk_at {A : Type} (f : A → Word) (width : ∀ a,(f a).length=3)
    (xs : List A) (j s : ℕ) (hj : j<xs.length) (hs : s<3) :
    (xs.flatMap f).getD (3*j+s) false=(f xs[j]).getD s false := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa only [width] using hs : s<(f a).length)]
    | succ j =>
      rw [List.flatMap_cons,show 3*(j+1)+s=(f a).length+(3*j+s) by rw [width]; omega,right_get]
      exact ih j (by simpa using hj)

theorem value_eq (n : ℕ) (T : Grid n) (a b : Fin n) (s : Fin 3) :
    value (encode n T) a.val b.val s.val=(bits (T a b)).getD s.val false := by
  rw [value,dimension_eq]
  let p := finProdFinEquiv (a,b)
  have index : p.val=a.val*n+b.val := by change b.val+n*a.val=_; ring
  have out : (encode n T).getD (n+1+3*(a.val*n+b.val)+s.val) false=(payload n T).getD (3*p.val+s.val) false := by
    unfold encode
    rw [show n+1+3*(a.val*n+b.val)+s.val=(List.replicate n true).length+(3*p.val+s.val+1) by simp [index]; omega,right_get]
    rfl
  rw [out]
  unfold payload
  rw [chunk_at _ (fun _ => bits_size _) _ p.val s.val (by simp) s.isLt]
  simp only [List.getElem_finRange]
  change (bits (T (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)).getD s.val false=_
  rw [show finProdFinEquiv.symm p=(a,b) from finProdFinEquiv.symm_apply_apply _]

theorem live_eq (n : ℕ) (T : Grid n) (a b : Fin n) :
    value (encode n T) a.val b.val 0=(T a b).isSome := by
  rw [show value _ _ _ 0=_ from value_eq n T a b 0]
  rcases T a b with _|(_|k) <;> rfl

def pinValue (c : Cell) := c.join.elim 0 (fun k => k.val+1)
theorem pin_eq (n : ℕ) (T : Grid n) (a b : Fin n) :
    pinNumber (encode n T) a.val b.val=pinValue (T a b) := by
  unfold pinNumber
  rw [show value _ _ _ 1=_ from value_eq n T a b 1,show value _ _ _ 2=_ from value_eq n T a b 2]
  rcases T a b with _|(_|k) <;> try rfl
  fin_cases k <;> rfl

end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OrderedSwaps.Ports

def support {n : ℕ} (r : Fin n → Cell) := Finset.univ.filter fun j => (r j).isSome
def fits {n : ℕ} (r : Fin n → Cell) (f : Fin n → Fin 3) :=
  (∀ i j,(r i).isSome → (r j).isSome → f i=f j → i=j) ∧ ∀ i k,r i=some (some k) → f i=k
def cubic {n : ℕ} (T : Grid n) := (∀ a,(support (T a)).card=3) ∧ ∀ b,(support (fun a => T a b)).card=3
def possible {n : ℕ} (T : Grid n) :=
  ∃ f : Fin n → Fin n → Fin 3, (∀ a,fits (T a) (f a)) ∧ ∀ b,fits (fun a => T a b) (fun a => f a b)

def good {n : ℕ} (honor : Bool) (r : Fin n → Cell) (g : Fin 3 → Fin n) :=
  Function.Injective g ∧ (∀ k,(r (g k)).isSome=true) ∧
    (honor=true → ∀ k b,r (g k)=some (some b) → b=k)

theorem any_triple {n : ℕ} (r : Fin n → Cell) (deg : (support r).card=3) :
    ∃ g,good false r g := by
  classical
  let e : Fin 3 ≃ ↥(support r) := Fintype.equivOfCardEq (by simp [deg])
  refine ⟨fun k => (e k).val,fun a b h => e.injective (Subtype.ext h),fun k => ?_,by simp⟩
  simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using (e k).property

theorem pinned_triple {n : ℕ} (r : Fin n → Cell) (deg : (support r).card=3) (f : Fin n → Fin 3)
    (legal : fits r f) : ∃ g,good true r g := by
  obtain ⟨g,inj,live,_⟩ := any_triple r deg
  have hi : Function.Injective (fun k => f (g k)) := fun a b h => inj (legal.1 _ _ (live a) (live b) h)
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨fun k => g (p.symm k),inj.comp p.symm.injective,fun k => live _,?_⟩
  intro _ k b hb
  exact (legal.2 _ _ hb).symm.trans (p.apply_symm_apply k)

theorem covers {n : ℕ} {r : Fin n → Cell} (deg : (support r).card=3)
    {honor g} (ok : good honor r g) (v : Fin n) (hv : (r v).isSome=true) : ∃ k,g k=v := by
  let slot (k : Fin 3) : support r := ⟨g k,by simpa [support] using ok.2.1 k⟩
  have bi : Function.Bijective slot := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => ok.1 (congrArg Subtype.val h),by simp [deg]⟩
  obtain ⟨k,eq⟩ := bi.2 ⟨v,by simpa [support] using hv⟩
  exact ⟨k,congrArg Subtype.val eq⟩

def colorOf {n} (g : Fin 3 → Fin n) (x : Fin n) : Fin 3 :=
  if x=g 0 then 0 else if x=g 1 then 1 else 2

theorem index_slot {n} (g : Fin 3 → Fin n) (inj : Function.Injective g) (k : Fin 3) : colorOf g (g k)=k := by
  fin_cases k <;> simp [colorOf,inj.eq_iff]

theorem slot_index {n} {r : Fin n → Cell} (deg : (support r).card=3) {honor g} (ok : good honor r g)
    (x : Fin n) (hx : (r x).isSome=true) : g (colorOf g x)=x := by
  obtain ⟨k,rfl⟩ := covers deg ok x hx
  rw [index_slot g ok.1]

theorem inactive_color {n} {r : Fin n → Cell} {honor g} (ok : good honor r g) (x : Fin n)
    (hx : (r x).isSome=false) : colorOf g x=2 := by
  have ne (k : Fin 3) : x≠g k := by intro e; rw [e,ok.2.1] at hx; contradiction
  simp [colorOf,ne]

def triple {n : ℕ} (q : Fin (n*(n*n))) (c : Fin 3) : Fin n :=
  let f : Fin n × Fin (n*n) := finProdFinEquiv.symm q
  let s : Fin n × Fin n := finProdFinEquiv.symm f.2
  ![f.1,s.1,s.2] c
def pack {n : ℕ} (g : Fin 3 → Fin n) : Fin (n*(n*n)) :=
  finProdFinEquiv (g 0,finProdFinEquiv (g 1,g 2))
theorem triple_pack {n : ℕ} (g : Fin 3 → Fin n) : triple (pack g)=g := by
  funext k; fin_cases k <;> simp [pack,triple]

def coord (n j c : ℕ) := if c=0 then j/(n*n) else if c=1 then (j%(n*n))/n else (j%(n*n))%n
theorem coord_eq {n} (j : Fin (n*(n*n))) (k : Fin 3) : coord n j.val k.val=(triple j k).val := by
  fin_cases k <;> rfl

end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OrderedSwaps.Search OMA.S_mo_464686
def line {n} (T : Grid n) (left : Bool) (i j : Fin n) := if left then T i j else T j i
def active (w : Word) (left : Bool) (i j : ℕ) := if left then value w i j 0 else value w j i 0
def mark (w : Word) (left : Bool) (i j : ℕ) := if left then pinNumber w i j else 0
def suitable (w : Word) (left : Bool) (i k c : ℕ) :=
  let v := coord (dimension w) k c
  active w left i v && (decide (mark w left i v=0) || decide (mark w left i v=c+1))
def distinct3 (f : ℕ → ℕ) := decide (f 0≠f 1) && decide (f 0≠f 2) && decide (f 1≠f 2)
def candidate (w : Word) (left : Bool) (i k : ℕ) :=
  distinct3 (coord (dimension w) k) && (List.range 3).all (suitable w left i k)
def limit (w : Word) := dimension w*(dimension w*dimension w)
def choice (w : Word) (left : Bool) (i : ℕ) := pick (limit w) (candidate w left i)
def allRows (w : Word) := (List.range (dimension w)).all fun i =>
  decide (choice w true i<limit w) && decide (choice w false i<limit w)

theorem pin_iff (c : Cell) (b : Fin 3) :
    pinValue c=0 ∨ pinValue c=b.val+1 ↔ ∀ k,c=some (some k) → k=b := by
  rcases c with _|(_|k)
  · simp [pinValue]
  · simp [pinValue]
  · fin_cases k <;> fin_cases b <;> decide

theorem distinct_iff {n} (g : Fin 3 → Fin n) :
    (g 0≠g 1 ∧ g 0≠g 2 ∧ g 1≠g 2) ↔ Function.Injective g := by
  constructor
  · rintro ⟨a,b,c⟩ i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro h
    exact ⟨fun eq => (by decide : (0 : Fin 3)≠1) (h eq),
      fun eq => (by decide : (0 : Fin 3)≠2) (h eq),fun eq => (by decide : (1 : Fin 3)≠2) (h eq)⟩

theorem eligible {n} (T : Grid n) (left : Bool) (i : Fin n) (j : Fin (n*(n*n))) (c : Fin 3) :
    suitable (encode n T) left i.val j.val c.val=true ↔
      (line T left i (triple j c)).isSome=true ∧
      (left=true → ∀ b,line T left i (triple j c)=some (some b) → b=c) := by
  cases left <;> simp [suitable,dimension_eq,coord_eq,active,mark,line,pin_eq,live_eq,pin_iff]

theorem candidate_eq {n} (T : Grid n) (left : Bool) (i : Fin n) (j : Fin (n*(n*n))) :
    candidate (encode n T) left i.val j.val=true ↔ good left (line T left i) (triple j) := by
  have d : distinct3 (coord n j.val)=true ↔ Function.Injective (triple j) := by
    simp only [distinct3,Bool.and_eq_true,decide_eq_true_eq,
      show coord n j.val 0=_ from coord_eq j 0,show coord n j.val 1=_ from coord_eq j 1,
      show coord n j.val 2=_ from coord_eq j 2]
    have ne (a b : Fin n) : a.val≠b.val ↔ a≠b :=
      ⟨fun h eq => h (congrArg Fin.val eq),fun h eq => h (Fin.ext eq)⟩
    rw [ne,ne,ne]
    exact and_assoc.trans (distinct_iff (triple j))
  simp only [candidate,Bool.and_eq_true,dimension_eq,d,List.all_eq_true,List.mem_range,good]
  constructor
  · rintro ⟨inj,all⟩
    have h (k : Fin 3) := (eligible T left i j k).mp (all _ k.isLt)
    exact ⟨inj,fun k => (h k).1,fun hl k => (h k).2 hl⟩
  · rintro ⟨inj,used,pins⟩
    exact ⟨inj,fun k hk => (eligible T left i j ⟨k,hk⟩).mpr ⟨used _,fun h => pins h _⟩⟩

theorem choice_iff {n} (T : Grid n) (left : Bool) (i : Fin n) :
    choice (encode n T) left i.val<limit (encode n T) ↔ ∃ g,good left (line T left i) g := by
  rw [choice,pick_iff]
  simp only [limit,dimension_eq]
  constructor
  · rintro ⟨j,hj,ok⟩
    exact ⟨_,(candidate_eq T left i ⟨j,hj⟩).mp ok⟩
  · rintro ⟨g,ok⟩
    exact ⟨(pack g).val,(pack g).isLt,(candidate_eq T left i (pack g)).mpr (by rwa [triple_pack])⟩

theorem success {n} (T : Grid n) (deg : cubic T) (answer : possible T) : allRows (encode n T)=true := by
  obtain ⟨f,rows,_⟩ := answer
  simp only [allRows,dimension_eq,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro i hi
  exact ⟨(choice_iff T true ⟨i,hi⟩).mpr (pinned_triple _ (deg.1 _) _ (rows _)),
    (choice_iff T false ⟨i,hi⟩).mpr (any_triple _ (deg.2 _))⟩
end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OrderedSwaps.Search OrderedSwaps.Ports OMA.S_mo_464686
abbrev Wire (n : ℕ) := Fin n × Fin n
def occupied {n} (T : Grid n) (x : Wire n) := (T x.1 x.2).isSome
def pins {n} (T : Grid n) (x : Wire n) := (T x.1 x.2).join
def turn {n} (left : Bool) (x : Wire n) : Wire n := if left then x else (x.2,x.1)

theorem index_ok {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :
    choice (encode n T) left i.val<n*(n*n) := by
  simp only [allRows,dimension_eq,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,limit] at yes
  cases left
  · exact (yes _ i.isLt).2
  · exact (yes _ i.isLt).1

def chosen {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :=
  triple (⟨choice (encode n T) left i.val,index_ok T yes left i⟩ : Fin (n*(n*n)))

theorem chosen_ok {n} (T : Grid n) (yes : allRows (encode n T)=true) (left : Bool) (i : Fin n) :
    good left (line T left i) (chosen T yes left i) := by
  apply (candidate_eq T left i _).mp
  have lt : choice (encode n T) left i.val<limit (encode n T) := by simpa only [limit,dimension_eq] using index_ok T yes left i
  exact (pick_spec _ _ ((pick_iff _ _).mp lt)).2

theorem line_deg {n} {T : Grid n} (reg : cubic T) (side : Bool) (i : Fin n) : (support (line T side i)).card=3 := by
  cases side
  · exact reg.2 _
  · exact reg.1 _

def family {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) (left : Bool) :
    Family (Fin n) (occupied T) where
  key x := (turn left x).1
  place i c := turn left (i,chosen T ok left i c)
  color x := colorOf (chosen T ok left (turn left x).1) (turn left x).2
  used i c := by
    cases left
    · exact (chosen_ok T ok false i).2.1 c
    · exact (chosen_ok T ok true i).2.1 c
  owner i c := by cases left <;> rfl
  code i c := by cases left <;> exact index_slot _ (chosen_ok T ok _ i).1 c
  inverse x hx := by
    obtain ⟨a,b⟩ := x
    cases left
    · exact congrArg (fun z => (z,b)) (slot_index (line_deg deg false b) (chosen_ok T ok false b) a hx)
    · exact congrArg (fun z => (a,z)) (slot_index (line_deg deg true a) (chosen_ok T ok true a) b hx)
  unused x hx := by cases left <;> exact inactive_color (chosen_ok T ok _ _) _ hx

theorem pin_join (c : Cell) (k : Fin 3) : c.join=some k ↔ c=some (some k) := by
  rcases c with _|(_|v) <;> simp

theorem seed_ok {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) :
    honors (pins T) (family T deg ok true).color := by
  rintro ⟨a,b⟩ c eq
  have h := (pin_join (T a b) c).mp eq
  let g := chosen T ok true a
  have hg := chosen_ok T ok true a
  have live : (line T true a b).isSome=true := by simp [line,h]
  have pos := slot_index (line_deg deg true a) hg b live
  exact (hg.2.2 rfl (colorOf g b) c (by rw [pos]; exact h)).symm

theorem local_inj {n} (r : Fin n → Cell) (deg : (support r).card=3) {left g} (hg : good left r g)
    (f : Fin n → Fin 3) : Function.Injective (fun k => f (g k)) ↔ ∀ i j,(r i).isSome → (r j).isSome → f i=f j → i=j := by
  constructor
  · intro hi i j ei ej eq
    obtain ⟨a,rfl⟩ := covers deg hg _ ei
    obtain ⟨b,rfl⟩ := covers deg hg _ ej
    exact congrArg g (hi eq)
  · intro h i j eq
    exact hg.1 (h _ _ (hg.2.1 _) (hg.2.1 _) eq)

theorem grid_iff {n} (T : Grid n) (deg : cubic T) (ok : allRows (encode n T)=true) :
    possible T ↔ ∃ f : Wire n → Fin 3,proper (family T deg ok true) f ∧ proper (family T deg ok false) f ∧ honors (pins T) f := by
  constructor
  · rintro ⟨f,l,r⟩
    refine ⟨fun x => f x.1 x.2,fun a => (local_inj _ (line_deg deg true a) (chosen_ok T ok true a) _).2 (l a).1,
      fun b => (local_inj _ (line_deg deg false b) (chosen_ok T ok false b) _).2 (r b).1,?_⟩
    rintro ⟨a,b⟩ k h
    exact (l a).2 b k ((pin_join _ _).mp h)
  · rintro ⟨f,l,r,h⟩
    refine ⟨fun a b => f (a,b),fun a => ⟨?_,?_⟩,fun b => ⟨?_,?_⟩⟩
    · exact (local_inj _ (line_deg deg true a) (chosen_ok T ok true a) _).1 (l a)
    · intro b k hb; exact h (a,b) k ((pin_join _ _).mpr hb)
    · exact (local_inj _ (line_deg deg false b) (chosen_ok T ok false b) _).1 (r b)
    · intro a k ha; exact h (a,b) k ((pin_join _ _).mpr ha)

end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686

def stubs (w : Word) := dimension w*dimension w
def rowId (w : Word) (x : ℕ) := x/dimension w
def colId (w : Word) (x : ℕ) := x%dimension w
def liveAt (w : Word) (x : ℕ) := value w (rowId w x) (colId w x) 0
def freeAt (w : Word) (x : ℕ) := liveAt w x && decide (pinNumber w (rowId w x) (colId w x)=0)
def location (w : Word) (left : Bool) (i c : ℕ) := coord (dimension w) (choice w left i) c
def finalColor (w : Word) (x : ℕ) :=
  let a := rowId w x
  let b := colId w x
  if a=location w false b 0 then 0 else if a=location w false b 1 then 1 else 2
def targetAt (w : Word) (x : ℕ) := if liveAt w x then
  colId w x * dimension w + location w true (colId w x) (finalColor w x) else x

def classAt (w : Word) (phase x : ℕ) :=
  if phase=0 then (if freeAt w x then rowId w x else dimension w+x)
  else if phase=1 then (if liveAt w x then colId w x else dimension w+x)
  else finalColor w x

def band (w : Word) (phase : ℕ) :=
  (List.range (stubs w)).flatMap fun x => ((List.range (stubs w)).filter
    (fun y => decide (x≠y ∧ classAt w phase x=classAt w phase y))).map (fun y => (x,y))

def output (w : Word) := if allRows w then
  ((List.range (stubs w)).map (targetAt w),(band w 0++band w 1)++band w 2)
  else ([1,0],[])
def write (w : Word) := encodeInstance (output w).1 (output w).2

theorem coord_row {n} (T : Grid n) (x : Wire n) : rowId (encode n T) (finProdFinEquiv x).val=x.1.val := by
  rw [rowId,dimension_eq]
  change (x.2.val+n*x.1.val)/n=_
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.2.isLt),Nat.div_eq_of_lt x.2.isLt,Nat.zero_add]
theorem coord_col {n} (T : Grid n) (x : Wire n) : colId (encode n T) (finProdFinEquiv x).val=x.2.val := by
  rw [colId,dimension_eq]
  change (x.2.val+n*x.1.val)%n=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.isLt]

theorem loc_eq {n} (T : Grid n) (good : allRows (encode n T)=true) (left : Bool) (i : Fin n) (c : Fin 3) :
    location (encode n T) left i.val c.val=(chosen T good left i c).val := by
  rw [location,dimension_eq]
  exact coord_eq ⟨_,index_ok T good left i⟩ c

theorem color_at {n} (T : Grid n) (reg : cubic T) (good : allRows (encode n T)=true) (x : Wire n) :
    finalColor (encode n T) (finProdFinEquiv x).val=((family T reg good false).color x).val := by
  rw [finalColor,coord_row,coord_col,show location (encode n T) false x.2.val 0=_ from loc_eq T good false x.2 0,
    show location (encode n T) false x.2.val 1=_ from loc_eq T good false x.2 1]
  change _=(colorOf (chosen T good false x.2) x.1).val
  let g := chosen T good false x.2
  change (if x.1.val=(g 0).val then 0 else if x.1.val=(g 1).val then 1 else 2)=(colorOf g x.1).val
  by_cases h:x.1=g 0
  · rw [if_pos (congrArg Fin.val h),colorOf,if_pos h]; rfl
  rw [if_neg (fun eq => h (Fin.ext eq)),colorOf,if_neg h]
  by_cases j:x.1=g 1
  · rw [if_pos (congrArg Fin.val j),if_pos j]; rfl
  · rw [if_neg (fun eq => j (Fin.ext eq)),if_neg j]; rfl

theorem live_at {n} (T : Grid n) (x : Wire n) :
    liveAt (encode n T) (finProdFinEquiv x).val=occupied T x := by
  rw [liveAt,coord_row,coord_col,live_eq]
  rfl

theorem free_at {n} (T : Grid n) (x : Wire n) :
    freeAt (encode n T) (finProdFinEquiv x).val=(occupied T x && (pins T x).isNone) := by
  rw [freeAt,live_at,coord_row,coord_col,pin_eq]
  unfold pins
  rcases T x.1 x.2 with _|(_|c) <;> simp [pinValue]

theorem target_at {n} (T : Grid n) (reg : cubic T) (good : allRows (encode n T)=true) (x : Wire n) :
    targetAt (encode n T) (finProdFinEquiv x).val=(finProdFinEquiv
      (OrderedSwaps.Ports.wirePerm (family T reg good true) (family T reg good false) (fun _ => Equiv.refl _) x)).val := by
  rw [targetAt,live_at,coord_col,dimension_eq,color_at T reg good,loc_eq T good]
  cases h : occupied T x with
  | false => simp [OrderedSwaps.Ports.wirePerm,OrderedSwaps.Ports.route,h]
  | true =>
    simp only [h,if_true,OrderedSwaps.Ports.wirePerm,Equiv.coe_fn_mk,OrderedSwaps.Ports.route,Equiv.refl_apply]
    let z := (chosen T good true x.2 ((family T reg good false).color x)).val
    change x.2.val*n+z=z+n*x.2.val
    ring

end OrderedSwaps.Table
end

section
/-! The numbered-wire and table lemmas are shared with the compulsory-swap
correctness proof. Here the witnesses are fixed-order subsequences. -/
namespace OrderedSwaps.Numbered
open OMA.S_mo_464686 OrderedSwaps.Blocks
variable {V : Type} [DecidableEq V]
def step (s : V → V) (e : V × V) : V → V := s ∘ Equiv.swap e.1 e.2

def run (s : V → V) (xs : List (V × V)) := xs.foldl step s

@[simp] theorem run_nil (s : V → V) : run s [] = s := rfl
@[simp] theorem run_cons (s : V → V) (e : V × V) (xs : List (V × V)) :
    run s (e::xs) = run (step s e) xs := rfl
theorem run_append (s : V → V) (xs ys : List (V × V)) :
    run s (xs++ys) = run (run s xs) ys := List.foldl_append
@[simp] theorem step_left (s : V → V) (a b : V) : step s (a,b) a = s b := by simp [step]
@[simp] theorem step_right (s : V → V) (a b : V) : step s (a,b) b = s a := by simp [step]
theorem step_fixed (s : V → V) {a b v : V} (ha : v≠a) (hb : v≠b) : step s (a,b) v = s v := by
  simp [step,Equiv.swap_apply_of_ne_of_ne ha hb]
end OrderedSwaps.Numbered

namespace OrderedSwaps.Numbered
open OMA.S_mo_464686 OrderedSwaps.Blocks
variable {V : Type} {N : ℕ}

def table (e : V ≃ Fin N) (s : V → V) := List.ofFn fun i => (e (s (e.symm i))).val
def pairCode (e : V ≃ Fin N) (p : V × V) : ℕ × ℕ := ((e p.1).val,(e p.2).val)

@[simp] theorem table_length (e : V ≃ Fin N) (s : V → V) : (table e s).length=N := by simp [table]
theorem table_inj (e : V ≃ Fin N) : Function.Injective (table e) := by
  intro s t h
  have eq := List.ofFn_injective h
  funext v
  have atv := congrFun eq (e v)
  apply e.injective
  apply Fin.ext
  simpa using atv
theorem table_id (e : V ≃ Fin N) : table e id=List.range N := by
  apply List.ext_getElem
  · simp
  intro k h g
  simp [table]
theorem table_at (e : V ≃ Fin N) (s : V → V) (v : V) :
    (table e s)[(e v).val]? = some (e (s v)).val := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp [table]

variable [DecidableEq V]
theorem table_step (e : V ≃ Fin N) (s : V → V) (a b : V) :
    applySwap (table e s) (pairCode e (a,b))=table e (step s (a,b)) := by
  simp only [applySwap,pairCode,table_at,Option.getD_some]
  apply List.ext_getElem
  · simp
  intro k h g
  have hk : k<N := by simpa using g
  let v := e.symm ⟨k,hk⟩
  have ev : (e v).val=k := by simp [v]
  have read (s : V → V) (h' : k<(table e s).length) : (table e s)[k] = (e (s v)).val := by simp [table,v]
  rw [List.getElem_set]
  by_cases vb:v=b
  · subst b
    simp [ev,read,step_right]
  have nb : (e b).val≠k := by
    intro eq
    exact vb (e.injective (Fin.ext (ev.trans eq.symm)))
  simp only [nb,ite_false]
  rw [List.getElem_set]
  by_cases va:v=a
  · subst a
    simp [ev,read,step_left]
  have na : (e a).val≠k := by
    intro eq
    exact va (e.injective (Fin.ext (ev.trans eq.symm)))
  simp [na,read,step_fixed s va vb]

theorem table_fold (e : V ≃ Fin N) (s : V → V) (ps : List (V × V)) :
    (ps.map (pairCode e)).foldl applySwap (table e s)=table e (run s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,List.foldl_cons,table_step,run_cons,ih]

omit [DecidableEq V] in
theorem table_valid (e : V ≃ Fin N) (s : V → V) (bij : Function.Bijective s) (ps : List (V × V)) :
    WellFormed (table e s) (ps.map (pairCode e)) := by
  classical
  let σ : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.ofBijective s bij).trans e)
  constructor
  · rw [table_length,←table_id e]
    have h := (σ.map_finRange_perm).map Fin.val
    simpa [table,List.ofFn_eq_map,List.map_map,Function.comp_def,σ] using h
  intro p hp
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨by simp [pairCode],by simp [pairCode]⟩

theorem run_action (s : V → V) (xs : List (Move V)) : run s xs = s ∘ action xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [run_cons,ih]
    rfl

def optional (t : List ℕ) (raw : List (ℕ × ℕ)) :=
  ∃ xs : List (ℕ × ℕ),xs.Sublist raw ∧ xs.foldl applySwap (List.range t.length)=t

theorem optional_table (e : V ≃ Fin N) (p : Equiv.Perm V) (ps : List (Move V)) :
    optional (table e p) (ps.map (pairCode e)) ↔ ∃ xs : List (Move V),xs.Sublist ps ∧ action xs=p := by
  unfold optional
  rw [table_length,←table_id e]
  constructor
  · rintro ⟨xs,h,done_⟩
    obtain ⟨ys,sub,rfl⟩ := List.sublist_map_iff.mp h
    refine ⟨ys,sub,?_⟩
    rw [table_fold,run_action] at done_
    exact Equiv.ext (congrFun (table_inj e done_))
  · rintro ⟨xs,h,act⟩
    refine ⟨xs.map (pairCode e),h.map _,?_⟩
    rw [table_fold,run_action,act]
    rfl

def all (e : V ≃ Fin N) := (List.finRange N).map e.symm
omit [DecidableEq V] in
theorem full (e : V ≃ Fin N) (x : V) : x∈all e := List.mem_map.mpr ⟨e x,List.mem_finRange _,e.symm_apply_apply x⟩
omit [DecidableEq V] in
theorem all_numbers (e : V ≃ Fin N) : (all e).map (fun x => (e x).val)=List.range N := by
  simp [all,List.map_map,Function.comp_def]
end OrderedSwaps.Numbered
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Ports OrderedSwaps.Numbered OrderedSwaps.Blocks
def keyNumber {n : ℕ} : Fin n ⊕ Wire n → ℕ
  | .inl a => a.val
  | .inr x => n+(finProdFinEquiv x).val

theorem key_injective (n : ℕ) : Function.Injective (@keyNumber n) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Fin.ext h)
  · change a.val=n+_ at h; have := a.isLt; omega
  · change n+_=b.val at h; have := b.isLt; omega
  · exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h)))

theorem left_key {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) (x : Wire n) :
    classAt (encode n T) 0 (finProdFinEquiv x).val =
      keyNumber ((family T reg ok true).bucket (fun x => (pins T x).isNone) x) := by
  change (if freeAt (encode n T) _ then rowId (encode n T) _ else dimension (encode n T)+_) = _
  rw [free_at,coord_row,dimension_eq]
  cases h:(occupied T x && (pins T x).isNone) <;> simp [Family.bucket,groupKey,h,keyNumber,family,turn]

theorem right_key {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) (x : Wire n) :
    classAt (encode n T) 1 (finProdFinEquiv x).val =
      keyNumber ((family T reg ok false).bucket (fun _ => true) x) := by
  change (if liveAt (encode n T) _ then colId (encode n T) _ else dimension (encode n T)+_) = _
  rw [live_at,coord_col,dimension_eq]
  cases h:occupied T x <;> simp [Family.bucket,groupKey,h,keyNumber,family,turn]

theorem numeric_band {V G : Type} [DecidableEq V] [DecidableEq G] {N : ℕ} (e : V ≃ Fin N)
    (g : V → G) (k : ℕ → ℕ) (classes : ∀ x y,g x=g y ↔ k (e x).val=k (e y).val) :
    (network (all e) g (all e)).map (pairCode e)=
      (List.range N).flatMap (fun x => ((List.range N).filter (fun y => decide (x≠y ∧ k x=k y))).map ((x,·))) := by
  let num (x : V) := (e x).val
  have ne (x y : V) : x≠y ↔ num x≠num y :=
    ⟨fun h b => h (e.injective (Fin.ext b)),fun h b => h (congrArg num b)⟩
  have part (x : V) : (row (all e) g x).map (pairCode e)=
      (((all e).map num).filter (fun y => decide (num x≠y ∧ k (num x)=k y))).map ((num x,·)) := by
    simp only [row,List.map_map,List.filter_map,Function.comp_def]
    change ((all e).filter (fun y => decide (x≠y ∧ g x=g y))).map (fun y => (num x,num y))=_
    have cond : (fun y => decide (x≠y ∧ g x=g y))=(fun y => decide (num x≠num y ∧ k (num x)=k (num y))) := by
      funext y
      simp only [ne,classes,num]
    rw [cond]
  rw [←all_numbers e]
  simp only [network,List.map_flatMap,List.flatMap_map]
  exact List.flatMap_congr (fun x _ => part x)

theorem bands {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) :
    let e := @finProdFinEquiv n n
    let p := family T reg ok true
    let q := family T reg ok false
    (program (all e) (p.bucket fun x => (pins T x).isNone) (q.bucket fun _ => true) q.color).map (pairCode e) =
      (band (encode n T) 0++band (encode n T) 1)++band (encode n T) 2 := by
  let w := encode n T
  let e := @finProdFinEquiv n n
  let p := family T reg ok true
  let q := family T reg ok false
  have size : stubs w=n*n := by simp [stubs,w,dimension_eq]
  have L := numeric_band e (p.bucket (fun x => (pins T x).isNone)) (classAt w 0) (fun x y => by
    rw [left_key T reg ok,left_key T reg ok]; exact (key_injective n).eq_iff.symm)
  have R := numeric_band e (q.bucket (fun _ => true)) (classAt w 1) (fun x y => by
    rw [right_key T reg ok,right_key T reg ok]; exact (key_injective n).eq_iff.symm)
  have Z := numeric_band e q.color (classAt w 2) (fun x y => by
    change q.color x=q.color y ↔ finalColor w (e x).val=finalColor w (e y).val
    rw [color_at T reg ok,color_at T reg ok]
    exact Fin.ext_iff)
  unfold program band
  simp only [List.map_append]
  change (_++_)++_=_
  rw [L,R,Z,show stubs (encode n T)=n*n from size]
end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Ports OrderedSwaps.Numbered OrderedSwaps.Blocks

theorem band_ne (w : Word) (k : ℕ) (p : ℕ × ℕ) (h : p∈band w k) : p.1≠p.2 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact (of_decide_eq_true (List.mem_filter.mp hy).2).1

theorem target_list {n} (T : Grid n) (reg : cubic T) (ok : allRows (encode n T)=true) :
    (List.range (stubs (encode n T))).map (targetAt (encode n T))=
      table finProdFinEquiv (wirePerm (family T reg ok true) (family T reg ok false) (fun _ => Equiv.refl _)) := by
  rw [show stubs (encode n T)=n*n by simp [stubs,dimension_eq],←all_numbers (@finProdFinEquiv n n)]
  simp only [List.map_map,Function.comp_def,target_at T reg ok]
  simp only [all,table,List.ofFn_eq_map,List.map_map,Function.comp_def]

theorem correct {n} (T : Grid n) (reg : cubic T) :
    ∃ t ps,write (encode n T)=encodeInstance t ps ∧ WellFormed t ps ∧
      (∀ p∈ps,p.1≠p.2) ∧ (possible T ↔ optional t ps) := by
  by_cases ok : allRows (encode n T)=true
  · let e := @finProdFinEquiv n n
    let p := family T reg ok true
    let q := family T reg ok false
    let prog := program (all e) (p.bucket fun x => (pins T x).isNone) (q.bucket fun _ => true) q.color
    let σ := wirePerm p q (fun _ => Equiv.refl _)
    refine ⟨table e σ,prog.map (pairCode e),?_,table_valid e σ σ.bijective prog,?_,?_⟩
    · have act : prog.map (pairCode e)=_ := bands T reg ok
      rw [write,output,if_pos ok,act]
      exact congrArg (fun t => encodeInstance t _) (target_list T reg ok)
    · have act : prog.map (pairCode e)=_ := bands T reg ok
      rw [act]
      intro a h
      rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact band_ne _ _ _ h
        · exact band_ne _ _ _ h
      · exact band_ne _ _ _ h
    · rw [optional_table]
      exact (grid_iff T reg ok).trans (program_iff (all e) (full e) p q _ (seed_ok T reg ok)).symm
  · refine ⟨[1,0],[],by simp [write,output,ok],⟨?_,by simp⟩,by simp,?_⟩
    · exact List.Perm.swap 0 1 []
    · have no : ¬possible T := fun h => ok (success T reg h)
      simp [no,Numbered.optional,show List.range 2=[0,1] from rfl]
end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost OrderedSwaps.Search
variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {a b i j c : D → ℕ}

theorem dimensionM (W : Bin e w) : U e (fun d => dimension (w d)) :=
  pickM (sizeOfWord W) (atBit (qfst.comp W) qsnd).not

theorem valueM (W : Bin e w) (A₁ : U e a) (B₁ : U e b) (C₁ : U e c) :
    B e (fun d => value (w d) (a d) (b d) (c d)) := by
  let n := dimensionM W
  exact atBit W (qadd (qadd (qadd n (qconst 1)) (qmul (qconst 3) (qadd (qmul A₁ n) B₁))) C₁)

theorem pinNumberM (W : Bin e w) (A₁ : U e a) (B₁ : U e b) :
    U e (fun d => pinNumber (w d) (a d) (b d)) :=
  (valueM W A₁ B₁ (qconst 1)).ite ((valueM W A₁ B₁ (qconst 2)).ite (qconst 3) (qconst 2))
    ((valueM W A₁ B₁ (qconst 2)).ite (qconst 1) (qconst 0))

theorem coordM {n : D → ℕ} (N : U e n) (J : U e j) (C : U e c) :
    U e (fun d => coord (n d) (j d) (c d)) := by
  let sq := qmul N N
  let rest := qmod J sq
  exact ((qeq C (qconst 0)).ite (qdiv J sq) ((qeq C (qconst 1)).ite (qdiv rest N) (qmod rest N))).of_eq
    (fun d => by simp [coord])

theorem limitM (W : Bin e w) : U e (fun d => limit (w d)) :=
  qmul (dimensionM W) (qmul (dimensionM W) (dimensionM W))

theorem suitableM (W : Bin e w) (left : Bool) (I : U e i) (J : U e j) (C : U e c) :
    B e (fun d => suitable (w d) left (i d) (j d) (c d)) := by
  let slot := coordM (dimensionM W) J C
  cases left with
  | true =>
    let pin := pinNumberM W I slot
    exact (valueM W I slot (qconst 0)).and ((qeq pin (qconst 0)).or (qeq pin (qadd C (qconst 1))))
  | false =>
    exact ((valueM W slot I (qconst 0)).and (qconst (eb:=encodeBool) true)).of_eq (fun d => by simp [suitable,active,mark])

theorem candidateM (W : Bin e w) (left : Bool) (I : U e i) (J : U e j) :
    B e (fun d => candidate (w d) left (i d) (j d)) := by
  let slot (k : ℕ) := coordM (dimensionM W) J (qconst k)
  let ne (a b : ℕ) := (qeq (slot a) (slot b)).not
  let distinct := ((ne 0 1).and (ne 0 2)).and (ne 1 2)
  let okay := (qconst (ea:=e) (eb:=unaryUnit) 3).forall_lt (suitableM (qfst.comp W) left (qfst.comp I) (qfst.comp J) qsnd)
  apply (distinct.and okay).of_eq
  intro d
  simp only [candidate,distinct3,decide_not,Function.comp_apply]

theorem choiceM (W : Bin e w) (left : Bool) (I : U e i) : U e (fun d => choice (w d) left (i d)) :=
  pickM (limitM W) (candidateM (qfst.comp W) left (qfst.comp I) qsnd)

theorem allRowsM (W : Bin e w) : B e (fun d => allRows (w d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp W
  let test (b : Bool) := qlt (choiceM outer b qsnd) (limitM outer)
  exact (dimensionM W).forall_lt ((test true).and (test false))

end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost
open PaperLib.Computability (polyTime_list_append)
variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {x y i c : D → ℕ}

theorem stubsM (W : Bin e w) : U e (fun d => stubs (w d)) := qmul (dimensionM W) (dimensionM W)
theorem rowM (W : Bin e w) (X : U e x) : U e (fun d => rowId (w d) (x d)) := qdiv X (dimensionM W)
theorem colM (W : Bin e w) (X : U e x) : U e (fun d => colId (w d) (x d)) := qmod X (dimensionM W)
theorem liveM (W : Bin e w) (X : U e x) : B e (fun d => liveAt (w d) (x d)) :=
  valueM W (rowM W X) (colM W X) (qconst 0)
theorem freeM (W : Bin e w) (X : U e x) : B e (fun d => freeAt (w d) (x d)) :=
  (liveM W X).and (qeq (pinNumberM W (rowM W X) (colM W X)) (qconst 0))
theorem locationM (W : Bin e w) (left : Bool) (I : U e i) (C : U e c) :
    U e (fun d => location (w d) left (i d) (c d)) := coordM (dimensionM W) (choiceM W left I) C

theorem finalColorM (W : Bin e w) (X : U e x) : U e (fun d => finalColor (w d) (x d)) := by
  let test (k : ℕ) := qeq (rowM W X) (locationM W false (colM W X) (qconst k))
  apply ((test 0).ite (qconst 0) ((test 1).ite (qconst 1) (qconst 2))).of_eq
  intro d; simp [finalColor]

theorem targetM (W : Bin e w) (X : U e x) : U e (fun d => targetAt (w d) (x d)) :=
  (liveM W X).ite (qadd (qmul (colM W X) (dimensionM W)) (locationM W true (colM W X) (finalColorM W X))) X

theorem classM (W : Bin e w) (phase : ℕ) (X : U e x) : U e (fun d => classAt (w d) phase (x d)) := by
  let rest := qadd (dimensionM W) X
  by_cases a : phase=0
  · exact ((freeM W X).ite (rowM W X) rest).of_eq (fun d => by simp [classAt,a])
  by_cases b : phase=1
  · exact ((liveM W X).ite (colM W X) rest).of_eq (fun d => by simp [classAt,b])
  exact (finalColorM W X).of_eq (fun d => by simp [classAt,a,b])

def emit (p : ℕ × ℕ) := OMA.S_mo_464686.encodeIndex p.1 ++ OMA.S_mo_464686.encodeIndex p.2
theorem oneM (W : Bin e w) (X : U e x) (Y : U e y) (phase : ℕ) :
    Bin e (fun d => if x d≠y d ∧ classAt (w d) phase (x d)=classAt (w d) phase (y d)
      then emit (x d,y d) else []) := by
  let test := (qeq X Y).not.and (qeq (classM W phase X) (classM W phase Y))
  let body := polyTime_list_append (putDelimit (binary X)) (putDelimit (binary Y))
  apply (test.ite body (qconst [])).of_eq
  intro d; simp [emit,OMA.S_mo_464686.encodeIndex]

theorem filter_body (w : Word) (phase x : ℕ) (ys : List ℕ) :
    ys.flatMap (fun y => if x≠y ∧ classAt w phase x=classAt w phase y then emit (x,y) else []) =
      (((ys.filter (fun y => decide (x≠y ∧ classAt w phase x=classAt w phase y))).map (fun y => (x,y))).flatMap emit) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x≠y ∧ classAt w phase x=classAt w phase y
    · simp only [List.flatMap_cons,if_pos h,List.filter_cons,decide_eq_true h,List.map_cons,if_true,ih]
    · simp only [List.flatMap_cons,if_neg h,List.filter_cons,decide_eq_false h,Bool.false_eq_true,if_false,List.nil_append,ih]

theorem bandM (W : Bin e w) (phase : ℕ) : Bin e (fun d => (band (w d) phase).flatMap emit) := by
  let outer := (qfst (eb:=unaryUnit)).comp W
  let inner := (qfst (eb:=unaryUnit)).comp outer
  let a := (qfst (eb:=unaryUnit)).comp (qsnd (ea:=e) (eb:=unaryUnit))
  let row := (stubsM outer).build_flatMap_bool (oneM inner a qsnd phase)
  apply ((stubsM W).build_flatMap_bool row).of_eq
  intro d
  simp only [Function.comp_apply,band,List.flatMap_assoc,filter_body]

theorem writeM (W : Bin e w) : Bin e (fun d => write (w d)) := by
  let next := targetM ((qfst (eb:=unaryUnit)).comp W) qsnd
  let target := putDelimit ((stubsM W).build_flatMap_bool (putDelimit (binary next)))
  let swaps := polyTime_list_append (polyTime_list_append (bandM W 0) (bandM W 1)) (bandM W 2)
  let reject := qconst (ea:=e) (eb:=id) (encodeInstance [1,0] [])
  apply ((allRowsM W).ite (polyTime_list_append target swaps) reject).of_eq
  intro d
  cases h : allRows (w d) <;> simp [write,output,h,encodeInstance,encodeWords,List.flatMap_map,
    OMA.S_mo_464686.encodeIndex,List.append_assoc]
  rfl
end OrderedSwaps.Table
end

section
namespace OrderedSwaps.Table
open OMA.S_mo_464686
theorem switches_obligation : OMA.R_mo_464686_R1_H2_R1.H3 := by
  refine ⟨write,?_,?_⟩
  · rintro g ⟨M,_⟩
    obtain ⟨R⟩ := writeM (e:=id) (w:=g) ⟨M⟩
    exact TM2Fin.finitize R
  · intro n T regular
    exact correct T regular
end OrderedSwaps.Table
end

theorem OMA.solution : OMA.R_mo_464686_R1_H2_R1.H3 := OrderedSwaps.Table.switches_obligation
