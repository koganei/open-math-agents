import OMAReductions.R_mo_464686_R1_H2_R1
import Mathlib

namespace SwapsPrecolor.Model


def pathEdges {n : ℕ} (a : Fin 4 → Fin n) : Finset (Sym2 (Fin n)) :=
  {s(a 0, a 1), s(a 1, a 2), s(a 2, a 3)}

def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin 4 → Fin n) : Prop :=
  Function.Injective a ∧ G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3)

def Extends {n : ℕ} (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)) : Prop :=
  ∃ parts : Finset (Finset (Sym2 (Fin n))),
    (∀ a ∈ paths, IsPath G a ∧ pathEdges a ∈ parts) ∧
    (∀ P ∈ parts, ∃ a, IsPath G a ∧ P = pathEdges a) ∧
    (∀ e ∈ G.edgeSet, ∃! P, P ∈ parts ∧ e ∈ P)

noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n))
    (paths : List (Fin 4 → Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)) ++
    (paths.flatMap fun a => (List.finRange 4).flatMap fun i =>
      (List.finRange n).map fun v => decide (v = a i))

def Recognition (input : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (paths : List (Fin 4 → Fin n)),
    encode G paths = input ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧
    (∀ e ∈ G.edgeSet, ¬G.IsBridge e) ∧ Extends G paths

/-- Polynomial-time computation using only finite stack alphabets. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ s, Finite (machine.tm.Γ s)

/-- Prefix the input with a unary length so the following witness can be decoded. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ [false] ++ p.1 ++ p.2

/-- A language has polynomial-length witnesses and a polynomial-time verifier. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Every NP language has a polynomial-time many-one reduction to this language. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ P : List Bool → Prop, InNP P →
    ∃ reduce : List Bool → List Bool, PolyTime id id reduce ∧
      ∀ input, P input ↔ L (reduce input)

end SwapsPrecolor.Model

/-! A finite-alphabet polynomial-time reduction from raw signed NAE-3-SAT words to cubic bipartite path-extension instances, including malformed words. Fiala supplied the original precoloring gadgets. @grp06 gave the earlier two-block substitution. Credit: @koganei for the graph machine and its proofs. -/

section
namespace PathExtension.PairMachine
open StateTransition
def oneStep {α : Type} {f : α → Option α} {a b : α} (h : f a=some b) :
    EvalsToInTime f a (some b) 1 := ⟨⟨1,h⟩,Nat.le_refl _⟩

def prepend {α : Type} {f : α → Option α} {a b z : α} {m : ℕ} (h : f a=some b)
    (run : EvalsToInTime f b (some z) m) : EvalsToInTime f a (some z) (m+1) :=
  EvalsToInTime.trans _ 1 m _ _ _ (oneStep h) run

theorem replicate_move (n : ℕ) (cs : List Bool) :
    List.replicate n true++true::cs=true::(List.replicate n true++cs) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (true :: ·) ih
end PathExtension.PairMachine

namespace PathExtension.Frame
open Turing TM2 StateTransition SwapsPrecolor.Model

/-- The certificate is the first field in the separator encoding used by CLRS-Lean. -/
def separated (p : List Bool × List Bool) : List (Option Bool) :=
  p.2.map some ++ [none] ++ p.1.map some

inductive Tape | input | marks | buffer | output deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.input,.marks,.buffer,.output}, by intro k; cases k <;> decide⟩

theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    (l : a.l=b.l) (v : a.var=b.var) (s : ∀ k, a.stk k=b.stk k) : a=b := by
  cases a; cases b; congr
  exact funext s

namespace ToSeparator
open Tape
abbrev alphabet : Tape → Type
  | output => Option Bool
  | _ => Bool

abbrev Cmd := TM2.Stmt alphabet (Fin 5) (Option Bool)
def jump (i : Fin 5) : Cmd := .load (fun _ => none) (.goto (fun _ => i))
def prog (i : Fin 5) : Cmd := ![
  .pop input (fun _ x => x) (.branch (fun x => x.getD false) (.push marks (fun _ => true) (jump 0)) (jump 1)),
  .pop marks (fun _ x => x) (.branch Option.isSome
    (.pop input (fun _ x => x) (.push buffer (fun x => x.getD false) (jump 1))) (jump 2)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 2)) (.push output (fun _ => none) (jump 3))),
  .pop input (fun _ x => x) (.branch Option.isSome (.push buffer (fun x => x.getD false) (jump 3)) (jump 4)),
  .pop buffer (fun _ x => x) (.branch Option.isSome (.push output id (jump 4)) (.load (fun _ => none) .halt))] i

abbrev machine : FinTM2 where
  K := Tape
  k₀ := input
  k₁ := output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

def cf (i : Option (Fin 5)) (xs cs rs : List Bool) (out : List (Option Bool)) : machine.Cfg :=
  ⟨i,none,fun | input => xs | marks => cs | buffer => rs | output => out⟩

theorem head_bit (xs cs : List Bool) : machine.step (cf (some 0) (true::xs) cs [] []) =
    some (cf (some 0) xs (true::cs) [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem head_end (xs cs : List Bool) : machine.step (cf (some 0) (false::xs) cs [] []) =
    some (cf (some 1) xs cs [] []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_x (b : Bool) (xs cs rs : List Bool) : machine.step (cf (some 1) (b::xs) (true::cs) rs []) =
    some (cf (some 1) xs cs (b::rs) []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_end (xs rs : List Bool) : machine.step (cf (some 1) xs [] rs []) =
    some (cf (some 2) xs [] rs []) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_x (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] (b::rs) out) =
    some (cf (some 2) w [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem separator (w : List Bool) (out : List (Option Bool)) : machine.step (cf (some 2) w [] [] out) =
    some (cf (some 3) w [] [] (none::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem copy_w (b : Bool) (w rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) (b::w) [] rs out) =
    some (cf (some 3) w [] (b::rs) out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch_w (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 3) [] [] rs out) =
    some (cf (some 4) [] [] rs out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem restore_w (b : Bool) (rs : List Bool) (out : List (Option Bool)) : machine.step (cf (some 4) [] [] (b::rs) out) =
    some (cf (some 4) [] [] rs (some b::out)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem finish (out : List (Option Bool)) : machine.step (cf (some 4) [] [] [] out) =
    some (cf none [] [] [] out) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

def header (n : ℕ) (xs cs : List Bool) : EvalsToInTime machine.step
    (cf (some 0) (List.replicate n true++false::xs) cs [] [])
    (some (cf (some 1) xs (List.replicate n true++cs) [] [])) (n+1) := by
  induction n generalizing cs with
  | zero => exact PairMachine.oneStep (head_end _ _)
  | succ n ih =>
    simpa [List.replicate_succ,PairMachine.replicate_move] using
      PairMachine.prepend (head_bit _ cs) (ih (true::cs))

def stageX (x w rs : List Bool) : EvalsToInTime machine.step
    (cf (some 1) (x++w) (List.replicate x.length true) rs [])
    (some (cf (some 2) w [] (x.reverse++rs) [])) (x.length+1) := by
  induction x generalizing rs with
  | nil => exact PairMachine.oneStep (copy_end _ _)
  | cons b xs ih =>
    simpa [List.replicate_succ,List.append_assoc] using
      PairMachine.prepend (copy_x b (xs++w) _ rs) (ih (b::rs))

def emitX (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 2) w [] rs out) (some (cf (some 3) w [] [] (none::(rs.reverse.map some++out)))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (separator _ _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_x b w rs out) (ih (some b::out))

def stageW (w rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 3) w [] rs out) (some (cf (some 4) [] [] (w.reverse++rs) out)) (w.length+1) := by
  induction w generalizing rs with
  | nil => exact PairMachine.oneStep (switch_w _ _)
  | cons b w ih =>
    simpa [List.append_assoc] using PairMachine.prepend (copy_w b w rs out) (ih (b::rs))

def emitW (rs : List Bool) (out : List (Option Bool)) : EvalsToInTime machine.step
    (cf (some 4) [] [] rs out) (some (cf none [] [] [] (rs.reverse.map some++out))) (rs.length+1) := by
  induction rs generalizing out with
  | nil => exact PairMachine.oneStep (finish _)
  | cons b rs ih =>
    simpa [List.append_assoc] using PairMachine.prepend (restore_w b rs out) (ih (some b::out))

def run (x w : List Bool) : TM2OutputsInTime machine (encodePair (x,w)) (some (separated (x,w)))
    (3*x.length+2*w.length+5) := by
  have a := header x.length (x++w) []
  have b := stageX x w []
  have c := emitX w x.reverse []
  have d := stageW w [] (none::x.map some)
  have e := emitW w.reverse (none::x.map some)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c d e
  have ab := EvalsToInTime.trans _ _ _ _ _ _ a b
  have abc := EvalsToInTime.trans _ _ _ _ _ _ ab c
  have de := EvalsToInTime.trans _ _ _ _ _ _ d e
  have all := EvalsToInTime.trans _ _ _ _ _ _ abc de
  have i : initList machine (encodePair (x,w)) =
      cf (some 0) (List.replicate x.length true++false::(x++w)) [] [] [] := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change encodePair (x,w) = _
      simp [encodePair,cf,List.append_assoc]
  have o : haltList machine (separated (x,w)) = cf none [] [] [] (w.map some++none::x.map some) := by
    apply cfg_ext
    · rfl
    · rfl
    · intro k
      cases k <;> try rfl
      change separated (x,w) = _
      simp [separated,cf,List.append_assoc]
  change EvalsToInTime _ (initList machine _) (some (haltList machine _)) _
  rw [i,o]
  convert all using 1; omega

noncomputable def compiler : TM2ComputableInPolyTime encodePair separated id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Option Bool)
  time := 2*Polynomial.X+5
  outputsFun := by
    rintro ⟨x,w⟩
    have r := run x w
    change TM2OutputsInTime machine ((encodePair (x,w)).map id) (some ((separated (x,w)).map id)) _
    rw [List.map_id,List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encodePair]; omega)}

end ToSeparator
end PathExtension.Frame

/-! Restrict the working alphabets of a Mathlib TM2 to the finitely many symbols it can
push. Retain all input and output letters so the alphabet equivalences are preserved. -/
namespace PathExtension.FiniteAlphabet
open Turing TM2 StateTransition
noncomputable section
open scoped Classical

section Instructions
variable {K Λ σ : Type} {Γ : K → Type} [Fintype σ]

/-- Every symbol a syntactic push instruction could write at any control state. -/
def writes : Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f q => Finset.univ.image (fun v => ⟨k,f v⟩) ∪ writes q
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => writes q ∪ writes r
  | .goto _ | .halt => ∅

variable (P : Finset (Sigma Γ))
abbrev Letter (k : K) := { x : Γ k // (⟨k,x⟩ : Sigma Γ) ∈ P }

instance letterFinite (k : K) : Finite (Letter P k) :=
  Finite.of_injective (fun x : Letter P k => (⟨⟨k,x.1⟩,x.2⟩ : P)) (by
    intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h))

def restrict : (q : Stmt Γ Λ σ) → writes q ⊆ P → Stmt (Letter P) Λ σ
  | .push k f q,h => .push k
      (fun v => ⟨f v,h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))⟩)
      (restrict q (Finset.Subset.trans Finset.subset_union_right h))
  | .peek k f q,h => .peek k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .pop k f q,h => .pop k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .load f q,h => .load f (restrict q h)
  | .branch f q r,h => .branch f (restrict q (Finset.Subset.trans Finset.subset_union_left h))
      (restrict r (Finset.Subset.trans Finset.subset_union_right h))
  | .goto f,_ => .goto f
  | .halt,_ => .halt

def eraseStacks (s : ∀ k, List (Letter P k)) (k : K) : List (Γ k) := (s k).map Subtype.val

def erase (c : TM2.Cfg (Letter P) Λ σ) : TM2.Cfg Γ Λ σ := ⟨c.l,c.var,eraseStacks P c.stk⟩

omit [Fintype σ] in
theorem erase_injective : Function.Injective (erase (Λ := Λ) (σ := σ) P) := by
  intro a b e
  cases a with | mk al av a =>
    cases b with | mk bl bv b =>
      obtain ⟨rfl,rfl,h⟩ := TM2.Cfg.mk.inj e
      congr
      funext k
      exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun h k)

variable [DecidableEq K]

theorem erase_update (s : ∀ k, List (Letter P k)) (j : K) (t : List (Letter P j)) :
    eraseStacks P (Function.update s j t) = Function.update (eraseStacks P s) j (t.map Subtype.val) := by
  funext k
  by_cases h : k=j
  · subst k; simp [eraseStacks]
  · simp [eraseStacks, Function.update_of_ne h]

theorem restrict_step (q : Stmt Γ Λ σ) (h : writes q ⊆ P) (v : σ) (s : ∀ k, List (Letter P k)) :
    erase P (TM2.stepAux (restrict P q h) v s) = TM2.stepAux q v (eraseStacks P s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [restrict,TM2.stepAux,ih,erase_update,List.map_cons]
    rfl
  | peek k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h]
    cases e : s k <;> simp [eraseStacks,e]
  | pop k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h,erase_update]
    cases e : s k <;> simp [eraseStacks,e]
  | load f q ih => exact ih _ _ _
  | branch f q r iq ir =>
    cases hfv : f v <;> simp [restrict,TM2.stepAux,hfv,iq,ir]
  | goto f => rfl
  | halt => rfl
end Instructions

section Bundle
variable (tm : FinTM2) [outFin : Fintype (tm.Γ tm.k₁)]
local instance stateFintype (t : FinTM2) : Fintype t.σ := t.σFin
local instance labelFintype (t : FinTM2) : Fintype t.Λ := t.ΛFin
local instance inputFintype (t : FinTM2) : Fintype (t.Γ t.k₀) := t.Γk₀Fin

def palette : Finset (Sigma tm.Γ) :=
  (Finset.univ.biUnion fun l => writes (tm.m l)) ∪
    Finset.univ.image (fun x : tm.Γ tm.k₀ => ⟨tm.k₀,x⟩) ∪
    Finset.univ.image (fun y : tm.Γ tm.k₁ => ⟨tm.k₁,y⟩)

theorem writes_sub (l : tm.Λ) : writes (tm.m l) ⊆ palette tm := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩))

theorem input_mem (x : tm.Γ tm.k₀) : (⟨tm.k₀,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))

theorem output_mem (x : tm.Γ tm.k₁) : (⟨tm.k₁,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

def compact : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := Letter (palette tm)
  Γk₀Fin := Fintype.ofFinite _
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  m l := restrict (palette tm) (tm.m l) (writes_sub tm l)

def inputEquiv : (compact tm).Γ (compact tm).k₀ ≃ tm.Γ tm.k₀ where
  toFun := Subtype.val
  invFun x := ⟨x,input_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outputEquiv : (compact tm).Γ (compact tm).k₁ ≃ tm.Γ tm.k₁ where
  toFun := Subtype.val
  invFun x := ⟨x,output_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def forget (c : (compact tm).Cfg) : tm.Cfg := erase (palette tm) c

theorem forget_step (c : (compact tm).Cfg) :
    ((compact tm).step c).map (forget tm) = tm.step (forget tm c) := by
  obtain ⟨_|l,v,s⟩ := c
  · rfl
  · exact congrArg some (restrict_step (palette tm) _ _ v s)

theorem initList_same (t : FinTM2) (xs : List (t.Γ t.k₀)) : (initList t xs).stk t.k₀ = xs := by
  unfold initList
  dsimp only
  rw [dif_pos (rfl : t.k₀=t.k₀)]
  rfl

theorem haltList_same (t : FinTM2) (xs : List (t.Γ t.k₁)) : (haltList t xs).stk t.k₁ = xs := by
  unfold haltList
  dsimp only
  rw [dif_pos (rfl : t.k₁=t.k₁)]
  rfl

theorem forget_init (w : List (tm.Γ tm.k₀)) :
    forget tm (initList (compact tm) (w.map (inputEquiv tm).symm)) = initList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₀
  · subst k
    change (((initList (compact tm) _).stk (compact tm).k₀).map Subtype.val) = (initList tm w).stk tm.k₀
    rw [initList_same,initList_same]
    exact (Equiv.listEquivOfEquiv (inputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,initList,compact,h]

theorem forget_halt (w : List (tm.Γ tm.k₁)) :
    forget tm (haltList (compact tm) (w.map (outputEquiv tm).symm)) = haltList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₁
  · subst k
    change (((haltList (compact tm) _).stk (compact tm).k₁).map Subtype.val) = (haltList tm w).stk tm.k₁
    rw [haltList_same,haltList_same]
    exact (Equiv.listEquivOfEquiv (outputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,haltList,compact,h]

theorem forget_iterate (c : Option (compact tm).Cfg) (n : ℕ) :
    ((flip bind (compact tm).step)^[n] c).map (forget tm) = (flip bind tm.step)^[n] (c.map (forget tm)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases c with
    | none => rfl
    | some c => rw [show (flip bind (compact tm).step) (some c) = (compact tm).step c from rfl,forget_step]; rfl

def compactRun {x : List (tm.Γ tm.k₀)} {y : List (tm.Γ tm.k₁)} {m : ℕ}
    (r : TM2OutputsInTime tm x (some y) m) :
    TM2OutputsInTime (compact tm) (x.map (inputEquiv tm).symm) (some (y.map (outputEquiv tm).symm)) m := by
  refine ⟨⟨r.steps,?_⟩,r.steps_le_m⟩
  let steps := r.steps
  change (flip bind (compact tm).step)^[steps] _ = _
  apply Option.map_injective (erase_injective (palette tm))
  change ((flip bind (compact tm).step)^[steps] _).map (forget tm) = some (forget tm (haltList _ _))
  simp only [forget_iterate,Option.map_some,forget_init,forget_halt]
  exact r.evals_in_steps

end Bundle

/-- Over finite output alphabets, Mathlib machines need no separate working-alphabet assumption. -/
def normalize {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) : TM2ComputableInPolyTime ea eb f := by
  letI : Fintype (m.tm.Γ m.tm.k₁) := Fintype.ofEquiv B m.outputAlphabet.symm
  exact {
    tm := compact m.tm
    inputAlphabet := (inputEquiv m.tm).trans m.inputAlphabet
    outputAlphabet := (outputEquiv m.tm).trans m.outputAlphabet
    time := m.time
    outputsFun := fun a => by
      have r := compactRun m.tm (m.outputsFun a)
      simp only [List.map_map] at r
      exact r }

theorem normalize_finite {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (s : (normalize m).tm.K) : Finite ((normalize m).tm.Γ s) :=
  letterFinite _ _

theorem poly_iff {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} :
    SwapsPrecolor.Model.PolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) :=
  ⟨fun ⟨m,_⟩ => ⟨m⟩,fun ⟨m⟩ => ⟨normalize m,normalize_finite m⟩⟩

end
end PathExtension.FiniteAlphabet

namespace PathExtension.Records
open Turing TM2 StateTransition

/-- Every record ends in a delimiter, including an empty record. -/
def pack {A : Type} (xs : List (List A)) : List (Option A) :=
  xs.flatMap (fun x => x.map some ++ [none])

theorem pack_length {A : Type} (xs : List (List A)) : (pack xs).length = (xs.map List.length).sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x.map some ++ [none]) ++ pack xs).length=_
    simp [ih]; omega

inductive Tape | input | buffer | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.buffer,.archive,.output},fun x => by cases x <;> decide⟩
inductive Stage | scan | loadRecord | collect | reverseOutput deriving DecidableEq
instance : Fintype Stage := ⟨{.scan,.loadRecord,.collect,.reverseOutput},fun x => by cases x <;> decide⟩

section
variable (m : FinTM2)
abbrev A := m.Γ m.k₀
abbrev B := m.Γ m.k₁
abbrev K := m.K ⊕ Tape
abbrev Label := m.Λ ⊕ Stage
abbrev alphabet : K m → Type
  | .inl k => m.Γ k
  | .inr .input => Option (A m)
  | .inr .buffer => A m
  | .inr .archive | .inr .output => Option (B m)

structure Mem where
  inner : m.σ
  readInput : Option (Option (A m)) := none
  readA : Option (A m) := none
  readB : Option (B m) := none
  readOutput : Option (Option (B m)) := none

local instance innerState : Fintype m.σ := m.σFin
local instance inputFintype : Fintype (A m) := m.Γk₀Fin
local instance labels : Fintype m.Λ := m.ΛFin
local instance stackKeys : Fintype m.K := m.kFin

instance [Fintype (B m)] : Fintype (Mem m) :=
  Fintype.ofEquiv (m.σ × Option (Option (A m)) × Option (A m) × Option (B m) × Option (Option (B m)))
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
     fun x => (x.inner,x.readInput,x.readA,x.readB,x.readOutput),fun _ => rfl,fun _ => rfl⟩

abbrev Cmd := TM2.Stmt (alphabet m) (Label m) (Mem m)
def resetMem (s : m.σ) : Mem m := {inner := s}
def jump (dest : Label m) : Cmd m := .load (fun _ => resetMem m m.initialState) (.goto (fun _ => dest))

/-- The caller leaves its input suffix and accumulated output on disjoint stackStore. -/
def call : m.Stmt → Cmd m
  | .push k f q => .push (.inl k) (fun s => f s.inner) (call q)
  | .peek k f q => .peek (.inl k) (fun s a => {s with inner := f s.inner a}) (call q)
  | .pop k f q => .pop (.inl k) (fun s a => {s with inner := f s.inner a}) (call q)
  | .load f q => .load (fun s => {s with inner := f s.inner}) (call q)
  | .branch f p q => .branch (fun s => f s.inner) (call p) (call q)
  | .goto f => .goto (fun s => .inl (f s.inner))
  | .halt => .goto (fun _ => .inr .collect)

def program [Inhabited (A m)] : Label m → Cmd m
  | .inl l => call m (m.m l)
  | .inr .scan =>
    .pop (.inr .input) (fun s t => {s with readInput := t})
      (.branch (fun s => s.readInput.isSome)
        (.branch (fun s => s.readInput.join.isSome)
          (.push (.inr .buffer) (fun s => s.readInput.join.getD default) (jump m (.inr .scan)))
          (jump m (.inr .loadRecord)))
        (jump m (.inr .reverseOutput)))
  | .inr .loadRecord =>
    .pop (.inr .buffer) (fun s a => {s with readA := a})
      (.branch (fun s => s.readA.isSome)
        (.push (.inl m.k₀) (fun s => s.readA.getD default) (jump m (.inr .loadRecord)))
        (jump m (.inl m.main)))
  | .inr .collect =>
    .pop (.inl m.k₁) (fun s b => {s with readB := b})
      (.branch (fun s => s.readB.isSome)
        (.push (.inr .archive) Mem.readB (jump m (.inr .collect)))
        (.push (.inr .archive) (fun _ => none) (jump m (.inr .scan))))
  | .inr .reverseOutput =>
    .pop (.inr .archive) (fun s t => {s with readOutput := t})
      (.branch (fun s => s.readOutput.isSome)
        (.push (.inr .output) (fun s => s.readOutput.join) (jump m (.inr .reverseOutput)))
        (.load (fun _ => resetMem m m.initialState) .halt))

abbrev machine [Inhabited (A m)] [Fintype (B m)] : FinTM2 where
  K := K m
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := alphabet m
  Γk₀Fin := inferInstanceAs (Fintype (Option (A m)))
  Λ := Label m
  main := .inr .scan
  σ := Mem m
  initialState := resetMem m m.initialState
  m := program m

def stackStore (inner : ∀ k,List (m.Γ k)) (input : List (Option (A m))) (buffer : List (A m))
    (archive output : List (Option (B m))) : ∀ k,List (alphabet m k)
  | .inl k => inner k
  | .inr .input => input
  | .inr .buffer => buffer
  | .inr .archive => archive
  | .inr .output => output

def cfg [Inhabited (A m)] [Fintype (B m)] (label : Option (Label m)) (v : m.σ) (inner : ∀ k,List (m.Γ k))
    (input : List (Option (A m))) (buffer : List (A m)) (archive output : List (Option (B m))) :
    (machine m).Cfg := ⟨label,resetMem m v,stackStore m inner input buffer archive output⟩

theorem stack_update (s : ∀ k,List (m.Γ k)) (x b a y) (k : m.K) (w : List (m.Γ k)) :
    Function.update (stackStore m s x b a y) (.inl k) w = stackStore m (Function.update s k w) x b a y := by
  funext i
  cases i with
  | inl j =>
    by_cases h : j=k
    · subst j; simp [stackStore,Function.update]
    · simp [Function.update,stackStore,h]
  | inr j => cases j <;> simp [stackStore,Function.update]
end
end PathExtension.Records

namespace PathExtension.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def during (input : List (Option (A m))) (archive : List (Option (B m))) (c : m.Cfg) : (machine m).Cfg :=
  cfg m (some (c.l.elim (.inr .collect) Sum.inl)) c.var c.stk input [] archive []

theorem call_aux (x : List (Option (A m))) (a : List (Option (B m))) (cmd : m.Stmt)
    (v : m.σ) (s : ∀ k,List (m.Γ k)) :
    TM2.stepAux (call m cmd) (resetMem m v) (stackStore m s x [] a []) = during m x a (TM2.stepAux cmd v s) := by
  induction cmd generalizing v s with
  | push k f q ih =>
    exact (congrArg (TM2.stepAux (call m q) (resetMem m v)) (stack_update m s x [] a [] k (f v::s k))).trans (ih _ _)
  | pop k f q ih =>
    exact (congrArg (TM2.stepAux (call m q) (resetMem m (f v (s k).head?))) (stack_update m s x [] a [] k (s k).tail)).trans (ih _ _)
  | peek k f q ih =>
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ip iq =>
    cases e : f v <;> simp [call,TM2.stepAux,resetMem,e]
    · exact iq _ _
    · exact ip _ _
  | goto | halt => rfl

theorem call_step (x : List (Option (A m))) (a : List (Option (B m))) (c d : m.Cfg) (h : m.step c=some d) :
    (machine m).step (during m x a c)=some (during m x a d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some d at h
    cases h
    exact congrArg some (call_aux m x a _ v s)

/-- A successful run can be embedded even when its final configuration returns to a caller. -/
def liftRun {X Y : Type} {f : X → Option X} {g : Y → Option Y} (tr : X → Y)
    (one : ∀ x y,f x=some y → g (tr x)=some (tr y)) {x y : X} {n : ℕ}
    (h : EvalsToInTime f x (some y) n) : EvalsToInTime g (tr x) (some (tr y)) n := by
  have aux (k : ℕ) (u v : X) (e : (flip Option.bind f)^[k] (some u)=some v) :
      (flip Option.bind g)^[k] (some (tr u))=some (tr v) := by
    induction k generalizing u v with
    | zero => exact congrArg (Option.map tr) e
    | succ k ih =>
      rw [Function.iterate_succ_apply] at e ⊢
      change (flip Option.bind f)^[k] (f u)=some v at e
      change (flip Option.bind g)^[k] (g (tr u))=some (tr v)
      cases z : f u with
      | none =>
        rw [z] at e
        have nil : (flip Option.bind f)^[k] none=none := by
          clear ih e
          induction k with
          | zero => rfl
          | succ k hi => rw [Function.iterate_succ_apply]; exact hi
        rw [nil] at e
        cases e
      | some u' =>
        rw [one u u' z]
        exact ih u' v (by rwa [z] at e)
  exact ⟨⟨h.steps,aux _ _ _ h.evals_in_steps⟩,h.steps_le_m⟩

def invoke (x : List (Option (A m))) (a : List (Option (B m))) (raw : List (A m)) (out : List (B m)) (n : ℕ)
    (h : TM2OutputsInTime m raw (some out) n) :
    EvalsToInTime (machine m).step (during m x a (initList m raw)) (some (during m x a (haltList m out))) n :=
  liftRun (during m x a) (call_step m x a) h

end PathExtension.Records

namespace PathExtension.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def emptyInner : ∀ k,List (m.Γ k) := fun _ => []
def onlyStack (k : m.K) (w : List (m.Γ k)) := Function.update (emptyInner m) k w

omit [Inhabited (A m)] [Fintype (B m)] in
theorem only_at (k : m.K) (w : List (m.Γ k)) : onlyStack m k w k=w := Function.update_self ..

omit [Inhabited (A m)] [Fintype (B m)] in
theorem only_empty (k : m.K) : onlyStack m k []=emptyInner m := by
  funext j; by_cases e : j=k
  · subst j; simp [onlyStack,Function.update,emptyInner]
  · simp [onlyStack,Function.update,e,emptyInner]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem buffer_update (r : ∀ k,List (m.Γ k)) (x b a y) (buf : List (A m)) :
    Function.update (stackStore m r x b a y) (.inr .buffer) buf=stackStore m r x buf a y := by
  funext i; rcases i with k|t
  · rfl
  · cases t <;> rfl

omit [Inhabited (A m)] [Fintype (B m)] in
theorem archive_update (r : ∀ k,List (m.Γ k)) (x b a y) (acc : List (Option (B m))) :
    Function.update (stackStore m r x b a y) (.inr .archive) acc=stackStore m r x b acc y := by
  funext i; rcases i with k|t
  · rfl
  · cases t <;> rfl

def scanCfg (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .scan)) m.initialState (emptyInner m) x b a []

def loadCfg (x : List (Option (A m))) (b w : List (A m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .loadRecord)) m.initialState (onlyStack m m.k₀ w) x b a []

def collectCfg (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :=
  cfg m (some (.inr .collect)) m.initialState (onlyStack m m.k₁ w) x [] a []

def drainCfg (a y : List (Option (B m))) :=
  cfg m (some (.inr .reverseOutput)) m.initialState (emptyInner m) [] [] a y

theorem cfg_ext {c d : (machine m).Cfg} (code : c.l=d.l) (memory : c.var=d.var)
    (tapes : ∀ k,c.stk k=d.stk k) : c=d := by
  cases c; cases d; congr; exact funext tapes

theorem scan_one (s : A m) (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    (machine m).step (scanCfg m (some s::x) b a)=some (scanCfg m x (s::b) a) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem scan_sep (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    (machine m).step (scanCfg m (none::x) b a)=some (loadCfg m x b [] a) := by
  unfold loadCfg
  rw [only_empty]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem scan_done (a : List (Option (B m))) :
    (machine m).step (scanCfg m [] [] a)=some (drainCfg m a []) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem load_one (s : A m) (x : List (Option (A m))) (b w : List (A m)) (a : List (Option (B m))) :
    (machine m).step (loadCfg m x (s::b) w a)=some (loadCfg m x b (s::w) a) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  let r := onlyStack m m.k₀ w
  change (Function.update (Function.update (stackStore m r x (s::b) a []) (.inr .buffer) b)
    (.inl m.k₀) (s::r m.k₀)) k = stackStore m (onlyStack m m.k₀ (s::w)) x b a [] k
  rw [buffer_update,stack_update,show r m.k₀=w from only_at ..]
  unfold r onlyStack
  rw [Function.update_idem]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem init_store (w : List (A m)) : (initList m w).stk=onlyStack m m.k₀ w := by
  funext j; by_cases h : j=m.k₀
  · subst j; simp [initList,onlyStack,Function.update]
  · simp [initList,onlyStack,emptyInner,Function.update,h]

omit [Inhabited (A m)] [Fintype (B m)] in
theorem halt_store (w : List (B m)) : (haltList m w).stk=onlyStack m m.k₁ w := by
  funext j; by_cases h : j=m.k₁
  · subst j; simp [haltList,onlyStack,Function.update]
  · simp [haltList,onlyStack,emptyInner,Function.update,h]

theorem load_done (x : List (Option (A m))) (w : List (A m)) (a : List (Option (B m))) :
    (machine m).step (loadCfg m x [] w a)=some (during m x a (initList m w)) := by
  unfold during
  rw [init_store]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem returned (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :
    during m x a (haltList m w)=collectCfg m x w a := by unfold during collectCfg; rw [halt_store]; rfl

theorem collect_one (s : B m) (x : List (Option (A m))) (w : List (B m)) (a : List (Option (B m))) :
    (machine m).step (collectCfg m x (s::w) a)=some (collectCfg m x w (some s::a)) := by
  let r := onlyStack m m.k₁ (s::w)
  have top : stackStore m r x [] a [] (.inl m.k₁)=s::w := only_at ..
  change some (TM2.stepAux (program m (.inr .collect)) (resetMem m m.initialState) (stackStore m r x [] a []))=_
  simp only [program,TM2.stepAux,top,jump]
  apply congrArg some
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m r x [] a []) (.inl m.k₁) w)
    (.inr .archive) (some s::a)) k=stackStore m (onlyStack m m.k₁ w) x [] (some s::a) [] k
  rw [stack_update,archive_update]
  unfold r onlyStack
  rw [Function.update_idem]

theorem collect_done (x : List (Option (A m))) (a : List (Option (B m))) :
    (machine m).step (collectCfg m x [] a)=some (scanCfg m x [] (none::a)) := by
  unfold collectCfg
  rw [only_empty]
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m (emptyInner m) x [] a []) (.inl m.k₁) [])
    (.inr .archive) (none::a)) k=stackStore m (emptyInner m) x [] (none::a) [] k
  rw [stack_update,archive_update,show Function.update (emptyInner m) m.k₁ []=emptyInner m from only_empty ..]

theorem drain_one (s : Option (B m)) (a y : List (Option (B m))) :
    (machine m).step (drainCfg m (s::a) y)=some (drainCfg m a (s::y)) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem drain_done (y : List (Option (B m))) :
    (machine m).step (drainCfg m [] y)=some (haltList (machine m) y) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl

theorem start (x : List (Option (A m))) : initList (machine m) x=scanCfg m x [] [] := by
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  rintro (j|t)
  · rfl
  · cases t <;> rfl
end PathExtension.Records

namespace PathExtension.Records
open Turing TM2 StateTransition
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)]

def scanRun (w : List (A m)) (x : List (Option (A m))) (b : List (A m)) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m (w.map some ++ none::x) b a)
      (some (loadCfg m x (w.reverse++b) [] a)) (w.length+1) := by
  induction w generalizing b with
  | nil => exact PairMachine.oneStep (scan_sep m x b a)
  | cons s w ih =>
    simpa only [List.map_cons,List.cons_append,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (scan_one m s (w.map some++none::x) b a) (ih (s::b))

def loadRun (b : List (A m)) (x : List (Option (A m))) (w : List (A m)) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (loadCfg m x b w a)
      (some (during m x a (initList m (b.reverse++w)))) (b.length+1) := by
  induction b generalizing w with
  | nil => exact PairMachine.oneStep (load_done m x w a)
  | cons s b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (load_one m s x b w a) (ih (s::w))

def collectRun (w : List (B m)) (x : List (Option (A m))) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (collectCfg m x w a)
      (some (scanCfg m x [] (none::(w.map some).reverse++a))) (w.length+1) := by
  induction w generalizing a with
  | nil => exact PairMachine.oneStep (collect_done m x a)
  | cons s w ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.length_cons]
      using PairMachine.prepend (collect_one m s x w a) (ih (some s::a))

def drainRun (a y : List (Option (B m))) :
    EvalsToInTime (machine m).step (drainCfg m a y)
      (some (haltList (machine m) (a.reverse++y))) (a.length+1) := by
  induction a generalizing y with
  | nil => exact PairMachine.oneStep (drain_done m y)
  | cons s a ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (drain_one m s a y) (ih (s::y))

def recordCost (inLen outLen bound : ℕ) := 2*inLen+outLen+bound+3

def recordRun (w : List (A m)) (v : List (B m)) (k : ℕ) (runs : TM2OutputsInTime m w (some v) k)
    (x : List (Option (A m))) (a : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m ((w.map some++[none])++x) [] a)
      (some (scanCfg m x [] (((v.map some++[none]).reverse)++a))) (recordCost w.length v.length k) := by
  have s := scanRun m w x [] a
  simp only [List.append_nil] at s
  have l := loadRun m w.reverse x [] a
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at l
  have t := invoke m x a w v k runs
  rw [returned] at t
  have startCall := EvalsToInTime.trans _ _ _ _ _ _ s l
  have called := EvalsToInTime.trans _ _ _ _ _ _ startCall t
  have all := EvalsToInTime.trans _ _ _ _ _ _ called (collectRun m v x a)
  have eq : recordCost w.length v.length k = v.length+1+(k+(w.length+1+(w.length+1))) := by unfold recordCost; omega
  rw [eq]
  simpa [List.append_assoc] using all

section
variable {D : Type} (input : D → List (A m)) (output : D → List (B m)) (bound : D → ℕ)
    (run : ∀ z,TM2OutputsInTime m (input z) (some (output z)) (bound z))

def sumCost (ds : List D) := (ds.map (fun z => recordCost (input z).length (output z).length (bound z))).sum

include run in
def streamRun (ds : List D) (acc : List (Option (B m))) :
    EvalsToInTime (machine m).step (scanCfg m (pack (ds.map input)) [] acc)
      (some (drainCfg m ((pack (ds.map output)).reverse++acc) [])) (sumCost m input output bound ds+1) := by
  induction ds generalizing acc with
  | nil => exact PairMachine.oneStep (scan_done m acc)
  | cons d ds ih =>
    let block := recordRun m (input d) (output d) _ (run d) (pack (ds.map input)) acc
    have tail := ih (((output d).map some++[none]).reverse++acc)
    have combine := EvalsToInTime.trans _ _ _ _ _ _ block tail
    simpa [pack,sumCost,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using combine

include run in
def fullRun (ds : List D) :
    TM2OutputsInTime (machine m) (pack (ds.map input)) (some (pack (ds.map output)))
      (sumCost m input output bound ds+(pack (ds.map output)).length+2) := by
  have s := streamRun m input output bound run ds []
  simp only [List.append_nil] at s
  have d := drainRun m (pack (ds.map output)).reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at d
  have combine := EvalsToInTime.trans _ _ _ _ _ _ s d
  rw [← start] at combine
  change EvalsToInTime _ _ (some _) _
  convert combine using 1; omega
end
end PathExtension.Records

namespace PathExtension.Records
open Turing StateTransition

def framed {D A : Type} (code : D → List A) (ds : List D) := pack (ds.map code)

theorem framed_cons {D A : Type} (code : D → List A) (d : D) (ds : List D) :
    framed code (d::ds) = (code d).map some ++ none::framed code ds := by
  change (((code d).map some++[none])++pack (ds.map code))=_
  rw [List.append_assoc]; rfl

theorem framed_size {D A : Type} (code : D → List A) (d : D) (ds : List D) :
    (framed code (d::ds)).length=(code d).length+(framed code ds).length+1 := by
  simp [framed_cons,Nat.add_assoc]

theorem count_bound {D A : Type} (code : D → List A) (ds : List D) : ds.length≤(framed code ds).length := by
  change _≤(pack _).length
  simp [pack_length]

theorem element_bound {D A : Type} (code : D → List A) (ds : List D) (d : D) (mem : d∈ds) :
    (code d).length≤(framed code ds).length := by
  induction ds with
  | nil => cases mem
  | cons a ds ih =>
    rw [framed_size]
    rcases List.mem_cons.mp mem with rfl|inside
    · omega
    · have h := ih inside; omega

theorem map_frame {D A B : Type} (code : D → List A) (f : A → B) (ds : List D) :
    (framed code ds).map (Option.map f) = framed (fun d => (code d).map f) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [framed_cons,List.map_append,List.map_cons,Option.map_none,List.map_map,ih]; rfl

theorem natEvalMono (p : Polynomial ℕ) {x y : ℕ} (h : x≤y) : p.eval x≤p.eval y := by
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun n _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n))

noncomputable def mapTime (p q : Polynomial ℕ) : Polynomial ℕ := Polynomial.X*(2*Polynomial.X+2*q+p+4)+2

section
variable {D : Type} (m : FinTM2) (input : D → List (A m)) (output : D → List (B m)) (time : D → ℕ)

theorem uniform (ds : List D) (n t b : ℕ)
    (inside : ∀ d∈ds,(input d).length≤n ∧ time d≤t ∧ (output d).length≤b) :
    sumCost m input output time ds + (framed output ds).length ≤ ds.length*(2*n+2*b+t+4) := by
  induction ds with
  | nil => simp [sumCost,framed,pack]
  | cons a ds ih =>
    have ha := inside a (by simp)
    have rest := ih (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    change recordCost _ _ _+sumCost m input output time ds + (framed output (a::ds)).length≤_
    rw [framed_size,List.length_cons,Nat.succ_mul]
    unfold recordCost
    omega

theorem packed_bound (ds : List D) (p q : Polynomial ℕ) (ht : ∀ d,time d≤p.eval (input d).length)
    (hy : ∀ d,(output d).length≤q.eval (input d).length) :
    sumCost m input output time ds+(framed output ds).length+2 ≤ (mapTime p q).eval (framed input ds).length := by
  let n := (framed input ds).length
  have h (d : D) (hd : d∈ds) := element_bound input ds d hd
  have r := uniform m input output time ds n (p.eval n) (q.eval n)
    (fun d hd => ⟨h d hd,(ht d).trans (natEvalMono p (h d hd)),(hy d).trans (natEvalMono q (h d hd))⟩)
  have bound := r.trans (Nat.mul_le_mul_right _ (count_bound input ds))
  simpa [mapTime,n] using Nat.add_le_add_right bound 2
end

/-- Apply a polynomial-time word machine independently to every terminated input record.
Arbitrary encodings are supported and records can have different lengths, including zero. -/
noncomputable def mapMachine {D E A' B' : Type} [Inhabited A'] [Fintype B']
    {ea : D → List A'} {eb : E → List B'} {f : D → E} (M : TM2ComputableInPolyTime ea eb f)
    (q : Polynomial ℕ) (outBound : ∀ d,(eb (f d)).length≤q.eval (ea d).length) :
    TM2ComputableInPolyTime (framed ea) (framed eb) (List.map f) := by
  letI : Inhabited (A M.tm) := ⟨M.inputAlphabet.symm default⟩
  letI : Fintype (B M.tm) := Fintype.ofEquiv B' M.outputAlphabet.symm
  let inp (d : D) := (ea d).map M.inputAlphabet.invFun
  let out (d : D) := (eb (f d)).map M.outputAlphabet.invFun
  let time (d : D) := M.time.eval (ea d).length
  refine { tm := machine M.tm, inputAlphabet := M.inputAlphabet.optionCongr, outputAlphabet := M.outputAlphabet.optionCongr,
           time := mapTime M.time q, outputsFun := ?_ }
  intro ds
  have r := fullRun M.tm inp out time M.outputsFun ds
  have limit := packed_bound M.tm inp out time ds M.time q (by intro d; simp [time,inp])
    (by intro d; simpa [out,inp] using outBound d)
  change TM2OutputsInTime (machine M.tm) ((framed ea ds).map (Option.map M.inputAlphabet.invFun))
    (some ((framed eb (ds.map f)).map (Option.map M.outputAlphabet.invFun))) _
  rw [map_frame,map_frame]
  have o : framed (fun d => (eb d).map M.outputAlphabet.invFun) (ds.map f)=framed out ds := by
    simp [framed,List.map_map,out,Function.comp_def]
  rw [o]
  have size : (framed inp ds).length=(framed ea ds).length := by
    rw [← map_frame ea M.inputAlphabet.invFun ds,List.length_map]
  rw [size] at limit
  exact {r with steps_le_m := r.steps_le_m.trans limit}

end PathExtension.Records

namespace PathExtension.Focus
open Turing TM2 StateTransition

/-- Marking one position retains every other input letter and its order. -/
abbrev Mark (A : Type) := A × Bool
def clear {A : Type} (a : A) : Mark A := (a,false)
def chosen {A : Type} (a : A) : Mark A := (a,true)

def rowsFrom {A : Type} (pre : List A) : List A → List (List (Mark A))
  | [] => []
  | x::xs => (pre.map clear ++ chosen x :: xs.map clear) :: rowsFrom (pre++[x]) xs

def rows {A : Type} (xs : List A) := rowsFrom [] xs

theorem rows_count {A : Type} (pre xs : List A) : (rowsFrom pre xs).length=xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (pre++[x]))

theorem rows_size {A : Type} (pre xs : List A) :
    (Records.pack (rowsFrom pre xs)).length=xs.length*(pre.length+xs.length+1) := by
  induction xs generalizing pre with
  | nil => simp [rowsFrom,Records.pack]
  | cons x xs ih =>
    change (((pre.map clear++chosen x::xs.map clear).map some++[none])++Records.pack (rowsFrom (pre++[x]) xs)).length=_
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,ih]
    ring

inductive Tape | input | back | front | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.back,.front,.archive,.output},fun k => by cases k <;> decide⟩
inductive Stage | start | load | restore | scan | wipe | drain deriving DecidableEq
instance : Fintype Stage := ⟨{.start,.load,.restore,.scan,.wipe,.drain},fun k => by cases k <;> decide⟩

abbrev alphabet (A : Type) : Tape → Type
  | .input => A
  | .back | .front => Mark A
  | .archive | .output => Option (Mark A)

structure Mem (A : Type) where
  carry : Bool := false
  raw : Option A := none
  letter : Option (Mark A) := none
  token : Option (Option (Mark A)) := none

instance {A : Type} [Fintype A] : Fintype (Mem A) :=
  Fintype.ofEquiv (Bool × Option A × Option (Mark A) × Option (Option (Mark A)))
    ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun s => (s.carry,s.raw,s.letter,s.token),fun _ => rfl,fun _ => rfl⟩

abbrev Cmd (A : Type) := TM2.Stmt (alphabet A) Stage (Mem A)
def clean (A : Type) (b : Bool) : Mem A := {carry:=b}
def jump {A : Type} (l : Stage) (f : Mem A → Bool := fun _ => false) : Cmd A :=
  .load (fun s => clean A (f s)) (.goto (fun _ => l))
def stop {A : Type} : Cmd A := .load (fun _ => clean A false) .halt

def program (A : Type) [Inhabited A] : Stage → Cmd A
  | .start => .pop .input (fun s x => {s with raw:=x})
    (.branch (fun s => s.raw.isSome) (.push .back (fun s => chosen (s.raw.getD default)) (jump .load)) stop)
  | .load => .pop .input (fun s x => {s with raw:=x})
    (.branch (fun s => s.raw.isSome) (.push .back (fun s => clear (s.raw.getD default)) (jump .load)) (jump .restore))
  | .restore => .pop .back (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome) (.push .front (fun s => s.letter.getD default) (jump .restore)) (jump .scan))
  | .scan => .pop .front (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome)
      (.push .archive (fun s => s.letter)
        (.push .back (fun s => ((s.letter.getD default).1,s.carry))
          (jump .scan (fun s => (s.letter.getD default).2))))
      (.push .archive (fun _ => none) (.branch Mem.carry (jump .wipe) (jump .restore))))
  | .wipe => .pop .back (fun s t => {s with letter:=t})
    (.branch (fun s => s.letter.isSome) (jump .wipe) (jump .drain))
  | .drain => .pop .archive (fun s t => {s with token:=t})
    (.branch (fun s => s.token.isSome) (.push .output (fun s => s.token.join) (jump .drain)) stop)

abbrev machine (A : Type) [Fintype A] [Inhabited A] : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet A
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Stage
  main := .start
  σ := Mem A
  initialState := clean A false
  m := program A

section
variable {A : Type} [Fintype A] [Inhabited A]

def cfg (l : Option Stage) (flag : Bool) (input : List A) (back front : List (Mark A))
    (archive output : List (Option (Mark A))) : (machine A).Cfg :=
  ⟨l,clean A flag,fun k => match k with
    | .input => input | .back => back | .front => front | .archive => archive | .output => output⟩

theorem cfg_ext {u v : (machine A).Cfg} (l : u.l=v.l) (s : u.var=v.var) (h : ∀ k,u.stk k=v.stk k) : u=v := by
  cases u; cases v; congr; exact funext h

theorem start_empty : (machine A).step (cfg (some .start) false [] [] [] [] []) =
    some (cfg none false [] [] [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem start_one (a : A) (xs : List A) : (machine A).step (cfg (some .start) false (a::xs) [] [] [] []) =
    some (cfg (some .load) false xs [chosen a] [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem load_one (a : A) (xs : List A) (b) : (machine A).step (cfg (some .load) false (a::xs) b [] [] []) =
    some (cfg (some .load) false xs (clear a::b) [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem load_done (b : List (Mark A)) : (machine A).step (cfg (some .load) false [] b [] [] []) =
    some (cfg (some .restore) false [] b [] [] []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem restore_one (m : Mark A) (b f t) : (machine A).step (cfg (some .restore) false [] (m::b) f t []) =
    some (cfg (some .restore) false [] b (m::f) t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem restore_done (f : List (Mark A)) (t) : (machine A).step (cfg (some .restore) false [] [] f t []) =
    some (cfg (some .scan) false [] [] f t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem scan_one (flag : Bool) (m : Mark A) (b f t) : (machine A).step (cfg (some .scan) flag [] b (m::f) t []) =
    some (cfg (some .scan) m.2 [] ((m.1,flag)::b) f (some m::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem row_done (b : List (Mark A)) (t) : (machine A).step (cfg (some .scan) false [] b [] t []) =
    some (cfg (some .restore) false [] b [] (none::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem last_done (b : List (Mark A)) (t) : (machine A).step (cfg (some .scan) true [] b [] t []) =
    some (cfg (some .wipe) false [] b [] (none::t) []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem wipe_one (m : Mark A) (b t) : (machine A).step (cfg (some .wipe) false [] (m::b) [] t []) =
    some (cfg (some .wipe) false [] b [] t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem wipe_done (t : List (Option (Mark A))) : (machine A).step (cfg (some .wipe) false [] [] [] t []) =
    some (cfg (some .drain) false [] [] [] t []) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem drain_one (m : Option (Mark A)) (t o) : (machine A).step (cfg (some .drain) false [] [] [] (m::t) o) =
    some (cfg (some .drain) false [] [] [] t (m::o)) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

theorem drain_done (o : List (Option (Mark A))) : (machine A).step (cfg (some .drain) false [] [] [] [] o) =
    some (cfg none false [] [] [] [] o) := by
  apply congrArg some; refine cfg_ext rfl rfl ?_; intro k; cases k <;> rfl

end
end PathExtension.Focus

namespace PathExtension.Focus
open StateTransition Turing

variable {A : Type} [Fintype A] [Inhabited A]

def loadRun (xs : List A) (b : List (Mark A)) :
    EvalsToInTime (machine A).step (cfg (some .load) false xs b [] [] [])
      (some (cfg (some .restore) false [] ((xs.map clear).reverse++b) [] [] [])) (xs.length+1) := by
  induction xs generalizing b with
  | nil => exact PairMachine.oneStep (load_done b)
  | cons a xs ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (load_one a xs b) (ih (clear a::b))

def restoreRun (b f : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .restore) false [] b f t [])
      (some (cfg (some .scan) false [] [] (b.reverse++f) t [])) (b.length+1) := by
  induction b generalizing f with
  | nil => exact PairMachine.oneStep (restore_done f t)
  | cons a b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (restore_one a b f t) (ih (a::f))

def shift (carry : Bool) : List (Mark A) → List (Mark A)
  | [] => []
  | a::xs => (a.1,carry)::shift a.2 xs

def lastFlag (carry : Bool) : List (Mark A) → Bool
  | [] => carry
  | a::xs => lastFlag a.2 xs

def scanRun (flag : Bool) (f b : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .scan) flag [] b f t [])
      (some (cfg (some (if lastFlag flag f then .wipe else .restore)) false []
        ((shift flag f).reverse++b) [] (none::(f.map some).reverse++t) [])) (f.length+1) := by
  induction f generalizing flag b t with
  | nil => cases flag with
    | false => exact PairMachine.oneStep (row_done b t)
    | true => exact PairMachine.oneStep (last_done b t)
  | cons a f ih =>
    have shifted : (shift flag (a::f)).reverse++b =
        (shift a.2 f).reverse++((a.1,flag)::b) := by simp [shift,List.append_assoc]
    have archived : (none::((a::f).map some).reverse)++t =
        (none::(f.map some).reverse)++some a::t := by simp [List.append_assoc]
    rw [shifted,archived]
    exact PairMachine.prepend (scan_one flag a b f t) (ih a.2 ((a.1,flag)::b) (some a::t))

def wipeRun (b : List (Mark A)) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .wipe) false [] b [] t [])
      (some (cfg (some .drain) false [] [] [] t [])) (b.length+1) := by
  induction b with
  | nil => exact PairMachine.oneStep (wipe_done t)
  | cons a b ih => exact PairMachine.prepend (wipe_one a b t) ih

def drainRun (t o : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .drain) false [] [] [] t o)
      (some (cfg none false [] [] [] [] (t.reverse++o))) (t.length+1) := by
  induction t generalizing o with
  | nil => exact PairMachine.oneStep (drain_done o)
  | cons a t ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using PairMachine.prepend (drain_one a t o) (ih (a::o))

end PathExtension.Focus

namespace PathExtension.Focus
open StateTransition Turing

def marked {A : Type} (pre : List A) (x : A) (xs : List A) :=
  pre.map clear ++ chosen x :: xs.map clear

theorem marked_len {A : Type} (pre : List A) (x : A) (xs : List A) :
    (marked pre x xs).length=pre.length+xs.length+1 := by simp [marked]; omega

theorem shift_clear {A : Type} (xs : List A) : shift false (xs.map clear)=xs.map clear := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (clear x::·) ih

theorem tail_clear {A : Type} (xs : List A) : lastFlag false (xs.map clear)=false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem shift_end {A : Type} (pre : List A) (x : A) :
    shift false (marked pre x [])=(pre++[x]).map clear := by
  induction pre with
  | nil => rfl
  | cons p pre ih => exact congrArg (clear p::·) ih

theorem flag_end {A : Type} (pre : List A) (x : A) : lastFlag false (marked pre x [])=true := by
  induction pre with
  | nil => rfl
  | cons p pre ih => exact ih

theorem shift_next {A : Type} (pre : List A) (x y : A) (xs : List A) :
    shift false (marked pre x (y::xs))=marked (pre++[x]) y xs := by
  induction pre with
  | nil => exact congrArg (fun ys => clear x::chosen y::ys) (shift_clear xs)
  | cons p pre ih => exact congrArg (clear p::·) ih

theorem flag_next {A : Type} (pre : List A) (x y : A) (xs : List A) : lastFlag false (marked pre x (y::xs))=false := by
  induction pre with
  | nil => exact tail_clear xs
  | cons p pre ih => exact ih

def block {A : Type} (m : List (Mark A)) := m.map some++[none]

theorem stack_block {A : Type} (m : List (Mark A)) (t : List (Option (Mark A))) :
    none::(m.map some).reverse++t=(block m).reverse++t := by simp [block]

def cycles (size remaining : ℕ) := 2*(size+1)*remaining

variable {A : Type} [Fintype A] [Inhabited A]

/-- Starting at the current focus, visit every remaining position and leave the
completed, reversed archive ready for its final pass. -/
def rowsRun (pre : List A) (x : A) (xs : List A) (t : List (Option (Mark A))) :
    EvalsToInTime (machine A).step (cfg (some .scan) false [] [] (marked pre x xs) t [])
      (some (cfg (some .drain) false [] [] [] ((Records.pack (rowsFrom pre (x::xs))).reverse++t) []))
      (cycles (pre.length+xs.length+1) (xs.length+1)) := by
  induction xs generalizing pre x t with
  | nil =>
    let m := marked pre x []
    have s := scanRun false m [] t
    rw [show lastFlag false m=true from flag_end _ _,if_pos rfl,List.append_nil,stack_block] at s
    have w := wipeRun (shift false m).reverse ((block m).reverse++t)
    have both := EvalsToInTime.trans _ _ _ _ _ _ s w
    have l : (shift false m).length=pre.length+1 := by rw [show shift false m=_ from shift_end pre x]; simp
    have n : m.length=pre.length+1 := by simp [m,marked]
    rw [List.length_reverse,l,n] at both
    simpa [cycles,rowsFrom,Records.pack,block,m,marked,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,two_mul] using both
  | cons y xs ih =>
    let m := marked pre x (y::xs)
    let newRow := marked (pre++[x]) y xs
    have s := scanRun false m [] t
    rw [show lastFlag false m=false from flag_next _ _ _ _,if_neg (by decide : false≠true),List.append_nil,stack_block,
      show shift false m=newRow from shift_next _ _ _ _] at s
    have r := restoreRun newRow.reverse [] ((block m).reverse++t)
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
    have sr := EvalsToInTime.trans _ _ _ _ _ _ s r
    have tail := ih (pre++[x]) y ((block m).reverse++t)
    have result := EvalsToInTime.trans _ _ _ _ _ _ sr tail
    have eq : (Records.pack (rowsFrom pre (x::y::xs))).reverse++t =
        (Records.pack (rowsFrom (pre++[x]) (y::xs))).reverse++((block m).reverse++t) := by
      change (block m++Records.pack (rowsFrom (pre++[x]) (y::xs))).reverse++t=_
      rw [List.reverse_append,List.append_assoc]
    rw [eq]
    have cost : cycles (pre.length+(y::xs).length+1) ((y::xs).length+1) =
        cycles ((pre++[x]).length+xs.length+1) (xs.length+1)+(newRow.length+1+(m.length+1)) := by
      simp only [cycles,m,newRow,marked_len,List.length_append,List.length_cons,List.length_nil]
      ring
    rw [cost]
    exact result

end PathExtension.Focus

namespace PathExtension.Focus
open Turing StateTransition

theorem initial_config {A : Type} [Fintype A] [Inhabited A] (xs : List A) :
    initList (machine A) xs=cfg (some .start) false xs [] [] [] [] := by
  refine cfg_ext rfl rfl ?_
  intro k; cases k <;> rfl

theorem halted_config {A : Type} [Fintype A] [Inhabited A] (o : List (Option (Mark A))) :
    haltList (machine A) o=cfg none false [] [] [] [] o := by
  refine cfg_ext rfl rfl ?_
  intro k; cases k <;> rfl

/-- The machine makes three linear passes for each position and two setup passes. -/
def budget (n : ℕ) := (3*n+2)*(n+1)+1

def fullRun {A : Type} [Fintype A] [Inhabited A] (xs : List A) :
    TM2OutputsInTime (machine A) xs (some (Records.pack (rows xs))) (budget xs.length) := by
  change EvalsToInTime (machine A).step (initList (machine A) xs) (some (haltList (machine A) (Records.pack (rows xs)))) _
  rw [initial_config,halted_config]
  cases xs with
  | nil =>
    have h := PairMachine.oneStep (start_empty (A:=A))
    exact {h with steps_le_m := h.steps_le_m.trans (by decide : 1≤budget 0)}
  | cons x xs =>
    let firstRow := marked [] x xs
    have l := PairMachine.prepend (start_one x xs) (loadRun xs [chosen x])
    have back : (xs.map clear).reverse++[chosen x]=firstRow.reverse := by simp [firstRow,marked]
    rw [back] at l
    have r := restoreRun firstRow.reverse [] []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r
    have prefixRun := EvalsToInTime.trans _ _ _ _ _ _ l r
    let bits := Records.pack (rowsFrom [] (x::xs))
    have main := rowsRun [] x xs []
    simp only [List.append_nil,List.length_nil,Nat.zero_add] at main
    have toArchive := EvalsToInTime.trans _ _ _ _ _ _ prefixRun main
    have last := drainRun bits.reverse []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at last
    have complete := EvalsToInTime.trans _ _ _ _ _ _ toArchive last
    have n : firstRow.length=xs.length+1 := by simp [firstRow,marked]
    have b : bits.length=(xs.length+1)*(xs.length+1+1) := by
      simp [bits,rows_size]
    change EvalsToInTime _ _ (some (cfg none false [] [] [] [] bits)) _
    convert complete using 1
    simp only [budget,cycles,n,b,List.length_cons]
    ring

noncomputable def compiler (A : Type) [Fintype A] [Inhabited A] :
    TM2ComputableInPolyTime id Records.pack (@rows A) where
  tm := machine A
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (3*Polynomial.X+2)*(Polynomial.X+1)+1
  outputsFun := by
    intro xs
    simpa [budget] using fullRun xs

theorem finite_work (A : Type) [Fintype A] [Inhabited A] (k : (machine A).K) : Finite ((machine A).Γ k) := by
  cases k with
  | input => exact inferInstanceAs (Finite A)
  | back | front => exact inferInstanceAs (Finite (Mark A))
  | archive | output => exact inferInstanceAs (Finite (Option (Mark A)))

end PathExtension.Focus

namespace PathExtension.Focus

/-- Out-of-range indices leave the whole word unmarked. Valid indices name
positions independently of duplicate input letters. -/
def point {A : Type} : List A → ℕ → List (Mark A)
  | [],_ => []
  | x::xs,0 => chosen x::xs.map clear
  | x::xs,n+1 => clear x::point xs n

theorem length_point {A : Type} (xs : List A) (n : ℕ) : (point xs n).length=xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with
    | zero => simp [point]
    | succ n => exact congrArg Nat.succ (ih n)

theorem point_get {A : Type} (xs : List A) (n : ℕ) (i : Fin xs.length) :
    (point xs n).get ⟨i.val,by rw [length_point]; exact i.isLt⟩ = (xs.get i,decide (i.val=n)) := by
  induction xs generalizing n with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases n <;> rfl
    · cases n with
      | zero => simp [point,clear,List.get_eq_getElem]
      | succ n =>
        change (point xs n).get _=(xs.get j,decide (j.val+1=n+1))
        simpa only [Nat.succ.injEq] using ih n j

theorem rows_index {A : Type} (pre xs : List A) :
    rowsFrom pre xs=(List.range xs.length).map (fun i => pre.map clear++point xs i) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    change (pre.map clear++chosen x::xs.map clear)::rowsFrom (pre++[x]) xs=_
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro n _
    simp [point,List.append_assoc]

theorem rows_positions {A : Type} (xs : List A) : rows xs=(List.finRange xs.length).map (fun i => point xs i.val) := by
  rw [rows,rows_index]
  simp only [List.map_nil,List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

end PathExtension.Focus

namespace PathExtension.IterMachine
open Turing TM2 StateTransition Records

/-- The caller reads an initial word and a unary budget. Each delimiter requests a
further application of the inner machine, with the previous output as the new input. -/
def packed {X : Type} (w : List X) (n : ℕ) := w.map some++List.replicate n none

section
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

def program : Label m → Cmd m
  | .inl l => call m (m.m l)
  | .inr .scan => Records.program m (.inr .scan)
  | .inr .loadRecord => Records.program m (.inr .loadRecord)
  | .inr .collect =>
    .peek (.inr .input) (fun s x => {s with readInput := x})
      (.branch (fun s => s.readInput.isSome)
        (.pop (.inl m.k₁) (fun s b => {s with readB := b})
          (.branch (fun s => s.readB.isSome)
            (.push (.inr .buffer) (fun s => again (s.readB.getD (again.symm default))) (jump m (.inr .collect)))
            (.pop (.inr .input) (fun s _ => s) (jump m (.inr .loadRecord)))))
        (.load (fun _ => resetMem m m.initialState) .halt))
  | .inr .reverseOutput =>
    .pop (.inr .buffer) (fun s b => {s with readA := b})
      (.branch (fun s => s.readA.isSome)
        (.push (.inl m.k₁) (fun s => again.symm (s.readA.getD default)) (jump m (.inr .reverseOutput)))
        (.load (fun _ => resetMem m m.initialState) .halt))

abbrev machine : FinTM2 := {Records.machine m with k₁ := .inl m.k₁, m := program m again}

def returnCfg (x : List (Option (A m))) (w : List (B m)) (acc : List (A m)) :=
  cfg m (some (.inr .collect)) m.initialState (onlyStack m m.k₁ w) x acc [] []

def copyCfg (b : List (A m)) (w : List (B m)) :=
  cfg m (some (.inr .reverseOutput)) m.initialState (onlyStack m m.k₁ w) [] b [] []

theorem start (x : List (Option (A m))) : initList (machine m again) x=scanCfg m x [] [] := by
  apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem finish (w : List (B m)) : cfg m none m.initialState (onlyStack m m.k₁ w) [] [] [] []=
    haltList (machine m again) w := by
  apply cfg_ext m <;> try rfl
  rintro (k|t)
  · by_cases h : k=m.k₁
    · subst k; simp [cfg,stackStore,onlyStack,haltList,Function.update]
    · simp [cfg,stackStore,onlyStack,haltList,Function.update,h,emptyInner]
  · cases t <;> rfl

theorem scan_letter (a : A m) (x : List (Option (A m))) (b : List (A m)) :
    (machine m again).step (scanCfg m (some a::x) b [])=some (scanCfg m x (a::b) []) := Records.scan_one m a x b []

theorem scan_mark (x : List (Option (A m))) (b : List (A m)) :
    (machine m again).step (scanCfg m (none::x) b [])=some (loadCfg m x b [] []) := Records.scan_sep m x b []

theorem scan_empty (b : List (A m)) : (machine m again).step (scanCfg m [] b [])=some (copyCfg m b []) := by
  unfold copyCfg
  rw [only_empty]
  apply congrArg some; apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

theorem load_letter (a : A m) (x : List (Option (A m))) (b w : List (A m)) :
    (machine m again).step (loadCfg m x (a::b) w [])=some (loadCfg m x b (a::w) []) := Records.load_one m a x b w []

theorem begin_call (x : List (Option (A m))) (w : List (A m)) :
    (machine m again).step (loadCfg m x [] w [])=some (during m x [] (initList m w)) := Records.load_done m x w []

theorem inner_step (x : List (Option (A m))) (u v : m.Cfg) (h : m.step u=some v) :
    (machine m again).step (during m x [] u)=some (during m x [] v) := by
  obtain ⟨l,s,stk⟩ := u
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) s stk)=some v at h
    cases h
    exact congrArg some (Records.call_aux m x [] _ s stk)

def invoke (x : List (Option (A m))) (w : List (A m)) (v : List (B m)) (t : ℕ)
    (ok : TM2OutputsInTime m w (some v) t) :
    EvalsToInTime (machine m again).step (during m x [] (initList m w)) (some (returnCfg m x v [])) t := by
  have h := Records.liftRun (during m x []) (inner_step m again x) ok
  rw [Records.returned] at h
  exact h

end
end PathExtension.IterMachine

namespace PathExtension.IterMachine
open Turing TM2 StateTransition Records
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

theorem move_letter (a : B m) (x : List (Option (A m))) (out : List (B m)) (acc : List (A m)) :
    (machine m again).step (returnCfg m (none::x) (a::out) acc)=some (returnCfg m (none::x) out (again a::acc)) := by
  let r := onlyStack m m.k₁ (a::out)
  have top : stackStore m r (none::x) acc [] [] (.inl m.k₁)=a::out := only_at ..
  change some (TM2.stepAux (program m again (.inr .collect)) (resetMem m m.initialState) (stackStore m r (none::x) acc [] []))=_
  have inp : stackStore m r (none::x) acc [] [] (.inr .input)=none::x := rfl
  simp only [program,TM2.stepAux,inp,top,jump]
  apply congrArg some
  refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m r (none::x) acc [] []) (.inl m.k₁) out)
    (.inr .buffer) (again a::acc)) k=stackStore m (onlyStack m m.k₁ out) (none::x) (again a::acc) [] [] k
  rw [stack_update,buffer_update]
  unfold r onlyStack
  rw [Function.update_idem]

theorem next_call (x : List (Option (A m))) (acc : List (A m)) :
    (machine m again).step (returnCfg m (none::x) [] acc)=some (loadCfg m x acc [] []) := by
  unfold returnCfg loadCfg
  rw [only_empty,only_empty]
  apply congrArg some; apply cfg_ext m <;> try rfl
  intro k
  change (Function.update (Function.update (stackStore m (emptyInner m) (none::x) acc [] []) (.inl m.k₁) [])
    (.inr .input) x) k = stackStore m (emptyInner m) x acc [] [] k
  rw [stack_update]
  have empty : Function.update (emptyInner m) m.k₁ []=emptyInner m := only_empty m m.k₁
  rw [empty]
  rcases k with k|t
  · rfl
  · cases t <;> rfl

theorem final_return (out : List (B m)) :
    (machine m again).step (returnCfg m [] out [])=some (haltList (machine m again) out) := by
  rw [←finish m again]
  rfl

theorem copy_letter (a : A m) (b : List (A m)) (out : List (B m)) :
    (machine m again).step (copyCfg m (a::b) out)=some (copyCfg m b (again.symm a::out)) := by
  apply congrArg some; refine cfg_ext m ?_ ?_ ?_ <;> try rfl
  intro k
  let r := onlyStack m m.k₁ out
  change (Function.update (Function.update (stackStore m r [] (a::b) [] []) (.inr .buffer) b)
    (.inl m.k₁) (again.symm a::r m.k₁)) k=stackStore m (onlyStack m m.k₁ (again.symm a::out)) [] b [] [] k
  rw [buffer_update,stack_update,show r m.k₁=out from only_at ..]
  unfold r onlyStack
  rw [Function.update_idem]

theorem copy_final (out : List (B m)) :
    (machine m again).step (copyCfg m [] out)=some (haltList (machine m again) out) := by
  rw [←finish m again]
  apply congrArg some; apply cfg_ext m <;> try rfl
  rintro (k|t)
  · rfl
  · cases t <;> rfl

def scanRun (w : List (A m)) (suffix : List (Option (A m))) (acc : List (A m)) :
    EvalsToInTime (machine m again).step (scanCfg m (w.map some++suffix) acc [])
      (some (scanCfg m suffix (w.reverse++acc) [])) w.length := by
  induction w generalizing acc with
  | nil => exact EvalsToInTime.refl _ _
  | cons a w ih =>
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (scan_letter m again a (w.map some++suffix) acc) (ih (a::acc))

def loadRun (b : List (A m)) (suffix : List (Option (A m))) (w : List (A m)) :
    EvalsToInTime (machine m again).step (loadCfg m suffix b w [])
      (some (during m suffix [] (initList m (b.reverse++w)))) (b.length+1) := by
  induction b generalizing w with
  | nil => exact PairMachine.oneStep (begin_call m again suffix w)
  | cons a b ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (load_letter m again a suffix b w) (ih (a::w))

def copyRun (b : List (A m)) (out : List (B m)) :
    EvalsToInTime (machine m again).step (copyCfg m b out)
      (some (haltList (machine m again) ((b.map again.symm).reverse++out))) (b.length+1) := by
  induction b generalizing out with
  | nil => exact PairMachine.oneStep (copy_final m again out)
  | cons a b ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (copy_letter m again a b out) (ih (again.symm a::out))

def moveRun (out : List (B m)) (x : List (Option (A m))) (acc : List (A m)) :
    EvalsToInTime (machine m again).step (returnCfg m (none::x) out acc)
      (some (loadCfg m x ((out.map again).reverse++acc) [] [])) (out.length+1) := by
  induction out generalizing acc with
  | nil => exact PairMachine.oneStep (next_call m again x acc)
  | cons a out ih =>
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      using @PairMachine.prepend (machine m again).Cfg _ _ _ _ _ (move_letter m again a x out acc) (ih (again a::acc))

end PathExtension.IterMachine

namespace PathExtension.IterMachine
open Turing TM2 StateTransition Records
variable (m : FinTM2) [Inhabited (A m)] [Fintype (B m)] (again : B m ≃ A m)

def chain {X : Type} {f : X → Option X} {x y z : X} {a b : ℕ}
    (u : EvalsToInTime f x (some y) a) (v : EvalsToInTime f y (some z) b) :
    EvalsToInTime f x (some z) (b+a) := EvalsToInTime.trans _ _ _ _ _ _ u v

def scanPositive (w : List (A m)) (suffix : List (Option (A m))) :
    EvalsToInTime (machine m again).step (scanCfg m (w.map some++none::suffix) [] [])
      (some (loadCfg m suffix w.reverse [] [])) (w.length+1) := by
  let a := IterMachine.scanRun m again w (none::suffix) []
  simp only [List.append_nil] at a
  let result := chain a (PairMachine.oneStep (scan_mark m again suffix w.reverse))
  simpa only [Nat.add_comm] using result

def launch (w : List (A m)) (out : List (B m)) (t : ℕ) (ok : TM2OutputsInTime m w (some out) t)
    (suffix : List (Option (A m))) :
    EvalsToInTime (machine m again).step (loadCfg m suffix w.reverse [] [])
      (some (returnCfg m suffix out [])) (t+(w.length+1)) := by
  have load := IterMachine.loadRun m again w.reverse suffix []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at load
  exact chain load (IterMachine.invoke m again suffix w out t ok)

def zeroRun (w : List (A m)) :
    TM2OutputsInTime (machine m again) (packed w 0) (some (w.map again.symm)) (2*w.length+2) := by
  have a := IterMachine.scanRun m again w [] []
  simp only [List.append_nil] at a
  have c := copyRun m again w.reverse []
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have whole := chain a (PairMachine.prepend (scan_empty m again w.reverse) c)
  change EvalsToInTime _ (initList _ _) _ _
  rw [start]
  simp only [packed,List.replicate_zero,List.append_nil]
  exact {whole with steps_le_m := whole.steps_le_m.trans (by omega)}

def cost {D : Type} (size time : D → ℕ) (f : D → D) : ℕ → D → ℕ
  | 0, _ => 1
  | k+1, d => 2*size d+2+time d+cost size time f k (f d)

section
variable {D : Type} (input : D → List (A m)) (out : D → List (B m)) (f : D → D) (t : D → ℕ)
  (same : ∀ d,(out d).map again=input d)
  (run : ∀ d,TM2OutputsInTime m (input d) (some (out (f d))) (t d))

include same run in
def remaining (k : ℕ) (d : D) :
    EvalsToInTime (machine m again).step (returnCfg m (List.replicate k none) (out d) [])
      (some (haltList (machine m again) (out (f^[k] d)))) (cost (fun d => (input d).length) t f k d) := by
  induction k generalizing d with
  | zero => exact PairMachine.oneStep (final_return m again (out d))
  | succ k ih =>
    let suffix : List (Option (A m)) := List.replicate k none
    have step := moveRun m again (out d) suffix []
    rw [same,List.append_nil] at step
    have l := launch m again _ _ _ (run d) suffix
    have result := chain (chain step l) (ih (f d))
    have len : (out d).length=(input d).length := by simpa using congrArg List.length (same d)
    rw [Function.iterate_succ_apply,List.replicate_succ]
    exact {result with steps_le_m := result.steps_le_m.trans (by dsimp [cost]; omega)}

include same run in
def positiveRun (k : ℕ) (d : D) :
    TM2OutputsInTime (machine m again) (packed (input d) (k+1)) (some (out (f^[k+1] d)))
      (cost (fun d => (input d).length) t f (k+1) d) := by
  let suffix : List (Option (A m)) := List.replicate k none
  let initial := scanPositive m again (input d) suffix
  let called := launch m again _ _ _ (run d) suffix
  let more := remaining m again input out f t same run k (f d)
  let result := chain (chain initial called) more
  change EvalsToInTime _ (initList _ _) _ _
  rw [start,packed,List.replicate_succ,Function.iterate_succ_apply]
  exact {result with steps_le_m := result.steps_le_m.trans (by dsimp [cost]; omega)}

end
end PathExtension.IterMachine

namespace PathExtension.IterMachine
open Turing TM2 StateTransition Records

theorem boundCost {D : Type} (size t : D → ℕ) (f : D → D) (p : Polynomial ℕ)
    (small : ∀ d,size (f d) ≤ size d) (timed : ∀ d,t d≤p.eval (size d)) (k : ℕ) (d : D) (n : ℕ) (hd : size d≤n) :
    cost size t f k d≤1+k*(2*n+2+p.eval n) := by
  induction k generalizing d with
  | zero => simp [cost]
  | succ k ih =>
    have more := ih (f d) ((small d).trans hd)
    have time := (timed d).trans (natEvalMono p hd)
    rw [cost,Nat.succ_mul k (2*n+2+p.eval n)]
    omega

noncomputable def iterationTime (p : Polynomial ℕ) :=
  2*Polynomial.X+3+Polynomial.X*(2*Polynomial.X+2+p)

def coding {D X : Type} (e : D → List X) (d : D × ℕ) := packed (e d.1) d.2

/-- Unary iteration of a polynomial-time transformation whose state encoding never grows.
The initial state is returned on zero iterations. The time bound includes the cost of
reinitializing the entire inner machine and transferring its output at every iteration. -/
noncomputable def compiler {D X : Type} [Fintype X] [Inhabited X] {e : D → List X} {f : D → D}
    (M : TM2ComputableInPolyTime e e f) (small : ∀ d,(e (f d)).length≤(e d).length) :
    TM2ComputableInPolyTime (coding e) e (fun p => f^[p.2] p.1) := by
  letI : Inhabited (A M.tm) := ⟨M.inputAlphabet.symm default⟩
  letI : Fintype (B M.tm) := Fintype.ofEquiv X M.outputAlphabet.symm
  let again := M.outputAlphabet.trans M.inputAlphabet.symm
  let input (d : D) := (e d).map M.inputAlphabet.invFun
  let out (d : D) := (e d).map M.outputAlphabet.invFun
  let t (d : D) := M.time.eval (e d).length
  have same (d : D) : (out d).map again=input d := by
    simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have back (d : D) : (input d).map again.symm=out d := by
    simp [out,input,again,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  refine {tm := machine M.tm again, inputAlphabet := M.inputAlphabet.optionCongr,
          outputAlphabet := M.outputAlphabet, time := iterationTime M.time,outputsFun := ?_}
  rintro ⟨d,k⟩
  have framing : (coding e (d,k)).map (Option.map M.inputAlphabet.invFun)=packed (input d) k := by
    simp [coding,packed,List.map_map,input,Function.comp_def]
  change TM2OutputsInTime (machine M.tm again) ((coding e (d,k)).map (Option.map M.inputAlphabet.invFun))
    (some (out (f^[k] d))) _
  rw [framing]
  have length : (coding e (d,k)).length=(e d).length+k := by simp [coding,packed]
  rw [length]
  have initial : (input d).length=(e d).length := List.length_map ..
  cases k with
  | zero =>
    have z := zeroRun M.tm again (input d)
    rw [back] at z
    refine {z with steps_le_m := z.steps_le_m.trans ?_}
    simp only [iterationTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Nat.add_zero,initial]
    omega
  | succ k =>
    have result := positiveRun M.tm again input out f t same M.outputsFun k d
    let n := (e d).length+(k+1)
    have within : (input d).length≤n := by dsimp [n]; omega
    have lt : k+1≤n := Nat.le_add_left _ _
    have limit := boundCost (fun d => (input d).length) t f M.time
      (fun d => by simpa [input] using small d) (fun d => by simp [input,t]) (k+1) d n within
    have prod := Nat.mul_le_mul_right (2*n+2+M.time.eval n) lt
    refine {result with steps_le_m := result.steps_le_m.trans (limit.trans ?_)}
    change 1+(k+1)*(2*n+2+M.time.eval n)≤(iterationTime M.time).eval n
    simp only [iterationTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega

end PathExtension.IterMachine

namespace PathExtension.StackGrowth
open Turing TM2 StateTransition

/-- The longest chain of pushes executed by one instruction tree. -/
def pushes {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => pushes q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ | .halt => 0

theorem bounded_update {K : Type} [DecidableEq K] {Γ : K → Type} {n : ℕ}
    {s : ∀ k,List (Γ k)} (hs : ∀ k,(s k).length≤n) (j : K) (w : List (Γ j))
    (hw : w.length≤n) (k : K) : ((Function.update s j w) k).length≤n := by
  by_cases h : k=j
  · subst k; simpa using hw
  · simpa [Function.update_of_ne h] using hs k

theorem aux_bound {K L S : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k,List (Γ k)) (n : ℕ)
    (hs : ∀ k,(s k).length≤n) (j : K) : ((TM2.stepAux q v s).stk j).length≤n+pushes q := by
  induction q generalizing v s n with
  | push k f q ih =>
    have h := ih v (Function.update s k (f v::s k)) (n+1)
      (bounded_update (fun i => (hs i).trans (Nat.le_succ _)) k _ (by simpa using hs k))
    simpa [pushes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  | pop k f q ih =>
    exact ih _ _ n (bounded_update hs k _ (by have hk := hs k; simp [List.length_tail]; omega))
  | peek k f q ih => exact ih _ _ _ hs
  | load f q ih => exact ih _ _ _ hs
  | branch f p q ip iq =>
    cases h : f v with
    | true => simpa [TM2.stepAux,h,pushes] using (ip v s n hs).trans (Nat.add_le_add_left (Nat.le_max_left _ (pushes q)) n)
    | false => simpa [TM2.stepAux,h,pushes] using (iq v s n hs).trans (Nat.add_le_add_left (Nat.le_max_right (pushes p) _) n)
  | halt | goto => simpa [TM2.stepAux,pushes] using hs j

noncomputable def rate (m : FinTM2) : ℕ :=
  letI := m.ΛFin
  Finset.univ.sup (fun l => pushes (m.m l))

theorem step_bound (m : FinTM2) {a b : m.Cfg} (h : m.step a=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m := by
  obtain ⟨l,v,s⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some b at h
    cases h
    let := m.ΛFin
    exact (aux_bound _ _ _ _ hs k).trans (Nat.add_le_add_left (Finset.le_sup (f:=fun i => pushes (m.m i)) (Finset.mem_univ l)) n)

theorem run_bound (m : FinTM2) (steps : ℕ) {a b : m.Cfg}
    (h : (flip Option.bind m.step)^[steps] (some a)=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m*steps := by
  induction steps generalizing b k with
  | zero => cases h; simpa using hs k
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (flip Option.bind m.step)^[s] (some a) with
    | none => rw [he] at h; cases h
    | some c =>
      rw [he] at h
      have grow := step_bound m (a:=c) (b:=b) h _ (fun j => ih he j) k
      simpa [Nat.mul_succ,Nat.add_assoc] using grow

/-- For every run of a given machine the output grows by at most its push rate per transition. -/
theorem output_bound (m : FinTM2) (x : List (Records.A m)) (y : List (Records.B m)) (t : ℕ)
    (h : TM2OutputsInTime m x (some y) t) : y.length≤x.length+rate m*t := by
  have initial (i : m.K) : ((initList m x).stk i).length≤x.length := by
    by_cases eq : i=m.k₀
    · subst i; simp [initList]
    · simp [initList,eq]
  have bound := run_bound m h.steps (a:=initList m x) (b:=haltList m y) h.evals_in_steps x.length initial m.k₁
  simpa [haltList] using bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (rate m) h.steps_le_m) _)

noncomputable def sizePolynomial {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ := Polynomial.X + Polynomial.C (rate M.tm)*M.time

theorem size_bound {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) (d : D) : (eb (f d)).length≤(sizePolynomial M).eval (ea d).length := by
  simpa [sizePolynomial] using output_bound M.tm _ _ _ (M.outputsFun d)

end PathExtension.StackGrowth

namespace PathExtension.Stream

structure Spec (S X Y : Type) where
  initial : S
  action : S → X → List Y × S
  finish : S → List Y

def runFrom {S X Y : Type} (s : Spec S X Y) : S → List X → List Y
  | v,[] => s.finish v
  | v,x::xs => (s.action v x).1 ++ runFrom s (s.action v x).2 xs

def run {S X Y : Type} (s : Spec S X Y) := runFrom s s.initial

open Turing TM2 StateTransition
inductive Tape | input | archive | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.archive,.output},fun k => by cases k <;> decide⟩

variable {S X Y : Type}
abbrev Label (S X Y : Type) := S ⊕ ((S × Option X) ⊕ (Unit ⊕ Option Y))
abbrev Mem (X Y : Type) := Option X × Option Y
abbrev alphabet (X Y : Type) : Tape → Type
  | .input => X
  | .archive | .output => Y

def scan (s : S) : Label S X Y := .inl s
def emit (s : S) (x : Option X) : Label S X Y := .inr (.inl (s,x))
def drain : Label S X Y := .inr (.inr (.inl ()))
def transfer (y : Option Y) : Label S X Y := .inr (.inr (.inr y))

abbrev Cmd (S X Y : Type) := TM2.Stmt (alphabet X Y) (Label S X Y) (Mem X Y)
def jump (l : Label S X Y) : Cmd S X Y := .load (fun _ => (none,none)) (.goto (fun _ => l))
def write : List Y → Cmd S X Y → Cmd S X Y
  | [],q => q
  | y::ys,q => .push .archive (fun _ => y) (write ys q)

def program (f : Spec S X Y) : Label S X Y → Cmd S X Y
  | .inl s => .pop .input (fun _ x => (x,none)) (.goto (fun v => emit s v.1))
  | .inr (.inl (s,none)) => write (f.finish s) (jump drain)
  | .inr (.inl (s,some x)) => write (f.action s x).1 (jump (scan (f.action s x).2))
  | .inr (.inr (.inl ())) => .pop .archive (fun _ y => (none,y)) (.goto (fun v => transfer v.2))
  | .inr (.inr (.inr (some y))) => .push .output (fun _ => y) (jump drain)
  | .inr (.inr (.inr none)) => .load (fun _ => (none,none)) .halt

abbrev machine [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet X Y
  Γk₀Fin := inferInstanceAs (Fintype X)
  Λ := Label S X Y
  main := scan f.initial
  σ := Mem X Y
  initialState := (none,none)
  m := program f

def store (x : List X) (a y : List Y) : ∀ k,List (alphabet X Y k)
  | .input => x
  | .archive => a
  | .output => y

def cfg (l : Option (Label S X Y)) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.Cfg (alphabet X Y) (Label S X Y) (Mem X Y) := ⟨l,v,store x a y⟩

theorem archive_update (x : List X) (a b y : List Y) :
    Function.update (store x a y) .archive b=store x b y := by
  funext k; cases k <;> rfl

theorem written (ys : List Y) (l : Label S X Y) (v : Mem X Y) (x : List X) (a y : List Y) :
    TM2.stepAux (write ys (jump l)) v (store x a y)=cfg (some l) (none,none) x (ys.reverse++a) y := by
  induction ys generalizing a with
  | nil => rfl
  | cons z zs ih =>
    change TM2.stepAux (write zs (jump l)) v (Function.update (store x a y) .archive (z::a))=_
    rw [archive_update,ih]
    simp

variable [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)
theorem start (xs : List X) : initList (machine f) xs=cfg (some (scan f.initial)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem finished (ys : List Y) : cfg (S:=S) (X:=X) none (none,none) [] [] ys=haltList (machine f) ys := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem read_step (s : S) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (scan s)) (none,none) xs a [])=
      some (cfg (some (emit s xs.head?)) (xs.head?,none) xs.tail a []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem emit_step (s : S) (x : X) (xs : List X) (a : List Y) :
    (machine f).step (cfg (some (emit s (some x))) (some x,none) xs a [])=
      some (cfg (some (scan (f.action s x).2)) (none,none) xs ((f.action s x).1.reverse++a) []) :=
  congrArg some (written ..)

theorem end_step (s : S) (a : List Y) :
    (machine f).step (cfg (some (emit s none)) (none,none) [] a [])=
      some (cfg (some drain) (none,none) [] ((f.finish s).reverse++a) []) :=
  congrArg some (written ..)

theorem drain_step (a y : List Y) :
    (machine f).step (cfg (some drain) (none,none) [] a y)=
      some (cfg (some (transfer a.head?)) (none,a.head?) [] a.tail y) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem put_step (z : Y) (a y : List Y) :
    (machine f).step (cfg (some (transfer (some z))) (none,some z) [] a y)=
      some (cfg (some drain) (none,none) [] a (z::y)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem done_step (y : List Y) :
    (machine f).step (cfg (some (transfer none)) (none,none) [] [] y)=
      some (cfg none (none,none) [] [] y) := rfl

end PathExtension.Stream

namespace PathExtension.Stream
open Turing TM2 StateTransition
variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (f : Spec S X Y)

def scan_run (s : S) (xs : List X) (a : List Y) :
    EvalsToInTime (machine f).step (cfg (some (scan s)) (none,none) xs a [])
      (some (cfg (some drain) (none,none) [] ((runFrom f s xs).reverse++a) [])) (2*xs.length+2) := by
  induction xs generalizing s a with
  | nil =>
    exact PairMachine.prepend (read_step f s [] a) (PairMachine.oneStep (end_step f s a))
  | cons x xs ih =>
    have tail := ih (f.action s x).2 ((f.action s x).1.reverse++a)
    have steps := PairMachine.prepend (read_step f s (x::xs) a) (PairMachine.prepend (emit_step f s x xs a) tail)
    simpa [FinTM2.Cfg,runFrom,List.reverse_append,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def drain_run (a y : List Y) :
    EvalsToInTime (machine f).step (cfg (some drain) (none,none) [] a y)
      (some (haltList (machine f) (a.reverse++y))) (2*a.length+2) := by
  induction a generalizing y with
  | nil =>
    rw [←finished]
    exact PairMachine.prepend (drain_step f [] y) (PairMachine.oneStep (done_step f y))
  | cons z a ih =>
    have steps := PairMachine.prepend (drain_step f (z::a) y) (PairMachine.prepend (put_step f z a y) (ih (z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using steps

def fullRun (xs : List X) : TM2OutputsInTime (machine f) xs (some (run f xs))
    (2*xs.length+2*(run f xs).length+4) := by
  have head := scan_run f f.initial xs []
  have tail := drain_run f (run f xs).reverse []
  simp only [List.append_nil] at head
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at tail
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start]
  have h := EvalsToInTime.trans _ _ _ _ _ _ head tail
  convert h using 1
  omega

def packet (s : S) : Option X → List Y
  | none => f.finish s
  | some x => (f.action s x).1

noncomputable def width : ℕ := Finset.univ.sup (fun (p : S × Option X) => (packet f p.1 p.2).length)

omit [Fintype Y] in
theorem packet_bound (s : S) (x : Option X) : (packet f s x).length≤width f :=
  Finset.le_sup (f:=fun (p : S × Option X) => (packet f p.1 p.2).length) (Finset.mem_univ (s,x))

omit [Fintype Y] in
theorem length_bound (s : S) (xs : List X) : (runFrom f s xs).length≤width f*(xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [runFrom,packet] using packet_bound f s none
  | cons x xs ih =>
    have A := packet_bound f s (some x)
    have B := ih (f.action s x).2
    simpa [runFrom,packet,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_le_add A B

/-- Each input letter and each output letter costs two transitions. The finite rule table
bounds the total output by the largest packet times one more than the input length. -/
noncomputable def compiler : TM2ComputableInPolyTime id id (run f) where
  tm := machine f
  inputAlphabet := Equiv.refl X
  outputAlphabet := Equiv.refl Y
  time := 2*Polynomial.X+2*(Polynomial.C (width f)*(Polynomial.X+1))+4
  outputsFun xs := by
    change TM2OutputsInTime (machine f) (xs.map id) (some ((run f xs).map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun f xs
    refine {r with steps_le_m := r.steps_le_m.trans ?_}
    have h := length_bound f f.initial xs
    change (run f xs).length≤_ at h
    simp
    omega

end PathExtension.Stream

namespace PathExtension.Subroutine
open Turing TM2 StateTransition
variable {K L V : Type} {Γ : K → Type} [DecidableEq K]

/-- A caller designates private stack names, labels, and a control-state field for a callee. -/
structure Link (m : FinTM2) (Γ : K → Type) (L V : Type) where
  key : m.K → K
  symbol : (j : m.K) → m.Γ j ≃ Γ (key j)
  entry : m.Λ → L
  resume : L
  read : V → m.σ
  set : V → m.σ → V

variable {m : FinTM2} (a : Link m Γ L V)

def compile : TM2.Stmt m.Γ m.Λ m.σ → TM2.Stmt Γ L V
  | .push j f q => .push (a.key j) (fun s => a.symbol j (f (a.read s))) (compile q)
  | .peek j f q => .peek (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .pop j f q => .pop (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .load f q => .load (fun s => a.set s (f (a.read s))) (compile q)
  | .branch f p q => .branch (fun s => f (a.read s)) (compile p) (compile q)
  | .goto f => .goto (fun s => a.entry (f (a.read s)))
  | .halt => .goto (fun _ => a.resume)

/-- The inactive stacks and control fields may have arbitrary, fixed contents. -/
structure Frame (a : Link m Γ L V) where
  mem : m.σ → V
  stack : (∀ j,List (m.Γ j)) → ∀ k,List (Γ k)
  read_mem : ∀ v,a.read (mem v)=v
  set_mem : ∀ v w,a.set (mem v) w=mem w
  at_key : ∀ s j,stack s (a.key j)=(s j).map (a.symbol j)
  update : ∀ s j w,Function.update (stack s) (a.key j) (w.map (a.symbol j))=stack (Function.update s j w)

namespace Frame

variable {a} (F : Frame a)

def lift (c : m.Cfg) : TM2.Cfg Γ L V :=
  ⟨some (c.l.elim a.resume a.entry),F.mem c.var,F.stack c.stk⟩

theorem head (s : ∀ j,List (m.Γ j)) (j : m.K) :
    ((F.stack s (a.key j)).head?).map (a.symbol j).symm=(s j).head? := by
  rw [F.at_key]
  cases s j <;> simp

theorem stepAux (q : TM2.Stmt m.Γ m.Λ m.σ) (v : m.σ) (s : ∀ j,List (m.Γ j)) :
    TM2.stepAux (compile a q) (F.mem v) (F.stack s)=F.lift (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    change TM2.stepAux _ _ (Function.update (F.stack s) (a.key k) (_::F.stack s (a.key k)))=_
    simp only [F.read_mem,F.at_key]
    rw [←List.map_cons,F.update]
    exact ih _ _
  | pop k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) (Function.update (F.stack s) (a.key k) (F.stack s (a.key k)).tail)=_
    have t : ((s k).map (a.symbol k)).tail=(s k).tail.map (a.symbol k) := by cases s k <;> rfl
    rw [F.read_mem,F.head,F.set_mem,F.at_key,t,F.update]
    exact ih _ _
  | peek k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) _=_
    rw [F.read_mem,F.head,F.set_mem]
    exact ih _ _
  | load f q ih =>
    change TM2.stepAux _ (a.set _ (f _)) _=_
    rw [F.read_mem,F.set_mem]
    exact ih _ _
  | branch f p q ip iq =>
    cases b : f v <;> simp only [compile,TM2.stepAux,F.read_mem,b,cond_false,cond_true]
    · exact iq _ _
    · exact ip _ _
  | goto f => simp [compile,TM2.stepAux,lift,F.read_mem]
  | halt => rfl

theorem step (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    (c d : m.Cfg) (h : m.step c=some d) : TM2.step prog (F.lift c)=some (F.lift d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some d at h
    cases h
    change some (TM2.stepAux (prog (a.entry l)) (F.mem v) (F.stack s))=_
    rw [hprog]
    exact congrArg some (F.stepAux (m.m l) v s)

def invoke (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    {c d : m.Cfg} {t : ℕ} (h : EvalsToInTime m.step c (some d) t) :
    EvalsToInTime (TM2.step prog) (F.lift c) (some (F.lift d)) t :=
  Records.liftRun F.lift (F.step prog hprog) h

end Frame
end PathExtension.Subroutine

namespace PathExtension.Twin
open Turing TM2 StateTransition
variable (m n : FinTM2) (T L V : Type) (C : T → Type)

abbrev Key := m.K ⊕ (n.K ⊕ T)
abbrev Label := m.Λ ⊕ (n.Λ ⊕ L)
abbrev Mem := m.σ × n.σ × V
abbrev alphabet : Key m n T → Type
  | .inl k => m.Γ k
  | .inr (.inl k) => n.Γ k
  | .inr (.inr k) => C k
abbrev Cmd := TM2.Stmt (alphabet m n T C) (Label m n L) (Mem m n V)

def left (ret : L) : Subroutine.Link m (alphabet m n T C) (Label m n L) (Mem m n V) where
  key := Sum.inl
  symbol k := Equiv.refl (m.Γ k)
  entry := Sum.inl
  resume := .inr (.inr ret)
  read := Prod.fst
  set s w := (w,s.2)

def right (ret : L) : Subroutine.Link n (alphabet m n T C) (Label m n L) (Mem m n V) where
  key k := .inr (.inl k)
  symbol k := Equiv.refl (n.Γ k)
  entry k := .inr (.inl k)
  resume := .inr (.inr ret)
  read s := s.2.1
  set s w := (s.1,w,s.2.2)

def store (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    ∀ k,List (alphabet m n T C k)
  | .inl k => x k
  | .inr (.inl k) => y k
  | .inr (.inr t) => z t

variable [DecidableEq T]

theorem updateL (x y z) (k : m.K) (w : List (m.Γ k)) :
    Function.update (store m n T C x y z) (.inl k) w=store m n T C (Function.update x k w) y z := by
  funext i; rcases i with j|j
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj e)),store]
  · cases j <;> rfl

theorem updateR (x y z) (k : n.K) (w : List (n.Γ k)) :
    Function.update (store m n T C x y z) (.inr (.inl k)) w=store m n T C x (Function.update y k w) z := by
  funext i; rcases i with j|(j|t)
  · rfl
  · by_cases h : j=k
    · subst j; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))),store]
  · rfl

theorem updateT (x y z) (k : T) (w : List (C k)) :
    Function.update (store m n T C x y z) (.inr (.inr k)) w=store m n T C x y (Function.update z k w) := by
  funext i; rcases i with j|(j|t)
  · rfl
  · rfl
  · by_cases h : t=k
    · subst t; simp [store]
    · simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Sum.inr.inj (Sum.inr.inj e))),store]

def leftFrame (ret : L) (nv : n.σ) (v : V) (y : ∀ k,List (n.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (left m n T L V C ret) where
  mem s := (s,nv,v)
  stack x := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C s y z) (.inl j) (w.map id)=_
    rw [List.map_id]; exact updateL m n T C s y z j w

def rightFrame (ret : L) (mv : m.σ) (v : V) (x : ∀ k,List (m.Γ k)) (z : ∀ t,List (C t)) :
    Subroutine.Frame (right m n T L V C ret) where
  mem s := (mv,s,v)
  stack y := store m n T C x y z
  read_mem _ := rfl
  set_mem _ _ := rfl
  at_key s j := by change s j=(s j).map id; rw [List.map_id]
  update s j w := by
    change Function.update (store m n T C x s z) (.inr (.inl j)) (w.map id)=_
    rw [List.map_id]; exact updateR m n T C x s z j w

def program (retL retR : L) (outer : L → Cmd m n T L V C) : Label m n L → Cmd m n T L V C
  | .inl l => Subroutine.compile (left m n T L V C retL) (m.m l)
  | .inr (.inl r) => Subroutine.compile (right m n T L V C retR) (n.m r)
  | .inr (.inr t) => outer t

end PathExtension.Twin

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

abbrev Phase := (Bool ⊕ (Bool × Option (B m))) ⊕ Unit
abbrev Work := Option (B m)
abbrev Token (_ : Unit) := B m
abbrev Key := Twin.Key m n Unit
abbrev Label := Twin.Label m n (Phase m)
abbrev Mem := Twin.Mem m n (Work m)
abbrev Cmd := Twin.Cmd m n Unit (Phase m) (Work m) (Token m)

def take (second : Bool) : Phase m := .inl (.inl second)
def carry (second : Bool) (b : Option (B m)) : Phase m := .inl (.inr (second,b))
def stop : Phase m := .inr ()
def outerLabel (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none)) (.goto (fun _ => l))

def outer (wire : B m ≃ A n) : Phase m → Cmd m n
  | .inl (.inl false) => .pop (.inl m.k₁) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m false s.2.2)))
  | .inl (.inl true) => .pop (.inr (.inr ())) (fun s b => (s.1,s.2.1,b))
      (.goto (fun s => outerLabel m n (carry m true s.2.2)))
  | .inl (.inr (false,some b)) => .push (.inr (.inr ())) (fun _ => b) (jump m n (outerLabel m n (take m false)))
  | .inl (.inr (true,some b)) => .push (.inr (.inl n.k₀)) (fun _ => wire b) (jump m n (outerLabel m n (take m true)))
  | .inl (.inr (false,none)) => jump m n (outerLabel m n (take m true))
  | .inl (.inr (true,none)) => jump m n (.inr (.inl n.main))
  | .inr () => .halt

def program (wire : B m ≃ A n) :=
  Twin.program m n Unit (Phase m) (Work m) (Token m) (take m false) (stop m) (outer m n wire)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
variable [Fintype (B m)]

abbrev machine (wire : B m ≃ A n) : FinTM2 where
  K := Key m n
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Unit (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := .inl m.main
  σ := Mem m n
  initialState := (m.initialState,n.initialState,none)
  m := program m n wire

def leftFrame := Twin.leftFrame m n Unit (Phase m) (Work m) (Token m) (take m false)
  n.initialState none (emptyInner n) (fun _ => [])
def rightFrame := Twin.rightFrame m n Unit (Phase m) (Work m) (Token m) (stop m)
  m.initialState none (emptyInner m) (fun _ => [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k)) (b : List (B m)) :
    TM2.Cfg (Twin.alphabet m n Unit (Token m)) (Label m n) (Mem m n) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Unit (Token m) x y (fun _ => b)⟩

def middle (p : Phase m) (v : Work m) (x b : List (B m)) (y : List (A n)) :=
  state m n (some (outerLabel m n p)) v (onlyStack m m.k₁ x) (onlyStack n n.k₀ y) b

variable (wire : B m ≃ A n)
theorem start (xs : List (A m)) : initList (machine m n wire) xs=(leftFrame m n).lift (initList m xs) := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store]
    · simp [initList,leftFrame,Subroutine.Frame.lift,Twin.leftFrame,Twin.store,h]
  · rfl
  · rfl

omit [Fintype (B m)] in
theorem after_left (w : List (B m)) : (leftFrame m n).lift (haltList m w)=middle m n (take m false) none w [] [] := by
  unfold middle
  rw [only_empty,←halt_store]
  rfl

omit [Fintype (B m)] in
theorem before_right (w : List (A n)) : state m n (some (.inr (.inl n.main))) none (emptyInner m)
    (onlyStack n n.k₀ w) []=(rightFrame m n).lift (initList n w) := by
  rw [←init_store]
  rfl

theorem after_right (w : List (B n)) :
    (machine m n wire).step ((rightFrame m n).lift (haltList n w))=some (haltList (machine m n wire) w) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right]
    · simp [haltList,rightFrame,Twin.rightFrame,Twin.store,
        program,Twin.program,stop,outer,TM2.stepAux,Twin.right,h]
  · rfl

end PathExtension.Pipeline

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

theorem read_left (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m false) none x b y)=
    some (middle m n (carry m false x.head?) x.head? x.tail b y) := by
  apply congrArg some
  change (⟨_,_,_⟩ : (machine m n wire).Cfg)=_
  apply PathExtension.Frame.cfg_ext
  · change some (outerLabel m n (carry m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_left (z : B m) (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false (some z)) (some z) x b y)=
    some (middle m n (take m false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem finish_left (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false none) none [] b y)=
    some (middle m n (take m true) none [] b y) := rfl

theorem read_buffer (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m true) none [] b y)=
    some (middle m n (carry m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem put_right (z : B m) (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true (some z)) (some z) [] b y)=
    some (middle m n (take m true) none [] b (wire z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inr (.inl n.k₀)) (wire z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem begin_right (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true none) none [] [] y)=
    some ((rightFrame m n).lift (initList n y)) := by
  rw [←before_right]
  unfold middle
  rw [only_empty]
  rfl

def rewind (x b : List (B m)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m false) none x b [])
      (some (middle m n (take m true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_left m n wire [] b []) (PairMachine.oneStep (finish_left m n wire b []))
  | cons z x ih =>
    have t := PairMachine.prepend (read_left m n wire (z::x) b [])
      (PairMachine.prepend (stash_left m n wire z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

def reload (b : List (B m)) (y : List (A n)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m true) none [] b y)
      (some ((rightFrame m n).lift (initList n (b.reverse.map wire++y)))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_buffer m n wire [] y) (PairMachine.oneStep (begin_right m n wire y))
  | cons z b ih =>
    have t := PairMachine.prepend (read_buffer m n wire (z::b) y)
      (PairMachine.prepend (put_right m n wire z b y) (ih (wire z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

end PathExtension.Pipeline

namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (y.map wire) (some z) u) :
    TM2OutputsInTime (machine m n wire) x (some z) (t+4*y.length+u+5) := by
  let M := machine m n wire
  have one := (leftFrame m n).invoke (program m n wire) (fun _ => rfl) first
  change EvalsToInTime M.step ((leftFrame m n).lift (initList m x)) (some ((leftFrame m n).lift (haltList m y))) t at one
  rw [←start m n wire,after_left] at one
  have two := rewind m n wire y []
  have three := reload m n wire y.reverse []
  simp only [List.append_nil] at two
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at three
  have four := (rightFrame m n).invoke (program m n wire) (fun _ => rfl) second
  change EvalsToInTime M.step _ _ u at four
  have five := PairMachine.oneStep (after_right m n wire z)
  have a := EvalsToInTime.trans M.step _ _ _ _ _ one two
  have b := EvalsToInTime.trans M.step _ _ _ _ _ a three
  have c := EvalsToInTime.trans M.step _ _ _ _ _ b four
  have d := EvalsToInTime.trans M.step _ _ _ _ _ c five
  change EvalsToInTime M.step _ (some (haltList M z)) _
  have clock : t+4*y.length+u+5=1+(u+(2*y.length+2+(2*y.length+2+t))) := by omega
  rw [clock]
  exact d

/-- Polynomial-time composition for arbitrary input and output representations. Each callee
has private stacks. Two transfers relay the intermediate word without assuming it is nonempty. -/
noncomputable def compose {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (P : TM2ComputableInPolyTime ea eb f) (Q : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let wire := P.outputAlphabet.trans Q.inputAlphabet.symm
  let := Q.tm.Γk₀Fin
  letI : Fintype (B P.tm) := Fintype.ofEquiv (A Q.tm) wire.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm wire,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := P.time+4*size+Q.time.comp size+5, outputsFun := ?_}
  intro d
  let mid := (eb (f d)).map P.outputAlphabet.invFun
  have relay : mid.map wire=(eb (f d)).map Q.inputAlphabet.invFun := by
    simp [mid,wire,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  have second := Q.outputsFun (f d)
  rw [←relay] at second
  let run := fullRun P.tm Q.tm wire _ mid _ _ _ (P.outputsFun d) second
  refine {run with steps_le_m := run.steps_le_m.trans ?_}
  have len := StackGrowth.size_bound P d
  change (eb (f d)).length ≤ size.eval (ea d).length at len
  have limit := natEvalMono Q.time len
  simp [mid,Polynomial.eval_comp]
  omega

end PathExtension.Pipeline

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2)

/-- Two buffers independently store reversed input and reversed left output. -/
abbrev Token : Bool → Type
  | false => A m
  | true => B m
abbrev Phase := (Bool × Bool) ⊕ ((Bool × Option (A m)) ⊕ ((Bool × Option (B m)) ⊕ Unit))
abbrev Work := Option (A m) × Option (B m)
abbrev Label := Twin.Label m n (Phase m)
abbrev Cmd := Twin.Cmd m n Bool (Phase m) (Work m) (Token m)
def take (output buffer : Bool) : Phase m := .inl (output,buffer)
def cin (buffer : Bool) (x : Option (A m)) : Phase m := .inr (.inl (buffer,x))
def cout (buffer : Bool) (x : Option (B m)) : Phase m := .inr (.inr (.inl (buffer,x)))
def switch : Phase m := .inr (.inr (.inr ()))
def label (p : Phase m) : Label m n := .inr (.inr p)
def jump (l : Label m n) : Cmd m n :=
  .load (fun _ => (m.initialState,n.initialState,none,none)) (.goto (fun _ => l))

def outer (input : A m ≃ A n) (output : B m ≃ B n) : Phase m → Cmd m n
  | .inl (false,false) => .pop (.inl m.k₀) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m false s.2.2.1)))
  | .inl (false,true) => .pop (.inr (.inr false)) (fun s x => (s.1,s.2.1,x,none)) (.goto (fun s => label m n (cin m true s.2.2.1)))
  | .inl (true,false) => .pop (.inl m.k₁) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m false s.2.2.2)))
  | .inl (true,true) => .pop (.inr (.inr true)) (fun s x => (s.1,s.2.1,none,x)) (.goto (fun s => label m n (cout m true s.2.2.2)))
  | .inr (.inl (false,some x)) => .push (.inr (.inr false)) (fun _ => x) (jump m n (label m n (take m false false)))
  | .inr (.inl (false,none)) => jump m n (label m n (take m false true))
  | .inr (.inl (true,some x)) => .push (.inl m.k₀) (fun _ => x)
      (.push (.inr (.inl n.k₀)) (fun _ => input x) (jump m n (label m n (take m false true))))
  | .inr (.inl (true,none)) => jump m n (.inl m.main)
  | .inr (.inr (.inl (false,some y))) => .push (.inr (.inr true)) (fun _ => y) (jump m n (label m n (take m true false)))
  | .inr (.inr (.inl (false,none))) => jump m n (label m n (take m true true))
  | .inr (.inr (.inl (true,some y))) => .push (.inr (.inl n.k₁)) (fun _ => output y) (jump m n (label m n (take m true true)))
  | .inr (.inr (.inl (true,none))) => .halt
  | .inr (.inr (.inr ())) => jump m n (.inr (.inl n.main))

def program (input : A m ≃ A n) (output : B m ≃ B n) :=
  Twin.program m n Bool (Phase m) (Work m) (Token m) (switch m) (take m true false) (outer m n input output)

local instance : Fintype m.K := m.kFin
local instance : Fintype n.K := n.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype n.Λ := n.ΛFin
local instance : Fintype m.σ := m.σFin
local instance : Fintype n.σ := n.σFin
local instance : Fintype (A m) := m.Γk₀Fin
variable [Fintype (B m)]

abbrev machine (input : A m ≃ A n) (output : B m ≃ B n) : FinTM2 where
  K := Twin.Key m n Bool
  k₀ := .inl m.k₀
  k₁ := .inr (.inl n.k₁)
  Γ := Twin.alphabet m n Bool (Token m)
  Γk₀Fin := m.Γk₀Fin
  Λ := Label m n
  main := label m n (take m false false)
  σ := Twin.Mem m n (Work m)
  initialState := (m.initialState,n.initialState,none,none)
  m := program m n input output

def buffers (x : List (A m)) (y : List (B m)) : ∀ k,List (Token m k)
  | false => x
  | true => y

def leftFrame (w : List (A n)) := Twin.leftFrame m n Bool (Phase m) (Work m) (Token m) (switch m)
  n.initialState (none,none) (onlyStack n n.k₀ w) (buffers m [] [])
def rightFrame (w : List (B m)) := Twin.rightFrame m n Bool (Phase m) (Work m) (Token m) (take m true false)
  m.initialState (none,none) (onlyStack m m.k₁ w) (buffers m [] [])

def state (l : Option (Label m n)) (v : Work m) (x : ∀ k,List (m.Γ k)) (y : ∀ k,List (n.Γ k))
    (a : List (A m)) (b : List (B m)) : TM2.Cfg (Twin.alphabet m n Bool (Token m)) (Label m n) (Twin.Mem m n (Work m)) :=
  ⟨l,(m.initialState,n.initialState,v),Twin.store m n Bool (Token m) x y (buffers m a b)⟩

def inputCfg (p : Phase m) (v : Option (A m)) (x y : List (A m)) (z : List (A n)) :=
  state m n (some (label m n p)) (v,none) (onlyStack m m.k₀ x) (onlyStack n n.k₀ z) y []
def outputCfg (p : Phase m) (v : Option (B m)) (x y : List (B m)) (z : List (B n)) :=
  state m n (some (label m n p)) (none,v) (onlyStack m m.k₁ x) (onlyStack n n.k₁ z) [] y

variable (input : A m ≃ A n) (output : B m ≃ B n)
theorem start (xs : List (A m)) : initList (machine m n input output) xs=inputCfg m n (take m false false) none xs [] [] := by
  apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · by_cases h : k=m.k₀
    · subst k; simp [initList,inputCfg,state,Twin.store,only_at]
    · simp [initList,inputCfg,state,Twin.store,onlyStack,emptyInner,h]
  · simp [inputCfg,state,Twin.store,only_empty,emptyInner,initList]
  · cases t <;> rfl

theorem call_right (w : List (B m)) (z : List (A n)) :
    (machine m n input output).step ((leftFrame m n z).lift (haltList m w))=
      some ((rightFrame m n w).lift (initList n z)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change (haltList m w).stk k=onlyStack m m.k₁ w k
    rw [halt_store]
  · change onlyStack n n.k₀ z j=(initList n z).stk j
    rw [init_store]
  · rfl

omit [Fintype (B m)] in
theorem return_right (w : List (B m)) (z : List (B n)) :
    (rightFrame m n w).lift (haltList n z)=outputCfg m n (take m true false) none w [] z := by
  unfold outputCfg
  rw [←halt_store n z]
  rfl

end PathExtension.Fork

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

theorem read_input (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false false) none x b y)=
    some (inputCfg m n (cin m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cin m false ((onlyStack m m.k₀ x) m.k₀).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₀ x) m.k₀).head?,none)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₀) (((onlyStack m m.k₀ x) m.k₀).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_input (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m false (some z)) (some z) x b y)=
    some (inputCfg m n (take m false false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_input (b : List (A m)) :
    (machine m n input output).step (inputCfg m n (cin m false none) none [] b [])=
    some (inputCfg m n (take m false true) none [] b []) := rfl

theorem read_dup (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false true) none x b y)=
    some (inputCfg m n (cin m true b.head?) b.head? x b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem duplicate (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true (some z)) (some z) x b y)=
    some (inputCfg m n (take m false true) none (z::x) b (input z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  let s := Twin.store m n Bool (Token m) (onlyStack m m.k₀ x) (onlyStack n n.k₀ y) (buffers m b [])
  let t := Function.update s (.inl m.k₀) (z::(onlyStack m m.k₀ x) m.k₀)
  change Function.update t (.inr (.inl n.k₀)) (input z::t (.inr (.inl n.k₀))) k=_
  unfold t s
  rw [only_at,Twin.updateL]
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₀)) (input z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem,Function.update_idem]
  rfl

theorem begin_left (x : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true none) none x [] y)=
    some ((leftFrame m n y).lift (initList m x)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  change onlyStack m m.k₀ x k=(initList m x).stk k
  rw [init_store]

theorem read_output (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true false) none x b y)=
    some (outputCfg m n (cout m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cout m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,none,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_output (z : B m) (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false (some z)) (some z) x b y)=
    some (outputCfg m n (take m true false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_output (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false none) none [] b y)=
    some (outputCfg m n (take m true true) none [] b y) := rfl

theorem read_join (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true true) none [] b y)=
    some (outputCfg m n (cout m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem prepend_output (z : B m) (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true (some z)) (some z) [] b y)=
    some (outputCfg m n (take m true true) none [] b (output z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₁)) (output z::(onlyStack n n.k₁ y) n.k₁) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem finished (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true none) none [] [] y)=some (haltList (machine m n input output) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change onlyStack m m.k₁ [] k=[]
    rw [only_empty]; rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,only_at,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
    · simp [haltList,h,onlyStack,emptyInner,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
  · cases t <;> rfl

end PathExtension.Fork

namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

def rewind_input (x b : List (A m)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false false) none x b [])
    (some (inputCfg m n (take m false true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_input m n input output [] b []) (PairMachine.oneStep (flip_input m n input output b))
  | cons z x ih =>
    have r := PairMachine.prepend (read_input m n input output (z::x) b [])
      (PairMachine.prepend (stash_input m n input output z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def copy_input (b x : List (A m)) (y : List (A n)) :
    EvalsToInTime (machine m n input output).step (inputCfg m n (take m false true) none x b y)
    (some ((leftFrame m n (b.reverse.map input++y)).lift (initList m (b.reverse++x)))) (2*b.length+2) := by
  induction b generalizing x y with
  | nil => exact PairMachine.prepend (read_dup m n input output x [] y) (PairMachine.oneStep (begin_left m n input output x y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_dup m n input output x (z::b) y)
      (PairMachine.prepend (duplicate m n input output z x b y) (ih (z::x) (input z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def rewind_output (x b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true false) none x b y)
    (some (outputCfg m n (take m true true) none [] (x.reverse++b) y)) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_output m n input output [] b y) (PairMachine.oneStep (flip_output m n input output b y))
  | cons z x ih =>
    have r := PairMachine.prepend (read_output m n input output (z::x) b y)
      (PairMachine.prepend (stash_output m n input output z x b y) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def join_output (b : List (B m)) (y : List (B n)) :
    EvalsToInTime (machine m n input output).step (outputCfg m n (take m true true) none [] b y)
    (some (haltList (machine m n input output) (b.reverse.map output++y))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_join m n input output [] y) (PairMachine.oneStep (finished m n input output y))
  | cons z b ih =>
    have r := PairMachine.prepend (read_join m n input output (z::b) y)
      (PairMachine.prepend (prepend_output m n input output z b y) (ih (output z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def fullRun (x : List (A m)) (y : List (B m)) (z : List (B n)) (t u : ℕ)
    (first : TM2OutputsInTime m x (some y) t) (second : TM2OutputsInTime n (x.map input) (some z) u) :
    TM2OutputsInTime (machine m n input output) x (some (y.map output++z)) (4*x.length+t+u+4*y.length+9) := by
  let M := machine m n input output
  have a := rewind_input m n input output x []
  have b := copy_input m n input output x.reverse [] []
  have c := (leftFrame m n (x.map input)).invoke (program m n input output) (fun _ => rfl) first
  have d := PairMachine.oneStep (call_right m n input output y (x.map input))
  have e := (rightFrame m n y).invoke (program m n input output) (fun _ => rfl) second
  have f := rewind_output m n input output y [] z
  have g := join_output m n input output y.reverse z
  simp only [List.append_nil] at a f
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at b g
  rw [←start m n input output] at a
  rw [←return_right] at f
  have ab := EvalsToInTime.trans M.step _ _ _ _ _ a b
  have abc := EvalsToInTime.trans M.step _ _ _ _ _ ab c
  have abcd := EvalsToInTime.trans M.step _ _ _ _ _ abc d
  have abcde := EvalsToInTime.trans M.step _ _ _ _ _ abcd e
  have abcdef := EvalsToInTime.trans M.step _ _ _ _ _ abcde f
  have allSteps := EvalsToInTime.trans M.step _ _ _ _ _ abcdef g
  have clock : 4*x.length+t+u+4*y.length+9=
      (2*y.length+2)+((2*y.length+2)+(u+(1+(t+((2*x.length+2)+(2*x.length+2)))))) := by omega
  change EvalsToInTime M.step _ (some (haltList M _)) _
  rw [clock]
  exact allSteps

/-- Duplicate the input, run two polynomial-time machines, and concatenate their outputs. -/
noncomputable def append {D X Y : Type} [Fintype Y] {ea : D → List X} {f g : D → List Y}
    (P : TM2ComputableInPolyTime ea id f) (Q : TM2ComputableInPolyTime ea id g) :
    TM2ComputableInPolyTime ea id (fun d => f d++g d) := by
  let input := P.inputAlphabet.trans Q.inputAlphabet.symm
  let output := P.outputAlphabet.trans Q.outputAlphabet.symm
  letI : Fintype (B P.tm) := Fintype.ofEquiv Y P.outputAlphabet.symm
  let size := StackGrowth.sizePolynomial P
  refine {tm := machine P.tm Q.tm input output,inputAlphabet := P.inputAlphabet,outputAlphabet := Q.outputAlphabet,
          time := 4*Polynomial.X+P.time+Q.time+4*size+9, outputsFun := ?_}
  intro d
  let x := (ea d).map P.inputAlphabet.invFun
  let y := (f d).map P.outputAlphabet.invFun
  have hin : x.map input=(ea d).map Q.inputAlphabet.invFun := by
    simp [x,input,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have hout : y.map output=(f d).map Q.outputAlphabet.invFun := by
    simp [y,output,List.map_map,Equiv.invFun_as_coe,Function.comp_def]
  have second := Q.outputsFun d
  rw [←hin] at second
  have r := fullRun P.tm Q.tm input output x y _ _ _ (P.outputsFun d) second
  rw [hout,←List.map_append] at r
  refine {r with steps_le_m := r.steps_le_m.trans ?_}
  have h := StackGrowth.size_bound P d
  change (f d).length ≤ size.eval (ea d).length at h
  simp [x,y]
  omega

end PathExtension.Fork

namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type)
inductive Tape | input | buffer | front | output deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.buffer,.front,.output},fun t => by cases t <;> decide⟩
abbrev alphabet : Tape → Type
  | .input => Option Y
  | .buffer | .front => Y
  | .output => Bool
abbrev Label := (Bool ⊕ Option (Option Y)) ⊕ (Option Y ⊕ (Bool ⊕ Bool))
abbrev Mem := Option (Option Y) × Option Y
abbrev Cmd := TM2.Stmt (alphabet Y) (Label Y) (Mem Y)

def scan : Label Y := .inl (.inl false)
def reverseLeft : Label Y := .inl (.inl true)
def save (x : Option (Option Y)) : Label Y := .inl (.inr x)
def move (x : Option Y) : Label Y := .inr (.inl x)
def compare (ok : Bool) : Label Y := .inr (.inr (.inl ok))
def cleanup (ok : Bool) : Label Y := .inr (.inr (.inr ok))
def jump (l : Label Y) : Cmd Y := .load (fun _ => (none,none)) (.goto (fun _ => l))

def program [DecidableEq Y] : Label Y → Cmd Y
  | .inl (.inl false) => .pop .input (fun _ x => (x,none)) (.goto (fun s => save Y s.1))
  | .inl (.inr (some (some x))) => .push .buffer (fun _ => x) (jump Y (scan Y))
  | .inl (.inr _) => jump Y (reverseLeft Y)
  | .inl (.inl true) => .pop .buffer (fun _ x => (none,x)) (.goto (fun s => move Y s.2))
  | .inr (.inl (some x)) => .push .front (fun _ => x) (jump Y (reverseLeft Y))
  | .inr (.inl none) => jump Y (compare Y true)
  | .inr (.inr (.inl ok)) =>
    .pop .input (fun _ x => (x,none)) (.pop .front (fun s y => (s.1,y))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => ok && decide (s.1.join=s.2)) (jump Y (compare Y true)) (jump Y (compare Y false)))
        (.branch (fun s => ok && s.2.isNone) (jump Y (cleanup Y true)) (jump Y (cleanup Y false)))))
  | .inr (.inr (.inr ok)) =>
    .pop .front (fun _ y => (none,y)) (.branch (fun s => s.2.isSome)
      (jump Y (cleanup Y false))
      (.push .output (fun _ => ok) (.load (fun _ => (none,none)) .halt)))

abbrev machine [Fintype Y] [DecidableEq Y] : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := alphabet Y
  Γk₀Fin := inferInstanceAs (Fintype (Option Y))
  Λ := Label Y
  main := scan Y
  σ := Mem Y
  initialState := (none,none)
  m := program Y

def cfg (l : Option (Label Y)) (v : Mem Y) (x : List (Option Y)) (b a : List Y) (o : List Bool := []) :
    TM2.Cfg (alphabet Y) (Label Y) (Mem Y) :=
  ⟨l,v,fun k => match k with | .input => x | .buffer => b | .front => a | .output => o⟩

def encoding (p : List Y × List Y) := p.1.map some ++ none :: p.2.map some

variable [Fintype Y] [DecidableEq Y]
theorem start (xs : List (Option Y)) : initList (machine Y) xs=cfg Y (some (scan Y)) (none,none) xs [] [] := by
  apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem readLeft (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (scan Y)) (none,none) x b [])=some (cfg Y (some (save Y x.head?)) (x.head?,none) x.tail b []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem saveLeft (y : Y) (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some (some y)))) (some (some y),none) x b [])=
      some (cfg Y (some (scan Y)) (none,none) x (y::b) []) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem separator (x : List (Option Y)) (b : List Y) :
    (machine Y).step (cfg Y (some (save Y (some none))) (some none,none) x b [])=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b []) := rfl

theorem readBuffer (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)=
      some (cfg Y (some (move Y b.head?)) (none,b.head?) x b.tail a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem restore (y : Y) (x : List (Option Y)) (b a : List Y) :
    (machine Y).step (cfg Y (some (move Y (some y))) (none,some y) x b a)=
      some (cfg Y (some (reverseLeft Y)) (none,none) x b (y::a)) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem beginTest (x : List (Option Y)) (a : List Y) :
    (machine Y).step (cfg Y (some (move Y none)) (none,none) x [] a)=
      some (cfg Y (some (compare Y true)) (none,none) x [] a) := rfl

theorem equalStep (y : Y) (ok : Bool) (x a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (some y::x.map some) [] a)=
      some (cfg Y (some (compare Y (ok && decide (some y=a.head?)))) (none,none) (x.map some) [] a.tail) := by
  cases h : ok && decide (some y=a.head?) <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,jump,h]
  all_goals intro k; cases k <;> rfl

theorem endTest (ok : Bool) (a : List Y) :
    (machine Y).step (cfg Y (some (compare Y ok)) (none,none) [] [] a)=
      some (cfg Y (some (cleanup Y (ok && a.head?.isNone))) (none,none) [] [] a.tail) := by
  cases h : ok && a.head?.isNone <;>
    apply congrArg some <;> apply Frame.cfg_ext <;> simp [program,TM2.stepAux,cfg,compare,cleanup,jump,h]
  all_goals intro k; cases k <;> rfl

theorem discard (z : Y) (a : List Y) (ok : Bool) :
    (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] (z::a))=
      some (cfg Y (some (cleanup Y false)) (none,none) [] [] a) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

theorem accept (ok : Bool) : (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] [])=
    some (haltList (machine Y) [ok]) := by
  apply congrArg some; apply Frame.cfg_ext <;> try rfl
  intro k; cases k <;> rfl

end PathExtension.CompareWords

namespace PathExtension.CompareWords
open Turing TM2 StateTransition
variable (Y : Type) [Fintype Y] [DecidableEq Y]

def scanRun (xs : List Y) (tail : List (Option Y)) (b : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (scan Y)) (none,none) (xs.map some++none::tail) b [])
      (some (cfg Y (some (reverseLeft Y)) (none,none) tail (xs.reverse++b) [])) (2*xs.length+2) := by
  induction xs generalizing b with
  | nil => exact PairMachine.prepend (readLeft Y (none::tail) b) (PairMachine.oneStep (separator Y tail b))
  | cons z xs ih =>
    have r := PairMachine.prepend (readLeft Y (some z::(xs.map some++none::tail)) b)
      (PairMachine.prepend (saveLeft Y z _ b) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def flipRun (b : List Y) (x : List (Option Y)) (a : List Y) :
    EvalsToInTime (machine Y).step (cfg Y (some (reverseLeft Y)) (none,none) x b a)
      (some (cfg Y (some (compare Y true)) (none,none) x [] (b.reverse++a))) (2*b.length+2) := by
  induction b generalizing a with
  | nil => exact PairMachine.prepend (readBuffer Y x [] a) (PairMachine.oneStep (beginTest Y x a))
  | cons z b ih =>
    have r := PairMachine.prepend (readBuffer Y x (z::b) a)
      (PairMachine.prepend (restore Y z x b a) (ih (z::a)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc] using r

def cleanRun (a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (cleanup Y ok)) (none,none) [] [] a)
      (some (haltList (machine Y) [ok && a.isEmpty])) (a.length+1) := by
  induction a generalizing ok with
  | nil => simpa [FinTM2.Cfg] using PairMachine.oneStep (accept Y ok)
  | cons z a ih => simpa [FinTM2.Cfg] using PairMachine.prepend (discard Y z a ok) (ih false)

def testRun (xs a : List Y) (ok : Bool) :
    EvalsToInTime (machine Y).step (cfg Y (some (compare Y ok)) (none,none) (xs.map some) [] a)
      (some (haltList (machine Y) [ok && decide (xs=a)])) (xs.length+a.length+2) := by
  induction xs generalizing a ok with
  | nil =>
    have r := PairMachine.prepend (endTest Y ok a) (cleanRun Y a.tail (ok && a.head?.isNone))
    have e : (ok && a.head?.isNone && a.tail.isEmpty)=(ok && decide ([] = a)) := by cases a <;> simp
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail])}
  | cons x xs ih =>
    let flag := ok && decide (some x=a.head?)
    have r := PairMachine.prepend (equalStep Y x ok xs a) (ih a.tail flag)
    have e : (flag && decide (xs=a.tail))=(ok && decide (x::xs=a)) := by
      cases a with
      | nil => simp [flag]
      | cons y a => simp [flag,Bool.and_assoc]; rfl
    rw [e] at r
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [List.length_tail]; omega)}

def fullRun (a b : List Y) : TM2OutputsInTime (machine Y) (encoding Y (a,b)) (some [decide (a=b)]) (5*a.length+b.length+6) := by
  have x := scanRun Y a (b.map some) []
  have y := flipRun Y a.reverse (b.map some) []
  have z := testRun Y b a true
  simp only [List.append_nil] at x
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at y
  simp only [Bool.true_and] at z
  have ab := EvalsToInTime.trans (machine Y).step _ _ _ _ _ x y
  have r := EvalsToInTime.trans (machine Y).step _ _ _ _ _ ab z
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [start,encoding]
  have eq : decide (a=b)=decide (b=a) := by by_cases h : a=b <;> simp_all [eq_comm]
  rw [eq]
  exact {r with steps_le_m := r.steps_le_m.trans (by omega)}

noncomputable def compiler : TM2ComputableInPolyTime (encoding Y) (fun b : Bool => [b]) (fun p => decide (p.1=p.2)) where
  tm := machine Y
  inputAlphabet := Equiv.refl (Option Y)
  outputAlphabet := Equiv.refl Bool
  time := 5*Polynomial.X+1
  outputsFun p := by
    obtain ⟨a,b⟩ := p
    change TM2OutputsInTime (machine Y) ((encoding Y (a,b)).map id) (some ([decide (a=b)].map id)) _
    rw [List.map_id,List.map_id]
    let r := fullRun Y a b
    exact {r with steps_le_m := r.steps_le_m.trans (by simp [encoding]; omega)}

end PathExtension.CompareWords

namespace PathExtension.Interop
open Turing
def reindex {α β δ A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (u : δ → α) (m : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (ea ∘ u) eb (f ∘ u) :=
  { m with outputsFun := fun z => m.outputsFun (u z) }
end PathExtension.Interop
namespace PathExtension.WordProgram
open Turing
noncomputable def uniform {D X Y : Type} {e : D → List X} {f g : D → List Y}
    (M : TM2ComputableInPolyTime e id f) (eq : ∀ d,f d=g d) : TM2ComputableInPolyTime e id g := by
  have same := funext eq
  exact same ▸ M

theorem composition {D E F X Y Z : Type} {ea : D → List X} {eb : E → List Y} {ec : F → List Z}
    {f : D → E} {g : E → F} (M : TM2ComputableInPolyTime ea eb f) (N : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := ⟨Pipeline.compose M N⟩
noncomputable def thenWord {D X Y Z : Type} {e : D → List X} {f : D → List Y} {g : List Y → List Z}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime e id (g ∘ f) :=
  Classical.choice (WordProgram.composition M N)

/-- A symbolwise substitution with fixed initial and final alphabets. -/
def substSpec {X Y : Type} (f : X → List Y) : Stream.Spec Unit X Y where
  initial := ()
  action _ s := (f s,())
  finish _ := []

theorem subst_run {X Y : Type} (f : X → List Y) (xs : List X) :
    Stream.runFrom (substSpec f) () xs=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x ++ ·) ih

noncomputable def substitute {X Y : Type} [Fintype X] [Fintype Y] (f : X → List Y) :
    TM2ComputableInPolyTime id id (List.flatMap f) :=
  uniform (Stream.compiler (substSpec f)) (subst_run f)
end PathExtension.WordProgram

namespace PathExtension.Records
open Turing
noncomputable def mapPolynomial {D E X Y : Type} [Inhabited X] [Fintype Y]
    {ea : D → List X} {eb : E → List Y} {f : D → E} (M : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (framed ea) (framed eb) (List.map f) := by
  exact mapMachine M (StackGrowth.sizePolynomial M) (StackGrowth.size_bound M)
end PathExtension.Records

namespace PathExtension.WordOps
open Turing
open WordProgram (uniform thenWord substitute)
noncomputable def append {D X Ω : Type} [Fintype X] [Fintype Ω] {e : D → List X} {f g : D → List Ω}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun d => f d++g d) := by
  exact Fork.append M N

/-- Drop outer record boundaries after a batch produces word-valued results. -/
def flattenSpec (Y : Type) : Stream.Spec Unit (Option Y) Y where
  initial := ()
  action _ s := (s.toList,())
  finish _ := []

theorem flatten_run {Y : Type} (xs : List (Option Y)) :
    Stream.runFrom (flattenSpec Y) () xs=xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s with
    | none => exact ih
    | some s => exact congrArg (s::·) ih

theorem unpack_records {D Y : Type} (e : D → List Y) (ds : List D) :
    (Records.framed e ds).filterMap id=ds.flatMap e := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.filterMap_append]
    change ((e d).map some).filterMap id ++ (Records.framed e ds).filterMap id = _
    rw [ih]
    simp

noncomputable def batch {D X Y : Type} [Inhabited X] [Fintype Y] {e : D → List X} {f : D → List Y}
    (M : TM2ComputableInPolyTime e id f) : TM2ComputableInPolyTime (Records.framed e) id (List.flatMap f) := by
  let mapped := Records.mapPolynomial M
  let flat := Interop.reindex (Records.framed (id : List Y → List Y)) (Stream.compiler (flattenSpec Y))
  let both := Classical.choice (WordProgram.composition mapped flat)
  apply uniform both
  intro ds
  change Stream.runFrom (flattenSpec Y) () (Records.framed id (ds.map f))=_
  rw [flatten_run,unpack_records]
  rw [List.flatMap_id,List.flatMap_def (l:=ds)]
end PathExtension.WordOps

namespace PathExtension.WordOps
open Turing
open WordProgram (uniform thenWord substitute)

def constSpec (X : Type) {Y : Type} (out : List Y) : Stream.Spec Unit X Y where
  initial := ()
  action _ _ := ([],())
  finish _ := out

theorem const_eval {X Y : Type} (out : List Y) (xs : List X) :
    Stream.runFrom (constSpec X out) () xs=out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def constant {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (out : List Y) :
    TM2ComputableInPolyTime e id (fun _ => out) :=
  uniform (Interop.reindex e (Stream.compiler (constSpec X out))) (fun d => const_eval _ (e d))

noncomputable def mapLetters {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) :
    TM2ComputableInPolyTime id id (List.map f) :=
  uniform (substitute (fun x => [f x])) (fun xs => by induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (f x::·) ih)

abbrev Test {D X : Type} (e : D → List X) (p : D → Bool) :=
  TM2ComputableInPolyTime e id (fun d => [p d])

def gateSpec (Y : Type) : Stream.Spec Bool (Bool ⊕ Y) Y where
  initial := false
  action b s := match s with
    | .inl c => ([],c)
    | .inr y => (if b then [y] else [],b)
  finish _ := []

theorem gate_payload {Y : Type} (b : Bool) (xs : List Y) :
    Stream.runFrom (gateSpec Y) b (xs.map Sum.inr) = if b then xs else [] := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b with
    | false => exact ih
    | true => exact congrArg (x::·) ih

/-- Emit an arbitrary word-valued result precisely when the Boolean test passes. -/
noncomputable def guarded {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {p : D → Bool} {f : D → List Y}
    (P : Test e p) (M : TM2ComputableInPolyTime e id f) :
    TM2ComputableInPolyTime e id (fun d => if p d then f d else []) := by
  let flag := thenWord P (mapLetters (Sum.inl : Bool → Bool ⊕ Y))
  let payload := thenWord M (mapLetters (Sum.inr : Y → Bool ⊕ Y))
  let both := append flag payload
  refine uniform (thenWord both (Stream.compiler (gateSpec Y))) (fun d => ?_)
  exact gate_payload (p d) (f d)

noncomputable def notTest {D X : Type} {e : D → List X} {p : D → Bool} (P : Test e p) : Test e (fun d => !(p d)) :=
  uniform (thenWord P (mapLetters Bool.not)) (fun _ => rfl)

def andSpec : Stream.Spec Bool Bool Bool where
  initial := true
  action state bit := ([],state && bit)
  finish state := [state]

noncomputable def andTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d && q d) := by
  refine uniform (thenWord (append P Q) (Stream.compiler andSpec)) (fun d => ?_)
  change [true && p d && q d]=_
  rw [Bool.true_and]

noncomputable def orTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d || q d) :=
  uniform (notTest (andTest (notTest P) (notTest Q))) (fun d => by change [!(!p d && !q d)]=[p d || q d]; cases p d <;> cases q d <;> rfl)

def anySpec : Stream.Spec Bool Bool Bool where
  initial := false
  action state bit := ([],state || bit)
  finish state := [state]

theorem any_run (b : Bool) (xs : List Bool) :
    Stream.runFrom anySpec b xs=[b || xs.any id] := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    change Stream.runFrom anySpec (b||x) xs=_
    rw [ih]
    simp [Bool.or_assoc]

end PathExtension.WordOps

namespace PathExtension.PointQuery
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps

abbrev At {D X : Type} (e : D → List X) := (d : D) × Fin (e d).length

def pointed {D X : Type} (e : D → List X) (p : At e) := Focus.point (e p.1) p.2.val
def positions {D X : Type} (e : D → List X) (d : D) : List (At e) :=
  (List.finRange (e d).length).map (fun i => ⟨d,i⟩)

theorem points_exact {D X : Type} (e : D → List X) (d : D) :
    Records.pack (Focus.rows (e d))=Records.framed (pointed e) (positions e d) := by
  rw [Focus.rows_positions]
  simp only [Records.framed,positions,List.map_map,Function.comp_def,pointed]

/-- The loop body may assume its input is a valid one-position marking. Its source
type retains the original object and the index, even when source letters repeat. -/
noncomputable def generate {D X : Type} [Inhabited X] [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime e (Records.framed (pointed e)) (positions e) := by
  let base := Interop.reindex e (Focus.compiler X)
  refine {base with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,points_exact] using base.outputsFun d

noncomputable def each {D X Y : Type} [Inhabited X] [Fintype X] [Fintype Y] {e : D → List X}
    {f : At e → List Y} (M : TM2ComputableInPolyTime (pointed e) id f) :
    TM2ComputableInPolyTime e id (fun d => (positions e d).flatMap f) := by
  let witness := WordProgram.composition (generate e) (batch M)
  exact Classical.choice witness

noncomputable def existsPos {D X : Type} [Inhabited X] [Fintype X] {e : D → List X}
    {f : At e → Bool} (M : Test (pointed e) f) : Test e (fun d => (positions e d).any f) := by
  let answers := each M
  refine uniform (thenWord answers (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false ((positions e d).flatMap fun p => [f p])=_
  rw [any_run]
  simp

def scanSpec {S X Y : Type} (initial : S) (step : S → X → S) (emit : S → List Y) :
    Stream.Spec S X Y where
  initial := initial
  action q x := ([],step q x)
  finish := emit

theorem scan_eq {S X Y : Type} (initial q : S) (step : S → X → S) (emit : S → List Y) (xs : List X) :
    Stream.runFrom (scanSpec initial step emit) q xs=emit (xs.foldl step q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

noncomputable def scan {D S X Y : Type} [Fintype S] [Fintype X] [Fintype Y] (e : D → List X)
    (q : S) (step : S → X → S) (emit : S → List Y) :
    TM2ComputableInPolyTime e id (fun d => emit ((e d).foldl step q)) :=
  uniform (Interop.reindex e (Stream.compiler (scanSpec q step emit)))
    (fun d => scan_eq _ _ _ _ (e d))

def markedOutput {X Y : Type} (f : X → List Y) (m : Focus.Mark X) := if m.2 then f m.1 else []

theorem clear_output {X Y : Type} (f : X → List Y) (xs : List X) :
    (xs.map Focus.clear).flatMap (markedOutput f)=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem one_output {X Y : Type} (f : X → List Y) (xs : List X) (i : Fin xs.length) :
    (Focus.point xs i.val).flatMap (markedOutput f)=f (xs.get i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change f x++(xs.map Focus.clear).flatMap (markedOutput f)=f x
      rw [clear_output,List.append_nil]
    · exact ih j

noncomputable def letter {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (f : X → List Y) :
    TM2ComputableInPolyTime (pointed e) id (fun p => f ((e p.1).get p.2)) :=
  uniform (Interop.reindex (pointed e) (substitute (markedOutput f))) (fun p => one_output f (e p.1) p.2)

theorem erase_point {X : Type} (w : List X) (i : ℕ) : (Focus.point w i).map Prod.fst=w := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih => cases i with
    | zero => simp [Focus.point,Focus.chosen,Focus.clear,List.map_map,Function.comp_def]
    | succ i => exact congrArg (x::·) (ih i)

noncomputable def forget {D X : Type} [Fintype X] (e : D → List X) :
    TM2ComputableInPolyTime (pointed e) e Sigma.fst := by
  let M := Interop.reindex (pointed e) (mapLetters (Prod.fst : Focus.Mark X → X))
  refine {M with outputsFun := fun p => ?_}
  have eq : (pointed e p).map Prod.fst=e p.1 := erase_point _ _
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun p

end PathExtension.PointQuery

namespace PathExtension.BoundedRows
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps PointQuery

abbrev Cell (X : Type) := X ⊕ Unit
def tick {X : Type} : Cell X := .inr ()
instance (X : Type) : Inhabited (Cell X) := ⟨tick⟩
def ticks (n : ℕ) := List.replicate n ()
abbrev Unary {D X : Type} (e : D → List X) (f : D → ℕ) := TM2ComputableInPolyTime e ticks f

/-- A fresh unary counter follows the original input on a disjoint alphabet. -/
def extend {D X : Type} (e : D → List X) (d : D) (n : ℕ) : List (Cell X) :=
  (e d).map Sum.inl ++ List.replicate n tick

abbrev Ix {D : Type} (b : D → ℕ) := (d : D) × Fin (b d)
def inner {D X : Type} (e : D → List X) (b : D → ℕ) (q : Ix b) := extend e q.1 q.2.val
def indices {D : Type} (b : D → ℕ) (d : D) : List (Ix b) := (List.finRange (b d)).map (fun i => ⟨d,i⟩)
def combined {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) := extend e d (b d)

noncomputable def combinedMachine {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} (B : Unary e b) :
    TM2ComputableInPolyTime e id (combined e b) := by
  let l := Interop.reindex e (mapLetters (Sum.inl : X → Cell X))
  let raw : TM2ComputableInPolyTime e id (fun d => ticks (b d)) := {B with outputsFun := B.outputsFun}
  let r := thenWord raw (mapLetters (fun _ : Unit => (tick : Cell X)))
  refine uniform (append l r) (fun d => ?_)
  change (e d).map Sum.inl ++ (List.replicate (b d) ()).map _=_
  simp [combined,extend]

def takeSpec (X : Type) : Stream.Spec Bool (Focus.Mark (Cell X)) (Option (Cell X)) where
  initial := true
  action active m := match m.1 with
    | .inl x => ([some (.inl x)],active)
    | .inr _ => (if active && !m.2 then [some tick] else [],active && !m.2)
  finish _ := [none]

def object {X : Type} (x : X) : Focus.Mark (Cell X) := Focus.clear (.inl x)

theorem take_objects {X : Type} (xs : List X) (tail : List (Focus.Mark (Cell X))) :
    Stream.runFrom (takeSpec X) true (xs.map object++tail)=
      (xs.map (some ∘ Sum.inl))++Stream.runFrom (takeSpec X) true tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (some (Sum.inl x)::·) ih

theorem take_ticks (X : Type) (i : ℕ) (tail : List (Focus.Mark (Cell X))) :
    Stream.runFrom (takeSpec X) true (List.replicate i (Focus.clear tick)++tail)=
    List.replicate i (some tick)++Stream.runFrom (takeSpec X) true tail := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]; exact congrArg (some tick::·) ih

theorem stop_ticks (X : Type) (i : ℕ) :
    Stream.runFrom (takeSpec X) false (List.replicate i (Focus.clear tick))=[none] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ]; exact ih

theorem point_prefix {A : Type} (xs ys : List A) (j : ℕ) :
    Focus.point (xs++ys) (xs.length+j)=xs.map Focus.clear++Focus.point ys j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.map_cons,List.cons_append]
    exact congrArg (Focus.clear x::·) ih

theorem point_repeat {A : Type} (a : A) (i k : ℕ) :
    Focus.point (List.replicate (i+1+k) a) i=List.replicate i (Focus.clear a)++Focus.chosen a::List.replicate k (Focus.clear a) := by
  induction i with
  | zero => rw [Nat.zero_add,Nat.one_add,List.replicate_succ]; simp [Focus.point]
  | succ i ih =>
    rw [show i.succ+1+k=(i+1+k)+1 by omega,List.replicate_succ,List.replicate_succ (n:=i)]
    exact congrArg (Focus.clear a::·) ih

def chunk {X : Type} (xs : List (Cell X)) := xs.map some++[none]

theorem take_index {D X : Type} (e : D → List X) (d : D) (n i : ℕ) (hi : i<n) :
    Stream.run (takeSpec X) (Focus.point (extend e d n) ((e d).length+i))=chunk (extend e d i) := by
  let k := n-(i+1)
  have hn : n=i+1+k := by dsimp [k]; omega
  rw [extend,show (e d).length=((e d).map (Sum.inl : X → Cell X)).length by simp,point_prefix,hn,point_repeat]
  change Stream.runFrom (takeSpec X) true (((e d).map Sum.inl).map Focus.clear++_)=_
  have h : ((e d).map (Sum.inl : X → Cell X)).map Focus.clear=(e d).map object := by rw [List.map_map]; rfl
  rw [h,take_objects,take_ticks]
  change (e d).map (some ∘ Sum.inl)++(List.replicate i (some tick)++Stream.runFrom (takeSpec X) false (List.replicate k (Focus.clear tick)))=_
  rw [stop_ticks]
  simp [chunk,extend,List.map_append,List.map_map,List.append_assoc]

def isTick {X : Type} : Cell X → Bool
  | .inl _ => false
  | .inr _ => true

def before {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) : List (Option (Cell X)) :=
  if isTick ((combined e b p.1).get p.2) then
    Stream.run (takeSpec X) (pointed (combined e b) p) else []

noncomputable def beforeMachine {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    TM2ComputableInPolyTime (pointed (combined e b)) id (before e b) :=
  guarded (letter (combined e b) (fun c => [isTick c]))
    (Interop.reindex (pointed (combined e b)) (Stream.compiler (takeSpec X)))

end PathExtension.BoundedRows

namespace PathExtension.BoundedRows
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps PointQuery

theorem sum_len {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (combined e b d).length=(e d).length+b d := by simp [combined,extend]

def segment {D X : Type} (e : D → List X) (d : D) (j : ℕ) :=
  if j<(e d).length then [] else chunk (extend e d (j-(e d).length))

theorem before_eq {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) :
    before e b p=segment e p.1 p.2.val := by
  obtain ⟨d,j⟩ := p
  have size : j.val < (e d).length+b d := j.isLt.trans_le (sum_len e b d).le
  by_cases h : j.val<(e d).length
  · have ht : isTick ((combined e b d).get j)=false := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=false
      erw [List.getElem_append_left (by simpa using h),List.getElem_map]; rfl
    simp only [before,ht,Bool.false_eq_true,if_false,segment,if_pos h]
  · have ht : isTick ((combined e b d).get j)=true := by
      change isTick (((e d).map Sum.inl++List.replicate (b d) tick)[j.val]'j.isLt)=true
      erw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),List.getElem_replicate]; rfl
    simp only [before,ht,if_true,segment,if_neg h]
    let k := j.val-(e d).length
    have eq : j.val=(e d).length+k := by dsimp [k]; omega
    change Stream.run (takeSpec X) (Focus.point (extend e d (b d)) j.val)=chunk (extend e d k)
    conv_lhs => rw [eq]
    exact take_index e d _ _ (by dsimp [k]; omega)

theorem flat_indices {Y : Type} (n : ℕ) (f : ℕ → List Y) :
    (List.finRange n).flatMap (fun i => f i.val)=(List.range n).flatMap f := by
  have h : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← h,List.flatMap_map]

theorem prefix_skip {D X : Type} (e : D → List X) (d : D) (n : ℕ) :
    (List.range ((e d).length+n)).flatMap (segment e d)=(List.range n).flatMap (fun i => chunk (extend e d i)) := by
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  have skip : (List.range (e d).length).flatMap (segment e d)=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj; simp [segment,List.mem_range.mp hj]
  rw [skip,List.nil_append]
  congr 1
  funext j
  simp [segment]

theorem index_records {D X : Type} (e : D → List X) (b : D → ℕ) (d : D) :
    (positions (combined e b) d).flatMap (before e b)=Records.framed (inner e b) (indices b d) := by
  have first : (positions (combined e b) d).flatMap (before e b)=
      (List.finRange (combined e b d).length).flatMap (fun j => segment e d j.val) := by
    rw [positions,List.flatMap_map]
    congr 1
    funext j; exact before_eq e b ⟨d,j⟩
  have last : Records.framed (inner e b) (indices b d)=
      (List.finRange (b d)).flatMap (fun j => chunk (extend e d j.val)) := by
    simp only [Records.framed,Records.pack,indices,List.map_map,List.flatMap_map]
    rfl
  rw [first,last,flat_indices _ (segment e d),flat_indices _ (fun j => chunk (extend e d j)),sum_len,prefix_skip]

/-- Produce one terminated context record with its unary index for every i < b(d).
The simulation of the body therefore only needs a specification on valid indices. -/
noncomputable def indexMachine {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} (B : Unary e b) :
    TM2ComputableInPolyTime e (Records.framed (inner e b)) (indices b) := by
  let encoding := combinedMachine B
  let typed : TM2ComputableInPolyTime e (combined e b) id := {encoding with outputsFun := encoding.outputsFun}
  let scan := each (beforeMachine e b)
  let both := Classical.choice (WordProgram.composition typed scan)
  refine {both with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,index_records] using both.outputsFun d

def collect {D : Type} {Y : Type} (b : D → ℕ) (body : Ix b → List Y) (d : D) :=
  (List.finRange (b d)).flatMap fun i => body ⟨d,i⟩

noncomputable def loop {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {b : D → ℕ}
    {f : Ix b → List Y} (B : Unary e b) (M : TM2ComputableInPolyTime (inner e b) id f) :
    TM2ComputableInPolyTime e id (collect b f) := by
  let both := Classical.choice (WordProgram.composition (indexMachine B) (batch M))
  refine uniform both (fun d => ?_)
  change ((List.finRange (b d)).map _).flatMap f=_
  rw [List.flatMap_map]; rfl

end PathExtension.BoundedRows

namespace PathExtension.UnaryOps
open Turing
open WordProgram (uniform thenWord substitute)
open WordOps BoundedRows

def raw {D X : Type} {e : D → List X} {f : D → ℕ} (M : Unary e f) :
    TM2ComputableInPolyTime e id (fun d => ticks (f d)) := {M with outputsFun := M.outputsFun}

def typed {D X : Type} {e : D → List X} {f : D → ℕ} (M : TM2ComputableInPolyTime e id (fun d => ticks (f d))) :
    Unary e f := {M with outputsFun := M.outputsFun}

theorem unitWord (xs : List Unit) : xs=ticks xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; exact congrArg (()::·) ih

noncomputable def fromLength {D X : Type} {e : D → List X} {f : D → ℕ} {out : D → List Unit}
    (M : TM2ComputableInPolyTime e id out) (h : ∀ d,(out d).length=f d) : Unary e f :=
  typed (uniform M (fun d => (unitWord (out d)).trans (congrArg ticks (h d))))

noncomputable def constNat {D X : Type} [Fintype X] (e : D → List X) (n : ℕ) : Unary e (fun _ => n) :=
  typed (constant e (ticks n))

noncomputable def size {D X : Type} [Fintype X] (e : D → List X) : Unary e (fun d => (e d).length) :=
  fromLength (Interop.reindex e (mapLetters (fun _ : X => ()))) (fun _ => List.length_map ..)

noncomputable def add {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d+g d) :=
  fromLength (append (raw F) (raw G)) (fun _ => by simp [ticks])

def dropTicks {X : Type} : Cell X → List X
  | .inl x => [x]
  | .inr _ => []

def keepTicks {X : Type} : Cell X → List Unit
  | .inl _ => []
  | .inr _ => [()]

theorem base_drop {X : Type} (xs : List X) : (xs.map Sum.inl).flatMap dropTicks=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

theorem base_skip {X : Type} (xs : List X) : (xs.map Sum.inl).flatMap keepTicks=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem ticks_drop (X : Type) (i : ℕ) : (List.replicate i (tick : Cell X)).flatMap dropTicks=[] := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem ticks_keep (X : Type) (i : ℕ) : (List.replicate i (tick : Cell X)).flatMap keepTicks=ticks i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (()::·) ih

noncomputable def outer {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    TM2ComputableInPolyTime (inner e b) e Sigma.fst := by
  let M := Interop.reindex (inner e b) (substitute dropTicks)
  refine {M with outputsFun := fun q => ?_}
  have eq : (inner e b q).flatMap dropTicks=e q.1 := by
    rw [BoundedRows.inner,extend,List.flatMap_append,base_drop,ticks_drop,List.append_nil]
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun q

noncomputable def counter {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    Unary (inner e b) (fun q => q.2.val) := by
  apply typed
  refine uniform (Interop.reindex (inner e b) (substitute keepTicks)) (fun q => ?_)
  change (inner e b q).flatMap keepTicks=_
  rw [BoundedRows.inner,extend,List.flatMap_append,base_skip,ticks_keep,List.nil_append]

noncomputable def lift {D X E Y : Type} [Fintype X] {e : D → List X} {o : E → List Y} {f : D → E}
    (b : D → ℕ) (M : TM2ComputableInPolyTime e o f) :
    TM2ComputableInPolyTime (inner e b) o (fun q => f q.1) := by
  let both := WordProgram.composition (outer e b) M
  exact Classical.choice both

theorem collect_const {D Y : Type} (b : D → ℕ) (f : D → List Y) (d : D) :
    (collect b (fun q => f q.1) d).length=b d*(f d).length := by
  simp [collect,List.length_flatMap]

noncomputable def mul {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d*g d) := by
  let body := lift f (raw G)
  refine fromLength (loop F body) (fun d => ?_)
  rw [collect_const f (fun d => ticks (g d)) d]
  simp [ticks]

noncomputable def listEq {D X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {e : D → List X} {f g : D → List Y}
    (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) : Test e (fun d => decide (f d=g d)) := by
  let l := thenWord F (mapLetters (some : Y → Option Y))
  let r := thenWord G (mapLetters (some : Y → Option Y))
  let enc := append (append l (constant e [none])) r
  let align := uniform enc (g:=fun d => CompareWords.encoding Y (f d,g d)) (fun d => by
    change ((f d).map some++[none])++(g d).map some=_
    simp [CompareWords.encoding,List.append_assoc])
  let paired : TM2ComputableInPolyTime e (CompareWords.encoding Y) (fun d => (f d,g d)) :=
    {align with outputsFun := align.outputsFun}
  let both := Pipeline.compose paired (CompareWords.compiler Y)
  exact {both with outputsFun := both.outputsFun}

noncomputable def eqNat {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d=g d)) := by
  refine uniform (listEq (raw F) (raw G)) (fun d => ?_)
  change [decide (ticks (f d)=ticks (g d))]=_
  have eq : ticks (f d)=ticks (g d) ↔ f d=g d := by
    constructor
    · intro h; simpa [ticks] using congrArg List.length h
    · exact congrArg ticks
  simp only [eq]

end PathExtension.UnaryOps

namespace PathExtension.UnaryOps
open Turing
open WordOps BoundedRows
open WordProgram (uniform thenWord)

noncomputable def existsN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Test e (fun d => (List.finRange (b d)).any fun i => p ⟨d,i⟩) := by
  let checks := loop B P
  refine uniform (thenWord checks (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false (collect b (fun q => [p q]) d)=_
  rw [any_run]
  simp [collect]

noncomputable def lt {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d<g d)) := by
  let test := eqNat (counter e g) (lift g F)
  refine uniform (existsN G test) (fun d => ?_)
  apply congrArg List.singleton
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨i,eq⟩; exact eq ▸ i.isLt
  · intro h; exact ⟨⟨f d,h⟩,rfl⟩

noncomputable def le {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Test e (fun d => decide (f d≤g d)) := by
  refine uniform (notTest (lt G F)) (fun d => ?_)
  change [!decide (g d<f d)]=[decide (f d≤g d)]
  by_cases h : f d≤g d <;> simp_all

noncomputable def count {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) :
    Unary e (fun d => (List.finRange (b d)).countP fun i => p ⟨d,i⟩) := by
  let emit := guarded P (constant (BoundedRows.inner e b) [()])
  refine fromLength (loop B emit) (fun d => ?_)
  change ((List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then [()] else [])).length=_
  generalize List.finRange (b d)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p ⟨d,x⟩=true <;> simp [List.flatMap_cons,h,ih]

theorem select_only {A Y : Type} [DecidableEq A] (xs : List A) (x : A) (v : A → List Y)
    (nd : xs.Nodup) (mem : x∈xs) : xs.flatMap (fun i => if i=x then v i else [])=v x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    by_cases h : y=x
    · subst y
      have tail : ys.flatMap (fun i => if i=x then v i else [])=[] :=
        List.flatMap_eq_nil_iff.mpr fun z hz => by
          have ne : z≠x := fun e => fresh (e ▸ hz)
          simp only [if_neg ne]
      simp [List.flatMap_cons,tail]
    · have later := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simp [List.flatMap_cons,h,ih unique later]

/-- Recover a uniquely specified, bounded unary value. The body may test the
candidate against the original input with any verified polynomial-time machine. -/
noncomputable def findNat {D X : Type} [Fintype X] {e : D → List X} {b f : D → ℕ} {p : Ix b → Bool}
    (B : Unary e b) (P : Test (BoundedRows.inner e b) p) (small : ∀ d,f d<b d)
    (spec : ∀ q : Ix b,p q=true ↔ q.2.val=f q.1) : Unary e f := by
  let emit := guarded P (raw (counter e b))
  refine typed (uniform (loop B emit) (fun d => ?_))
  let k : Fin (b d) := ⟨f d,small d⟩
  have eq (i : Fin (b d)) : p ⟨d,i⟩=true ↔ i=k := (spec ⟨d,i⟩).trans (show i.val=k.val ↔ i=k from Fin.ext_iff.symm)
  change (List.finRange (b d)).flatMap (fun i => if p ⟨d,i⟩ then ticks i.val else [])=ticks (f d)
  simp only [eq]
  exact select_only _ k (fun i => ticks i.val) (List.nodup_finRange _) (List.mem_finRange _)

noncomputable def succ {D X : Type} [Fintype X] {e : D → List X} {f : D → ℕ} (F : Unary e f) :
    Unary e (fun d => f d+1) := add F (constNat e 1)

noncomputable def branch {D X : Type} [Fintype X] {e : D → List X} {p : D → Bool} {f g : D → ℕ}
    (P : Test e p) (F : Unary e f) (G : Unary e g) : Unary e (fun d => if p d then f d else g d) := by
  refine typed (uniform (append (guarded P (raw F)) (guarded (notTest P) (raw G))) (fun d => ?_))
  cases p d <;> simp

end PathExtension.UnaryOps

namespace PathExtension.UnaryOps
open Turing WordOps BoundedRows
open WordProgram (uniform)

noncomputable def sub {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d-g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let test := orTest (andTest (le a b) (eqNat i zero)) (eqNat (add i b) a)
  refine findNat (succ F) test (fun d => by omega) (fun q => ?_)
  change (decide (f q.1≤g q.1) && decide (q.2.val=0) || decide (q.2.val+g q.1=f q.1))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]; omega

theorem quotient_test (a b i : ℕ) :
    (b=0 ∧ i=0 ∨ 0<b ∧ i*b≤a ∧ a<(i+1)*b) ↔ i=a/b := by
  by_cases eq : b=0
  · subst b; simp
  · have pos := Nat.pos_of_ne_zero eq
    simp only [eq,false_and,false_or,pos,true_and]
    constructor
    · rintro ⟨lo,hi⟩; exact (Nat.div_eq_of_lt_le lo hi).symm
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

noncomputable def div {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d/g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let none := andTest (eqNat b zero) (eqNat i zero)
  let some := andTest (lt zero b) (andTest (le (mul i b) a) (lt a (mul (succ i) b)))
  refine findNat (succ F) (orTest none some) (fun d => Nat.lt_succ_of_le (Nat.div_le_self _ _)) (fun q => ?_)
  change (decide (g q.1=0) && decide (q.2.val=0) ||
    (decide (0<g q.1) && (decide (q.2.val*g q.1≤f q.1) && decide (f q.1<(q.2.val+1)*g q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact quotient_test _ _ _

noncomputable def mod {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d%g d) := by
  let M := sub F (mul G (div F G))
  have eq : (fun d => f d-g d*(f d/g d))=(fun d => f d%g d) := by
    funext d
    have h := Nat.mod_add_div (f d) (g d)
    omega
  exact eq ▸ M

end PathExtension.UnaryOps

namespace PathExtension.WordLookup
open Turing
open WordOps BoundedRows PointQuery
open WordProgram (uniform thenWord)
open UnaryOps (raw)

def indexSpec (X : Type) : Stream.Spec Bool (Focus.Mark X) Unit where
  initial := true
  action b m := (if b && !m.2 then [()] else [],b && !m.2)
  finish _ := []

theorem exhausted {X : Type} (xs : List (Focus.Mark X)) :
    Stream.runFrom (indexSpec X) false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem pointIndex {X : Type} (xs : List X) (i : Fin xs.length) :
    Stream.runFrom (indexSpec X) true (Focus.point xs i.val)=ticks i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact exhausted _
    · exact congrArg (()::·) (ih j)

noncomputable def pointNat {D X : Type} [Fintype X] (e : D → List X) :
    Unary (pointed e) (fun q => q.2.val) := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex (pointed e) (Stream.compiler (indexSpec X))) (fun q => ?_)
  exact pointIndex (e q.1) q.2

noncomputable def liftPoint {D E X Y : Type} [Fintype X] {e : D → List X} {o : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime e o f) : TM2ComputableInPolyTime (pointed e) o (fun q => f q.1) := by
  let both := WordProgram.composition (forget e) M
  exact Classical.choice both

theorem unique_index {X Y : Type} (xs : List X) (k : ℕ) (emit : X → List Y) :
    (List.finRange xs.length).flatMap (fun i => if i.val=k then emit (xs.get i) else []) =
    xs[k]?.elim [] emit := by
  by_cases h : k<xs.length
  · let j : Fin xs.length := ⟨k,h⟩
    have eq (i : Fin xs.length) : i.val=k ↔ i=j := (show i.val=j.val ↔ i=j from Fin.ext_iff.symm)
    rw [List.getElem?_eq_getElem h]
    simp only [eq,Option.elim_some]
    exact UnaryOps.select_only _ j (fun i => emit (xs.get i)) (List.nodup_finRange _) (List.mem_finRange _)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    have ne : i.val≠k := fun eq => h (eq ▸ i.isLt)
    simp only [if_neg ne]

/-- Indexed symbol lookup can emit a finite word. Out-of-range indices emit no symbols. -/
noncomputable def atIndex {D X Y : Type} [Fintype X] [Inhabited X] [Fintype Y] {e : D → List X} {f : D → ℕ}
    (F : Unary e f) (emit : X → List Y) :
    TM2ComputableInPolyTime e id (fun d => (e d)[f d]?.elim [] emit) := by
  let hit := UnaryOps.eqNat (pointNat e) (liftPoint F)
  let take := guarded hit (letter e emit)
  refine uniform (each take) (fun d => ?_)
  change ((List.finRange (e d).length).map _).flatMap _=_
  rw [List.flatMap_map]
  simpa only [Function.comp_apply,decide_eq_true_eq] using unique_index (e d) (f d) emit

end PathExtension.WordLookup

namespace PathExtension.WordLookup
open Turing
open WordOps BoundedRows
open WordProgram (uniform thenWord substitute)

def pair {Y : Type} (p : List Y × ℕ) := extend Prod.fst p p.2

noncomputable def pairIndex (Y : Type) [Fintype Y] : Unary (@pair Y) Prod.snd := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex pair (substitute (@UnaryOps.keepTicks Y))) (fun p => ?_)
  change (extend Prod.fst p p.2).flatMap UnaryOps.keepTicks=ticks p.2
  rw [extend,List.flatMap_append,UnaryOps.base_skip,UnaryOps.ticks_keep,List.nil_append]

def extract {Y Z : Type} (f : Y → List Z) : Cell Y → List Z
  | .inl y => f y
  | .inr _ => []

theorem pair_eval {Y Z : Type} (xs : List Y) (i : ℕ) (emit : Y → List Z) :
    (pair (xs,i))[i]?.elim [] (extract emit)=xs[i]?.elim [] emit := by
  by_cases valid : i<xs.length
  · have valid' : i<(pair (xs,i)).length := by simp [pair,extend]; omega
    rw [List.getElem?_eq_getElem valid',List.getElem?_eq_getElem valid]
    change extract emit ((xs.map Sum.inl++List.replicate i tick)[i]'valid')=_
    erw [List.getElem_append_left (by simpa using valid),List.getElem_map]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt valid)]
    unfold pair extend
    simp only [List.getElem?_append,List.length_map,if_neg valid]
    cases h : (List.replicate i (tick : Cell Y))[i-xs.length]? with
    | none => rfl
    | some s =>
      have mem := List.mem_of_getElem? h
      have eq := List.eq_of_mem_replicate mem
      subst s; rfl

noncomputable def load {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    TM2ComputableInPolyTime e pair (fun d => (w d,i d)) := by
  let l := thenWord W (mapLetters (Sum.inl : Y → Cell Y))
  let r := thenWord (UnaryOps.raw I) (mapLetters (fun _ : Unit => (tick : Cell Y)))
  let enc := uniform (append l r) (g:=fun d => pair (w d,i d)) (fun d => by
    change (w d).map Sum.inl ++ (List.replicate (i d) ()).map _=_
    simp [pair,extend])
  exact {enc with outputsFun := enc.outputsFun}

noncomputable def lookup {D X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) (emit : Y → List Z) :
    TM2ComputableInPolyTime e id (fun d => (w d)[i d]?.elim [] emit) := by
  let get := atIndex (pairIndex Y) (extract emit)
  let both := Classical.choice (WordProgram.composition (load W I) get)
  exact uniform both (fun d => pair_eval (w d) (i d) emit)

noncomputable def bit {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    Test e (fun d => (w d)[i d]?.getD false) := by
  let read := lookup W I (fun b => [b])
  refine uniform (thenWord read (Stream.compiler anySpec)) (fun d => ?_)
  change Stream.runFrom anySpec false ((w d)[i d]?.elim [] (fun b => [b]))=[(w d)[i d]?.getD false]
  cases (w d)[i d]? with
  | none => rfl
  | some b => cases b <;> rfl

end PathExtension.WordLookup

namespace PathExtension.RankSelect
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

def indices (p : ℕ → Bool) (b : ℕ) := (List.range b).filter p
def count (p : ℕ → Bool) (b : ℕ) := (indices p b).length
def nth (p : ℕ → Bool) (b k : ℕ) := (indices p b)[k]?.getD 0

theorem member {p : ℕ → Bool} {b i : ℕ} : i∈indices p b ↔ i<b ∧ p i=true := by
  simp [indices]

theorem rank_hit {p : ℕ → Bool} {i b : ℕ} (hi : i<b) (hp : p i=true) :
    (indices p b)[count p i]?=some i := by
  let k := b-(i+1)
  have split : b=(i+1)+k := by dsimp [k]; omega
  have words : indices p b=indices p i++i::((List.range k).map (i+1+·)).filter p := by
    rw [split,indices,List.range_add,List.range_succ,List.filter_append,List.filter_append]
    simp [indices,hp,List.append_assoc]
  rw [words]
  simp [count]

theorem lookup_iff {p : ℕ → Bool} {b k i : ℕ} :
    (indices p b)[k]?=some i ↔ i<b ∧ p i=true ∧ count p i=k := by
  constructor
  · intro h
    obtain ⟨hi,hp⟩ := member.mp (List.mem_of_getElem? h)
    have eq := (rank_hit hi hp).trans h.symm
    have hk : count p i<(indices p b).length := by
      by_contra! nh
      have no := List.getElem?_eq_none nh
      rw [rank_hit hi hp] at no; cases no
    exact ⟨hi,hp,(List.getElem?_inj hk ((List.nodup_range.filter _))).mp eq⟩
  · rintro ⟨hi,hp,rfl⟩; exact rank_hit hi hp

theorem nth_bound (p : ℕ → Bool) (b k : ℕ) : nth p b k<b+1 := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none => simp
  | some i => exact Nat.lt_succ_of_lt (lookup_iff.mp h).1

theorem nth_spec (p : ℕ → Bool) (b k i : ℕ) :
    (count p b≤k ∧ i=0 ∨ i<b ∧ p i=true ∧ count p i=k) ↔ i=nth p b k := by
  unfold nth
  cases h : (indices p b)[k]? with
  | none =>
    have out : count p b≤k := List.getElem?_eq_none_iff.mp h
    have no : ¬(i<b ∧ p i=true ∧ count p i=k) := by
      intro t; have yes := lookup_iff.mpr t; rw [h] at yes; cases yes
    simp [out,no]
  | some j =>
    have inBounds : k<count p b := by
      by_contra! out
      have no : (indices p b)[k]?=none := List.getElem?_eq_none out
      rw [h] at no; cases no
    rw [←lookup_iff,h]
    simp [Nat.not_le_of_lt inBounds,eq_comm]

/-- A predicate on natural-number positions whose operands may come from any
polynomial-time context. The base projection supplies the original data. -/
structure Mask {D X : Type} (e : D → List X) (p : D → ℕ → Bool) where
  test : ∀ {C A : Type} [Fintype A] {enc : C → List A} {base : C → D} {j : C → ℕ},
    TM2ComputableInPolyTime enc e base → Unary enc j → Test enc (fun c => p (base c) (j c))

noncomputable def prefixCount {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) :
    Unary enc (fun c => count (p (s c)) (b c)) := by
  let test := P.test (lift b S) (counter enc b)
  let M := UnaryOps.count B test
  have eq (c : C) : (List.finRange (b c)).countP (fun i => p (s c) i.val)=count (p (s c)) (b c) := by
    have vals : (List.finRange (b c)).map Fin.val=List.range (b c) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp
    rw [count,indices,← vals,←List.countP_eq_length_filter,List.countP_map]
    rfl
  exact funext eq ▸ M

noncomputable def selectMachine {D X C A : Type} [Fintype A] {e : D → List X} {p : D → ℕ → Bool}
    (P : Mask e p) {enc : C → List A} {b k : C → ℕ} {s : C → D}
    (S : TM2ComputableInPolyTime enc e s) (B : Unary enc b) (K : Unary enc k) :
    Unary enc (fun c => nth (p (s c)) (b c) (k c)) := by
  let bound := fun c => b c+1
  let i := counter enc bound
  let base := lift bound S
  let zero := constNat (BoundedRows.inner enc bound) 0
  let endAt := lift bound B
  let desired := lift bound K
  let missing := andTest (le (prefixCount P base endAt) desired) (eqNat i zero)
  let found := andTest (lt i endAt) (andTest (P.test base i) (eqNat (prefixCount P base i) desired))
  refine findNat (succ B) (orTest missing found) (fun c => nth_bound _ _ _) (fun q => ?_)
  change (decide (count (p (s q.1)) (b q.1)≤k q.1) && decide (q.2.val=0) ||
    (decide (q.2.val<b q.1) && (p (s q.1) q.2.val && decide (count (p (s q.1)) q.2.val=k q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact nth_spec _ _ _ _

end PathExtension.RankSelect

namespace PathExtension.GraphLayout
open BoundedRows
/-- Each candidate either names a real vertex or is skipped. Path candidates work
the same way. The ordering condition fixes the project's unary and one-hot encoding. -/
structure Layout (D : Type) where
  n : D → ℕ
  vbound : D → ℕ
  pbound : D → ℕ
  vertex : (d : D) → Fin (vbound d) → Option (Fin (n d))
  vertex_order : ∀ d,(List.finRange (vbound d)).filterMap (vertex d)=List.finRange (n d)
  path : (d : D) → Fin (pbound d) → Option (Fin 4 → Fin (n d))
  edge : (d : D) → Fin (n d) → Fin (n d) → Bool

namespace Layout
variable {D : Type} (L : Layout D)
def paths (d : D) := (List.finRange (L.pbound d)).filterMap (L.path d)
def header (q : Ix L.vbound) := (L.vertex q.1 q.2).elim [] (fun _ => [true])
def afterV (q : Ix L.vbound) := L.vbound q.1
def afterP (q : Ix L.pbound) := L.vbound q.1

def cell (q : Ix L.afterV) : List Bool :=
  (L.vertex q.1.1 q.1.2).elim [] fun u => (L.vertex q.1.1 q.2).elim [] fun v => [L.edge q.1.1 u v]

def label (j : Fin 4) (q : Ix L.afterP) : List Bool :=
  (L.path q.1.1 q.1.2).elim [] fun p => (L.vertex q.1.1 q.2).elim [] fun v => [decide (v=p j)]

def row (q : Ix L.vbound) := collect L.afterV L.cell q
def oneLabel (j : Fin 4) (q : Ix L.pbound) := collect L.afterP (L.label j) q
def labels (q : Ix L.pbound) := L.oneLabel 0 q ++ L.oneLabel 1 q ++ L.oneLabel 2 q ++ L.oneLabel 3 q

def word (d : D) := collect L.vbound L.header d ++ [false] ++ collect L.vbound L.row d ++ collect L.pbound L.labels d

theorem selected {A B Y : Type} (xs : List A) (get : A → Option B) (f : B → List Y) :
    xs.flatMap (fun x => (get x).elim [] f)=(xs.filterMap get).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : get x <;> simp [List.flatMap_cons,h,ih]

theorem singles {A Y : Type} (xs : List A) (f : A → Y) : xs.flatMap (fun x => [f x])=xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x::·) ih

theorem header_exact (d : D) : collect L.vbound L.header d=List.replicate (L.n d) true := by
  change (List.finRange (L.vbound d)).flatMap (fun i => (L.vertex d i).elim [] (fun _ => [true]))=_
  rw [selected,L.vertex_order,singles _ (fun _ => true)]
  simp

theorem row_exact (d : D) (i : Fin (L.vbound d)) :
    L.row ⟨d,i⟩=(L.vertex d i).elim [] (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  unfold row collect cell afterV
  cases h : L.vertex d i with
  | none => simp [h]
  | some u =>
    simp only [h,Option.elim_some]
    rw [selected,L.vertex_order,singles]

theorem matrix_exact (d : D) : collect L.vbound L.row d =
    (List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  simp only [collect,L.row_exact]
  rw [selected,L.vertex_order]

theorem oneLabel_exact (j : Fin 4) (d : D) (i : Fin (L.pbound d)) :
    L.oneLabel j ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange (L.n d)).map (fun v => decide (v=p j))) := by
  unfold oneLabel collect label afterP
  cases h : L.path d i with
  | none => simp [h]
  | some p =>
    simp only [h,Option.elim_some]
    rw [selected _ (L.vertex d) (fun v => [decide (v=p j)]),L.vertex_order,singles _ (fun v => decide (v=p j))]

theorem labels_exact (d : D) (i : Fin (L.pbound d)) :
    L.labels ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [labels,oneLabel_exact]
  cases h : L.path d i with
  | none => rfl
  | some p =>
    change (_++_++_++_)=List.flatMap _ [0,1,2,3]
    simp [List.append_assoc]

theorem paths_exact (d : D) : collect L.pbound L.labels d = (L.paths d).flatMap (fun p =>
    (List.finRange 4).flatMap fun j => (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [collect,L.labels_exact,paths]
  rw [selected]

theorem word_order (d : D) : L.word d = List.replicate (L.n d) true ++ [false] ++
    ((List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u))) ++
    ((L.paths d).flatMap (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j))) := by
  rw [word,header_exact,matrix_exact,paths_exact]

theorem registered (d : D) (G : SimpleGraph (Fin (L.n d))) (adj : ∀ u v,L.edge d u v=true ↔ G.Adj u v) :
    L.word d=SwapsPrecolor.Model.encode G (L.paths d) := by
  classical
  have eq (u : Fin (L.n d)) : L.edge d u=(fun v => decide (G.Adj u v)) := by
    funext v; apply Bool.eq_iff_iff.mpr; simp [adj]
  rw [word_order,SwapsPrecolor.Model.encode]
  simp only [eq,List.append_assoc]

end Layout
end PathExtension.GraphLayout

namespace PathExtension.GraphLayout.Layout
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

variable {D X : Type} [Fintype X] (L : Layout D) (e : D → List X)

/-- Each local query receives the original source and the chosen candidate indices.
It emits no bit for a skipped candidate. The common serializer handles all four
path labels, the complete adjacency matrix and the unary vertex count. -/
structure Queries where
  vertices : Unary e L.vbound
  requests : Unary e L.pbound
  header : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.header
  edge : TM2ComputableInPolyTime (BoundedRows.inner (BoundedRows.inner e L.vbound) L.afterV) id L.cell
  vertexLabel : ∀ j : Fin 4,TM2ComputableInPolyTime
    (BoundedRows.inner (BoundedRows.inner e L.pbound) L.afterP) id (L.label j)

noncomputable def writer (Q : L.Queries e) : TM2ComputableInPolyTime e id L.word := by
  let head := loop Q.vertices Q.header
  let delim := constant e [false]
  let vx : Unary (BoundedRows.inner e L.vbound) L.afterV := lift L.vbound Q.vertices
  let px : Unary (BoundedRows.inner e L.pbound) L.afterP := lift L.pbound Q.vertices
  let row : TM2ComputableInPolyTime (BoundedRows.inner e L.vbound) id L.row := loop vx Q.edge
  let matrix := loop Q.vertices row
  let slot (i : Fin 4) : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id (L.oneLabel i) :=
    loop px (Q.vertexLabel i)
  let label : TM2ComputableInPolyTime (BoundedRows.inner e L.pbound) id L.labels :=
    append (append (append (slot 0) (slot 1)) (slot 2)) (slot 3)
  let requests := loop Q.requests label
  exact append (append (append head delim) matrix) requests

/-- A concrete correctness condition for a polynomial-time machine producing the
*registered* path-graph encoding, with filtered vertex and request candidates. -/
noncomputable def registeredMachine (Q : L.Queries e) (G : (d : D) → SimpleGraph (Fin (L.n d)))
    (adj : ∀ d u v,L.edge d u v=true ↔ (G d).Adj u v) :
    TM2ComputableInPolyTime e id (fun d => SwapsPrecolor.Model.encode (G d) (L.paths d)) :=
  uniform (L.writer e Q) (fun d => L.registered d (G d) (adj d))

end PathExtension.GraphLayout.Layout

namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps
def prefixSpec : Stream.Spec Bool Bool Unit where
  initial := true
  action active b := (if active && b then [()] else [],active && b)
  finish _ := []

theorem prefix_tail (xs : List Bool) : Stream.runFrom prefixSpec false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def identity {D X : Type} [Fintype X] (e : D → List X) : TM2ComputableInPolyTime e e id := by
  let M := Interop.reindex e (mapLetters (@id X))
  refine {M with outputsFun := fun d => ?_}
  simpa only [Function.comp_apply,id_eq,List.map_id] using M.outputsFun d
end PathExtension.BoardAccess
namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform)
noncomputable def compose {C D E X Y Z : Type} {e : C → List X} {i : D → List Y} {o : E → List Z}
    {f : C → D} {h : D → E} (M : TM2ComputableInPolyTime e i f) (N : TM2ComputableInPolyTime i o h) :
    TM2ComputableInPolyTime e o (fun c => h (f c)) :=
  Classical.choice (WordProgram.composition M N)

noncomputable def chooseWord {C X Y : Type} [Fintype X] [Fintype Y] {e : C → List X} {p : C → Bool}
    {f g : C → List Y} (P : Test e p) (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun c => if p c then f c else g c) := by
  refine uniform (append (guarded P F) (guarded (notTest P) G)) (fun c => ?_)
  cases p c <;> simp
end PathExtension.RectGrid


namespace PathExtension.GraphView
theorem label_decisions {n : ℕ} (a b : Fin n) :
    decide (a.val=b.val)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]
end PathExtension.GraphView
end

section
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
open Finset SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model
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
open SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model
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
open SwapsPrecolor.Model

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
open Finset SwapsPrecolor.Model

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
open Finset SwapsPrecolor.Model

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
open SwapsPrecolor.Model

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
open Finset SwapsPrecolor.Model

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
open Finset SimpleGraph SwapsPrecolor.Model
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
open SimpleGraph Finset SwapsPrecolor.Model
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
open Finset SwapsPrecolor.Model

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
open Completion Variable Clause SwapsPrecolor.Model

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
open Completion Splice Variable Clause SwapsPrecolor.Model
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
    SwapsPrecolor.Model.Recognition (graphWord (splitOr φ)) ↔ ∃ α,disjunctions φ α :=
  (graph_recognition _).trans (split_equiv φ)
end PathExtension.Formula

namespace PathExtension.Formula
open SwapsPrecolor.Model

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
open SwapsPrecolor.Model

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
end

section
namespace PathExtension.BoardAccess
open Turing
open BoundedRows WordOps UnaryOps
open WordProgram (uniform thenWord)

structure Data where
  n : ℕ
  table : Edge n → Symbol

def input (d : Data) := sourceWord d.table
def addr (d : Data) (i k : ℕ) := d.n+1+3*i+k
def field (d : Data) (i k : ℕ) := (input d)[addr d i k]?.getD false
def marked (d : Data) (i : ℕ) := field d i 1 || field d i 2

theorem prefix_run (n : ℕ) (xs : List Bool) :
    Stream.runFrom prefixSpec true (List.replicate n true++false::xs)=ticks n := by
  induction n with
  | zero => exact prefix_tail xs
  | succ n ih => rw [List.replicate_succ,List.cons_append]; exact congrArg (()::·) ih

noncomputable def dimension : Unary input Data.n := by
  apply typed
  refine uniform (Interop.reindex input (Stream.compiler prefixSpec)) (fun d => ?_)
  exact prefix_run _ _

noncomputable def dimAt {C A : Type} {e : C → List A} {s : C → Data} (S : TM2ComputableInPolyTime e input s) :
    Unary e (fun c => (s c).n) := by
  let both := WordProgram.composition S dimension
  exact Classical.choice both

noncomputable def fieldTest {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {i : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (k : ℕ) : Test e (fun c => field (s c) (i c) k) := by
  let W : TM2ComputableInPolyTime e id (fun c => input (s c)) := {S with outputsFun := S.outputsFun}
  let index := add (add (succ (dimAt S)) (mul (constNat e 3) I)) (constNat e k)
  exact WordLookup.bit W index

noncomputable def mask : RankSelect.Mask input marked where
  test S I := orTest (fieldTest S I 1) (fieldTest S I 2)

theorem get_block {A : Type} (xs : List A) (bits : A → List Bool) (len : ∀ a,(bits a).length=3)
    (i : Fin xs.length) (k : Fin 3) : (xs.flatMap bits)[3*i.val+k.val]?=(bits (xs.get i))[k.val]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (bits x++xs.flatMap bits)[3*0+k.val]?=_
      simp only [Nat.mul_zero,Nat.zero_add]
      exact List.getElem?_append_left (by rw [len]; exact k.isLt)
    · change (bits x++xs.flatMap bits)[3*(j.val+1)+k.val]?=_
      rw [List.getElem?_append_right (by rw [len]; omega),len]
      rw [show 3*(j.val+1)+k.val-3=3*j.val+k.val by omega]
      exact ih j

def edgeAt (d : Data) (i : Fin (d.n*d.n)) : Edge d.n := finProdFinEquiv.symm i

theorem pair_count (n : ℕ) : (pairs n).length=n*n := by simp [pairs]

theorem field_correct (d : Data) (i : Fin (d.n*d.n)) (k : Fin 3) :
    field d i.val k.val=((symbolBits (d.table (edgeAt d i)))[k.val]?).getD false := by
  unfold field input sourceWord addr
  have cut : (List.replicate d.n true).length≤d.n+1+3*i.val+k.val := by simp; omega
  rw [List.getElem?_append_right cut,List.length_replicate]
  rw [show d.n+1+3*i.val+k.val-d.n=(3*i.val+k.val)+1 by omega]
  change (((pairs d.n).flatMap (fun e => symbolBits (d.table e)))[3*i.val+k.val]?).getD false=_
  let j : Fin (pairs d.n).length := ⟨i.val,by rw [pair_count]; exact i.isLt⟩
  have eq := get_block (pairs d.n) (fun e => symbolBits (d.table e)) (fun e => symbol_length _) j k
  have data : (pairs d.n).get j=edgeAt d i := by simp [pairs,List.get_eq_getElem,j,edgeAt]
  rw [data] at eq
  exact congrArg (fun a : Option Bool => a.getD false) eq

def present (d : Data) (i : ℕ) := field d i 0
def colorNat (d : Data) (i : ℕ) := if field d i 1 then (if field d i 2 then 2 else 1) else 0

theorem facts (d : Data) (i : Fin (d.n*d.n)) :
    present d i.val=(d.table (edgeAt d i)).isSome ∧ marked d i.val=(d.table (edgeAt d i)).join.isSome ∧
      colorNat d i.val=(givenColor d.table (edgeAt d i)).val := by
  unfold present marked colorNat givenColor
  have zero := field_correct d i 0
  have one := field_correct d i 1
  have two := field_correct d i 2
  change field d i.val 0=((symbolBits (d.table (edgeAt d i)))[0]?).getD false at zero
  change field d i.val 1=((symbolBits (d.table (edgeAt d i)))[1]?).getD false at one
  change field d i.val 2=((symbolBits (d.table (edgeAt d i)))[2]?).getD false at two
  rw [zero,one,two]
  rcases d.table (edgeAt d i) with _|(_|c)
  · decide
  · decide
  · fin_cases c <;> decide

end PathExtension.BoardAccess


namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps UnaryOps

def pins (d : Data) := marks d.table
def ord (d : Data) := markIndex (pins d) (marks_nodup d.table)
def number (d : Data) := coordinates (pins d) (marks_nodup d.table)
def side (d : Data) := d.n+(pins d).length*3
def numPaths (d : Data) := (pins d).length
def total (d : Data) := side d+side d
def picked (d : Data) (k : ℕ) := RankSelect.nth (marked d) (d.n*d.n) k

theorem mark_numbers (d : Data) : (pins d).map (fun e => (finProdFinEquiv e).val)=
    RankSelect.indices (marked d) (d.n*d.n) := by
  have aux (js : List (Fin (d.n*d.n))) :
      ((js.map (edgeAt d)).filter (fun e => (d.table e).join.isSome)).map (fun e => (finProdFinEquiv e).val)=
      (js.map Fin.val).filter (marked d) := by
    induction js with
    | nil => rfl
    | cons i js ih =>
      have ev : finProdFinEquiv (edgeAt d i)=i := Equiv.apply_symm_apply _ _
      have eq := (facts d i).2.1
      cases h : marked d i <;> simp only [List.map_cons,List.filter_cons,←eq,h,Bool.false_eq_true,if_false,if_true,ev,ih]
  have vals : (List.finRange (d.n*d.n)).map Fin.val=List.range (d.n*d.n) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [RankSelect.indices,←vals]
  exact aux _

theorem paths_count (d : Data) : RankSelect.count (marked d) (d.n*d.n)=numPaths d := by
  simpa only [RankSelect.count,numPaths,List.length_map] using (congrArg List.length (mark_numbers d)).symm

theorem picked_at (d : Data) (i : Fin (pins d).length) :
    picked d i.val=(finProdFinEquiv ((pins d).get i)).val := by
  rw [picked,RankSelect.nth,←mark_numbers,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem edge_picked (d : Data) (s : ↥(pins d).toFinset) :
    picked d (ord d s).val=(finProdFinEquiv s.val).val := by
  rw [picked_at]
  have eq := (ord d).symm_apply_apply s
  exact congrArg (fun v : ↥(pins d).toFinset => (finProdFinEquiv v.val).val) eq

noncomputable def pathCountAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => numPaths (s c)) := by
  let b := mul (dimAt S) (dimAt S)
  let M := RankSelect.prefixCount mask S b
  have eq : (fun c => RankSelect.count (marked (s c)) ((s c).n*(s c).n))=(fun c => numPaths (s c)) :=
    funext fun c => paths_count (s c)
  exact eq ▸ M

noncomputable def sideAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => side (s c)) :=
  add (dimAt S) (mul (pathCountAt S) (constNat e 3))

noncomputable def totalAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data}
    (S : TM2ComputableInPolyTime e input s) : Unary e (fun c => total (s c)) :=
  add (sideAt S) (sideAt S)

noncomputable def pickedAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (K : Unary e k) : Unary e (fun c => picked (s c) (k c)) :=
  RankSelect.selectMachine mask S (mul (dimAt S) (dimAt S)) K

theorem core_number (d : Data) (i : Fin d.n) : (number d (.inl i)).val=i.val := rfl
theorem pin_number (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    (number d (.inr (s,k))).val=d.n+(k.val+3*(ord d s).val) := rfl

def position (d : Data) (u : ℕ) := (u-d.n)/3
def port (d : Data) (u : ℕ) := (u-d.n)%3
def endpoint (d : Data) (u : ℕ) := picked d (position d u)

theorem pin_position (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    position d (number d (.inr (s,k))).val=(ord d s).val := by
  rw [position,pin_number]; omega

theorem pin_port (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    port d (number d (.inr (s,k))).val=k.val := by
  rw [port,pin_number]; omega

theorem pin_endpoints (d : Data) (s : ↥(pins d).toFinset) (k : Fin 3) :
    endpoint d (number d (.inr (s,k))).val / d.n=s.val.1.val ∧
    endpoint d (number d (.inr (s,k))).val % d.n=s.val.2.val := by
  rw [endpoint,pin_position,edge_picked]
  have h := finProdFinEquiv.symm_apply_apply s.val
  exact ⟨congrArg (fun p : Edge d.n => p.1.val) h,congrArg (fun p : Edge d.n => p.2.val) h⟩

end PathExtension.BoardAccess


namespace PathExtension.BoardAccess

/-- The local left-to-right adjacency bit, written on natural-number coordinates. -/
def oriented (d : Data) (u v : ℕ) : Bool :=
  if u<d.n then
    if v<d.n then present d (v+d.n*u) && !marked d (v+d.n*u)
    else decide (u=endpoint d v/d.n ∧ port d v=0)
  else if v<d.n then decide (v=endpoint d u%d.n ∧ port d u=0)
    else decide (position d u=position d v ∧ ¬(port d u=0 ∧ port d v=0))

def rawAdj (d : Data) (u v : ℕ) : Bool :=
  if u<side d then
    if v<side d then false else oriented d u (v-side d)
  else if v<side d then oriented d v (u-side d) else false

theorem free_cell (d : Data) (i j : Fin d.n) :
    (present d (j.val+d.n*i.val) && !marked d (j.val+d.n*i.val))=true ↔
      (i,j)∈sourceBoard d.table ∧ (i,j)∉(pins d).toFinset := by
  have h := facts d (finProdFinEquiv (i,j))
  simp only [edgeAt,Equiv.symm_apply_apply] at h
  have pres : present d (j.val+d.n*i.val)=(d.table (i,j)).isSome := h.1
  have mark : marked d (j.val+d.n*i.val)=(d.table (i,j)).join.isSome := h.2.1
  rw [pres,mark]
  rw [pins,is_mark]
  simp [sourceBoard]

theorem oriented_correct (d : Data) (u v : Node (pins d).toFinset) :
    oriented d (number d u).val (number d v).val=true ↔ connected (sourceBoard d.table) (pins d).toFinset u v := by
  have outside (s : ↥(pins d).toFinset) (k : Fin 3) : ¬ (number d (.inr (s,k))).val<d.n := by rw [pin_number]; omega
  cases u with
  | inl i => cases v with
    | inl j =>
      rw [oriented,core_number,core_number,if_pos i.isLt,if_pos j.isLt]
      exact free_cell d i j
    | inr p =>
      obtain ⟨s,k⟩ := p
      rw [oriented,core_number,if_pos i.isLt,if_neg (outside _ _),(pin_endpoints d s k).1,pin_port,decide_eq_true_eq]
      change (i.val=s.val.1.val ∧ k.val=0) ↔ i=s.val.1 ∧ k=0
      simp only [Fin.ext_iff]
      rfl
  | inr p =>
    obtain ⟨s,k⟩ := p
    cases v with
    | inl j =>
      rw [oriented,core_number,if_neg (outside _ _),if_pos j.isLt,(pin_endpoints d s k).2,pin_port,decide_eq_true_eq]
      change (j.val=s.val.2.val ∧ k.val=0) ↔ j=s.val.2 ∧ k=0
      simp only [Fin.ext_iff]
      rfl
    | inr q =>
      obtain ⟨t,l⟩ := q
      rw [oriented,if_neg (outside _ _),if_neg (outside _ _),pin_position,pin_position,pin_port,pin_port,decide_eq_true_eq]
      change ((ord d s).val=(ord d t).val ∧ ¬(k.val=0 ∧ l.val=0)) ↔ s=t ∧ ¬(k=0 ∧ l=0)
      have st : (ord d s).val=(ord d t).val ↔ s=t := Fin.ext_iff.symm.trans (ord d).apply_eq_iff_eq
      rw [st]
      simp only [Fin.ext_iff]
      rfl

def indexedEdge (d : Data) (i j : Fin (side d)) :=
  decide (connected (sourceBoard d.table) (pins d).toFinset ((number d).symm i) ((number d).symm j))

theorem local_bit (d : Data) (a b : Fin (side d)) : oriented d a.val b.val=indexedEdge d a b := by
  obtain ⟨u,rfl⟩ := (number d).surjective a
  obtain ⟨v,rfl⟩ := (number d).surjective b
  apply Bool.eq_iff_iff.mpr
  simp only [indexedEdge,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact oriented_correct _ _ _

theorem raw_bit (d : Data) (u v : Fin (total d)) :
    rawAdj d u.val v.val=crossBit (indexedEdge d) u v := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective v
  unfold crossBit
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i => cases b with
    | inl j =>
      change rawAdj d i.val j.val=_
      simp [rawAdj,i.isLt,j.isLt]
    | inr j =>
      change rawAdj d i.val (side d+j.val)=_
      simp [rawAdj,i.isLt,local_bit]
  | inr i => cases b with
    | inl j =>
      change rawAdj d (side d+i.val) j.val=_
      simp [rawAdj,j.isLt,local_bit]
    | inr j =>
      change rawAdj d (side d+i.val) (side d+j.val)=_
      simp [rawAdj]

end PathExtension.BoardAccess


namespace PathExtension.BoardAccess
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

noncomputable def chooseTest {C A : Type} [Fintype A] {e : C → List A} {p q r : C → Bool}
    (P : Test e p) (Q : Test e q) (R : Test e r) : Test e (fun c => if p c then q c else r c) := by
  refine uniform (orTest (andTest P Q) (andTest (notTest P) R)) (fun c => ?_)
  change [(p c && q c) || (!p c && r c)]=[if p c then q c else r c]
  cases p c <;> simp

section
variable {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {i j : C → ℕ}

noncomputable def posAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => position (s c) (i c)) :=
  div (sub I (dimAt S)) (constNat e 3)

noncomputable def portAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => port (s c) (i c)) :=
  mod (sub I (dimAt S)) (constNat e 3)

noncomputable def colorAt (S : TM2ComputableInPolyTime e input s) (I : Unary e i) :
    Unary e (fun c => colorNat (s c) (i c)) :=
  branch (fieldTest S I 1) (branch (fieldTest S I 2) (constNat e 2) (constNat e 1)) (constNat e 0)

noncomputable def orientedTest (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (J : Unary e j) :
    Test e (fun c => oriented (s c) (i c) (j c)) := by
  let n := dimAt S
  let loc := add J (mul n I)
  let free := andTest (fieldTest S loc 0) (notTest (mask.test S loc))
  let row := div (pickedAt S (posAt S J)) n
  let col := mod (pickedAt S (posAt S I)) n
  let zero := constNat e 0
  let zI := eqNat (portAt S I) zero
  let zJ := eqNat (portAt S J) zero
  let same := eqNat (posAt S I) (posAt S J)
  let left := andTest (eqNat I row) zJ
  let right := andTest (eqNat J col) zI
  let internal := andTest same (notTest (andTest zI zJ))
  let pcb := chooseTest (lt I n) (chooseTest (lt J n) free left) (chooseTest (lt J n) right internal)
  refine uniform pcb (fun c => ?_)
  change [if decide (i c<(s c).n) then (if decide (j c<(s c).n) then present (s c) (j c+(s c).n*i c) && !marked (s c) (j c+(s c).n*i c)
    else decide (i c=endpoint (s c) (j c)/(s c).n) && decide (port (s c) (j c)=0)) else
    (if decide (j c<(s c).n) then decide (j c=endpoint (s c) (i c)%(s c).n) && decide (port (s c) (i c)=0)
    else decide (position (s c) (i c)=position (s c) (j c)) && !(decide (port (s c) (i c)=0) && decide (port (s c) (j c)=0)))]=_
  simp [oriented]

noncomputable def adjacencyTest (S : TM2ComputableInPolyTime e input s) (I : Unary e i) (J : Unary e j) :
    Test e (fun c => rawAdj (s c) (i c) (j c)) := by
  let n := sideAt S
  let off : Test e (fun _ => false) := constant e [false]
  let lr := orientedTest S I (sub J n)
  let rl := orientedTest S J (sub I n)
  let M := chooseTest (lt I n) (chooseTest (lt J n) off lr) (chooseTest (lt J n) rl off)
  refine uniform M (fun c => ?_)
  change [if decide (i c<side (s c)) then (if decide (j c<side (s c)) then false else oriented (s c) (i c) (j c-side (s c)))
    else (if decide (j c<side (s c)) then oriented (s c) (j c) (i c-side (s c)) else false)]=_
  simp [rawAdj]

end
end PathExtension.BoardAccess


namespace PathExtension.BoardAccess
open Turing WordOps BoundedRows UnaryOps
open WordProgram (uniform)

def request (d : Data) (i : Fin (numPaths d)) : Fin 4 → Fin (total d) :=
  let s := (ord d).symm i
  vertices (halves (side d)) (markTile (number d) s (givenColor d.table s.val))

def requestedPort (d : Data) (i : ℕ) (j : Fin 4) :=
  let c := colorNat d (picked d i)
  if j=1 then (c+1)%3 else if j=2 then (c+2)%3 else c

def labelNat (d : Data) (i : ℕ) (j : Fin 4) :=
  (if j=0 ∨ j=2 then side d else 0)+(d.n+(requestedPort d i j+3*i))

theorem color_picked (d : Data) (i : Fin (numPaths d)) :
    colorNat d (picked d i.val)=(givenColor d.table ((ord d).symm i).val).val := by
  let s := (ord d).symm i
  have eq : ord d s=i := (ord d).apply_symm_apply _
  have h := (facts d (finProdFinEquiv s.val)).2.2
  change colorNat d (picked d i.val)=_
  rw [←eq,edge_picked]
  simpa only [edgeAt,Equiv.symm_apply_apply] using h

theorem request_index (d : Data) (i : Fin (numPaths d)) (j : Fin 4) :
    (request d i j).val=labelNat d i.val j := by
  let s := (ord d).symm i
  let c := givenColor d.table s.val
  have eq : ord d s=i := (ord d).apply_symm_apply _
  have col : colorNat d (picked d i.val)=c.val := color_picked d i
  fin_cases j
  · change side d+(number d (.inr (s,c))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col]
  · change (number d (.inr (s,c+1))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col,Fin.add_def]
  · change side d+(number d (.inr (s,c+2))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col,Fin.add_def]
  · change (number d (.inr (s,c))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col]

noncomputable def labelAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (K : Unary e k) (j : Fin 4) :
    Unary e (fun q => labelNat (s q) (k q) j) := by
  let z := constNat e 0
  let three := constNat e 3
  let c := colorAt S (pickedAt S K)
  let port : Unary e (fun q => requestedPort (s q) (k q) j) := by
    by_cases h : j=1
    · simpa only [requestedPort,if_pos h] using mod (succ c) three
    · by_cases h' : j=2
      · simpa only [requestedPort,if_neg h,if_pos h'] using mod (add c (constNat e 2)) three
      · simpa only [requestedPort,if_neg h,if_neg h'] using c
  let offset : Unary e (fun q => if j=0 ∨ j=2 then side (s q) else 0) := by
    by_cases h : j=0 ∨ j=2
    · simpa only [if_pos h] using sideAt S
    · simpa only [if_neg h] using z
  exact add offset (add (dimAt S) (add port (mul three K)))

end PathExtension.BoardAccess


namespace PathExtension.BoardAccess
open Turing BoundedRows WordOps UnaryOps GraphLayout
open WordProgram (uniform)

def layout : Layout Data where
  n := total
  vbound := total
  pbound := numPaths
  vertex _ i := some i
  vertex_order _ := by simp
  path d i := some (request d i)
  edge d u v := rawAdj d u.val v.val

theorem listed_requests (d : Data) :
    layout.paths d = (listedMarks (pins d) (marks_nodup d.table)).map (fun s =>
      vertices (halves (side d)) (markTile (number d) s (givenColor d.table s.val))) := by
  change (List.finRange (numPaths d)).filterMap (fun i => some (request d i))=_
  simp only [List.filterMap_eq_map',listedMarks,List.map_map]
  rfl

theorem layout_word (d : Data) : layout.word d=compileTable d.table := by
  rw [layout.word_order,listed_requests]
  change List.replicate (total d) true ++ [false] ++
    ((List.finRange (total d)).flatMap (fun u => (List.finRange (total d)).map (fun v => rawAdj d u.val v.val))) ++ _ = _
  simp_rw [raw_bit]
  unfold compileTable compiledWord
  change _ = List.replicate (total d) true ++ false::((_ ++ _))
  simp only [List.append_assoc,List.singleton_append]
  rfl

noncomputable def queries : layout.Queries input where
  vertices := totalAt (identity input)
  requests := pathCountAt (identity input)
  header := constant (BoundedRows.inner input total) [true]
  edge := by
    let first := outer input total
    let base := lift layout.afterV first
    let u := lift layout.afterV (counter input total)
    let v := counter (BoundedRows.inner input total) layout.afterV
    exact adjacencyTest base u v
  vertexLabel j := by
    let first := outer input numPaths
    let base := lift layout.afterP first
    let k := lift layout.afterP (counter input numPaths)
    let v := counter (BoundedRows.inner input numPaths) layout.afterP
    let test := eqNat v (labelAt base k j)
    refine uniform test (fun q => ?_)
    simp only [GraphLayout.Layout.label,layout,Option.elim_some]
    have h := GraphView.label_decisions (n:=total q.1.1) q.2 (request q.1.1 q.1.2 j)
    erw [request_index] at h
    exact congrArg List.singleton h

/-- The complete precolored-table to path-graph transformation has an explicit
polynomial-time finite-alphabet TM2 implementation, including numbering, pin
lookup and each bit of the final adjacency matrix and prescribed path labels. -/
noncomputable def tableMachine : TM2ComputableInPolyTime input id (fun d => compileTable d.table) :=
  uniform (layout.writer input queries) layout_word

theorem table_answer (d : Data) (h : cubic (sourceBoard d.table)) :
    SwapsPrecolor.Model.Recognition (compileTable d.table) ↔ compatible d.table := table_correct _ h

theorem table_promise (d : Data) (h : cubic (sourceBoard d.table)) : promised (compileTable d.table) := table_promised _ h

/-- When the earlier cubic-completion stage provides the canonical table, the full
final graph writer composes with it directly, without any raw-word parsing obligation. -/
noncomputable def afterTable {C A : Type} {e : C → List A} {f : C → Data}
    (M : TM2ComputableInPolyTime e input f) : TM2ComputableInPolyTime e id (fun c => compileTable (f c).table) := by
  let both := WordProgram.composition M tableMachine
  exact Classical.choice both

end PathExtension.BoardAccess


namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform thenWord)
open Completion (Table)

/-- A family of rectangular precoloring tables with word-computable dimensions
and random-access cells. Indices outside the rectangle may have arbitrary values. -/
structure Grid.Code {D X : Type} (g : Grid D) (e : D → List X) where
  height : Unary e g.height
  width : Unary e g.width
  cell : ∀ {C A : Type} [Fintype A] {enc : C → List A} {base : C → D} {i j : C → ℕ},
    TM2ComputableInPolyTime enc e base → Unary enc i → Unary enc j →
      TM2ComputableInPolyTime enc id (fun c => [g.cell (base c) (i c) (j c)])

noncomputable def cellPresent {C X : Type} {e : C → List X} {f : C → Symbol}
    (M : TM2ComputableInPolyTime e id (fun c => [f c])) : Test e (fun c => (f c).isSome) :=
  uniform (thenWord M (mapLetters (fun s : Symbol => s.isSome))) (fun _ => rfl)

noncomputable def rowCount {D X C A : Type} [Fintype A] {g : Grid D} {e : D → List X} (G : g.Code e)
    {enc : C → List A} {s : C → D} {i : C → ℕ} (S : TM2ComputableInPolyTime enc e s) (I : Unary enc i) :
    Unary enc (fun c => rowDegree g (s c) (i c)) := by
  let b := fun c => g.width (s c)
  exact UnaryOps.count (compose S G.width) (cellPresent (G.cell (lift b S) (lift b I) (counter enc b)))

noncomputable def colCount {D X C A : Type} [Fintype A] {g : Grid D} {e : D → List X} (G : g.Code e)
    {enc : C → List A} {s : C → D} {j : C → ℕ} (S : TM2ComputableInPolyTime enc e s) (J : Unary enc j) :
    Unary enc (fun c => colDegree g (s c) (j c)) := by
  let b := fun c => g.height (s c)
  exact UnaryOps.count (compose S G.height) (cellPresent (G.cell (lift b S) (counter enc b) (lift b J)))

noncomputable def diagonalCode {C A : Type} [Fintype A] {enc : C → List A} {a b n : C → ℕ}
    (A₁ : Unary enc a) (B : Unary enc b) (N : Unary enc n) :
    TM2ComputableInPolyTime enc id (fun c => [diagonal (a c) (b c) (n c)]) := by
  let P := andTest (eqNat B A₁) (lt N (constNat enc 3))
  let M := chooseWord P (constant enc ([some none] : List Symbol)) (constant enc [none])
  refine uniform M (fun c => ?_)
  change (if decide (b c=a c) && decide (n c<3) then [some none] else [none])=[diagonal (a c) (b c) (n c)]
  by_cases h : b c=a c ∧ n c<3 <;> simp [diagonal,h]

noncomputable def growCode {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) : (grown g).Code e where
  height := add G.height G.width
  width := add G.height G.width
  cell {C A} _ {enc s i j} S I J := by
    let h := compose S G.height
    let w := compose S G.width
    let u := sub I h
    let v := sub J w
    let r := diagonalCode I v (rowCount G S I)
    let c := diagonalCode u J (colCount G S u)
    let M := chooseWord (lt I h) (chooseWord (lt J w) (G.cell S I J) r) (chooseWord (lt J w) c (G.cell S v u))
    refine uniform M (fun z => ?_)
    by_cases hi : i z<g.height (s z) <;> by_cases hj : j z<g.width (s z) <;> simp [grown,hi,hj]

end PathExtension.RectGrid


namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open WordProgram (uniform thenWord substitute)

/-- Serialize the square indexed by the first dimension. Completion produces
a square, so its row and column dimensions agree definitionally. -/
def asData {D : Type} (g : Grid D) (d : D) : BoardAccess.Data :=
  ⟨g.height d,fun e => g.cell d e.1.val e.2.val⟩

def tableTokens {D : Type} (g : Grid D) (d : D) :=
  let n := g.height d
  (List.finRange (n*n)).flatMap fun k => symbolBits (g.cell d (k.val/n) (k.val%n))

theorem asData_word {D : Type} (g : Grid D) (d : D) :
    BoardAccess.input (asData g d)=List.replicate (g.height d) true++[false]++tableTokens g d := by
  unfold BoardAccess.input sourceWord pairs tableTokens
  rw [List.flatMap_map,List.append_assoc]
  rfl

noncomputable def serialize {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e BoardAccess.input (asData g) := by
  let b := fun d => g.height d*g.height d
  let B := mul G.height G.height
  let s := outer e b
  let h := lift b G.height
  let k := counter e b
  let cell := G.cell s (div k h) (mod k h)
  let codes := thenWord cell (substitute symbolBits)
  let body := uniform codes (g:=fun q : Ix b => symbolBits (g.cell q.1 (q.2.val/g.height q.1) (q.2.val%g.height q.1)))
    (fun q => by change symbolBits _++[]=symbolBits _; rw [List.append_nil])
  let data : TM2ComputableInPolyTime e id (tableTokens g) := loop B body
  let ones := uniform (thenWord (raw G.height) (mapLetters (fun _ : Unit => true)))
    (g:=fun d => List.replicate (g.height d) true) (fun d => by change (List.replicate _ ()).map _=_; simp)
  let M := uniform (append (append ones (constant e [false])) data) (g:=fun d => BoardAccess.input (asData g d))
    (fun d => (asData_word g d).symm)
  exact {M with outputsFun := M.outputsFun}

noncomputable def completionMachine {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e BoardAccess.input (asData (completed g)) := serialize (growCode (growCode (growCode G)))

def path {D : Type} (g : Grid D) (d : D) := compileTable (asData (completed g) d).table

noncomputable def graphMachine {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) :
    TM2ComputableInPolyTime e id (path g) := BoardAccess.afterTable (completionMachine G)

theorem path_agrees {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    path g d=reduceWord (Completion.cubeWord (g.table d)) := by
  have eq : (asData (completed g) d).table=Completion.cells (Completion.number (g.table d)) := by
    funext q
    exact congrFun (congrFun (completed_table g d) q.1) q.2
  rw [path,eq,Completion.cubeWord,reduce_table _ (Completion.registered_cubic _ (Completion.number_cubic _ ok))]
  rfl

theorem path_correct {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    SwapsPrecolor.Model.Recognition (path g d) ↔ Completion.feasible (g.table d) := by
  rw [path_agrees g d ok]
  exact Completion.target_iff _ ok

theorem path_promised {D : Type} (g : Grid D) (d : D) (ok : Completion.inRange (g.table d) 0) :
    promised (path g d) := by
  rw [path_agrees g d ok]; exact Completion.target_promised _

end PathExtension.RectGrid


namespace PathExtension.RecordSelect
open Turing BoundedRows UnaryOps WordOps
open WordProgram (uniform thenWord)

def sep {Y : Type} (w : List (Option Y)) (i : ℕ) : Bool := (w[i]?).any Option.isNone

def offset {Y : Type} (w : List (Option Y)) (i : ℕ) := RankSelect.count (sep w) i

def increment {Y : Type} (a : Option Y) : ℕ := if a.isNone then 1 else 0

theorem offset_next {Y : Type} (a : Option Y) (w : List (Option Y)) (i : ℕ) :
    offset (a::w) (i+1)=increment a+offset w i := by
  simp only [offset,RankSelect.count,RankSelect.indices,List.range_succ_eq_map,List.filter_cons]
  have tail : ((List.range i).map Nat.succ).filter (sep (a::w))=
      ((List.range i).filter (sep w)).map Nat.succ := by
    rw [List.filter_map]
    rfl
  cases a <;> simp [sep,increment,tail,Nat.add_comm]

def scan {Y : Type} : List (Option Y) → ℕ → ℕ → List Y
  | [], _, _ => []
  | none::w, n, k => scan w (n+1) k
  | some x::w, n, k => (if n=k then [x] else [])++scan w n k

def selected {Y : Type} (w : List (Option Y)) (n k i : ℕ) : List Y :=
  if n+offset w i=k then (w[i]?).elim [] Option.toList else []

theorem select_succ {Y : Type} (a : Option Y) (w : List (Option Y)) (n k i : ℕ) :
    selected (a::w) n k (i+1)=selected w (n+increment a) k i := by
  simp [selected,offset_next,Nat.add_assoc]

theorem indexed_scan {Y : Type} (w : List (Option Y)) (n k : ℕ) :
    (List.range w.length).flatMap (selected w n k)=scan w n k := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have step : (fun i : ℕ => selected (a::w) n k i.succ)=selected w (n+increment a) k := by
      funext i; exact select_succ .. 
    rw [step,ih]
    cases a <;> simp [selected,offset,RankSelect.count,RankSelect.indices,increment,scan]

theorem scan_before {Y : Type} (w : List (Option Y)) (n k : ℕ) (lt : k<n) : scan w n k=[] := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => exact ih _ (by omega)
    | some x => simp [scan,Nat.ne_of_gt lt,ih _ lt]

theorem scan_record {Y : Type} (r : List Y) (w : List (Option Y)) (n k : ℕ) :
    scan (r.map some++none::w) n k=(if n=k then r else [])++scan w (n+1) k := by
  induction r with
  | nil => simp [scan]
  | cons a r ih =>
    simp only [List.map_cons,List.cons_append,scan,ih]
    by_cases h : n=k <;> simp [h]

theorem scan_framed {D Y : Type} (e : D → List Y) (ds : List D) (n k : ℕ) :
    scan (Records.framed e ds) n (n+k)=ds[k]?.elim [] e := by
  induction ds generalizing n k with
  | nil => rfl
  | cons a ds ih =>
    rw [Records.framed_cons,scan_record]
    cases k with
    | zero => simp [scan_before _ (n+1) n (by omega)]
    | succ k =>
      rw [show n+(k+1)=n+1+k by omega,if_neg (by omega : n≠n+1+k),List.nil_append,ih]
      rfl

noncomputable def separatorMask (Y : Type) [Fintype Y] : RankSelect.Mask id (@sep Y) where
  test {C A} _ {enc s i} S I := by
    let read := WordLookup.lookup S I (fun x => [x.isNone])
    let any := thenWord read (Stream.compiler anySpec)
    refine uniform any (fun c => ?_)
    change Stream.runFrom anySpec false
      (((s c)[i c]?).elim [] (fun x => [x.isNone]))=[sep (s c) (i c)]
    unfold sep
    cases (s c)[i c]? with
    | none => rfl
    | some x => cases x <;> rfl

/-- Read the k-th delimiter-terminated record. An out-of-range index produces the empty word. -/
noncomputable def getRecord {C D X Y : Type} [Fintype X] [Fintype Y] {enc : C → List X}
    {e : D → List Y} {ds : C → List D} {k : C → ℕ}
    (S : TM2ComputableInPolyTime enc (Records.framed e) ds) (K : Unary enc k) :
    TM2ComputableInPolyTime enc id (fun c => (ds c)[k c]?.elim [] e) := by
  let w := fun c => Records.framed e (ds c)
  let W : TM2ComputableInPolyTime enc id w := {S with outputsFun := S.outputsFun}
  let b := fun c => (w c).length
  let B : Unary enc b := Classical.choice (WordProgram.composition W (size id))
  let base := lift b W
  let i := counter enc b
  let test := eqNat (RankSelect.prefixCount (separatorMask Y) base i) (lift b K)
  let value := WordLookup.lookup base i Option.toList
  let output := loop B (guarded test value)
  refine uniform output (fun c => ?_)
  change (List.finRange (w c).length).flatMap
    (fun j => if decide (offset (w c) j.val=k c) then ((w c)[j.val]?).elim [] Option.toList else [])=_
  have atIndex (j : Fin (w c).length) : (if decide (offset (w c) j.val=k c) then
      ((w c)[j.val]?).elim [] Option.toList else [])=selected (w c) 0 (k c) j.val := by simp [selected]
  simp_rw [atIndex]
  rw [flat_indices,indexed_scan]
  simpa only [Nat.zero_add] using scan_framed e (ds c) 0 (k c)

end PathExtension.RecordSelect


namespace PathExtension.FialaRing
open Turing BoundedRows WordOps UnaryOps Variable WordProgram
open Variable.Tag

def near (r c : ℕ) : Bool :=
  (decide (r=0) && (decide (c=2) || decide (c=3))) ||
  (decide (r=1) && decide (c=3)) || (decide (r=c) && (decide (r=2) || decide (r=3)))

def cell (n r c i j : ℕ) : Symbol :=
  if decide (r=0) && (decide (c=0) && decide (i=j)) then some (some 0)
  else if decide (r=1) && (decide (c=1) && decide (i=j)) then some (some 1)
  else if (near r c && decide (i=j)) || (decide (r=1) && (decide (c=2) && decide (j=(i+1)%n)))
    then some none else none

theorem cell_ring {k : ℕ} (r c : Tag) (i j : Fin (k+1)) :
    cell (k+1) (tagIndex r).val (tagIndex c).val i.val j.val=Variable.raw (r,i) (c,j) := by
  have same : i.val=j.val ↔ j=i := by rw [Fin.ext_iff,eq_comm]
  have next : j.val=(i.val+1)%(k+1) ↔ j=i+1 := by
    rw [Fin.ext_iff,Fin.val_add]
    simp [Nat.add_mod_mod]
  cases r <;> cases c <;>
    simp [cell,near,tagIndex,Variable.raw,varPort,variableTable,Variable.single,same,next]
  all_goals by_cases h : j=i <;> simp_all [eq_comm]

noncomputable def query {D X : Type} [Fintype X] {e : D → List X} {n r c i j : D → ℕ}
    (N : Unary e n) (R : Unary e r) (C : Unary e c) (I : Unary e i) (J : Unary e j) :
    TM2ComputableInPolyTime e id (fun d => [cell (n d) (r d) (c d) (i d) (j d)]) := by
  let ri (v : ℕ) := eqNat R (constNat e v)
  let cj (v : ℕ) := eqNat C (constNat e v)
  let same := eqNat I J
  let next := eqNat J (mod (succ I) N)
  let red := andTest (ri 0) (andTest (cj 0) same)
  let green := andTest (ri 1) (andTest (cj 1) same)
  let close := orTest (orTest (andTest (ri 0) (orTest (cj 2) (cj 3))) (andTest (ri 1) (cj 3)))
    (andTest (eqNat R C) (orTest (ri 2) (ri 3)))
  let free := orTest (andTest close same) (andTest (ri 1) (andTest (cj 2) next))
  let output := RectGrid.chooseWord red (constant e ([some (some 0)] : List Symbol))
    (RectGrid.chooseWord green (constant e ([some (some 1)] : List Symbol))
    (RectGrid.chooseWord free (constant e ([some none] : List Symbol)) (constant e [none])))
  refine uniform output (fun d => ?_)
  have boxed (a b c : Bool) : (if a then [some (some 0)] else if b then [some (some 1)]
      else if c then [some none] else [none]) = ([if a then some (some 0) else if b then some (some 1)
      else if c then some none else none] : List Symbol) := by
    cases a <;> cases b <;> cases c <;> rfl
  exact boxed _ _ _

end PathExtension.FialaRing

namespace PathExtension.FialaCoordinates
open Turing BoundedRows WordOps UnaryOps Formula Variable
open WordProgram (uniform)

def layers (m : ℕ) := m*3+1
def span (m : ℕ) := 4*layers m
def splitAt (v m : ℕ) := v*span m
def owner (m u : ℕ) := u/span m
def tag (m u : ℕ) := (u%span m)/layers m
def level (m u : ℕ) := (u%span m)%layers m

theorem fields {v m : ℕ} (a : VRow v m) :
    owner m (varIndex v m a).val=a.1.val ∧ tag m (varIndex v m a).val=(tagIndex a.2.1).val ∧
    level m (varIndex v m a).val=a.2.2.val := by
  have high := finProdFinEquiv.symm_apply_apply (a.1,nodeIndex (m*3) a.2)
  have low := finProdFinEquiv.symm_apply_apply (tagIndex a.2.1,a.2.2)
  have outer : owner m (varIndex v m a).val=a.1.val :=
    congrArg (fun p : Fin v × Fin (span m) => p.1.val) high
  have inner : (varIndex v m a).val%span m=(nodeIndex (m*3) a.2).val :=
    congrArg (fun p : Fin v × Fin (span m) => p.2.val) high
  refine ⟨outer,?_,?_⟩
  · rw [tag,inner]
    exact congrArg (fun p : Fin 4 × Fin (layers m) => p.1.val) low
  · rw [level,inner]
    exact congrArg (fun p : Fin 4 × Fin (layers m) => p.2.val) low

def ringBlock (m u v : ℕ) : Symbol :=
  if owner m u=owner m v then FialaRing.cell (layers m) (tag m u) (tag m v) (level m u) (level m v) else none

theorem ringBlock_correct {v m : ℕ} (x y : VRow v m) :
    ringBlock m (varIndex v m x).val (varIndex v m y).val=
      Splice.blocks (fun _ : Fin v => @Variable.raw (m*3)) x y := by
  simp only [ringBlock,(fields x).1,(fields y).1,(fields x).2.1,(fields y).2.1,(fields x).2.2,(fields y).2.2,
    ←Fin.ext_iff,Splice.blocks,layers,FialaRing.cell_ring]

noncomputable def layerCode {C X : Type} [Fintype X] {e : C → List X} {m : C → ℕ} (M : Unary e m) :
    Unary e (fun d => layers (m d)) := succ (mul M (constNat e 3))

noncomputable def spanCode {C X : Type} [Fintype X] {e : C → List X} {m : C → ℕ} (M : Unary e m) :
    Unary e (fun d => span (m d)) := mul (constNat e 4) (layerCode M)

noncomputable def blockCode {C X : Type} [Fintype X] {e : C → List X} {m u v : C → ℕ}
    (M : Unary e m) (U : Unary e u) (V : Unary e v) :
    TM2ComputableInPolyTime e id (fun d => [ringBlock (m d) (u d) (v d)]) := by
  let size := spanCode M
  let n := layerCode M
  let a := mod U size
  let b := mod V size
  let inner := FialaRing.query n (div a n) (div b n) (mod a n) (mod b n)
  let mach := RectGrid.chooseWord (eqNat (div U size) (div V size)) inner (constant e ([none] : List Symbol))
  refine uniform mach (fun d => ?_)
  by_cases h : owner (m d) (u d)=owner (m d) (v d) <;> simp [ringBlock,owner] at h ⊢ <;> simp [h,tag,level]

end PathExtension.FialaCoordinates


namespace PathExtension.FiniteChoice
open Turing BoundedRows WordOps UnaryOps WordProgram

def choose {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y) :=
  (xs.find? check).elim fallback emit

theorem miss {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y)
    (no : ∀ a∈xs,check a=false) : choose xs check emit fallback=fallback := by
  have h : xs.find? check=none := List.find?_eq_none.mpr (fun a ha => by simp [no a ha])
  simp [choose,h]

theorem hit {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y)
    (a : A) (ha : a∈xs) (only : ∀ x,check x=true ↔ x=a) : choose xs check emit fallback=emit a := by
  have found := List.find?_isSome.mpr ⟨a,ha,(only a).mpr rfl⟩
  cases h : xs.find? check with
  | none => simp [h] at found
  | some x =>
    obtain rfl := (only x).mp (List.find?_some h)
    simp [choose,h]

noncomputable def machine {D X A Y : Type} [Fintype X] [Fintype Y] {e : D → List X}
    {check : A → D → Bool} {emit : A → D → Y} {fallback : D → Y}
    (P : ∀ a,Test e (check a)) (M : ∀ a,TM2ComputableInPolyTime e id (fun d => [emit a d]))
    (F : TM2ComputableInPolyTime e id (fun d => [fallback d])) (xs : List A) :
    TM2ComputableInPolyTime e id (fun d => [choose xs (fun a => check a d) (fun a => emit a d) (fallback d)]) := by
  induction xs with
  | nil => exact F
  | cons a xs ih =>
    refine uniform (RectGrid.chooseWord (P a) (M a) ih) (fun d => ?_)
    cases h : check a d <;> simp [choose,h]

end PathExtension.FiniteChoice
end

section
namespace PathExtension.CanonicalNAE
abbrev Lit := Formula.Lit
abbrev Triple := Formula.Triple

def litBits (l : Lit) : List Bool := l.2 :: (List.replicate l.1 true ++ [false])
def lits (t : Triple) : List Lit := [t.1,t.2.1,t.2.2]
def slot (t : Triple) (j : Fin 3) : Lit := ![t.1,t.2.1,t.2.2] j
def body (t : Triple) : List Bool := (lits t).flatMap litBits
def encode (ts : List Triple) : List Bool := ts.flatMap body

abbrev State := Bool × Fin 3
def start : State := (true,0)
def advance (j : Fin 3) : Fin 3 := j+1
def next (q : State) (b : Bool) : State :=
  if q.1 then (false,q.2) else if b then q else (true,advance q.2)

end PathExtension.CanonicalNAE
end

section
namespace PathExtension.CanonicalNAE

structure Reader where
  done : List Lit
  pending : Option Lit

def initial : Reader := ⟨[],none⟩

def read (p : Reader) (b : Bool) : Reader :=
  match p.pending with
  | none => ⟨p.done,some (0,b)⟩
  | some (n,s) => if b then ⟨p.done,some (n+1,s)⟩ else ⟨p.done++[(n,s)],none⟩

def render (p : Reader) : List Bool := p.done.flatMap litBits ++
  p.pending.elim [] (fun l => l.2 :: List.replicate l.1 true)

theorem render_read (p : Reader) (b : Bool) : render (read p b)=render p++[b] := by
  obtain ⟨ds, _ | ⟨n,s⟩⟩ := p
  · simp [render,read]
  · cases b <;> simp [render,read,litBits,List.append_assoc,List.replicate_succ']

theorem render_fold (xs : List Bool) (p : Reader) : render (xs.foldl read p)=render p++xs := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih => simp [List.foldl_cons,ih,render_read,List.append_assoc]

theorem read_ticks (ds : List Lit) (s : Bool) (i n : ℕ) :
    (List.replicate n true).foldl read ⟨ds,some (i,s)⟩=⟨ds,some (i+n,s)⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    change (List.replicate n true).foldl read ⟨ds,some (i+1,s)⟩=_
    rw [ih,Nat.add_right_comm]
    rfl

theorem read_lit (ds : List Lit) (l : Lit) :
    (litBits l).foldl read ⟨ds,none⟩=⟨ds++[l],none⟩ := by
  rcases l with ⟨n,s⟩
  simp [litBits,List.foldl_append,read_ticks,read]

theorem read_all (ls ds : List Lit) :
    (ls.flatMap litBits).foldl read ⟨ds,none⟩=⟨ds++ls,none⟩ := by
  induction ls generalizing ds with
  | nil => simp
  | cons l ls ih => simp [List.foldl_append,read_lit,ih,List.append_assoc]

def group : List Lit → Option (List Triple)
  | [] => some []
  | a::b::c::xs => (group xs).map ((a,b,c)::·)
  | _ => none

theorem group_lits (ts : List Triple) : group (ts.flatMap lits)=some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [lits,group,ih]

theorem ungroup : ∀ (ls : List Lit) (ts : List Triple), group ls=some ts → ts.flatMap lits=ls
  | [],ts,h => by simpa [group] using congrArg (fun x => x.elim [] (List.flatMap lits)) h.symm
  | [_],_,h => by cases h
  | [_,_],_,h => by cases h
  | a::b::c::xs,ts,h => by
    change (group xs).map _=some ts at h
    obtain ⟨rest,hrest,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [lits,ungroup xs rest hrest]

theorem group_complete : ∀ (ls : List Lit), ls.length%3=0 → ∃ ts, group ls=some ts
  | [],_ => ⟨[],rfl⟩
  | [_],h => by cases h
  | [_,_],h => by cases h
  | a::b::c::xs,h => by
    simp only [List.length_cons] at h
    obtain ⟨ts,e⟩ := group_complete xs (by omega)
    exact ⟨(a,b,c)::ts,by simp [group,e]⟩

def parse (w : List Bool) : Option (List Triple) :=
  let p := w.foldl read initial
  if p.pending.isNone then group p.done else none

theorem encode_flat (ts : List Triple) : encode ts=(ts.flatMap lits).flatMap litBits := by
  rw [List.flatMap_assoc]
  rfl

theorem parse_encode (ts : List Triple) : parse (encode ts)=some ts := by
  simp [parse,encode_flat,initial,read_all,group_lits]

theorem encode_of_parse (w : List Bool) (ts : List Triple) (h : parse w=some ts) : encode ts=w := by
  have eq := render_fold w initial
  cases hp : w.foldl read initial with
  | mk ds current =>
    cases current with
    | none =>
      have hg : group ds=some ts := by simpa [parse,hp] using h
      rw [hp] at eq
      simpa [encode_flat,ungroup ds ts hg,render,initial] using eq
    | some k => simp [parse,hp] at h

def stateOf (p : Reader) : State := (p.pending.isNone,⟨p.done.length%3,Nat.mod_lt _ (by decide)⟩)

theorem state_read (p : Reader) (b : Bool) : stateOf (read p b)=next (stateOf p) b := by
  obtain ⟨ds, _ | ⟨n,s⟩⟩ := p
  · rfl
  · cases b
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [read,stateOf,next,advance,Fin.val_add]
    · rfl

theorem state_fold (w : List Bool) (p : Reader) :
    stateOf (w.foldl read p)=w.foldl next (stateOf p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => simp [List.foldl_cons,ih,state_read]

def valid (w : List Bool) : Bool := decide (w.foldl next start=start)

theorem valid_iff (w : List Bool) : valid w=true ↔ ∃ ts, parse w=some ts := by
  have st := state_fold w initial
  change stateOf (w.foldl read initial)=w.foldl next start at st
  unfold valid
  rw [decide_eq_true_eq,←st]
  cases hp : w.foldl read initial with
  | mk ds pending =>
    cases pending with
    | some k => simp [stateOf,start,parse,hp]
    | none =>
      change (true,(⟨ds.length%3,_⟩ : Fin 3))=start ↔ _
      constructor
      · intro h
        have e := congrArg (fun x : State => x.2.val) h
        obtain ⟨ts,ht⟩ := group_complete ds e
        exact ⟨ts,by simp [parse,hp,ht]⟩
      · rintro ⟨ts,ht⟩
        have hg : group ds=some ts := by simpa [parse,hp] using ht
        rw [←ungroup ds ts hg]
        refine Prod.ext ?_ ?_
        · rfl
        apply Fin.ext
        change (ts.flatMap lits).length%3=0
        have len : (ts.flatMap lits).length=3*ts.length := by
          induction ts with
          | nil => rfl
          | cons t ts ih => simp [lits] at ih ⊢; omega
        omega

end PathExtension.CanonicalNAE
end

section
namespace PathExtension.CanonicalNAE
def satisfiable (ts : List Triple) := ∃ σ, ∀ t ∈ ts, Formula.localNae σ t

/-- The source is a language of raw bits. An incomplete literal or clause is rejected. -/
def language (w : List Bool) := ∃ ts, encode ts=w ∧ satisfiable ts

theorem encode_injective : Function.Injective encode := by
  intro xs ys eq
  simpa only [parse_encode, Option.some.injEq] using congrArg parse eq

theorem language_encode (ts : List Triple) : language (encode ts) ↔ satisfiable ts := by
  constructor
  · rintro ⟨ls,h,hs⟩
    exact encode_injective h ▸ hs
  · exact fun h => ⟨ts,rfl,h⟩

def reject : List Triple := [((0,true),(0,true),(0,true))]

theorem reject_unsat : ¬satisfiable reject := by
  rintro ⟨σ,h⟩
  have v := h ((0,true),(0,true),(0,true)) (by simp [reject])
  simp [Formula.localNae,Clause.nae,Formula.truth] at v

def complete (w : List Bool) : List Triple := (parse w).getD reject

theorem complete_answer (w : List Bool) : language w ↔ satisfiable (complete w) := by
  cases h : parse w with
  | some ts =>
    have eq := encode_of_parse w ts h
    simpa only [complete,h,Option.getD_some,eq] using language_encode ts
  | none =>
    simp only [complete,h,Option.getD_none]
    constructor
    · rintro ⟨ts,rfl,_⟩
      simp [parse_encode] at h
    · exact fun r => (reject_unsat r).elim

end PathExtension.CanonicalNAE
end

section
namespace PathExtension.CanonicalNAE
open Turing BoundedRows WordOps WordProgram Formula
/-- The sign is followed by the index in unary and a zero. Mark a completed literal,
or mark only a completed triple, depending on which level of framing the reader needs. -/
def framer (each : Bool) : Stream.Spec State Bool (Option Bool) where
  initial := start
  action q b := ([some b] ++ (if !q.1 && !b && (each || decide (q.2=2)) then [none] else []),next q b)
  finish _ := []

def mark (each : Bool) (j : Fin 3) : List (Option Bool) := if each || decide (j=2) then [none] else []

theorem skip_ticks (each : Bool) (j : Fin 3) (n : ℕ) (xs : List Bool) :
    Stream.runFrom (framer each) (false,j) (List.replicate n true++xs)=
      (List.replicate n true).map some++Stream.runFrom (framer each) (false,j) xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons,List.cons_append]
    exact congrArg (some true::·) ih

theorem read_literal (each : Bool) (j : Fin 3) (l : Lit) (xs : List Bool) :
    Stream.runFrom (framer each) (true,j) (litBits l++xs)=
      (litBits l).map some++mark each j++Stream.runFrom (framer each) (true,advance j) xs := by
  change some l.2::Stream.runFrom (framer each) (false,j) ((List.replicate l.1 true++[false])++xs)=_
  rw [List.append_assoc,skip_ticks]
  change some l.2 :: ((List.replicate l.1 true).map some ++ (([some false]++mark each j)++_))=_
  simp [litBits,List.append_assoc]
  rfl

theorem triple_frame (each : Bool) (t : Triple) (xs : List Bool) :
    Stream.runFrom (framer each) start (body t++xs)=
      (if each then Records.framed litBits (lits t) else (body t).map some++[none])++
      Stream.runFrom (framer each) start xs := by
  change Stream.runFrom (framer each) (true,0) ((lits t).flatMap litBits++xs)=_
  simp only [lits,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [read_literal,read_literal,read_literal]
  cases each <;> simp [start,advance,mark,body,lits,Records.framed,Records.pack,List.append_assoc]

theorem all_frames (ts : List Triple) : Stream.run (framer false) (encode ts)=Records.framed body ts := by
  change Stream.runFrom (framer false) start (encode ts)=_
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Stream.runFrom _ start (body t++encode ts)=_
    rw [triple_frame,Records.framed_cons,ih]
    simp [List.append_assoc]

theorem inner_frames (ls : List Triple) (i : ℕ) : Stream.run (framer true) (ls[i]?.elim [] body)=
    Records.framed litBits (ls[i]?.elim [] lits) := by
  cases h : ls[i]? with
  | none => rfl
  | some t =>
    have r := triple_frame true t []
    simpa [Stream.run,framer,Stream.runFrom] using r

noncomputable def tripleFraming : TM2ComputableInPolyTime encode (Records.framed body) id := by
  let M := uniform (Interop.reindex encode (Stream.compiler (framer false))) all_frames
  exact {M with outputsFun := M.outputsFun}

def symbols {Y : Type} : Option Y → List Unit
  | none => [()]
  | some _ => []

theorem marked_count {D Y : Type} (code : D → List Y) (ds : List D) :
    (Records.framed code ds).flatMap symbols=ticks ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.flatMap_append,List.flatMap_map]
    have empty : (code d).flatMap (fun a => symbols (some a))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
    rw [empty,List.nil_append]
    exact congrArg (()::·) ih

noncomputable def clauses : Unary encode List.length := by
  let raw : TM2ComputableInPolyTime encode id (Records.framed body) := {tripleFraming with outputsFun := tripleFraming.outputsFun}
  exact UnaryOps.typed (uniform (thenWord raw (substitute symbols)) (marked_count body))

def wordAt (ts : List Triple) (i : ℕ) (j : Fin 3) := ts[i]?.elim [] (fun t => litBits (slot t j))

noncomputable def literalAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {i : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (I : Unary e i) (j : Fin 3) :
    TM2ComputableInPolyTime e id (fun d => wordAt (s d) (i d) j) := by
  let block := RecordSelect.getRecord (RectGrid.compose S tripleFraming) I
  let ls := fun d => (s d)[i d]?.elim [] lits
  let machine := uniform (thenWord block (Stream.compiler (framer true))) (fun d => inner_frames (s d) (i d))
  let framed : TM2ComputableInPolyTime e (Records.framed litBits) ls := {machine with outputsFun := machine.outputsFun}
  refine uniform (RecordSelect.getRecord framed (UnaryOps.constNat e j.val)) (fun d => ?_)
  change (((s d)[i d]?.elim [] lits)[j.val]?).elim [] litBits=_
  unfold wordAt
  cases (s d)[i d]? with
  | none => simp
  | some t => fin_cases j <;> rfl

end PathExtension.CanonicalNAE
end

section
namespace PathExtension.CanonicalNAE
open Turing BoundedRows WordOps UnaryOps WordProgram

def word (ts : List Triple) (c j : ℕ) :=
  if j=0 then wordAt ts c 0 else if j=1 then wordAt ts c 1 else wordAt ts c 2

noncomputable def readWord {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    TM2ComputableInPolyTime e id (fun d => word (s d) (c d) (j d)) := by
  let M := RectGrid.chooseWord (eqNat J (constNat e 0)) (literalAt S C₁ 0)
    (RectGrid.chooseWord (eqNat J (constNat e 1)) (literalAt S C₁ 1) (literalAt S C₁ 2))
  exact uniform M (fun d => by simp [word])

def varNat (ts : List Triple) (c j : ℕ) := (word ts c j).length-2
def positive (ts : List Triple) (c j : ℕ) := (word ts c j)[0]?.getD false

noncomputable def indexAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    Unary e (fun d => varNat (s d) (c d) (j d)) :=
  sub (RectGrid.compose (readWord S C₁ J) (size id)) (constNat e 2)

noncomputable def signAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (C₁ : Unary e c) (J : Unary e j) :
    Test e (fun d => positive (s d) (c d) (j d)) :=
  WordLookup.bit (readWord S C₁ J) (constNat e 0)

theorem valid_word (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    word ts c.val j.val=litBits (slot (ts.get c) j) := by
  fin_cases j <;> simp [word,wordAt]

theorem valid_index (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    varNat ts c.val j.val=(slot (ts.get c) j).1 := by simp [varNat,valid_word,litBits]

theorem valid_sign (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    positive ts c.val j.val=(slot (ts.get c) j).2 := by simp [positive,valid_word,litBits]

abbrev biggest := Formula.largest

theorem big_iff (ts : List Triple) (k : ℕ) : k<biggest ts ↔
    ∃ t∈ts,k<t.1.1 ∨ k<t.2.1.1 ∨ k<t.2.2.1 := by
  induction ts with
  | nil => simp [biggest,Formula.largest]
  | cons t ts ih =>
    change k < max t.1.1 (max t.2.1.1 (max t.2.2.1 (biggest ts))) ↔ _
    simp only [lt_max_iff,ih,List.mem_cons]
    constructor
    · rintro (ha|hb|hc|ht)
      · exact ⟨t,Or.inl rfl,Or.inl ha⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inl hb)⟩
      · exact ⟨t,Or.inl rfl,Or.inr (Or.inr hc)⟩
      · obtain ⟨u,hu,h⟩ := ht
        exact ⟨u,Or.inr hu,h⟩
    · rintro ⟨u,(rfl|hu),h⟩
      · rcases h with ha|hb|hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr ⟨u,hu,h⟩))

theorem largest_bound (ts : List Triple) : biggest ts≤(encode ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change max t.1.1 (max t.2.1.1 (max t.2.2.1 (biggest ts))) ≤ (body t++encode ts).length
    simp [body,lits,litBits]
    omega


noncomputable def above {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (K : Unary e k) :
    Test e (fun d => decide (k d<biggest (s d))) := by
  let n := fun d => (s d).length
  let base := lift n S
  let i := counter e n
  let test (j : ℕ) := lt (lift n K) (indexAt base i (constNat (BoundedRows.inner e n) j))
  let M := existsN (RectGrid.compose S clauses) (orTest (test 0) (orTest (test 1) (test 2)))
  refine uniform M (fun d => ?_)
  apply congrArg List.singleton
  apply Bool.eq_iff_iff.mpr
  change ((List.finRange (s d).length).any (fun c =>
    decide (k d<varNat (s d) c.val 0) || (decide (k d<varNat (s d) c.val 1) || decide (k d<varNat (s d) c.val 2))))=true ↔ _
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,decide_eq_true_eq,big_iff]
  have eq (c : Fin (s d).length) : (k d<varNat (s d) c.val 0 ∨ k d<varNat (s d) c.val 1 ∨ k d<varNat (s d) c.val 2) ↔
      k d<((s d).get c).1.1 ∨ k d<((s d).get c).2.1.1 ∨ k d<((s d).get c).2.2.1 := by
    rw [show varNat (s d) c.val 0=_ from valid_index (s d) c 0,
      show varNat (s d) c.val 1=_ from valid_index (s d) c 1,show varNat (s d) c.val 2=_ from valid_index (s d) c 2]
    rfl
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,(s d).get_mem c,(eq c).mp h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨c,(eq c).mpr h⟩

noncomputable def biggestMachine : Unary encode biggest := by
  let b := fun ts => (encode ts).length+1
  let enc := BoundedRows.inner encode b
  let B := succ (size encode)
  let S := outer encode b
  let q := counter encode b
  let aboveQ := above S q
  let previous := above S (sub q (constNat enc 1))
  let p := andTest (notTest aboveQ) (orTest (eqNat q (constNat enc 0)) previous)
  refine findNat B p (fun ts => Nat.lt_succ_of_le (largest_bound ts)) (fun i => ?_)
  change ((!decide (i.2.val<biggest i.1)) && (decide (i.2.val=0) || decide (i.2.val-1<biggest i.1)))=true ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq]
  omega

end PathExtension.CanonicalNAE
end

section
namespace PathExtension.FialaPlacement
open Turing BoundedRows WordOps UnaryOps WordProgram FialaCoordinates CanonicalNAE

abbrev num := @List.length CanonicalNAE.Triple
abbrev vars (ts : List CanonicalNAE.Triple) := biggest ts+1
abbrev instanceOf := Formula.fromTriples

noncomputable def numCode : Unary encode num := clauses
noncomputable def varsCode : Unary encode vars := succ biggestMachine

theorem read_pair (ts : List CanonicalNAE.Triple) (c : Fin (num ts)) (j : Fin 3) :
    ((instanceOf ts c j).1.val,(instanceOf ts c j).2)=(varNat ts c.val j.val,positive ts c.val j.val) := by
  rw [valid_index,valid_sign]
  have limits := Formula.bounds (ts.get_mem c)
  have bound : (slot (ts.get c) j).1 < biggest ts+1 := by
    fin_cases j
    · exact Nat.lt_succ_of_le limits.1
    · exact Nat.lt_succ_of_le limits.2.1
    · exact Nat.lt_succ_of_le limits.2.2
  have value : (instanceOf ts c j)=(Fin.ofNat (biggest ts+1) (slot (ts.get c) j).1,(slot (ts.get c) j).2) := by
    fin_cases j <;> rfl
  rw [value]
  exact Prod.ext (Nat.mod_eq_of_lt bound) rfl

def put (ts : List Triple) (c : ℕ) (r : Fin 9) : ℕ :=
  let m := num ts
  match Clause.terminal r with
  | none => splitAt (vars ts) m+(r.val+9*c)
  | some j => (j.val+3*c)+layers m*(if positive ts c j.val then 2 else 3)+span m*varNat ts c j.val

theorem put_exact (ts : List Triple) (c : Fin (num ts)) (r : Fin 9) :
    put ts c.val r=(Formula.rowIndex (vars ts) (num ts) (Formula.placeClause (instanceOf ts) (c,r))).val := by
  unfold put Formula.placeClause
  cases q : Clause.terminal r with
  | none => rfl
  | some j =>
    have eq := read_pair ts c j
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    change (instanceOf ts c j).1.val=varNat ts c.val j.val at a
    change (instanceOf ts c j).2=positive ts c.val j.val at b
    change (j.val+3*c.val)+layers (num ts)*(if positive ts c.val j.val then 2 else 3)+span (num ts)*varNat ts c.val j.val =
      (j.val+3*c.val)+layers (num ts)*(tagIndex (Formula.signTag (instanceOf ts c j).2)).val+
        span (num ts)*(instanceOf ts c j).1.val
    rw [←a,←b]
    cases (instanceOf ts c j).2 <;> rfl

noncomputable def putCode {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (K : Unary e k) (r : Fin 9) :
    Unary e (fun d => put (s d) (k d) r) := by
  let m := RectGrid.compose S numCode
  let n := layerCode m
  let l := spanCode m
  cases q : Clause.terminal r with
  | none =>
    let M := add (mul (RectGrid.compose S varsCode) l) (add (constNat e r.val) (mul (constNat e 9) K))
    simpa only [put,q,splitAt] using M
  | some j =>
    let J := constNat e j.val
    let sign := branch (signAt S K J) (constNat e 2) (constNat e 3)
    let M := add (add (add J (mul (constNat e 3) K)) (mul n sign)) (mul l (indexAt S K J))
    simpa only [put,q] using M

end PathExtension.FialaPlacement

namespace PathExtension.FialaClause
open Turing BoundedRows WordOps UnaryOps WordProgram CanonicalNAE FialaPlacement Formula

def coreAt (r : Fin 9) (k : ℕ) : Symbol :=
  FiniteChoice.choose (List.finRange 6) (fun j => decide (k=j.val)) (Clause.core r) none

theorem core_exact (r : Fin 9) (k : Fin 6) : coreAt r k.val=Clause.core r k :=
  FiniteChoice.hit _ _ _ _ k (List.mem_finRange _) (fun j => by simp [Fin.ext_iff,eq_comm])

def entry (ts : List CanonicalNAE.Triple) (u c k : ℕ) : Symbol :=
  FiniteChoice.choose (List.finRange 9) (fun r => decide (put ts c r=u)) (fun r => coreAt r k) none

theorem put_iff (ts : List CanonicalNAE.Triple) (u : Row (vars ts) (num ts)) (c : Fin (num ts)) (r : Fin 9) :
    put ts c.val r=(rowIndex (vars ts) (num ts) u).val ↔ placeClause (instanceOf ts) (c,r)=u := by
  rw [put_exact,←Fin.ext_iff,(rowIndex (vars ts) (num ts)).injective.eq_iff]

theorem entry_correct (ts : List CanonicalNAE.Triple) (u : Row (vars ts) (num ts)) (c : Fin (num ts)) (k : Fin 6) :
    entry ts (rowIndex (vars ts) (num ts) u).val c.val k.val=rightBoard (instanceOf ts) u (c,k) := by
  let φ := instanceOf ts
  let P := cPlace φ
  let t := Splice.blocks (fun _ : Fin (num ts) => Clause.core)
  cases h : P.get u with
  | none =>
    have empty := P.rows_none t u h
    change _=P.rows t u (c,k)
    rw [empty]
    apply FiniteChoice.miss
    intro r _
    apply decide_eq_false
    intro heq
    have placed := (put_iff ts u c r).mp heq
    have hit := P.get_put (c,r)
    change P.get (placeClause φ (c,r))=some (c,r) at hit
    rw [←placed] at h
    cases h.symm.trans hit
  | some x =>
    obtain ⟨d,r⟩ := x
    have placed := P.put_get u (d,r) h
    change placeClause φ (d,r)=u at placed
    subst u
    rw [right_at]
    change _=if d=c then Clause.core r k else none
    by_cases same : d=c
    · subst d
      rw [if_pos rfl,←core_exact]
      apply FiniteChoice.hit _ _ _ _ r (List.mem_finRange _)
      intro q
      rw [decide_eq_true_eq,put_iff]
      constructor
      · intro matchEq
        exact congrArg Prod.snd (place_inj φ matchEq)
      · rintro rfl; rfl
    · rw [if_neg same]
      apply FiniteChoice.miss
      intro q _
      apply decide_eq_false
      intro eq
      have paired := place_inj φ ((put_iff ts _ c q).mp eq)
      exact same (congrArg Prod.fst paired).symm

noncomputable def coreCode {D X : Type} [Fintype X] {e : D → List X} {k : D → ℕ}
    (K : Unary e k) (r : Fin 9) : TM2ComputableInPolyTime e id (fun d => [coreAt r (k d)]) :=
  FiniteChoice.machine (fun j : Fin 6 => eqNat K (constNat e j.val))
    (fun j => constant e [Clause.core r j]) (constant e [none]) (List.finRange 6)

noncomputable def query {D X : Type} [Fintype X] {e : D → List X} {s : D → List CanonicalNAE.Triple} {u c k : D → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (U : Unary e u) (C : Unary e c) (K : Unary e k) :
    TM2ComputableInPolyTime e id (fun d => [entry (s d) (u d) (c d) (k d)]) :=
  FiniteChoice.machine (fun r => eqNat (putCode S C r) U)
    (fun r => coreCode K r) (constant e [none]) (List.finRange 9)

end PathExtension.FialaClause

namespace PathExtension.FialaGrid
open Turing BoundedRows WordOps UnaryOps FialaCoordinates FialaPlacement
open CanonicalNAE (Triple encode)
open WordProgram (uniform)
open Formula (VRow CRow Row rowIndex colIndex varIndex)

def cut (ts : List Triple) := splitAt (vars ts) (num ts)

def cell (ts : List Triple) (u v : ℕ) : Symbol :=
  if v<cut ts then (if u<cut ts then ringBlock (num ts) u v else none)
  else FialaClause.entry ts u ((v-cut ts)/6) ((v-cut ts)%6)

def grid : RectGrid.Grid (List Triple) where
  height ts := cut ts+num ts*9
  width ts := cut ts+num ts*6
  cell := cell

noncomputable def cutCode : Unary encode cut := mul varsCode (spanCode numCode)

noncomputable def code : grid.Code encode where
  height := add cutCode (mul numCode (constNat encode 9))
  width := add cutCode (mul numCode (constNat encode 6))
  cell {C A} _ {e s u v} S U V := by
    let h := RectGrid.compose S cutCode
    let m := RectGrid.compose S numCode
    let diff := sub V h
    let cons := constNat e 6
    let left := RectGrid.chooseWord (lt U h) (blockCode m U V) (constant e ([none] : List Symbol))
    let right := FialaClause.query S U (div diff cons) (mod diff cons)
    let M := RectGrid.chooseWord (lt V h) left right
    refine uniform M (fun d => ?_)
    by_cases hv : v d<cut (s d) <;> by_cases hu : u d<cut (s d) <;> simp [grid,cell,hv,hu]

theorem indexed (ts : List Triple) (a : Row (vars ts) (num ts)) (b : VRow (vars ts) (num ts) ⊕ (Fin (num ts) × Fin 6)) :
    grid.table ts (rowIndex (vars ts) (num ts) a) (colIndex (vars ts) (num ts) b)=Formula.board (instanceOf ts) a b := by
  let v := vars ts
  let m := num ts
  cases b with
  | inl b =>
    have hb : (varIndex v m b).val<cut ts := (varIndex v m b).isLt
    cases a with
    | inl a =>
      have ha : (varIndex v m a).val<cut ts := (varIndex v m a).isLt
      change (if (varIndex v m b).val<cut ts then (if (varIndex v m a).val<cut ts then _ else _) else _)=
        Formula.leftBoard v m (.inl a) b
      rw [if_pos hb,if_pos ha,Formula.left_at]
      exact ringBlock_correct a b
    | inr a =>
      change (if (varIndex v m b).val<cut ts then (if cut ts+(finProdFinEquiv a).val<cut ts then _ else _) else _)=
        Formula.leftBoard v m (.inr a) b
      rw [if_pos hb,if_neg (by omega : ¬cut ts+(finProdFinEquiv a).val<cut ts),Formula.left_empty]
  | inr b =>
    let j := (finProdFinEquiv b).val
    change (if cut ts+j<cut ts then _ else FialaClause.entry ts (rowIndex v m a).val ((cut ts+j-cut ts)/6) ((cut ts+j-cut ts)%6))=
      Formula.rightBoard (instanceOf ts) a b
    rw [if_neg (by omega : ¬cut ts+j<cut ts),Nat.add_sub_cancel_left]
    have h := finProdFinEquiv.symm_apply_apply b
    have divEq : j/6=b.1.val := congrArg (fun x : Fin m × Fin 6 => x.1.val) h
    have modEq : j%6=b.2.val := congrArg (fun x : Fin m × Fin 6 => x.2.val) h
    rw [divEq,modEq]
    exact FialaClause.entry_correct ts a b.1 b.2

theorem table_exact (ts : List Triple) :
    grid.table ts=Completion.pull (rowIndex (vars ts) (num ts)).symm (colIndex (vars ts) (num ts)).symm
      (Formula.board (instanceOf ts)) := by
  funext a b
  obtain ⟨x,rfl⟩ := (rowIndex (vars ts) (num ts)).surjective a
  obtain ⟨y,rfl⟩ := (colIndex (vars ts) (num ts)).surjective b
  unfold Completion.pull
  simp only [Equiv.symm_apply_apply]
  exact indexed ts x y

theorem cubic_input (ts : List Triple) : Completion.inRange (grid.table ts) 0 := by
  rw [table_exact]
  exact Completion.pull_range _ _ _ _ (Formula.board_range _)

theorem exact_word (ts : List Triple) : RectGrid.path grid ts=Formula.naeGraph ts := by
  rw [RectGrid.path_agrees grid ts (cubic_input ts),table_exact]
  rfl

noncomputable def graphMachine : TM2ComputableInPolyTime encode id Formula.naeGraph :=
  uniform (RectGrid.graphMachine code) exact_word

end PathExtension.FialaGrid
end

section
namespace PathExtension.CanonicalNAE
open Turing SwapsPrecolor.Model

noncomputable def validity : WordOps.Test id valid :=
  PointQuery.scan id start next (fun q => [decide (q=start)])

theorem fixed_word (w : List Bool) :
    (if valid w then w else encode reject)=encode (complete w) := by
  cases h : parse w with
  | some ts =>
    rw [if_pos ((valid_iff w).mpr ⟨ts,h⟩),←encode_of_parse w ts h]
    simp [complete,parse_encode]
  | none =>
    have n : valid w≠true := fun hv => by simpa [h] using (valid_iff w).mp hv
    simp [n,complete,h]

noncomputable def completeMachine : TM2ComputableInPolyTime id encode complete := by
  let raw := RectGrid.chooseWord validity (BoardAccess.identity (@id (List Bool))) (WordOps.constant id (encode reject))
  let corrected := WordProgram.uniform raw fixed_word
  exact {corrected with outputsFun := corrected.outputsFun}

end PathExtension.CanonicalNAE
end

namespace OrderedSwaps.TableSource
open Turing PathExtension PathExtension.CanonicalNAE

def data (w : List Bool) := RectGrid.asData (RectGrid.completed FialaGrid.grid) (complete w)
def writeTable (w : List Bool) := BoardAccess.input (data w)

noncomputable def serializer : TM2ComputableInPolyTime id BoardAccess.input data :=
  RectGrid.compose (f:=complete) (h:=RectGrid.asData (RectGrid.completed FialaGrid.grid))
    completeMachine (RectGrid.completionMachine FialaGrid.code)

theorem compiled_table (w : List Bool) :
    (fun i j => (data w).table (i,j))=Completion.number (FialaGrid.grid.table (complete w)) :=
  RectGrid.completed_table FialaGrid.grid (complete w)

theorem table_source : OMA.R_mo_464686_R1_H2_R1.H2 := by
  refine ⟨writeTable,?_,?_⟩
  · intro f cost
    have old : SwapsPrecolor.Model.PolyTime id id f := cost
    obtain ⟨M⟩ := FiniteAlphabet.poly_iff.mp old
    let machine : TM2ComputableInPolyTime id id writeTable := {serializer with outputsFun := serializer.outputsFun}
    exact FiniteAlphabet.poly_iff.mpr ⟨RectGrid.compose (f:=f) (h:=writeTable) M machine⟩
  · intro w
    let ts := complete w
    let T := fun i j => (data w).table (i,j)
    have reg := Completion.number_cubic (FialaGrid.grid.table ts) (FialaGrid.cubic_input ts)
    have degree : Completion.inRange T 3 :=
      (congrArg (fun u => Completion.inRange u 3) (compiled_table w)).mpr reg
    refine ⟨(data w).n,T,?_,⟨?_,?_⟩,?_⟩
    · unfold writeTable BoardAccess.input sourceWord pairs
      rw [List.flatMap_map]
      rfl
    · intro a
      exact Nat.le_antisymm (degree.1 a).2 (degree.1 a).1
    · intro b
      exact Nat.le_antisymm (degree.2 b).2 (degree.2 b).1
    · change language w ↔ Completion.feasible T
      have graph : language w ↔ SwapsPrecolor.Model.Recognition (Formula.naeGraph ts) :=
        (complete_answer w).trans (Formula.nae_recognition ts).symm
      rw [←FialaGrid.exact_word ts,RectGrid.path_correct FialaGrid.grid ts (FialaGrid.cubic_input ts)] at graph
      have back : Completion.feasible T ↔ Completion.feasible (FialaGrid.grid.table ts) :=
        (Iff.of_eq (congrArg Completion.feasible (compiled_table w))).trans (Completion.number_iff _)
      exact graph.trans back.symm

end OrderedSwaps.TableSource
theorem OMA.solution : OMA.R_mo_464686_R1_H2_R1.H2 := OrderedSwaps.TableSource.table_source

