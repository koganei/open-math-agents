import Frame
namespace PathExtension.BlockCode
open Turing TM2 StateTransition OMA.S_mo_267038

/-- A column gives one output bit for every source letter. -/
def word {A : Type} (columns : List (A → Bool)) (x : List A) : List Bool :=
  x.flatMap fun a => columns.map (fun f => f a)

theorem length_word {A : Type} (c : List (A → Bool)) (x : List A) :
    (word c x).length = x.length*c.length := by
  induction x with
  | nil => simp [word]
  | cons a x ih => simp [word,Nat.succ_mul] at ih ⊢; omega

theorem injective_word {A : Type} (c : List (A → Bool)) (hc : 0<c.length)
    (h : Function.Injective (fun a => c.map (fun f => f a))) : Function.Injective (word c) := by
  have sizes (u v : List A) (e : word c u=word c v) : u.length=v.length := by
    have t := congrArg List.length e
    rw [length_word,length_word] at t
    exact Nat.eq_of_mul_eq_mul_right hc t
  intro xs
  induction xs with
  | nil =>
    intro ys e
    have hy := sizes [] ys e
    exact (List.eq_nil_of_length_eq_zero hy.symm).symm
  | cons a xs ih =>
    intro ys e
    cases ys with
    | nil => have bad := sizes (a::xs) [] e; simp at bad
    | cons b ys =>
      obtain ⟨head,tail⟩ := List.append_inj e (by simp)
      exact congrArg₂ List.cons (h head) (ih tail)

inductive Stack | input | buffer | output deriving DecidableEq
instance : Fintype Stack := ⟨{.input,.buffer,.output},by intro k; cases k <;> decide⟩
open Stack
abbrev alphabet (A : Type) : Stack → Type
  | output => Bool
  | _ => A
abbrev Cmd (A : Type) := TM2.Stmt (alphabet A) Bool (Option A)

variable {A : Type}
def jump (l : Bool) : Cmd A := .load (fun _ => none) (.goto (fun _ => l))

/-- Install a constant-width block of push instructions into the per-symbol transition. -/
def install (columns : List (A → Bool)) (q : Cmd A) : Cmd A :=
  columns.foldl (fun rest f => .push output (fun v => v.elim false f) rest) q

/-- During copying the read symbol is present on the only branch that pushes to the buffer. -/
def program [Inhabited A] (columns : List (A → Bool)) : Bool → Cmd A
  | false => .pop input (fun _ x => x) (.branch Option.isSome
      (.push buffer (fun x => x.getD default) (jump false)) (jump true))
  | true => .pop buffer (fun _ x => x) (.branch Option.isSome
      (install columns (jump true)) (.load (fun _ => none) .halt))

abbrev machine [Fintype A] [Inhabited A] (columns : List (A → Bool)) : FinTM2 where
  K := Stack
  k₀ := input
  k₁ := output
  Γ := alphabet A
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Bool
  main := false
  σ := Option A
  initialState := none
  m := program columns

def tapes (x buf : List A) (out : List Bool) : ∀ k, List (alphabet A k)
  | input => x
  | buffer => buf
  | output => out

theorem out_update (x buf : List A) (out bits : List Bool) :
    Function.update (tapes x buf out) output bits = tapes x buf bits := by
  funext k; cases k <;> rfl

theorem install_step (columns : List (A → Bool)) (q : Cmd A) (a : A) (x buf : List A) (out : List Bool) :
    TM2.stepAux (install columns q) (some a) (tapes x buf out) =
      TM2.stepAux q (some a) (tapes x buf (columns.map (fun f => f a)++out)) := by
  induction columns generalizing q out with
  | nil => rfl
  | cons f fs ih =>
    change TM2.stepAux (install fs (.push output (fun v => v.elim false f) q)) _ _ = _
    rw [ih]
    simp only [TM2.stepAux,Option.elim_some,out_update,List.map_cons,List.cons_append]
    rfl

section
variable [Fintype A] [Inhabited A] (columns : List (A → Bool))

def cf (l : Option Bool) (x buf : List A) (out : List Bool) : (machine columns).Cfg :=
  ⟨l,none,tapes x buf out⟩

theorem stage (a : A) (xs buf : List A) :
    (machine columns).step (cf columns (some false) (a::xs) buf []) =
      some (cf columns (some false) xs (a::buf) []) := by
  apply congrArg some
  apply Frame.cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem switch (buf : List A) :
    (machine columns).step (cf columns (some false) [] buf []) =
      some (cf columns (some true) [] buf []) := by
  apply congrArg some
  apply Frame.cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

theorem emit (a : A) (buf : List A) (out : List Bool) :
    (machine columns).step (cf columns (some true) [] (a::buf) out) =
      some (cf columns (some true) [] buf ((columns.map (fun f => f a))++out)) := by
  have e : Function.update (tapes [] (a::buf) out) buffer buf = tapes [] buf out := by
    funext k; cases k <;> rfl
  change some (TM2.stepAux (install columns (jump true)) (some a) (Function.update (tapes [] (a::buf) out) buffer buf)) = _
  rw [e,install_step]
  rfl

theorem finish (out : List Bool) : (machine columns).step (cf columns (some true) [] [] out) =
    some (cf columns none [] [] out) := by
  apply congrArg some
  apply Frame.cfg_ext
  · rfl
  · rfl
  · intro k; cases k <;> rfl

def stageRun (xs buf : List A) : EvalsToInTime (machine columns).step
    (cf columns (some false) xs buf []) (some (cf columns (some true) [] (xs.reverse++buf) [])) (xs.length+1) := by
  induction xs generalizing buf with
  | nil => exact PairMachine.oneStep (switch _ _)
  | cons a xs ih => simpa [List.append_assoc] using PairMachine.prepend (stage columns a xs buf) (ih (a::buf))

def emitRun (buf : List A) (out : List Bool) : EvalsToInTime (machine columns).step
    (cf columns (some true) [] buf out) (some (cf columns none [] [] (word columns buf.reverse++out))) (buf.length+1) := by
  induction buf generalizing out with
  | nil => exact PairMachine.oneStep (finish _ _)
  | cons a buf ih =>
    simpa [word,List.append_assoc] using
      PairMachine.prepend (emit columns a buf out) (ih (columns.map (fun f => f a)++out))

def run (x : List A) : TM2OutputsInTime (machine columns) x (some (word columns x)) (2*x.length+2) := by
  have a := stageRun columns x []
  have b := emitRun columns x.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  have ab := EvalsToInTime.trans _ _ _ _ _ _ a b
  have i : initList (machine columns) x = cf columns (some false) x [] [] := by
    apply Frame.cfg_ext
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  have o : haltList (machine columns) (word columns x) = cf columns none [] [] (word columns x) := by
    apply Frame.cfg_ext
    · rfl
    · rfl
    · intro k; cases k <;> rfl
  change EvalsToInTime _ (initList _ _) (some (haltList _ _)) _
  rw [i,o]
  convert ab using 1; omega

noncomputable def compiler : TM2ComputableInPolyTime id id (word columns) where
  tm := machine columns
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+2
  outputsFun := by
    intro x
    have r := run columns x
    change TM2OutputsInTime (machine columns) (x.map id) (some ((word columns x).map id)) _
    rw [List.map_id,List.map_id]
    exact {r with steps_le_m := r.steps_le_m.trans (by simp)}
end
end PathExtension.BlockCode
