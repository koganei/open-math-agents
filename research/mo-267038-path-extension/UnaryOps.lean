import BoundedLoop
import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.ListPairEq
namespace PathExtension.UnaryOps
open Turing CLRS.Chapter34.Turing.PolyBuilder
open ThreeCNF.SharedNAE (uniform thenWord substitute)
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
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch (outer e b) M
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
  let paired : TM2ComputableInPolyTime e (fun z : List Y × List Y => CLRS.Chapter34.pairEncoding z.1 z.2)
      (fun d => (f d,g d)) := {enc with outputsFun := enc.outputsFun}
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch paired (ListPairEq.computableInPolyTime Y))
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

