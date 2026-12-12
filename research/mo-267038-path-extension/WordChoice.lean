import WordOps
namespace PathExtension.WordOps
open Turing CLRS.Chapter34.Turing.PolyBuilder
open ThreeCNF.SharedNAE (uniform thenWord substitute)

def constSpec (X : Type) {Y : Type} (out : List Y) : StatefulFlatMapSpec Unit X Y where
  initial := ()
  action _ _ := ([],())
  finish _ := out

theorem const_eval {X Y : Type} (out : List Y) (xs : List X) :
    rewriteStatefulFlatMapFrom (constSpec X out) () xs=out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def constant {D X Y : Type} [Fintype X] [Fintype Y] (e : D → List X) (out : List Y) :
    TM2ComputableInPolyTime e id (fun _ => out) :=
  uniform (Interop.reindex e (statefulFlatMap_computableInPolyTime (constSpec X out))) (fun d => const_eval _ (e d))

noncomputable def mapLetters {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) :
    TM2ComputableInPolyTime id id (List.map f) :=
  uniform (substitute (fun x => [f x])) (fun xs => by induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (f x::·) ih)

abbrev Test {D X : Type} (e : D → List X) (p : D → Bool) :=
  TM2ComputableInPolyTime e id (fun d => [p d])

def gateSpec (Y : Type) : StatefulFlatMapSpec Bool (Bool ⊕ Y) Y where
  initial := false
  action b s := match s with
    | .inl c => ([],c)
    | .inr y => (if b then [y] else [],b)
  finish _ := []

theorem gate_payload {Y : Type} (b : Bool) (xs : List Y) :
    rewriteStatefulFlatMapFrom (gateSpec Y) b (xs.map Sum.inr) = if b then xs else [] := by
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
  refine uniform (thenWord both (statefulFlatMap_computableInPolyTime (gateSpec Y))) (fun d => ?_)
  exact gate_payload (p d) (f d)

noncomputable def notTest {D X : Type} {e : D → List X} {p : D → Bool} (P : Test e p) : Test e (fun d => !(p d)) :=
  uniform (thenWord P (mapLetters Bool.not)) (fun _ => rfl)

def andSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := true
  action state bit := ([],state && bit)
  finish state := [state]

noncomputable def andTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d && q d) := by
  refine uniform (thenWord (append P Q) (statefulFlatMap_computableInPolyTime andSpec)) (fun d => ?_)
  change [true && p d && q d]=_
  rw [Bool.true_and]

noncomputable def orTest {D X : Type} [Fintype X] {e : D → List X} {p q : D → Bool}
    (P : Test e p) (Q : Test e q) : Test e (fun d => p d || q d) :=
  uniform (notTest (andTest (notTest P) (notTest Q))) (fun d => by change [!(!p d && !q d)]=[p d || q d]; cases p d <;> cases q d <;> rfl)

def anySpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action state bit := ([],state || bit)
  finish state := [state]

theorem any_run (b : Bool) (xs : List Bool) :
    rewriteStatefulFlatMapFrom anySpec b xs=[b || xs.any id] := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    change rewriteStatefulFlatMapFrom anySpec (b||x) xs=_
    rw [ih]
    simp [Bool.or_assoc]

end PathExtension.WordOps

