import NamedGraph
import RecordSelect
import RectGrid
namespace PathExtension.LiteralAccess
open Turing BoundedRows WordOps UnaryOps ThreeCNF
open CLRS.Chapter34 (Literal CNFSym encLit litIndex litSym)
open CLRS.Chapter34.CNFSym
open ThreeCNF.SharedNAE

def countSep {Y : Type} : Option Y → List Unit
  | none => [()]
  | some _ => []

theorem recordCount {D Y : Type} (e : D → List Y) (ds : List D) :
    (Records.framed e ds).flatMap countSep=ticks ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.flatMap_append,List.flatMap_map]
    have rest : (e d).flatMap (fun a => countSep (some a))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
    rw [rest,List.nil_append]
    exact congrArg (()::·) ih

noncomputable def clauses : Unary encode List.length := by
  let raw : TM2ComputableInPolyTime encode id (Records.framed body) := {tripleFraming with outputsFun := tripleFraming.outputsFun}
  exact typed (uniform (thenWord raw (substitute countSep)) (recordCount body))

def wordAt (ts : List Triple) (c : ℕ) (j : Fin 3) := ts[c]?.elim [] (fun t => encLit (atSlot t j))

noncomputable def literalArray (j : Fin 3) :
    TM2ComputableInPolyTime encode (Records.framed (fun t => encLit (atSlot t j))) id := by
  let L := literalMachine j
  let mapped := Records.mapPolynomial L
  let M := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch tripleFraming mapped)
  refine {M with outputsFun := fun ts => ?_}
  have eq : Records.framed id (ts.map (fun t => encLit (atSlot t j))) =
      Records.framed (fun t => encLit (atSlot t j)) ts := by simp [Records.framed,List.map_map]
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun ts

noncomputable def fixedWord {C A : Type} [Fintype A] {enc : C → List A} {s : C → List Triple} {c : C → ℕ}
    (S : TM2ComputableInPolyTime enc encode s) (C₁ : Unary enc c) (j : Fin 3) :
    TM2ComputableInPolyTime enc id (fun d => wordAt (s d) (c d) j) := by
  let F := RectGrid.compose S (literalArray j)
  exact RecordSelect.getRecord (ds:=s) (e:=fun t => encLit (atSlot t j)) F C₁

def word (ts : List Triple) (c j : ℕ) :=
  if j=0 then wordAt ts c 0 else if j=1 then wordAt ts c 1 else wordAt ts c 2

noncomputable def readWord {C A : Type} [Fintype A] {enc : C → List A} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime enc encode s) (C₁ : Unary enc c) (J : Unary enc j) :
    TM2ComputableInPolyTime enc id (fun d => word (s d) (c d) (j d)) := by
  let M := RectGrid.chooseWord (eqNat J (constNat enc 0)) (fixedWord S C₁ 0)
    (RectGrid.chooseWord (eqNat J (constNat enc 1)) (fixedWord S C₁ 1) (fixedWord S C₁ 2))
  exact uniform M (fun d => by simp [word])

def varNat (ts : List Triple) (c j : ℕ) := (word ts c j).length-3
def positive (ts : List Triple) (c j : ℕ) := (word ts c j).head? == some posMark

noncomputable def indexAt {C A : Type} [Fintype A] {enc : C → List A} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime enc encode s) (C₁ : Unary enc c) (J : Unary enc j) :
    Unary enc (fun d => varNat (s d) (c d) (j d)) :=
  sub (RectGrid.compose (readWord S C₁ J) (size id)) (constNat enc 3)

noncomputable def signAt {C A : Type} [Fintype A] {enc : C → List A} {s : C → List Triple} {c j : C → ℕ}
    (S : TM2ComputableInPolyTime enc encode s) (C₁ : Unary enc c) (J : Unary enc j) :
    Test enc (fun d => positive (s d) (c d) (j d)) := by
  let W := readWord S C₁ J
  let first := WordLookup.lookup W (constNat enc 0) (fun a => [decide (a=posMark)])
  let M := thenWord first (CLRS.Chapter34.Turing.PolyBuilder.statefulFlatMap_computableInPolyTime anySpec)
  refine uniform M (fun d => ?_)
  change CLRS.Chapter34.Turing.PolyBuilder.rewriteStatefulFlatMapFrom anySpec false
    (((word (s d) (c d) (j d))[0]?).elim [] (fun a => [decide (a=posMark)]))=[positive (s d) (c d) (j d)]
  unfold positive
  cases word (s d) (c d) (j d) with
  | nil => rfl
  | cons a w => cases a <;> rfl

theorem valid_word (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    word ts c.val j.val=encLit (atSlot (ts.get c) j) := by
  fin_cases j <;> simp [word,wordAt]

theorem valid_index (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    varNat ts c.val j.val=(toLit (atSlot (ts.get c) j)).1 := by
  rw [varNat,valid_word]
  cases atSlot (ts.get c) j <;> simp [encLit,toLit,litIndex]

theorem valid_sign (ts : List Triple) (c : Fin ts.length) (j : Fin 3) :
    positive ts c.val j.val=(toLit (atSlot (ts.get c) j)).2 := by
  rw [positive,valid_word]
  cases atSlot (ts.get c) j <;> rfl

end PathExtension.LiteralAccess

