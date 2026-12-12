import ClauseRecords
import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.FixedPairSameInputConcat
namespace PathExtension.ThreeCNF.ClauseRecords
open Turing
open CLRS.Chapter34 (CNFSym Literal Clause encLit litSym litIndex)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder
open UnaryFrameSym

def pairCode : CNFSym → UnaryFrameSym × UnaryFrameSym
  | clauseMark => (tick,tick)
  | posMark => (tick,separator)
  | negMark => (tick,frameEnd)
  | varMark => (separator,tick)
  | endMark => (separator,separator)

def pairDecode : UnaryFrameSym → UnaryFrameSym → CNFSym
  | tick,tick => clauseMark
  | tick,separator => posMark
  | tick,frameEnd => negMark
  | separator,tick => varMark
  | _,_ => endMark

noncomputable def concatenate {D X : Type} [Fintype X] {e : D → List X} {f g : D → List CNFSym}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun d => f d++g d) :=
  fixedPairSameInputConcat_computableInPolyTime pairCode pairDecode (fun s => by cases s <;> rfl) M N

def bump (i : Fin 5) : Fin 5 := ⟨min (i.val+1) 4,by omega⟩
def markWidth : Fin 5 → CNFSym := ![clauseMark,posMark,negMark,varMark,endMark]
def capped (n : ℕ) : Fin 5 := ⟨min n 4,by omega⟩
def signed : CNFSym → Bool
  | posMark | negMark => true
  | _ => false

def widthSpec : StatefulFlatMapSpec (Fin 5) CNFSym CNFSym where
  initial := 0
  action i s := ([],if signed s then bump i else i)
  finish i := [markWidth i]

theorem width_step (xs tail : List CNFSym) (i : Fin 5) :
    rewriteStatefulFlatMapFrom widthSpec i (xs++tail) =
      rewriteStatefulFlatMapFrom widthSpec (xs.foldl (fun k s => if signed s then bump k else k) i) tail := by
  induction xs generalizing i with
  | nil => rfl
  | cons s xs ih =>
    change rewriteStatefulFlatMapFrom widthSpec (if signed s then bump i else i) (xs++tail) = _
    exact ih _

theorem dots_fixed (k : ℕ) (i : Fin 5) :
    (List.replicate k endMark).foldl (fun j s => if signed s then bump j else j) i=i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

theorem bump_lit (l : Literal) (i : Fin 5) :
    (encLit l).foldl (fun j s => if signed s then bump j else j) i = bump i := by
  cases l <;> exact dots_fixed _ _

theorem width_clause (c : Clause) (n : ℕ) :
    rewriteStatefulFlatMapFrom widthSpec (capped n) (payload c) = [markWidth (capped (n+c.length))] := by
  induction c generalizing n with
  | nil => rfl
  | cons l c ih =>
    change rewriteStatefulFlatMapFrom widthSpec (capped n) (encLit l++payload c)=_
    rw [width_step,bump_lit]
    have eq : bump (capped n)=capped (n+1) := by apply Fin.ext; simp [bump,capped]; omega
    rw [eq,ih]
    congr 3
    simp [Nat.add_comm,Nat.add_left_comm]

noncomputable def widthMachine : TM2ComputableInPolyTime payload id (fun c => [markWidth (capped c.length)]) := by
  let raw := statefulFlatMap_computableInPolyTime widthSpec
  refine { raw with outputsFun := fun c => ?_ }
  have h := raw.outputsFun (payload c)
  have eq : rewriteStatefulFlatMap widthSpec (payload c)=[markWidth (capped c.length)] := by
    change rewriteStatefulFlatMapFrom widthSpec (capped 0) (payload c)=_
    simpa only [Nat.zero_add] using width_clause c 0
  rw [eq] at h
  exact h

def copySpec : StatefulFlatMapSpec Unit CNFSym CNFSym where
  initial := ()
  action _ s := ([s],())
  finish _ := []

theorem copy_run (xs : List CNFSym) : rewriteStatefulFlatMapFrom copySpec () xs=xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => exact congrArg (s::·) ih

noncomputable def copyRecord : TM2ComputableInPolyTime payload id payload := by
  let raw := statefulFlatMap_computableInPolyTime copySpec
  refine { raw with outputsFun := fun c => ?_ }
  have h := raw.outputsFun (payload c)
  have eq : rewriteStatefulFlatMap copySpec (payload c)=payload c := copy_run _
  rw [eq] at h
  exact h

noncomputable def annotated : TM2ComputableInPolyTime payload id (fun c => markWidth (capped c.length)::payload c) :=
  concatenate widthMachine copyRecord
end PathExtension.ThreeCNF.ClauseRecords
