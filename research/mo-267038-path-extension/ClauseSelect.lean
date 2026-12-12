import ClauseWidth
namespace PathExtension.ThreeCNF.ClauseRecords
open Turing
open CLRS.Chapter34 (CNFSym Literal Clause encLit litSym litIndex)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder

inductive SelectMode | header | first | second | third | emit | stop deriving DecidableEq, Fintype
open SelectMode

def startAt (j : Fin 3) : CNFSym → SelectMode
  | posMark => first
  | negMark => if j=0 then first else second
  | varMark => ![first,second,third] j
  | _ => stop

def selectSpec (j : Fin 3) : StatefulFlatMapSpec SelectMode CNFSym CNFSym where
  initial := header
  action mode s := match mode with
    | header => ([],startAt j s)
    | first => if signed s then ([s],emit) else ([],first)
    | second => ([],if signed s then first else second)
    | third => ([],if signed s then second else third)
    | emit => if signed s then ([],stop) else ([s],emit)
    | stop => ([],stop)
  finish _ := []

def scan (j : Fin 3) := rewriteStatefulFlatMapFrom (selectSpec j)

theorem stopped (j : Fin 3) (xs : List CNFSym) : scan j stop xs=[] := by
  induction xs with
  | nil => rfl
  | cons s xs ih => exact ih

theorem emit_dots (j : Fin 3) (n : ℕ) (xs : List CNFSym) :
    scan j emit (List.replicate n endMark++xs)=List.replicate n endMark++scan j emit xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,List.cons_append]; exact congrArg (endMark::·) ih

theorem skip_dots (j : Fin 3) (mode : SelectMode) (h : mode=first ∨ mode=second)
    (n : ℕ) (xs : List CNFSym) :
    scan j mode (List.replicate n endMark++xs)=scan j mode xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append]; rcases h with rfl|rfl <;> exact ih

theorem copy_lit (j : Fin 3) (l : Literal) (tail : List CNFSym) :
    scan j first (encLit l++tail)=encLit l++scan j emit tail := by
  have eq : scan j first (encLit l++tail)=litSym l::varMark::scan j emit (List.replicate (litIndex l+1) endMark++tail) := by
    cases l <;> rfl
  rw [eq,emit_dots]; rfl

theorem skip_lit (j : Fin 3) (mode next : SelectMode) (which : mode=second ∧ next=first ∨ mode=third ∧ next=second)
    (l : Literal) (tail : List CNFSym) : scan j mode (encLit l++tail)=scan j next tail := by
  have eq : scan j mode (encLit l++tail)=scan j next (List.replicate (litIndex l+1) endMark++tail) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases l <;> rfl
  rw [eq,skip_dots _ _ (which.imp And.right And.right)]

theorem emit_payload (j : Fin 3) (c : Clause) : scan j emit (payload c)=[] := by
  rcases c with _|⟨l,c⟩
  · rfl
  · have eq : scan j emit (payload (l::c))=scan j stop (varMark::List.replicate (litIndex l+1) endMark++payload c) := by
      cases l <;> rfl
    rw [eq,stopped]

def headWord (c : Clause) := c.head?.elim [] encLit

theorem first_word (j : Fin 3) (c : Clause) : scan j first (payload c)=headWord c := by
  cases c with
  | nil => rfl
  | cons l c =>
    change scan j first (encLit l++payload c)=encLit l
    rw [copy_lit,emit_payload,List.append_nil]

theorem second_word (j : Fin 3) (c : Clause) : scan j second (payload c)=headWord c.tail := by
  cases c with
  | nil => rfl
  | cons l c =>
    change scan j second (encLit l++payload c)=headWord c
    rw [skip_lit _ _ first (Or.inl ⟨rfl,rfl⟩),first_word]

theorem third_word (j : Fin 3) (c : Clause) : scan j third (payload c)=headWord c.tail.tail := by
  cases c with
  | nil => rfl
  | cons l c =>
    change scan j third (encLit l++payload c)=headWord c.tail
    rw [skip_lit _ _ second (Or.inr ⟨rfl,rfl⟩),second_word]

def slotLit (j : Fin 3) : Clause → Option Literal
  | [a] => some a
  | [a,b] => some (![a,b,b] j)
  | [a,b,c] => some (![a,b,c] j)
  | _ => none

theorem select_exact (j : Fin 3) (c : Clause) :
    rewriteStatefulFlatMap (selectSpec j) (markWidth (capped c.length)::payload c)=(slotLit j c).elim [] encLit := by
  change scan j (startAt j (markWidth (capped c.length))) (payload c)=_
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩
  · rfl
  · exact first_word j [a]
  · fin_cases j
    · exact first_word _ [a,b]
    · exact second_word _ [a,b]
    · exact second_word _ [a,b]
  · fin_cases j
    · exact first_word _ [a,b,d]
    · exact second_word _ [a,b,d]
    · exact third_word _ [a,b,d]
  · have cap : capped (a::b::d::e::rest).length=4 := by apply Fin.ext; simp [capped]
    rw [cap]
    exact stopped j _

noncomputable def selectMachine (j : Fin 3) : TM2ComputableInPolyTime payload id
    (fun c => (slotLit j c).elim [] encLit) := by
  let raw := statefulFlatMap_computableInPolyTime (selectSpec j)
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch annotated raw
  let machine := Classical.choice both
  refine {machine with outputsFun := fun c => ?_}
  have h := machine.outputsFun c
  simpa only [Function.comp_apply,select_exact] using h

end PathExtension.ThreeCNF.ClauseRecords
