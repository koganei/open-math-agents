import SharedNAE
import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.ExactPolynomialClock

namespace PathExtension.ThreeCNF.SharedNAE
open Turing
open CLRS.Chapter34 (CNFSym Literal litIndex encLit)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder
open ClauseRecords

def body (t : Triple) := payload (lits t)
def atSlot (t : Triple) (j : Fin 3) := ![t.a,t.b,t.c] j

noncomputable def uniform {D X Y : Type} {e : D → List X} {f g : D → List Y}
    (M : TM2ComputableInPolyTime e id f) (eq : ∀ d,f d=g d) : TM2ComputableInPolyTime e id g := by
  have same := funext eq
  exact same ▸ M

noncomputable def thenWord {D X Y Z : Type} {e : D → List X} {f : D → List Y} {g : List Y → List Z}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime e id (g ∘ f) :=
  Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch M N)

noncomputable def literalMachine (j : Fin 3) : TM2ComputableInPolyTime body id (fun t => encLit (atSlot t j)) :=
  uniform (Interop.reindex lits (selectMachine j)) (fun _ => rfl)

/-- A symbolwise substitution with fixed initial and final alphabets. -/
def substSpec {X Y : Type} (f : X → List Y) : StatefulFlatMapSpec Unit X Y where
  initial := ()
  action _ s := (f s,())
  finish _ := []

theorem subst_run {X Y : Type} (f : X → List Y) (xs : List X) :
    rewriteStatefulFlatMapFrom (substSpec f) () xs=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x ++ ·) ih

noncomputable def substitute {X Y : Type} [Fintype X] [Fintype Y] (f : X → List Y) :
    TM2ComputableInPolyTime id id (List.flatMap f) :=
  uniform (statefulFlatMap_computableInPolyTime (substSpec f)) (subst_run f)

def dots (n : ℕ) := List.replicate n CNFSym.endMark

theorem dots_add (m n : ℕ) : dots m++dots n=dots (m+n) := (List.replicate_add ..).symm

theorem subst_dots {f : CNFSym → List CNFSym} {k : ℕ} (eq : f endMark=dots k) (n : ℕ) :
    (dots n).flatMap f=dots (k*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f endMark++(dots n).flatMap f=dots (k*(n+1))
    rw [eq,ih,dots_add,Nat.mul_succ]
    congr 1
    omega

def doubled : CNFSym → List CNFSym
  | endMark => dots 2
  | s => [s]

def tagging : CNFSym → List CNFSym
  | negMark => dots 3
  | _ => dots 2

theorem promote_word (l : Literal) : (encLit l).flatMap doubled=encLit (promote l) := by
  cases l with
  | pos i =>
    change posMark::varMark::(dots (i+1)).flatMap doubled=posMark::varMark::dots (2*i+1+1)
    rw [subst_dots (f:=doubled) (k:=2) rfl]; congr 3
  | neg i =>
    change negMark::varMark::(dots (i+1)).flatMap doubled=negMark::varMark::dots (2*i+1+1)
    rw [subst_dots (f:=doubled) (k:=2) rfl]; congr 3

theorem tag_word (l : Literal) : (encLit l).flatMap tagging=dots (tag l) := by
  cases l with
  | pos i =>
    change dots 2++(dots 2++(dots (i+1)).flatMap tagging)=dots (2*(i+3))
    rw [subst_dots (f:=tagging) (k:=2) rfl,dots_add,dots_add]; congr 1; omega
  | neg i =>
    change dots 3++(dots 2++(dots (i+1)).flatMap tagging)=dots (2*(i+3)+1)
    rw [subst_dots (f:=tagging) (k:=2) rfl,dots_add,dots_add]; congr 1; omega

noncomputable def promotedMachine (j : Fin 3) :
    TM2ComputableInPolyTime body id (fun t => encLit (promote (atSlot t j))) :=
  uniform (thenWord (literalMachine j) (substitute doubled)) (fun t => promote_word (atSlot t j))

noncomputable def tagMachine (j : Fin 3) :
    TM2ComputableInPolyTime body id (fun t => dots (tag (atSlot t j))) :=
  uniform (thenWord (literalMachine j) (substitute tagging)) (fun t => tag_word (atSlot t j))

def polyDots {X : Type} (p : Polynomial ℕ) (xs : List X) := dots (p.eval xs.length)

theorem unit_dots (xs : List Unit) : xs.flatMap (fun _ => [endMark]) = dots xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (endMark::·) ih

noncomputable def clockDots (p : Polynomial ℕ) : TM2ComputableInPolyTime id id (@polyDots CNFSym p) :=
  uniform (thenWord (exactPolynomialClock_computableInPolyTime p) (substitute (fun _ : Unit => [endMark]))) (fun xs => by
    change (exactPolynomialClock p xs).flatMap _=dots (p.eval xs.length)
    rw [unit_dots,exactPolynomialClock_length])

def constSpec (xs : List CNFSym) : StatefulFlatMapSpec Unit CNFSym CNFSym where
  initial := ()
  action _ _ := ([],())
  finish _ := xs

theorem const_run (xs ys : List CNFSym) : rewriteStatefulFlatMapFrom (constSpec xs) () ys=xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact ih

noncomputable def fixed (xs : List CNFSym) : TM2ComputableInPolyTime body id (fun _ => xs) :=
  uniform (Interop.reindex body (statefulFlatMap_computableInPolyTime (constSpec xs))) (fun t => const_run xs (body t))

noncomputable def auxDots : TM2ComputableInPolyTime body id (fun t => dots (aux t.a t.b+1)) := by
  let sum := concatenate (tagMachine 0) (tagMachine 1)
  let square := thenWord sum (clockDots (2*Polynomial.X^2))
  let linear := thenWord (tagMachine 0) (substitute (fun _ : CNFSym => dots 2))
  refine uniform (concatenate (concatenate (fixed (dots 3)) square) linear) (fun t => ?_)
  change (dots 3++polyDots _ (dots (tag t.a)++dots (tag t.b)))++(dots (tag t.a)).flatMap _=dots (aux t.a t.b+1)
  rw [subst_dots (f:=fun _ => dots 2) (k:=2) rfl]
  simp only [polyDots,List.length_append,dots,List.length_replicate,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change (dots 3++dots (2*(tag t.a+tag t.b)^2))++dots (2*tag t.a)=dots (aux t.a t.b+1)
  rw [dots_add,dots_add]
  congr 1
  unfold aux pair
  ring

end PathExtension.ThreeCNF.SharedNAE

