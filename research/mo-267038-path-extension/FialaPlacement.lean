import FialaCoordinates
namespace PathExtension.FialaPlacement
open Turing BoundedRows WordOps UnaryOps FialaCoordinates ThreeCNF LiteralAccess
open ThreeCNF.SharedNAE

def num (ts : List Triple) := (ts.map graphTriple).length
def vars (ts : List Triple) := biggest ts+1
def instanceOf (ts : List Triple) := Formula.fromTriples (ts.map graphTriple)

noncomputable def numCode : Unary encode num := (show @List.length Triple=num by funext ts; simp [num]) ▸ clauses
noncomputable def varsCode : Unary encode vars := succ biggestMachine

def original (ts : List Triple) (c : Fin (num ts)) : Fin ts.length := ⟨c.val,by simpa [num] using c.isLt⟩

theorem read_pair (ts : List Triple) (c : Fin (num ts)) (j : Fin 3) :
    ((instanceOf ts c j).1.val,(instanceOf ts c j).2)=(varNat ts c.val j.val,positive ts c.val j.val) := by
  let ci := original ts c
  have pos : ci.val=c.val := rfl
  have mapped : (ts.map graphTriple).get c=graphTriple (ts.get ci) := by simp [List.get_eq_getElem,ci,original]
  have limits := Formula.bounds ((ts.map graphTriple).get_mem c)
  rw [mapped] at limits
  have hi (a : Formula.Lit) (h : a.1≤biggest ts) : (Fin.ofNat (biggest ts+1) a.1).val=a.1 :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)
  rw [←pos,valid_index,valid_sign]
  have vals : (instanceOf ts c j)=
      (Fin.ofNat (biggest ts+1) (toLit (atSlot (ts.get ci) j)).1,(toLit (atSlot (ts.get ci) j)).2) := by
    unfold instanceOf Formula.fromTriples
    rw [mapped]
    fin_cases j <;> rfl
  rw [vals]
  congr 1
  apply hi
  fin_cases j
  · exact limits.1
  · exact limits.2.1
  · exact limits.2.2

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

