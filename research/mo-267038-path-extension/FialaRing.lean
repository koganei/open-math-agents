import FormulaSize
namespace PathExtension.FialaRing
open Turing BoundedRows WordOps UnaryOps Variable ThreeCNF.SharedNAE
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
