import PointQuery
namespace PathExtension.BoundedRows
open Turing CLRS.Chapter34.Turing.PolyBuilder
open ThreeCNF.SharedNAE (uniform thenWord substitute)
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

def takeSpec (X : Type) : StatefulFlatMapSpec Bool (Focus.Mark (Cell X)) (Option (Cell X)) where
  initial := true
  action active m := match m.1 with
    | .inl x => ([some (.inl x)],active)
    | .inr _ => (if active && !m.2 then [some tick] else [],active && !m.2)
  finish _ := [none]

def object {X : Type} (x : X) : Focus.Mark (Cell X) := Focus.clear (.inl x)

theorem take_objects {X : Type} (xs : List X) (tail : List (Focus.Mark (Cell X))) :
    rewriteStatefulFlatMapFrom (takeSpec X) true (xs.map object++tail)=
      (xs.map (some ∘ Sum.inl))++rewriteStatefulFlatMapFrom (takeSpec X) true tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (some (Sum.inl x)::·) ih

theorem take_ticks (X : Type) (i : ℕ) (tail : List (Focus.Mark (Cell X))) :
    rewriteStatefulFlatMapFrom (takeSpec X) true (List.replicate i (Focus.clear tick)++tail)=
    List.replicate i (some tick)++rewriteStatefulFlatMapFrom (takeSpec X) true tail := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]; exact congrArg (some tick::·) ih

theorem stop_ticks (X : Type) (i : ℕ) :
    rewriteStatefulFlatMapFrom (takeSpec X) false (List.replicate i (Focus.clear tick))=[none] := by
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
    rewriteStatefulFlatMap (takeSpec X) (Focus.point (extend e d n) ((e d).length+i))=chunk (extend e d i) := by
  let k := n-(i+1)
  have hn : n=i+1+k := by dsimp [k]; omega
  rw [extend,show (e d).length=((e d).map (Sum.inl : X → Cell X)).length by simp,point_prefix,hn,point_repeat]
  change rewriteStatefulFlatMapFrom (takeSpec X) true (((e d).map Sum.inl).map Focus.clear++_)=_
  have h : ((e d).map (Sum.inl : X → Cell X)).map Focus.clear=(e d).map object := by rw [List.map_map]; rfl
  rw [h,take_objects,take_ticks]
  change (e d).map (some ∘ Sum.inl)++(List.replicate i (some tick)++rewriteStatefulFlatMapFrom (takeSpec X) false (List.replicate k (Focus.clear tick)))=_
  rw [stop_ticks]
  simp [chunk,extend,List.map_append,List.map_map,List.append_assoc]

def isTick {X : Type} : Cell X → Bool
  | .inl _ => false
  | .inr _ => true

def before {D X : Type} (e : D → List X) (b : D → ℕ) (p : At (combined e b)) : List (Option (Cell X)) :=
  if isTick ((combined e b p.1).get p.2) then
    rewriteStatefulFlatMap (takeSpec X) (pointed (combined e b) p) else []

noncomputable def beforeMachine {D X : Type} [Fintype X] (e : D → List X) (b : D → ℕ) :
    TM2ComputableInPolyTime (pointed (combined e b)) id (before e b) :=
  guarded (letter (combined e b) (fun c => [isTick c]))
    (Interop.reindex (pointed (combined e b)) (statefulFlatMap_computableInPolyTime (takeSpec X)))

end PathExtension.BoundedRows

