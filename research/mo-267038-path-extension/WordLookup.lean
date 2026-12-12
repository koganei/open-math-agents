import UnaryLogic
namespace PathExtension.WordLookup
open Turing CLRS.Chapter34.Turing.PolyBuilder
open WordOps BoundedRows PointQuery
open ThreeCNF.SharedNAE (uniform thenWord)
open UnaryOps (raw)

def indexSpec (X : Type) : StatefulFlatMapSpec Bool (Focus.Mark X) Unit where
  initial := true
  action b m := (if b && !m.2 then [()] else [],b && !m.2)
  finish _ := []

theorem exhausted {X : Type} (xs : List (Focus.Mark X)) :
    rewriteStatefulFlatMapFrom (indexSpec X) false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem pointIndex {X : Type} (xs : List X) (i : Fin xs.length) :
    rewriteStatefulFlatMapFrom (indexSpec X) true (Focus.point xs i.val)=ticks i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact exhausted _
    · exact congrArg (()::·) (ih j)

noncomputable def pointNat {D X : Type} [Fintype X] (e : D → List X) :
    Unary (pointed e) (fun q => q.2.val) := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex (pointed e) (statefulFlatMap_computableInPolyTime (indexSpec X))) (fun q => ?_)
  exact pointIndex (e q.1) q.2

noncomputable def liftPoint {D E X Y : Type} [Fintype X] {e : D → List X} {o : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime e o f) : TM2ComputableInPolyTime (pointed e) o (fun q => f q.1) := by
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch (forget e) M
  exact Classical.choice both

theorem unique_index {X Y : Type} (xs : List X) (k : ℕ) (emit : X → List Y) :
    (List.finRange xs.length).flatMap (fun i => if i.val=k then emit (xs.get i) else []) =
    xs[k]?.elim [] emit := by
  by_cases h : k<xs.length
  · let j : Fin xs.length := ⟨k,h⟩
    have eq (i : Fin xs.length) : i.val=k ↔ i=j := (show i.val=j.val ↔ i=j from Fin.ext_iff.symm)
    rw [List.getElem?_eq_getElem h]
    simp only [eq,Option.elim_some]
    exact UnaryOps.select_only _ j (fun i => emit (xs.get i)) (List.nodup_finRange _) (List.mem_finRange _)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    have ne : i.val≠k := fun eq => h (eq ▸ i.isLt)
    simp only [if_neg ne]

/-- Indexed symbol lookup can emit a finite word. Out-of-range indices emit no symbols. -/
noncomputable def atIndex {D X Y : Type} [Fintype X] [Inhabited X] [Fintype Y] {e : D → List X} {f : D → ℕ}
    (F : Unary e f) (emit : X → List Y) :
    TM2ComputableInPolyTime e id (fun d => (e d)[f d]?.elim [] emit) := by
  let hit := UnaryOps.eqNat (pointNat e) (liftPoint F)
  let take := guarded hit (letter e emit)
  refine uniform (each take) (fun d => ?_)
  change ((List.finRange (e d).length).map _).flatMap _=_
  rw [List.flatMap_map]
  simpa only [Function.comp_apply,decide_eq_true_eq] using unique_index (e d) (f d) emit

end PathExtension.WordLookup

