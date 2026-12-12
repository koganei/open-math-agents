import WordLookup
namespace PathExtension.WordLookup
open Turing CLRS.Chapter34.Turing.PolyBuilder
open WordOps BoundedRows
open ThreeCNF.SharedNAE (uniform thenWord substitute)

def pair {Y : Type} (p : List Y × ℕ) := extend Prod.fst p p.2

noncomputable def pairIndex (Y : Type) [Fintype Y] : Unary (@pair Y) Prod.snd := by
  apply UnaryOps.typed
  refine uniform (Interop.reindex pair (substitute (@UnaryOps.keepTicks Y))) (fun p => ?_)
  change (extend Prod.fst p p.2).flatMap UnaryOps.keepTicks=ticks p.2
  rw [extend,List.flatMap_append,UnaryOps.base_skip,UnaryOps.ticks_keep,List.nil_append]

def extract {Y Z : Type} (f : Y → List Z) : Cell Y → List Z
  | .inl y => f y
  | .inr _ => []

theorem pair_eval {Y Z : Type} (xs : List Y) (i : ℕ) (emit : Y → List Z) :
    (pair (xs,i))[i]?.elim [] (extract emit)=xs[i]?.elim [] emit := by
  by_cases valid : i<xs.length
  · have valid' : i<(pair (xs,i)).length := by simp [pair,extend]; omega
    rw [List.getElem?_eq_getElem valid',List.getElem?_eq_getElem valid]
    change extract emit ((xs.map Sum.inl++List.replicate i tick)[i]'valid')=_
    rw [List.getElem_append_left (by simpa using valid),List.getElem_map]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt valid)]
    unfold pair extend
    simp only [List.getElem?_append,List.length_map,if_neg valid]
    cases h : (List.replicate i (tick : Cell Y))[i-xs.length]? with
    | none => rfl
    | some s =>
      have mem := List.mem_of_getElem? h
      have eq := List.eq_of_mem_replicate mem
      subst s; rfl

noncomputable def load {D X Y : Type} [Fintype X] [Fintype Y] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    TM2ComputableInPolyTime e pair (fun d => (w d,i d)) := by
  let l := thenWord W (mapLetters (Sum.inl : Y → Cell Y))
  let r := thenWord (UnaryOps.raw I) (mapLetters (fun _ : Unit => (tick : Cell Y)))
  let enc := uniform (append l r) (g:=fun d => pair (w d,i d)) (fun d => by
    change (w d).map Sum.inl ++ (List.replicate (i d) ()).map _=_
    simp [pair,extend])
  exact {enc with outputsFun := enc.outputsFun}

noncomputable def lookup {D X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {e : D → List X} {w : D → List Y} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) (emit : Y → List Z) :
    TM2ComputableInPolyTime e id (fun d => (w d)[i d]?.elim [] emit) := by
  let get := atIndex (pairIndex Y) (extract emit)
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch (load W I) get)
  exact uniform both (fun d => pair_eval (w d) (i d) emit)

noncomputable def bit {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {i : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (I : Unary e i) :
    Test e (fun d => (w d)[i d]?.getD false) := by
  let read := lookup W I (fun b => [b])
  refine uniform (thenWord read (statefulFlatMap_computableInPolyTime anySpec)) (fun d => ?_)
  change rewriteStatefulFlatMapFrom anySpec false ((w d)[i d]?.elim [] (fun b => [b]))=[(w d)[i d]?.getD false]
  cases (w d)[i d]? with
  | none => rfl
  | some b => cases b <;> rfl

end PathExtension.WordLookup

