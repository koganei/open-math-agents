import TagMachine
namespace PathExtension.WordOps
open Turing
open CLRS.Chapter34.Turing.PolyBuilder
open UnaryFrameSym
open ThreeCNF.SharedNAE (uniform thenWord substitute)

section Codec
variable (Ω : Type) [Fintype Ω]
noncomputable def rank := Fintype.equivFin Ω
noncomputable def code (x : Ω) := List.replicate ((rank Ω) x).val tick ++ [separator]

def digit (n k : ℕ) : Fin (n+1) := ⟨min k n,by omega⟩
def increment {n} (i : Fin (n+1)) := digit n (i.val+1)
theorem increment_digit {n} (k : ℕ) : increment (digit n k)=digit n (k+1) := by
  apply Fin.ext
  simp [digit,increment]
  omega

noncomputable def decodeSpec : StatefulFlatMapSpec (Fin (Fintype.card Ω+1)) UnaryFrameSym Ω where
  initial := 0
  action i sym := match sym with
    | tick => ([],increment i)
    | separator => (if h : i.val<Fintype.card Ω then [(rank Ω).symm ⟨i.val,h⟩] else [],0)
    | frameEnd => ([],0)
  finish _ := []

theorem consume_ticks (k j : ℕ) (tail : List UnaryFrameSym) :
    rewriteStatefulFlatMapFrom (decodeSpec Ω) (digit _ j) (List.replicate k tick++tail) =
    rewriteStatefulFlatMapFrom (decodeSpec Ω) (digit _ (j+k)) tail := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    change rewriteStatefulFlatMapFrom (decodeSpec Ω) (increment (digit _ j)) _=_
    rw [increment_digit,ih]
    congr 2
    omega

theorem consume_code (x : Ω) (tail : List UnaryFrameSym) :
    rewriteStatefulFlatMapFrom (decodeSpec Ω) 0 (code Ω x++tail)=
      x::rewriteStatefulFlatMapFrom (decodeSpec Ω) 0 tail := by
  let i := rank Ω x
  change rewriteStatefulFlatMapFrom (decodeSpec Ω) (digit _ 0) ((List.replicate i.val tick++[separator])++tail)=_
  rw [List.append_assoc,consume_ticks,Nat.zero_add]
  have hd : digit (Fintype.card Ω) i.val=i.castSucc := Fin.ext (Nat.min_eq_left i.isLt.le)
  rw [hd]
  change (if h : i.val<Fintype.card Ω then [(rank Ω).symm ⟨i.val,h⟩] else []) ++ _=_
  rw [dif_pos i.isLt]
  change (rank Ω).symm ((rank Ω) x) :: _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem decode_word (xs : List Ω) :
    rewriteStatefulFlatMapFrom (decodeSpec Ω) 0 (xs.flatMap (code Ω))=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,consume_code,ih]
end Codec

/-- Concatenate the outputs of any two polynomial-time machines on the same input,
for arbitrary finite output alphabets, including the empty alphabet. -/
noncomputable def append {D X Ω : Type} [Fintype X] [Fintype Ω] {e : D → List X} {f g : D → List Ω}
    (M : TM2ComputableInPolyTime e id f) (N : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun d => f d++g d) := by
  let put := substitute (code Ω)
  let joined := unaryFrameSameInputConcat_computableInPolyTime (thenWord M put) (thenWord N put)
  refine uniform (thenWord joined (statefulFlatMap_computableInPolyTime (decodeSpec Ω))) (fun d => ?_)
  change rewriteStatefulFlatMapFrom (decodeSpec Ω) 0 ((f d).flatMap _++(g d).flatMap _)=_
  rw [←List.flatMap_append,decode_word]

/-- Drop outer record boundaries after a batch produces word-valued results. -/
def flattenSpec (Y : Type) : StatefulFlatMapSpec Unit (Option Y) Y where
  initial := ()
  action _ s := (s.toList,())
  finish _ := []

theorem flatten_run {Y : Type} (xs : List (Option Y)) :
    rewriteStatefulFlatMapFrom (flattenSpec Y) () xs=xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s with
    | none => exact ih
    | some s => exact congrArg (s::·) ih

theorem unpack_records {D Y : Type} (e : D → List Y) (ds : List D) :
    (Records.framed e ds).filterMap id=ds.flatMap e := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.filterMap_append]
    change ((e d).map some).filterMap id ++ (Records.framed e ds).filterMap id = _
    rw [ih]
    simp

noncomputable def batch {D X Y : Type} [Inhabited X] [Fintype Y] {e : D → List X} {f : D → List Y}
    (M : TM2ComputableInPolyTime e id f) : TM2ComputableInPolyTime (Records.framed e) id (List.flatMap f) := by
  let mapped := Records.mapPolynomial M
  let flat := Interop.reindex (Records.framed (id : List Y → List Y)) (statefulFlatMap_computableInPolyTime (flattenSpec Y))
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch mapped flat)
  apply uniform both
  intro ds
  change rewriteStatefulFlatMapFrom (flattenSpec Y) () (Records.framed id (ds.map f))=_
  rw [flatten_run,unpack_records]
  rw [List.flatMap_id,List.flatMap_def (l:=ds)]

end PathExtension.WordOps

