import RankSelect
import ArrayLookup
namespace PathExtension.RecordSelect
open Turing BoundedRows UnaryOps WordOps
open ThreeCNF.SharedNAE (uniform thenWord)

def sep {Y : Type} (w : List (Option Y)) (i : ℕ) : Bool := (w[i]?).any Option.isNone

def offset {Y : Type} (w : List (Option Y)) (i : ℕ) := RankSelect.count (sep w) i

def increment {Y : Type} (a : Option Y) : ℕ := if a.isNone then 1 else 0

theorem offset_next {Y : Type} (a : Option Y) (w : List (Option Y)) (i : ℕ) :
    offset (a::w) (i+1)=increment a+offset w i := by
  simp only [offset,RankSelect.count,RankSelect.indices,List.range_succ_eq_map,List.filter_cons]
  have tail : ((List.range i).map Nat.succ).filter (sep (a::w))=
      ((List.range i).filter (sep w)).map Nat.succ := by
    rw [List.filter_map]
    rfl
  cases a <;> simp [sep,increment,tail,Nat.add_comm]

def scan {Y : Type} : List (Option Y) → ℕ → ℕ → List Y
  | [], _, _ => []
  | none::w, n, k => scan w (n+1) k
  | some x::w, n, k => (if n=k then [x] else [])++scan w n k

def selected {Y : Type} (w : List (Option Y)) (n k i : ℕ) : List Y :=
  if n+offset w i=k then (w[i]?).elim [] Option.toList else []

theorem select_succ {Y : Type} (a : Option Y) (w : List (Option Y)) (n k i : ℕ) :
    selected (a::w) n k (i+1)=selected w (n+increment a) k i := by
  simp [selected,offset_next,Nat.add_assoc]

theorem indexed_scan {Y : Type} (w : List (Option Y)) (n k : ℕ) :
    (List.range w.length).flatMap (selected w n k)=scan w n k := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have step : (fun i : ℕ => selected (a::w) n k i.succ)=selected w (n+increment a) k := by
      funext i; exact select_succ .. 
    rw [step,ih]
    cases a <;> simp [selected,offset,RankSelect.count,RankSelect.indices,increment,scan]

theorem scan_before {Y : Type} (w : List (Option Y)) (n k : ℕ) (lt : k<n) : scan w n k=[] := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => exact ih _ (by omega)
    | some x => simp [scan,Nat.ne_of_gt lt,ih _ lt]

theorem scan_record {Y : Type} (r : List Y) (w : List (Option Y)) (n k : ℕ) :
    scan (r.map some++none::w) n k=(if n=k then r else [])++scan w (n+1) k := by
  induction r with
  | nil => simp [scan]
  | cons a r ih =>
    simp only [List.map_cons,List.cons_append,scan,ih]
    by_cases h : n=k <;> simp [h]

theorem scan_framed {D Y : Type} (e : D → List Y) (ds : List D) (n k : ℕ) :
    scan (Records.framed e ds) n (n+k)=ds[k]?.elim [] e := by
  induction ds generalizing n k with
  | nil => rfl
  | cons a ds ih =>
    rw [Records.framed_cons,scan_record]
    cases k with
    | zero => simp [scan_before _ (n+1) n (by omega)]
    | succ k =>
      rw [show n+(k+1)=n+1+k by omega,if_neg (by omega : n≠n+1+k),List.nil_append,ih]
      rfl

noncomputable def separatorMask (Y : Type) [Fintype Y] : RankSelect.Mask id (@sep Y) where
  test {C A} _ {enc s i} S I := by
    let read := WordLookup.lookup S I (fun x => [x.isNone])
    let any := thenWord read (CLRS.Chapter34.Turing.PolyBuilder.statefulFlatMap_computableInPolyTime anySpec)
    refine uniform any (fun c => ?_)
    change CLRS.Chapter34.Turing.PolyBuilder.rewriteStatefulFlatMapFrom anySpec false
      (((s c)[i c]?).elim [] (fun x => [x.isNone]))=[sep (s c) (i c)]
    unfold sep
    cases (s c)[i c]? with
    | none => rfl
    | some x => cases x <;> rfl

/-- Read the k-th delimiter-terminated record. An out-of-range index produces the empty word. -/
noncomputable def getRecord {C D X Y : Type} [Fintype X] [Fintype Y] {enc : C → List X}
    {e : D → List Y} {ds : C → List D} {k : C → ℕ}
    (S : TM2ComputableInPolyTime enc (Records.framed e) ds) (K : Unary enc k) :
    TM2ComputableInPolyTime enc id (fun c => (ds c)[k c]?.elim [] e) := by
  let w := fun c => Records.framed e (ds c)
  let W : TM2ComputableInPolyTime enc id w := {S with outputsFun := S.outputsFun}
  let b := fun c => (w c).length
  let B : Unary enc b := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch W (size id))
  let base := lift b W
  let i := counter enc b
  let test := eqNat (RankSelect.prefixCount (separatorMask Y) base i) (lift b K)
  let value := WordLookup.lookup base i Option.toList
  let output := loop B (guarded test value)
  refine uniform output (fun c => ?_)
  change (List.finRange (w c).length).flatMap
    (fun j => if decide (offset (w c) j.val=k c) then ((w c)[j.val]?).elim [] Option.toList else [])=_
  have atIndex (j : Fin (w c).length) : (if decide (offset (w c) j.val=k c) then
      ((w c)[j.val]?).elim [] Option.toList else [])=selected (w c) 0 (k c) j.val := by simp [selected]
  simp_rw [atIndex]
  rw [flat_indices,indexed_scan]
  simpa only [Nat.zero_add] using scan_framed e (ds c) 0 (k c)

end PathExtension.RecordSelect

