import Board433
import CanonicalData
namespace PathExtension.CanonicalNAE
open Turing BoundedRows WordOps WordProgram Formula
/-- The sign is followed by the index in unary and a zero. Mark a completed literal,
or mark only a completed triple, depending on which level of framing the reader needs. -/
def framer (each : Bool) : Stream.Spec State Bool (Option Bool) where
  initial := start
  action q b := ([some b] ++ (if !q.1 && !b && (each || decide (q.2=2)) then [none] else []),next q b)
  finish _ := []

def mark (each : Bool) (j : Fin 3) : List (Option Bool) := if each || decide (j=2) then [none] else []

theorem skip_ticks (each : Bool) (j : Fin 3) (n : ℕ) (xs : List Bool) :
    Stream.runFrom (framer each) (false,j) (List.replicate n true++xs)=
      (List.replicate n true).map some++Stream.runFrom (framer each) (false,j) xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons,List.cons_append]
    exact congrArg (some true::·) ih

theorem read_literal (each : Bool) (j : Fin 3) (l : Lit) (xs : List Bool) :
    Stream.runFrom (framer each) (true,j) (litBits l++xs)=
      (litBits l).map some++mark each j++Stream.runFrom (framer each) (true,advance j) xs := by
  change some l.2::Stream.runFrom (framer each) (false,j) ((List.replicate l.1 true++[false])++xs)=_
  rw [List.append_assoc,skip_ticks]
  change some l.2 :: ((List.replicate l.1 true).map some ++ (([some false]++mark each j)++_))=_
  simp [litBits,List.append_assoc]
  rfl

theorem triple_frame (each : Bool) (t : Triple) (xs : List Bool) :
    Stream.runFrom (framer each) start (body t++xs)=
      (if each then Records.framed litBits (lits t) else (body t).map some++[none])++
      Stream.runFrom (framer each) start xs := by
  change Stream.runFrom (framer each) (true,0) ((lits t).flatMap litBits++xs)=_
  simp only [lits,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [read_literal,read_literal,read_literal]
  cases each <;> simp [start,advance,mark,body,lits,Records.framed,Records.pack,List.append_assoc]

theorem all_frames (ts : List Triple) : Stream.run (framer false) (encode ts)=Records.framed body ts := by
  change Stream.runFrom (framer false) start (encode ts)=_
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Stream.runFrom _ start (body t++encode ts)=_
    rw [triple_frame,Records.framed_cons,ih]
    simp [List.append_assoc]

theorem inner_frames (ls : List Triple) (i : ℕ) : Stream.run (framer true) (ls[i]?.elim [] body)=
    Records.framed litBits (ls[i]?.elim [] lits) := by
  cases h : ls[i]? with
  | none => rfl
  | some t =>
    have r := triple_frame true t []
    simpa [Stream.run,framer,Stream.runFrom] using r

noncomputable def tripleFraming : TM2ComputableInPolyTime encode (Records.framed body) id := by
  let M := uniform (Interop.reindex encode (Stream.compiler (framer false))) all_frames
  exact {M with outputsFun := M.outputsFun}

def symbols {Y : Type} : Option Y → List Unit
  | none => [()]
  | some _ => []

theorem marked_count {D Y : Type} (code : D → List Y) (ds : List D) :
    (Records.framed code ds).flatMap symbols=ticks ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Records.framed_cons,List.flatMap_append,List.flatMap_map]
    have empty : (code d).flatMap (fun a => symbols (some a))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
    rw [empty,List.nil_append]
    exact congrArg (()::·) ih

noncomputable def clauses : Unary encode List.length := by
  let raw : TM2ComputableInPolyTime encode id (Records.framed body) := {tripleFraming with outputsFun := tripleFraming.outputsFun}
  exact UnaryOps.typed (uniform (thenWord raw (substitute symbols)) (marked_count body))

def wordAt (ts : List Triple) (i : ℕ) (j : Fin 3) := ts[i]?.elim [] (fun t => litBits (slot t j))

noncomputable def literalAt {C X : Type} [Fintype X] {e : C → List X} {s : C → List Triple} {i : C → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (I : Unary e i) (j : Fin 3) :
    TM2ComputableInPolyTime e id (fun d => wordAt (s d) (i d) j) := by
  let block := RecordSelect.getRecord (RectGrid.compose S tripleFraming) I
  let ls := fun d => (s d)[i d]?.elim [] lits
  let machine := uniform (thenWord block (Stream.compiler (framer true))) (fun d => inner_frames (s d) (i d))
  let framed : TM2ComputableInPolyTime e (Records.framed litBits) ls := {machine with outputsFun := machine.outputsFun}
  refine uniform (RecordSelect.getRecord framed (UnaryOps.constNat e j.val)) (fun d => ?_)
  change (((s d)[i d]?.elim [] lits)[j.val]?).elim [] litBits=_
  unfold wordAt
  cases (s d)[i d]? with
  | none => simp
  | some t => fin_cases j <;> rfl

end PathExtension.CanonicalNAE

