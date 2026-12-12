import RecordNative
import NormalizeCNF
namespace PathExtension.ThreeCNF.ClauseRecords
open Turing
open CLRS.Chapter34 (CNFSym Literal Clause CNF encCNF encLit encClause decodeCNF)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder

def payload (c : Clause) := c.flatMap encLit

/-- Shift each opening clause marker to the previous record's end; the final flush
terminates the last record even if that clause is empty. -/
def framing : StatefulFlatMapSpec Bool CNFSym (Option CNFSym) where
  initial := false
  action active s :=
    if s=clauseMark then (if active then [none] else [],true) else ([some s],active)
  finish active := if active then [none] else []

theorem payload_no_marker (c : Clause) : clauseMark∉payload c := by
  intro h
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp h
  cases l <;> simp [encLit,CLRS.Chapter34.litSym,CLRS.Chapter34.litIndex] at hl

theorem copy_payload (xs tail : List CNFSym) (h : clauseMark∉xs) :
    rewriteStatefulFlatMapFrom framing true (xs++tail) =
      xs.map some ++ rewriteStatefulFlatMapFrom framing true tail := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have ne : s≠clauseMark := fun e => h (e ▸ List.mem_cons_self ..)
    have fresh : clauseMark∉xs := fun hm => h (List.mem_cons_of_mem _ hm)
    have act : framing.action true s=([some s],true) := by simp [framing,ne]
    simp only [List.cons_append,rewriteStatefulFlatMapFrom,act,List.map_cons,List.nil_append,ih fresh]


theorem framing_exact (f : CNF) (active : Bool) :
    rewriteStatefulFlatMapFrom framing active (encCNF f) =
      (if active then [none] else []) ++ Records.framed payload f := by
  induction f generalizing active with
  | nil => cases active <;> rfl
  | cons c cs ih =>
    change rewriteStatefulFlatMapFrom framing active (clauseMark::(payload c ++ encCNF cs)) = _
    have sep : framing.action active clauseMark=((if active then [none] else []),true) := by simp [framing]
    rw [rewriteStatefulFlatMapFrom,sep]
    change (if active then [none] else [])++rewriteStatefulFlatMapFrom framing true (payload c++encCNF cs)=_
    rw [copy_payload _ _ (payload_no_marker c),ih true,Records.framed_cons]
    rfl

noncomputable def frameMachine : TM2ComputableInPolyTime encCNF (Records.framed payload) id := by
  let raw := statefulFlatMap_computableInPolyTime framing
  refine { raw with outputsFun := fun f => ?_ }
  have h := raw.outputsFun (encCNF f)
  have eq : rewriteStatefulFlatMap framing (encCNF f)=Records.framed payload f := by
    exact framing_exact f false
  rw [eq] at h
  exact h

noncomputable def rawClauses : TM2ComputableInPolyTime id (Records.framed payload) decodeCNF := by
  let normalize := Normalize.normalizerMachine
  let stage : TM2ComputableInPolyTime id encCNF decodeCNF :=
    {normalize with outputsFun := normalize.outputsFun}
  let witnesses := TM2Comp.TM2ComputableInPolyTime.comp_scratch stage frameMachine
  exact Classical.choice witnesses

end PathExtension.ThreeCNF.ClauseRecords
