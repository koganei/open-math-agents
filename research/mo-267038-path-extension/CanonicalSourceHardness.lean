import CanonicalLanguage
import NamedGraph

namespace PathExtension.ThreeCNF.BinaryNAE
open CLRS.Chapter34 (CNFSym Literal litIndex encLit encClause encCNF ThreeCNFSat)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder
open Turing
open SharedNAE (graphTriple named namedMachine)
abbrev Mode := Bool × Bool

def closeLit (q : Mode) : List Bool := if q.1 then [false] else []

/-- Delay the final zero until the next polarity marker. The first endMark is compulsory
in the five-symbol source and every remaining endMark contributes one unary tick. -/
def writer : StatefulFlatMapSpec Mode CNFSym Bool where
  initial := (false,false)
  action q
    | .posMark => (closeLit q++[true],(true,false))
    | .negMark => (closeLit q++[false],(true,false))
    | .endMark => (if q.2 then [true] else [],(q.1,true))
    | _ => ([],q)
  finish := closeLit

theorem run_ticks (n : ℕ) (xs : List CNFSym) :
    rewriteStatefulFlatMapFrom writer (true,true) (List.replicate n endMark++xs)=
    List.replicate n true++rewriteStatefulFlatMapFrom writer (true,true) xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    exact congrArg (true::·) ih

theorem run_literal (q : Mode) (l : Literal) (xs : List CNFSym) :
    rewriteStatefulFlatMapFrom writer q (encLit l++xs)=
    closeLit q++(toLit l).2::(List.replicate (toLit l).1 true++rewriteStatefulFlatMapFrom writer (true,true) xs) := by
  cases l with
  | pos n =>
    simp only [encLit,CLRS.Chapter34.litIndex,List.replicate_succ,List.cons_append]
    change (closeLit q++[true])++rewriteStatefulFlatMapFrom writer (true,true) (List.replicate n endMark++xs)=_
    rw [run_ticks,List.append_assoc]
    rfl
  | neg n =>
    simp only [encLit,CLRS.Chapter34.litIndex,List.replicate_succ,List.cons_append]
    change (closeLit q++[false])++rewriteStatefulFlatMapFrom writer (true,true) (List.replicate n endMark++xs)=_
    rw [run_ticks,List.append_assoc]
    rfl

theorem run_clause (q : Mode) (t : SharedNAE.Triple) (xs : List CNFSym) :
    rewriteStatefulFlatMapFrom writer q (encClause (SharedNAE.lits t)++xs)=
    closeLit q++(toLit t.a).2::(List.replicate (toLit t.a).1 true++[false]++
      (toLit t.b).2::(List.replicate (toLit t.b).1 true++[false]++
      (toLit t.c).2::(List.replicate (toLit t.c).1 true++rewriteStatefulFlatMapFrom writer (true,true) xs))) := by
  change rewriteStatefulFlatMapFrom writer q ((SharedNAE.lits t).flatMap encLit++xs)=_
  simp only [SharedNAE.lits,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [run_literal,run_literal,run_literal]
  simp [closeLit]

theorem writes (ts : List SharedNAE.Triple) (q : Mode) :
    rewriteStatefulFlatMapFrom writer q (SharedNAE.encode ts)=closeLit q++CanonicalNAE.encode (ts.map graphTriple) := by
  induction ts generalizing q with
  | nil => simp [SharedNAE.encode,encCNF,CanonicalNAE.encode,rewriteStatefulFlatMapFrom,writer]
  | cons t ts ih =>
    change rewriteStatefulFlatMapFrom writer q (encClause (SharedNAE.lits t)++SharedNAE.encode ts)=_
    rw [run_clause,ih]
    simp [CanonicalNAE.encode,CanonicalNAE.body,CanonicalNAE.lits,CanonicalNAE.litBits,
      SharedNAE.graphTriple,closeLit,List.append_assoc]

noncomputable def binaryMachine : TM2ComputableInPolyTime SharedNAE.encode CanonicalNAE.encode (List.map graphTriple) := by
  let raw := Interop.reindex SharedNAE.encode (statefulFlatMap_computableInPolyTime writer)
  let result := SharedNAE.uniform raw (fun ts => writes ts (false,false))
  exact {result with outputsFun := result.outputsFun}

theorem source_hard : OMA.S_mo_267038.NPHard CanonicalNAE.language := by
  apply Interop.transport_hardness ThreeCNFSat CanonicalNAE.language CLRS.Chapter34.threeCNFSat_npHard
  let out := fun xs => CanonicalNAE.encode ((named xs).map graphTriple)
  have raw : TM2ComputableInPolyTime id id out := by
    let M := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch namedMachine binaryMachine)
    exact {M with outputsFun := M.outputsFun}
  refine ⟨out,⟨raw⟩,fun xs => ?_⟩
  change xs∈ThreeCNFSat ↔ CanonicalNAE.language (CanonicalNAE.encode ((named xs).map graphTriple))
  rw [CanonicalNAE.language_encode]
  change _ ↔ ∃ σ,∀ t∈(named xs).map graphTriple,Formula.localNae σ t
  simp only [List.forall_mem_map,Formula.localNae,SharedNAE.graphTriple,SharedNAE.truth_eq]
  change _ ↔ ∃ σ,∀ t∈SharedNAE.convert (SharedNAE.strictTriples _),SharedNAE.evalNae σ t
  rw [SharedNAE.convert_sat,SharedNAE.triples_strict,ClauseRecords.strict_sat]
  rfl

end PathExtension.ThreeCNF.BinaryNAE
#print axioms PathExtension.ThreeCNF.BinaryNAE.source_hard
