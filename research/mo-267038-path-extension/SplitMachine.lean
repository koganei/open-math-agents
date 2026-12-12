import TagMachine
namespace PathExtension.ThreeCNF.SharedNAE
open Turing
open CLRS.Chapter34 (CNFSym encLit encCNF encClause decodeCNF)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder
open ClauseRecords

/-- Two clauses are emitted for one exact triple. The only data copied across
the boundary are a polynomial-length name and the third input literal. -/
noncomputable def splitMachine : TM2ComputableInPolyTime body encode split := by
  let x := promotedMachine 0
  let y := promotedMachine 1
  let z := promotedMachine 2
  let posAux := concatenate (fixed [posMark,varMark]) auxDots
  let negAux := concatenate (fixed [negMark,varMark]) auxDots
  let l := concatenate (fixed [clauseMark]) (concatenate x (concatenate y posAux))
  let r := concatenate (fixed [clauseMark]) (concatenate negAux (concatenate z (fixed (encLit (.pos 0)))))
  let M := uniform (concatenate l r) (g:=fun t => encode (split t)) (fun t => by
    change ([clauseMark]++(encLit (promote t.a)++(encLit (promote t.b)++([posMark,varMark]++dots (aux t.a t.b+1)))))++
      ([clauseMark]++(([negMark,varMark]++dots (aux t.a t.b+1))++(encLit (promote t.c)++encLit (.pos 0)))) = _
    simp [encode,split,lits,left,right,encCNF,encClause,encLit,CLRS.Chapter34.litSym,CLRS.Chapter34.litIndex,dots,List.append_assoc])
  exact {M with outputsFun := M.outputsFun}

noncomputable def tripleFraming : TM2ComputableInPolyTime encode (Records.framed body) id := by
  let M := Interop.reindex (List.map lits) frameMachine
  refine {M with outputsFun := fun ts => ?_}
  have same : Records.framed payload (ts.map lits)=Records.framed body ts := by
    simp only [Records.framed,List.map_map]; rfl
  simpa only [Function.comp_apply,id_eq,same,encode] using M.outputsFun ts

theorem flatten_split (ts : List Triple) :
    (Records.framed encode (ts.map split)).filterMap id=encode (convert ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,Records.framed_cons,List.filterMap_append]
    change ((encode (split t)).map some).filterMap id ++ (Records.framed encode (ts.map split)).filterMap id = _
    rw [ih]
    simp [encode,convert,encCNF,List.map_append,List.flatMap_append]

noncomputable def convertMachine : TM2ComputableInPolyTime encode encode convert := by
  let batch := Records.mapPolynomial splitMachine
  let both := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch tripleFraming batch)
  let flatten := Interop.reindex (Records.framed encode) (statefulFlatMap_computableInPolyTime flattenSpec)
  let M := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch both flatten)
  refine {M with outputsFun := fun ts => ?_}
  have eq : rewriteStatefulFlatMap flattenSpec (Records.framed encode (ts.map split))=encode (convert ts) :=
    (flatten_run _).trans (flatten_split _)
  simpa only [Function.comp_apply,id_eq,eq] using M.outputsFun ts

noncomputable def strictTripleMachine : TM2ComputableInPolyTime id encode (strictTriples ∘ decodeCNF) := by
  refine {strictMachine with outputsFun := fun xs => ?_}
  simpa only [Function.comp_apply,encode,triples_strict] using strictMachine.outputsFun xs

def named (xs : List CNFSym) := convert (strictTriples (decodeCNF xs))

noncomputable def namedMachine : TM2ComputableInPolyTime id encode named :=
  Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch strictTripleMachine convertMachine)

theorem named_hard : CLRS.Chapter34.NPHard language := by
  intro Γ L inNP
  have hard := CLRS.Chapter34.threeCNFSat_npHard Γ L inNP
  exact hard.trans ⟨fun xs => encode (named xs),⟨{namedMachine with outputsFun := namedMachine.outputsFun}⟩,fun xs => (convert_exact xs).symm⟩

theorem binary_nae_hard : OMA.S_mo_267038.NPHard (BlockCode.binaryLanguage columns language) :=
  BlockCode.binary_hard columns _ (by decide) columns_injective named_hard

end PathExtension.ThreeCNF.SharedNAE

