import ClauseSelect
namespace PathExtension.ThreeCNF.ClauseRecords
open Turing
open CLRS.Chapter34 (CNFSym Literal Clause CNF encLit encClause encCNF evalClause evalCNF
  CnfSatisfiable IsThreeCNF decodeCNF ThreeCNFSat)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder

def impossible : CNF := [[.pos 0,.pos 0,.pos 0],[.neg 0,.neg 0,.neg 0]]

def repair : Clause → CNF
  | [a] => [[a,a,a]]
  | [a,b] => [[a,b,b]]
  | [a,b,c] => [[a,b,c]]
  | _ => impossible

def strict (f : CNF) : CNF := f.flatMap repair

theorem impossible_false (σ : ℕ → Bool) : ¬evalCNF σ impossible := by
  cases e : σ 0 <;> simp [impossible,evalCNF,evalClause,CLRS.Chapter34.evalLit,e]

theorem repair_exact (σ : ℕ → Bool) (c : Clause) :
    evalCNF σ (repair c) ↔ c.length≤3 ∧ evalClause σ c := by
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩ <;>
    simp [repair,impossible_false,CLRS.Chapter34.evalCNF_singleton,evalClause]

theorem strict_width (f : CNF) : ∀ c∈strict f,c.length=3 := by
  intro c h
  obtain ⟨xs,_,hc⟩ := List.mem_flatMap.mp h
  rcases xs with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩ <;> simp [repair,impossible] at hc <;> aesop

theorem strict_sat (f : CNF) : CnfSatisfiable (strict f) ↔ IsThreeCNF f ∧ CnfSatisfiable f := by
  have point (σ : ℕ → Bool) : evalCNF σ (strict f) ↔ ∀ c∈f,c.length≤3 ∧ evalClause σ c := by
    constructor
    · intro h c hc
      apply (repair_exact _ _).mp
      exact fun a ha => h a (List.mem_flatMap.mpr ⟨c,hc,ha⟩)
    · intro h c hc
      obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hc
      exact (repair_exact _ _).mpr (h z hz) c hm
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨fun c hc => ((point σ).mp h c hc).1,σ,fun c hc => ((point σ).mp h c hc).2⟩
  · rintro ⟨width,σ,h⟩
    exact ⟨σ,(point σ).mpr (fun c hc => ⟨width c hc,h c hc⟩)⟩

def prefixFor (s : CNFSym) : List CNFSym :=
  if s=posMark ∨ s=negMark ∨ s=varMark then [clauseMark] else encCNF impossible

def firstSpec : StatefulFlatMapSpec Bool CNFSym CNFSym where
  initial := true
  action active s := (if active then prefixFor s else [],false)
  finish _ := []

theorem after_header (xs : List CNFSym) : rewriteStatefulFlatMapFrom firstSpec false xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def prefixMachine : TM2ComputableInPolyTime payload id (fun c => prefixFor (markWidth (capped c.length))) := by
  let raw := statefulFlatMap_computableInPolyTime firstSpec
  let both := TM2Comp.TM2ComputableInPolyTime.comp_scratch annotated raw
  let M := Classical.choice both
  refine {M with outputsFun := fun c => ?_}
  have eq : (rewriteStatefulFlatMap firstSpec) (markWidth (capped c.length)::payload c) = prefixFor (markWidth (capped c.length)) := by
    change prefixFor _ ++ rewriteStatefulFlatMapFrom firstSpec false (payload c) = _
    rw [after_header,List.append_nil]
  have h := M.outputsFun c
  simpa only [Function.comp_apply,eq,id_eq] using h

theorem repair_word (c : Clause) :
    prefixFor (markWidth (capped c.length)) ++ (slotLit 0 c).elim [] encLit ++
      (slotLit 1 c).elim [] encLit ++ (slotLit 2 c).elim [] encLit = encCNF (repair c) := by
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩
  · simp [repair,slotLit,capped,markWidth,prefixFor]
  · change ((([clauseMark]++encLit a)++encLit a)++encLit a) = clauseMark::(encLit a++(encLit a++(encLit a++[])))++[]
    simp [List.append_assoc]
  · change ((([clauseMark]++encLit a)++encLit b)++encLit b) = clauseMark::(encLit a++(encLit b++(encLit b++[])))++[]
    simp [List.append_assoc]
  · change ((([clauseMark]++encLit a)++encLit b)++encLit d) = clauseMark::(encLit a++(encLit b++(encLit d++[])))++[]
    simp [List.append_assoc]
  · have cap : capped (a::b::d::e::rest).length=4 := by apply Fin.ext; simp [capped]
    rw [cap]
    simp [markWidth,prefixFor,slotLit,repair]

noncomputable def repairMachine : TM2ComputableInPolyTime payload encCNF repair := by
  let M := concatenate (concatenate (concatenate prefixMachine (selectMachine 0)) (selectMachine 1)) (selectMachine 2)
  refine {M with outputsFun := fun c => ?_}
  simpa only [repair_word,id_eq] using M.outputsFun c

def flattenSpec : StatefulFlatMapSpec Unit (Option CNFSym) CNFSym where
  initial := ()
  action _ s := (s.toList,())
  finish _ := []

theorem flatten_run (xs : List (Option CNFSym)) :
    rewriteStatefulFlatMapFrom flattenSpec () xs=xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons s xs ih => cases s with
    | none => exact ih
    | some s => exact congrArg (s::·) ih

theorem flatten_repaired (f : CNF) :
    (Records.framed encCNF (f.map repair)).filterMap id=encCNF (strict f) := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,Records.framed_cons,List.filterMap_append]
    change ((encCNF (repair c)).map some).filterMap id ++ (Records.framed encCNF (cs.map repair)).filterMap id = _
    rw [ih]
    simp [strict,encCNF,List.flatMap_append]

noncomputable def strictMachine : TM2ComputableInPolyTime id encCNF (strict ∘ decodeCNF) := by
  let mapped := Records.mapPolynomial repairMachine
  let firstStages := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch rawClauses mapped)
  let flattened := statefulFlatMap_computableInPolyTime flattenSpec
  let finish := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch firstStages
    (show TM2ComputableInPolyTime (Records.framed encCNF) id (fun fs : List CNF => rewriteStatefulFlatMap flattenSpec (Records.framed encCNF fs)) from
      Interop.reindex (Records.framed encCNF) flattened))
  refine {finish with outputsFun := fun xs => ?_}
  change TM2OutputsInTime _ _ (some (List.map _ (encCNF (strict (decodeCNF xs))))) _
  have h := finish.outputsFun xs
  have eq : rewriteStatefulFlatMap flattenSpec (Records.framed encCNF ((decodeCNF xs).map repair))=encCNF (strict (decodeCNF xs)) :=
    (flatten_run _).trans (flatten_repaired _)
  simpa only [Function.comp_apply,eq,id_eq] using h

def exactLanguage : Set (List CNFSym) :=
  {xs | ∃ f : CNF,encCNF f=xs ∧ (∀ c∈f,c.length=3) ∧ CnfSatisfiable f}

theorem strict_mem (xs : List CNFSym) : encCNF (strict (decodeCNF xs))∈exactLanguage ↔ xs∈ThreeCNFSat := by
  let f := strict (decodeCNF xs)
  constructor
  · rintro ⟨g,eq,_,h⟩
    have same : g=f := by simpa only [CLRS.Chapter34.decodeCNF_encCNF] using congrArg decodeCNF eq
    rw [same] at h
    exact (strict_sat _).mp h
  · intro h; exact ⟨f,rfl,strict_width _,(strict_sat _).mpr h⟩

theorem exact_hard : CLRS.Chapter34.NPHard exactLanguage := by
  intro Γ L inNP
  have h := CLRS.Chapter34.threeCNFSat_npHard Γ L inNP
  exact h.trans ⟨fun xs => encCNF (strict (decodeCNF xs)),⟨{strictMachine with outputsFun := strictMachine.outputsFun}⟩,fun x => (strict_mem x).symm⟩

end PathExtension.ThreeCNF.ClauseRecords
