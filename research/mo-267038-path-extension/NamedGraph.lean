import SplitMachine
import NamedTriples
namespace PathExtension.ThreeCNF.SharedNAE
open Turing
open OMA.S_mo_267038 (Recognition)
open CLRS.Chapter34 (CNFSym Literal evalLitBool)
open ClauseRecords

def graphTriple (t : Triple) : Formula.Triple := (toLit t.a,toLit t.b,toLit t.c)

def graph (ts : List Triple) := Formula.graphWord (Formula.fromTriples (ts.map graphTriple))

theorem truth_eq (σ : ℕ → Bool) (l : Literal) : Formula.truth σ (toLit l)=evalLitBool σ l := by
  cases l <;> rfl

theorem graph_answer (ts : List Triple) : Recognition (graph ts) ↔ ∃ σ,∀ t∈ts,evalNae σ t := by
  change Recognition (Formula.naeGraph (ts.map graphTriple)) ↔ _
  rw [Formula.nae_recognition]
  simp only [List.forall_mem_map,Formula.localNae,graphTriple,truth_eq,evalNae]

theorem graph_promise (ts : List Triple) : promised (graph ts) := Formula.graph_promised _

/-- A graph machine only needs a correctness-and-time proof on canonical, exact NAE triples.
All arbitrary-input decoding and invalid-clause handling are discharged by namedMachine. -/
theorem hard_of_canonical_graph (M : TM2ComputableInPolyTime encode id graph) :
    OMA.S_mo_267038.NPHard Recognition := by
  let raw := Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch namedMachine M)
  apply Interop.transport_hardness CLRS.Chapter34.ThreeCNFSat Recognition CLRS.Chapter34.threeCNFSat_npHard
  refine ⟨graph ∘ named,⟨raw⟩,fun xs => ?_⟩
  change xs∈CLRS.Chapter34.ThreeCNFSat ↔ Recognition (graph (convert (strictTriples _)))
  rw [graph_answer,convert_sat,triples_strict,ClauseRecords.strict_sat]
  rfl

end PathExtension.ThreeCNF.SharedNAE

