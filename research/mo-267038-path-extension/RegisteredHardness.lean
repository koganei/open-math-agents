import FialaGrid
import RegisteredGoals
namespace PathExtension.FialaGrid
open Turing OMA.S_mo_267038
open ThreeCNF.SharedNAE (named namedMachine)
open CLRS.Chapter34 (CNFSym ThreeCNFSat threeCNFSat_npHard)

def rawGraphWord (xs : List CNFSym) := ThreeCNF.SharedNAE.graph (named xs)

noncomputable def rawGraphMachine : TM2ComputableInPolyTime id id rawGraphWord :=
  RectGrid.compose (f:=named) (h:=ThreeCNF.SharedNAE.graph) namedMachine graphMachine

theorem raw_answer (xs : List CNFSym) : xs∈ThreeCNFSat ↔ Recognition (rawGraphWord xs) := by
  rw [rawGraphWord,ThreeCNF.SharedNAE.graph_answer]
  change _ ↔ ∃ σ,∀ t∈ThreeCNF.SharedNAE.convert (ThreeCNF.SharedNAE.strictTriples _),ThreeCNF.SharedNAE.evalNae σ t
  rw [ThreeCNF.SharedNAE.convert_sat,ThreeCNF.SharedNAE.triples_strict,ThreeCNF.ClauseRecords.strict_sat]
  rfl

theorem raw_family (xs : List CNFSym) : coloredTarget (rawGraphWord xs) := (reduce_target _).1

/-- The actual H2 child of the submitted reduction, including the well-formed cubic
bipartite instance and its prescribed color triples for every input of every NP language. -/
theorem registered_hardness : OMA.R_mo_267038_R2.H2 := by
  intro A hA
  obtain ⟨f,⟨M⟩,correct⟩ := threeCNFSat_npHard Bool A ((Interop.np_iff A).mp hA)
  refine ⟨rawGraphWord ∘ f,FiniteAlphabet.poly_iff.mpr (TM2Comp.TM2ComputableInPolyTime.comp_scratch M rawGraphMachine),?_⟩
  intro x
  obtain ⟨n,E,qs,regular,rep⟩ := raw_family (f x)
  refine ⟨n,E,qs,?_,rep,?_⟩
  · intro i
    exact ⟨regular.1 i,regular.2 i⟩
  · have accepts := (correct x).trans (raw_answer (f x))
    rw [rep,canonical E qs regular] at accepts
    exact accepts

end PathExtension.FialaGrid

