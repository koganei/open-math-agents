import QueryGraph
import QueryWitness
import FiniteComposition
namespace PathExtension
open OMA.S_mo_267038

/-- The existing reductions, executable programs and finite-alphabet composition discharge
the registered root from exactly three remaining machine-level results. -/
theorem finish_from_machines
    (fiala : NPHard sourceLanguage)
    (graphProgram : PolyTime id id reduceWord)
    (witnessProgram : PolyTime encodePair (fun b => [b]) (fun p => PathTranscript.verifier p.1 p.2)) :
    InNP Recognition ∧ NPHard Recognition :=
  OMA.R_mo_267038_R2.main
    (PathTranscript.verifier_machine witnessProgram)
    (lift_source fiala (fun _ hf => finite_composition hf graphProgram))
    checkedGraph checkedWitness

/-- The verifier machine alone gives membership with a linear certificate bound. -/
theorem membership_from_verifier
    (cost : PolyTime encodePair (fun b => [b]) (fun p => PathTranscript.verifier p.1 p.2)) :
    InNP Recognition := by
  refine ⟨3*Polynomial.X,_,cost,?_⟩
  intro x
  simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using PathTranscript.linear_witness x

theorem one_hot_second :
    PolyTime encodePair (fun b => [b]) (PathTranscript.Automaton.oneHot ∘ Prod.snd) :=
  finite_composition PathTranscript.PairMachine.finite_snd PathTranscript.Automaton.hot_poly
end PathExtension
#print axioms PathExtension.finite_composition
#print axioms PathExtension.finish_from_machines
#print axioms PathExtension.one_hot_second
#print axioms PathExtension.membership_from_verifier
