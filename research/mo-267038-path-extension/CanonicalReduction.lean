import CanonicalGrid
import CanonicalLanguage

namespace PathExtension.CanonicalNAE
open Turing OMA.S_mo_267038

noncomputable def validity : WordOps.Test id valid :=
  PointQuery.scan id start next (fun q => [decide (q=start)])

theorem fixed_word (w : List Bool) :
    (if valid w then w else encode reject)=encode (complete w) := by
  cases h : parse w with
  | some ts =>
    rw [if_pos ((valid_iff w).mpr ⟨ts,h⟩),←encode_of_parse w ts h]
    simp [complete,parse_encode]
  | none =>
    have n : valid w≠true := fun hv => by simpa [h] using (valid_iff w).mp hv
    simp [n,complete,h]

noncomputable def completeMachine : TM2ComputableInPolyTime id encode complete := by
  let raw := RectGrid.chooseWord validity (BoardAccess.identity (@id (List Bool))) (WordOps.constant id (encode reject))
  let corrected := WordProgram.uniform raw fixed_word
  exact {corrected with outputsFun := corrected.outputsFun}

def toGraph (w : List Bool) := Formula.naeGraph (complete w)

noncomputable def reductionMachine : TM2ComputableInPolyTime id id toGraph :=
  RectGrid.compose (f:=complete) (h:=Formula.naeGraph) completeMachine FialaGrid.graphMachine

theorem correct (w : List Bool) : language w ↔ Recognition (toGraph w) :=
  (complete_answer w).trans (Formula.nae_recognition (complete w)).symm

theorem output_family (w : List Bool) : coloredTarget (toGraph w) := (reduce_target _).1

theorem disjoint_paths (w : List Bool) : promised (toGraph w) := Formula.nae_promised _

/-- Given NP-hardness of conventional signed, unary-variable NAE-3-SAT, this proves
the registered H2 child with an unconditional polynomial graph writer on every bitstring. -/
theorem registered_of_nae (hard : NPHard language) : OMA.R_mo_267038_R2.H2 := by
  intro A hA
  obtain ⟨f,hf,h⟩ := hard A hA
  obtain ⟨M⟩ := FiniteAlphabet.poly_iff.mp hf
  refine ⟨toGraph ∘ f,FiniteAlphabet.poly_iff.mpr ⟨RectGrid.compose (f:=f) (h:=toGraph) M reductionMachine⟩,?_⟩
  intro w
  obtain ⟨n,E,qs,reg,rep⟩ := output_family (f w)
  refine ⟨n,E,qs,fun i => ⟨reg.1 i,reg.2 i⟩,rep,?_⟩
  have e := (h w).trans (correct (f w))
  rw [rep,canonical E qs reg] at e
  exact e

end PathExtension.CanonicalNAE
#print axioms PathExtension.CanonicalNAE.reductionMachine
#print axioms PathExtension.CanonicalNAE.registered_of_nae
#print axioms PathExtension.CanonicalNAE.disjoint_paths
