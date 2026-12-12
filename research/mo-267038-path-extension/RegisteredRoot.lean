import OMAReductions.R_mo_267038_R2_H2_R1
import PaperBridge
import CanonicalReduction

theorem PathExtension.source_step : OMA.R_mo_267038_R2_H2_R1.H1 :=
  PathExtension.PaperBridge.canonical_hard

open PathExtension PathExtension.CanonicalNAE OMA.S_mo_267038 in
theorem PathExtension.writer_step : OMA.R_mo_267038_R2_H2_R1.H2 := by
  refine ⟨toGraph,?_,?_⟩
  · intro f cost
    obtain ⟨M⟩ := FiniteAlphabet.poly_iff.mp cost
    exact FiniteAlphabet.poly_iff.mpr ⟨RectGrid.compose (f:=f) (h:=toGraph) M reductionMachine⟩
  · intro x
    obtain ⟨n,E,qs,reg,rep⟩ := output_family x
    refine ⟨n,E,qs,fun i => ⟨reg.1 i,reg.2 i⟩,rep,?_⟩
    have eq := correct x
    rw [rep,canonical E qs reg] at eq
    exact eq

theorem PathExtension.registered_hardness : OMA.R_mo_267038_R2.H2 :=
  OMA.R_mo_267038_R2_H2_R1.main PathExtension.source_step PathExtension.writer_step

theorem PathExtension.registered_root : type_of% @OMA.S_mo_267038.main :=
  OMA.R_mo_267038_R2.main OMA.solution PathExtension.registered_hardness
    PathExtension.project_equivalence PathTranscript.short_witness

#print axioms PathExtension.source_step
#print axioms PathExtension.writer_step
#print axioms PathExtension.registered_hardness
#print axioms PathExtension.registered_root
