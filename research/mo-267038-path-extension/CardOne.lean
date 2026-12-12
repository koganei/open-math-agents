import Mathlib
namespace PathTranscript

/-- The finite-set singleton characterization used by the registered verifier.
Mathlib in the pinned CLRS toolchain provides the singleton-set version. -/
theorem card_eq_one_iff_existsUnique {A : Type} {s : Finset A} :
    s.card=1 ↔ ∃! a,a∈s := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,by simp,fun b hb => by simpa using hb⟩
  · rintro ⟨a,ha,one⟩
    exact ⟨a,Finset.ext (fun b => by simpa only [Finset.mem_singleton] using
      (show b∈s ↔ b=a from ⟨one b,fun h => h ▸ ha⟩))⟩

end PathTranscript

