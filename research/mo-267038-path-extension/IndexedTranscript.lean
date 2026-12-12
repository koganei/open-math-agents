import PathTests
import VerifierFacts
namespace PathExtension.IndexedTranscript
open OMA.S_mo_267038 (pathEdges IsPath)
open Finset

def indexed {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) : Prop :=
  (∀ i : Fin xs.length,IsPath G (xs.get i) ∧ ∃ j : Fin ys.length,pathEdges (ys.get j)=pathEdges (xs.get i)) ∧
  (∀ j : Fin ys.length,IsPath G (ys.get j)) ∧
  ∀ u v : Fin n,G.Adj u v → ∃ j : Fin ys.length,
    s(u,v)∈pathEdges (ys.get j) ∧ ∀ k : Fin ys.length,s(u,v)∈pathEdges (ys.get k) → pathEdges (ys.get k)=pathEdges (ys.get j)

theorem member {n : ℕ} (ys : List (Fin 4 → Fin n)) (P : Finset (Sym2 (Fin n))) :
    P∈ys.toFinset.image pathEdges ↔ ∃ j : Fin ys.length,pathEdges (ys.get j)=P := by
  classical
  simp only [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨p,hp,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨j,eq⟩
  · rintro ⟨j,h⟩; exact ⟨_,ys.get_mem j,h⟩

theorem exact_transcript {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    indexed G xs ys ↔ PathTranscript.transcript G xs ys := by
  classical
  constructor
  · rintro ⟨ask,paths,cover⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨(ask i).1,(member ys _).mpr (ask i).2⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact paths i
    · intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro edge
        obtain ⟨j,h,unique⟩ := cover u v edge
        refine ⟨_,⟨(member ys _).mpr ⟨j,rfl⟩,h⟩,?_⟩
        rintro P ⟨hp,he⟩
        obtain ⟨k,rfl⟩ := (member ys P).mp hp
        exact unique k he
  · rintro ⟨ask,paths,cover⟩
    refine ⟨fun i => ⟨(ask _ (xs.get_mem i)).1,(member ys _).mp (ask _ (xs.get_mem i)).2⟩,
      fun j => paths _ (ys.get_mem j),?_⟩
    intro u v edge
    obtain ⟨P,⟨hp,he⟩,unique⟩ := cover s(u,v) edge
    obtain ⟨j,rfl⟩ := (member ys P).mp hp
    exact ⟨j,he,fun k hk => unique _ ⟨(member ys _).mpr ⟨k,rfl⟩,hk⟩⟩

end PathExtension.IndexedTranscript

