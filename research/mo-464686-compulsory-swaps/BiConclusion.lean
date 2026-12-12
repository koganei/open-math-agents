import BiVerify
namespace OrderedSwaps.Bipartite
open OMA.S_mo_464686 OrderedSwaps.Network OrderedSwaps.Private

/-- Prescribing an arbitrary target permutation is NP-complete even on
simple bipartite swap graphs of maximum degree three. -/
theorem npComplete : NPComplete language := by
  refine ⟨member,?_⟩
  intro L h
  obtain ⟨f,fast,ok⟩ := Private.hard L h
  refine ⟨f,fast,?_⟩
  intro x
  obtain ⟨t,ps,eq,valid,sp,bi,red⟩ := ok x
  rw [red,eq,Words.language_encode]
  constructor
  · exact fun ⟨_,hit⟩ => ⟨t,ps,rfl,valid,sp,bi,hit⟩
  rintro ⟨t',ps',word,legal,_,_,hit⟩
  exact (Words.language_encode t ps).mp ⟨t',ps',word,legal,hit⟩

theorem efficient_iff : InP language ↔ ∀ L : Language, InP L ↔ InNP L :=
  ⟨fun h L => ⟨SwapsCheck.p_subset_np,fun a => SwapsCheck.pullback_p (npComplete.2 L a) h⟩,
   fun h => (h _).2 member⟩

#print axioms Private.equivalence
#print axioms Private.extend_correct
#print axioms Private.bipartite_source
#print axioms Private.output_bi
#print axioms Private.hard
#print axioms check_complete
#print axioms check_sound
#print axioms member
#print axioms npComplete
#print axioms efficient_iff
#check npComplete
end OrderedSwaps.Bipartite
