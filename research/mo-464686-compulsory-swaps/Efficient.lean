import Conclusion

namespace SwapsCheck
open OMA.S_mo_464686 Computability P156

theorem p_subset_np {L : Language} (p : InP L) : InNP L := by
  obtain ⟨f,⟨m,_⟩,hf⟩ := p
  have decideM : ComputableInPolyTime id encodeBool f := ⟨m⟩
  obtain ⟨alg⟩ := (OrderedSwaps.Verify.pairInput.comp qfst).comp decideM
  refine ⟨0,fun w => f w.1,TM2Fin.finitize alg,fun x => ?_⟩
  rw [hf x]
  exact ⟨fun ok => ⟨[],Nat.zero_le _,ok⟩,fun ⟨_,_,yes⟩ => yes⟩

theorem pullback_p {L S : Language} (r : ReducesTo L S) (p : InP S) : InP L := by
  obtain ⟨f,⟨m,_⟩,hf⟩ := p
  obtain ⟨g,⟨n,_⟩,hg⟩ := r
  have reduceM : ComputableInPolyTime id id g := ⟨n⟩
  have decideM : ComputableInPolyTime id encodeBool f := ⟨m⟩
  obtain ⟨alg⟩ := reduceM.comp decideM
  exact ⟨f ∘ g,TM2Fin.finitize alg,fun x => (hg x).trans (hf (g x))⟩

theorem efficient_iff :
    EfficientlySolvable ↔ (∀ L : Language, InP L ↔ InNP L) :=
  ⟨fun p L => ⟨p_subset_np,fun h => pullback_p (npComplete.2 L h) p⟩,
   fun h => (h swapLanguage).2 npComplete.1⟩

#print axioms efficient_iff
#check efficient_iff
end SwapsCheck
