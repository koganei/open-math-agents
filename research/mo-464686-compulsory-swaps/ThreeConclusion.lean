import Efficient
import ThreeCost
import ThreeVerify

namespace OrderedSwaps.Subcubic
open OMA.S_mo_464686 OrderedSwaps.Network OrderedSwaps.Words OrderedSwaps.Cost

theorem hard (A : Language) (ha : InNP A) :
    ∃ f : Word → Word, PolyTime id id f ∧
      ∀ x, ∃ t ps, f x=encodeInstance t ps ∧ WellFormed t ps ∧ Sparse t.length ps ∧
        (A x ↔ swapLanguage (f x)) := by
  obtain ⟨g,⟨M,_⟩,source⟩ := SwapsCheck.sourceHard A ha
  obtain ⟨R⟩ := write3M (e:=id) (w:=g) ⟨M⟩
  refine ⟨write3 ∘ g,TM2Fin.finitize R,?_⟩
  intro x
  obtain ⟨t,ps,eq,valid,ne,reach⟩ := source x
  let s : Input := ⟨t,ps,valid.1,fun p hp => ⟨(valid.2 p hp).1,(valid.2 p hp).2,ne p hp⟩⟩
  have encoded : (write3 ∘ g) x=encodeInstance (plan s).target3 (plan s).moves3 := by
    rw [Function.comp_apply,eq,write3,layout_eq t ps valid]
  have ok := written_sparse s
  refine ⟨_,_,encoded,ok.1,ok.2,?_⟩
  rw [encoded]
  exact reach.trans (correct3 s)

theorem npComplete : NPComplete simpleLanguage := by
  refine ⟨member,?_⟩
  intro A ha
  obtain ⟨f,fast,conditions⟩ := hard A ha
  refine ⟨f,fast,?_⟩
  intro x
  obtain ⟨t,ps,eq,valid,sp,red⟩ := conditions x
  rw [red,part (f x) [],eq,test_input t ps valid]
  exact ⟨fun h => ⟨h,sp⟩,And.left⟩

theorem efficient_iff : InP simpleLanguage ↔ ∀ A : Language, InP A ↔ InNP A :=
  ⟨fun h A => ⟨SwapsCheck.p_subset_np,fun a => SwapsCheck.pullback_p (npComplete.2 A a) h⟩,
   fun h => (h _).2 member⟩

#print axioms OrderedSwaps.Network.compress
#print axioms OrderedSwaps.Network.typed3
#print axioms OrderedSwaps.Network.local_unique
#print axioms OrderedSwaps.Network.written_sparse
#print axioms OrderedSwaps.Cost.Layout.sizes
#print axioms OrderedSwaps.Words.correct3
#print axioms member
#print axioms hard
#print axioms npComplete
#print axioms efficient_iff
#check npComplete
end OrderedSwaps.Subcubic
