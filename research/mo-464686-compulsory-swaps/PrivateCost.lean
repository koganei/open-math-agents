import PrivateWords
namespace OrderedSwaps.Private
open OMA.S_mo_464686 OrderedSwaps.Cost OrderedSwaps.Words Computability P156
open PaperLib.Computability (polyTime_list_append)

variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {i : D → ℕ}

theorem group3M (W : Bin e w) (I : U e i) :
    Bin e (fun d => (group3 (layout (w d)) (i d)).flatMap encPair) := by
  let y := qadd (wiresM W) I
  let a := pairM (endpointM W I (qconst 0)) y
  let b := pairM (endpointM W I (qconst 1)) y
  apply (polyTime_list_append a (polyTime_list_append b a)).of_eq
  intro d; simp [group3,layout]

theorem extendedTargetM (W : Bin e w) :
    Bin e (fun d => (extendedTarget (layout (w d))).flatMap OMA.S_mo_464686.encodeIndex) := by
  let fixed := (stagesM W).build_flatMap_bool (indexM (qadd (qfst.comp (wiresM W)) qsnd))
  apply (polyTime_list_append (writeLast W false) fixed).of_eq
  intro d; simp [extendedTarget,layout,List.flatMap_map]
theorem extendedMovesM (W : Bin e w) :
    Bin e (fun d => (extendedMoves (layout (w d))).flatMap encPair) := by
  apply ((stagesM W).build_flatMap_bool (group3M (qfst.comp W) qsnd)).of_eq
  intro d; simp [extendedMoves,List.flatMap_assoc,layout]

def write (w : Word) := encodeInstance (extendedTarget (layout w)) (extendedMoves (layout w))
theorem writeM (W : Bin e w) : Bin e (fun d => write (w d)) :=
  polyTime_list_append (putDelimit (extendedTargetM W)) (extendedMovesM W)

theorem bipartite_source (L : Language) (h : InNP L) :
    ∃ g : Word → Word, PolyTime id id g ∧
    ∀ x, ∃ t ps, g x=encodeInstance t ps ∧ WellFormed t ps ∧ Bi ps ∧ (L x ↔ optionalReach t ps) := by
  obtain ⟨f,⟨M,_⟩,source⟩ := SwapsCheck.sourceHard L h
  obtain ⟨R⟩ := writeM (e:=id) (w:=f) ⟨M⟩
  refine ⟨write ∘ f,TM2Fin.finitize R,?_⟩
  intro x
  obtain ⟨t,ps,eq,ok,ne,red⟩ := source x
  let s : Input := ⟨t,ps,ok.1,fun p hp => ⟨(ok.2 p hp).1,(ok.2 p hp).2,ne p hp⟩⟩
  refine ⟨_,_,?_,extend_valid s,source_bi s,red.trans (extend_correct s)⟩
  rw [Function.comp_apply,eq,write,layout_eq t ps ok]

end OrderedSwaps.Private
