import BinaryCost
import FrameMath
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686 P156 OrderedSwaps.Frames
open PaperLib.Computability (polyTime_list_append)

variable {D A : Type} [Finite A] {e : D → List A}
theorem frameWidth {w : D → Word} (W : Bin e w) : U e (fun x => width (w x)) := by
  let enc := withIndex e
  have good : B enc (fun p : D × ℕ => complete (w p.1) p.2) :=
    (qadd (qsnd (ea:=e) (eb:=unaryUnit)) (qconst 1)).forall_lt
      (atBit (qfst.comp (qfst.comp W)) (qmul (qconst 2) qsnd))
  exact (sizeOfWord W).count_lt good

theorem firstPart {w : D → Word} (W : Bin e w) : Bin e (fun x => first (w x)) :=
  (frameWidth W).build_bool_list (atBit (qfst.comp W) (qadd (qmul (qconst 2) qsnd) (qconst 1)))

theorem dropBits {w : D → Word} {k : D → ℕ} (W : Bin e w) (K : U e k) :
    Bin e (fun d => (w d).drop (k d)) := by
  apply ((qsub (sizeOfWord W) K).build_bool_list (atBit (qfst.comp W) (qadd (qfst.comp K) qsnd))).of_eq
  intro d
  apply List.ext_getElem
  · simp
  · intro j _ hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_drop,List.getD_eq_getElem?_getD]
    have h : k d+j<(w d).length := by simp only [List.length_drop] at hj; omega
    simp [h]

theorem restPart {w : D → Word} (W : Bin e w) : Bin e (fun d => rest (w d)) :=
  dropBits W (qadd (qmul (qconst 2) (frameWidth W)) (qconst 1))

theorem skipFields {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    Bin e (fun d => after (w d) (i d)) := by
  let step := fun p : (D × ℕ) × Word => rest p.2
  have st : Bin (encodeProdList (withIndex e) (id : Word → Word)) step := restPart qsnd
  have inv (d : D) (j : ℕ) : iterUnary step w d j=after (w d) j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg rest ih
  obtain ⟨p,hp⟩ := W.exists_output_length_poly
  exact (I.iterate_unary W st p (fun d j _ => by rw [inv]; exact (after_size _ _).trans (hp d))).of_eq (fun d => inv d (i d))

theorem readField {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    Bin e (fun d => field (w d) (i d)) := firstPart (skipFields W I)

theorem countFields {w : D → Word} (W : Bin e w) : U e (fun d => fields (w d)) := by
  let size := sizeOfWord (skipFields (qfst.comp W) (qsnd (ea:=e) (eb:=unaryUnit)))
  have test := qlt (qconst 0) size
  apply ((sizeOfWord W).count_lt test).of_eq
  intro d
  unfold fields
  congr 1
  apply List.filter_congr
  intro j _
  change decide (0 < (after (w d) j).length)= !(after (w d) j).isEmpty
  cases after (w d) j <;> rfl

theorem putDelimit {w : D → Word} (W : Bin e w) : Bin e (fun d => delimit (w d)) := by
  let each := polyTime_list_append (qconst [true]) (bitWord (atBit (qfst.comp W) (qsnd (ea:=e) (eb:=unaryUnit))))
  apply (polyTime_list_append ((sizeOfWord W).build_flatMap_bool each) (qconst [false])).of_eq
  intro d
  unfold delimit
  congr 1
  have indexed (v : Word) : (List.range v.length).map (fun j => v.getD j false)=v := by
    apply List.ext_getElem
    · simp
    · intro j _ hj; simp [List.getD_eq_getElem?_getD,hj]
  simpa only [List.flatMap_map,Function.comp_def,List.singleton_append] using
    congrArg (List.flatMap (fun bit : Bool => [true,bit])) (indexed (w d))

end OrderedSwaps.Cost

