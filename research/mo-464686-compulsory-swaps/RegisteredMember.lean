import VerifierCost
import OMAReductions.R_mo_464686_R1
namespace OrderedSwaps.Verify
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost OrderedSwaps.Frames
open PaperLib.Computability (polyTime_list_append)

theorem pairInput : InputM encodeWords (id : Data → Data) := by
  have raw : Bin encodeWords encodeWords := ComputableInPolyTime.reencode
    (computableInPolyTime_id (id : Word → Word)) (fun _ => rfl)
  have fst : Bin encodeWords Prod.fst := (firstPart raw).of_eq (fun p => first_correct p.1 p.2)
  have snd : Bin encodeWords Prod.snd := (restPart raw).of_eq (fun p => rest_correct p.1 p.2)
  exact fst.prodMk snd

variable {D A : Type} [Finite A] {e : D → List A} {x : D → Data}
theorem reencodeM (X : InputM e x) : Bin e (fun d => encodeInstance (goal (x d)) (original (x d))) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let target := (sizeM X).build_flatMap_bool (putDelimit (binary (wantM outer qsnd)))
  let a := putDelimit (binary (readM outer qsnd false false))
  let b := putDelimit (binary (readM outer qsnd false true))
  let pairs := (countMachine X).build_flatMap_bool (polyTime_list_append a b)
  apply (polyTime_list_append (putDelimit target) pairs).of_eq
  intro d
  simp [goal,original,stream,List.flatMap_map,encodeInstance,encodeWords,OMA.S_mo_464686.encodeIndex,readP,side]

theorem acceptMachine (X : InputM e x) : B e (fun d => accepts (x d)) := by
  let raw := wordEq (reencodeM X) (X.comp qfst)
  let legal := (raw.and (safeM X false)).and (safeM X true)
  exact (legal.and (countsM X)).and (achievesM X)

theorem member_obligation : OMA.R_mo_464686_R1.H1 := by
  obtain ⟨M⟩ := acceptMachine pairInput
  refine ⟨Polynomial.X,accepts,TM2Fin.finitize M,?_⟩
  intro w
  simp only [Polynomial.eval_X]
  exact ⟨complete w,fun ⟨c,_,ok⟩ => sound (w,c) ok⟩

end OrderedSwaps.Verify

