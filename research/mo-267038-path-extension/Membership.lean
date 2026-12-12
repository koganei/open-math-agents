import Coverage
import BridgeSearch
import ExecutableVerifier
namespace PathExtension.PathMembership
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView
open FiniteTests PathQueries
open OMA.S_mo_267038 (encode Recognition InNP NPHard PolyTime)
open ThreeCNF.SharedNAE (uniform)

def checks (p : Pair) := (GraphView.repr (p.1,p.1)=p.1 ∧ GraphView.repr p=p.2) ∧ cubicCondition p ∧ BridgeSearch.test p ∧ good p

noncomputable def checkMachine : Check pairCode checks := by
  let sameInput := makePair first first
  let x := RectGrid.compose sameInput render
  let xOK := ofTest (p:=fun p : Pair => GraphView.repr (p.1,p.1)=p.1) (listEq x first) (fun _ => by simp)
  let wOK := ofTest (p:=fun p : Pair => GraphView.repr p=p.2) (listEq render second) (fun _ => by simp)
  exact both (both xOK wOK) (both cubicCode (both BridgeSearch.check coverage))

theorem bridge_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    BridgeSearch.test (encode G xs,encode G ys) ↔ ∀ e∈G.edgeSet,¬G.IsBridge e := by
  rw [BridgeSearch.test_exact]
  change (∀ e∈(graphAt (encode G xs) (dimension (encode G xs))).edgeSet,
    ¬(graphAt (encode G xs) (dimension (encode G xs))).IsBridge e) ↔ _
  rw [dimension_encoded,graph_encoded]

theorem checks_exact (p : Pair) : checks p ↔ PathTranscript.witness p.1 p.2 := by
  obtain ⟨x,w⟩ := p
  constructor
  · rintro ⟨⟨hx,hw⟩,degree,bridges,parts⟩
    let n := dimension x
    let G := graphAt x n
    let xs := pathsAt x n
    let ys := pathsAt w n
    change encode G xs=x at hx
    change encode G ys=w at hw
    have cub := cubic_encoded G xs ys
    have free := bridge_encoded G xs ys
    have partition := good_encoded G xs ys
    rw [hx,hw] at cub free partition
    exact ⟨n,G,xs,ys,hx,hw,cub.mp degree,free.mp bridges,partition.mp parts⟩
  · rintro ⟨n,G,xs,ys,rfl,rfl,deg,bridges,parts⟩
    exact ⟨⟨prescribed_repr G xs xs,prescribed_repr G xs ys⟩,
      (cubic_encoded G xs ys).mpr deg,(bridge_encoded G xs ys).mpr bridges,(good_encoded G xs ys).mpr parts⟩

/-- An explicit polynomial-time machine for the registered executable verifier on every
pair of raw binary words, with its original treatment of repeated or reversed paths. -/
noncomputable def verifierMachine : TM2ComputableInPolyTime pairCode id (fun p => [PathTranscript.verifier p.1 p.2]) := by
  classical
  refine uniform checkMachine (fun p => congrArg List.singleton ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,checks_exact,PathTranscript.verifier_exact]

theorem verifier_poly : PolyTime pairCode (fun b : Bool => [b]) (fun p => PathTranscript.verifier p.1 p.2) := by
  let M := verifierMachine
  apply FiniteAlphabet.poly_iff.mpr
  exact ⟨{M with outputsFun := M.outputsFun}⟩

theorem registered_membership : OMA.R_mo_267038_R2.H1 :=
  ⟨_,verifier_poly,PathTranscript.verifier_exact⟩

theorem recognition_inNP : InNP Recognition := by
  refine ⟨(Polynomial.X+1)*(4*Polynomial.X+1),_,verifier_poly,?_⟩
  intro x
  simpa using PathTranscript.recognition_verifier x

/-- The original binary NP-completeness statement, using the registered definitions
and a single joint kernel dependency graph back to the original Cook–Levin source. -/
theorem recognition_np_complete : InNP Recognition ∧ NPHard Recognition :=
  ⟨recognition_inNP,FialaGrid.recognition_hard⟩

end PathExtension.PathMembership

