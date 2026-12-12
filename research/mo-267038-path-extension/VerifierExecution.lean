import Membership
namespace PathExtension.VerifierExecution
open WordArrays GraphView PathQueries BridgeSearch

/-- Store each breadth-first layer before computing the next one. -/
def layers (q : E) : ℕ → List Bool
  | 0 => (List.finRange (net.n q)).map (fun i => decide (i.val=net.target q))
  | k+1 =>
    let prev := layers q k
    (List.finRange (net.n q)).map fun i => bit prev i.val ||
      (List.finRange (net.n q)).any (fun j => bit prev j.val && net.edge q i.val j.val)

theorem layer_exact (q : E) (k : ℕ) : layers q k=(List.finRange (net.n q)).map (DepthSearch.layer net q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [layers,ih]
    have atIndex (i : Fin (net.n q)) : bit ((List.finRange (net.n q)).map (DepthSearch.layer net q k)) i.val=
        DepthSearch.layer net q k i := by simp [bit]
    simp only [atIndex,DepthSearch.layer]

def bridgeless (p : Pair) := (List.finRange (order p)).all fun u => (List.finRange (order p)).all fun v =>
  !(adjacent p u.val v.val) || bit (layers ⟨⟨p,u⟩,v⟩ (order p)) u.val

theorem bridges_exact (p : Pair) : bridgeless p=true ↔ BridgeSearch.test p := by
  simp only [bridgeless,BridgeSearch.test,List.all_eq_true,List.mem_finRange,true_implies,layer_exact,DepthSearch.fullBits,
    Bool.or_eq_true,Bool.not_eq_true']
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  cases adjacent p u.val v.val <;> simp
  rfl

instance goodDec (p : Pair) : Decidable (good p) := by
  unfold good conditions PathTests.valid Function.Injective
  infer_instance

instance cubicDec (p : Pair) : Decidable (cubicCondition p) := by unfold cubicCondition; infer_instance

def run (p : Pair) : Bool :=
  ((layout.word (p.1,p.1)==p.1) && (layout.word p==p.2)) &&
  (decide (cubicCondition p) && (bridgeless p && decide (good p)))

theorem layout_repr (p : Pair) : layout.word p=GraphView.repr p := by
  rw [layout.registered p (graphAt p.1 (order p)) (adj_correct p.1 (order p))]
  apply congrArg (OMA.S_mo_267038.encode (graphAt p.1 (order p)))
  change (List.finRange (countPaths p)).filterMap (fun i => some (pathAt p.2 (order p) i))=_
  rw [List.filterMap_eq_map']
  rfl

theorem run_verifier (p : Pair) : run p=PathTranscript.verifier p.1 p.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [PathTranscript.verifier_exact,←PathMembership.checks_exact]
  simp only [run,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bridges_exact,layout_repr,PathMembership.checks]

end PathExtension.VerifierExecution

