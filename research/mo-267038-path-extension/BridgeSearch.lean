import DepthSearch
import PathQueries
namespace PathExtension.BridgeSearch
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView GraphLayer
open PathQueries (adjacent)

abbrev V := Ix order
def secondOrder (q : V) := order q.1
abbrev E := Ix secondOrder
abbrev vertexCode := BoundedRows.inner pairCode order
abbrev edgeCode := BoundedRows.inner vertexCode secondOrder

def left (q : E) := q.1.2.val
def right (q : E) := q.2.val
def kept (u v i j : ℕ) := !((decide (u=i) && decide (v=j)) || (decide (u=j) && decide (v=i)))

def net : Network E where
  n q := order q.1.1
  target := right
  edge q i j := adjacent q.1.1 i j && kept (left q) (right q) i j

noncomputable def root : TM2ComputableInPolyTime edgeCode pairCode (fun q : E => q.1.1) :=
  lift secondOrder (outer pairCode order)

noncomputable def leftCode : Unary edgeCode left := lift secondOrder (counter pairCode order)
noncomputable def rightCode : Unary edgeCode right := counter vertexCode secondOrder

noncomputable def networkCode : net.Code edgeCode where
  order := orderAt root
  target := rightCode
  edge {C A} _ {e s i j} S I J := by
    let base := RectGrid.compose S root
    let u := RectGrid.compose S leftCode
    let v := RectGrid.compose S rightCode
    let raw := adjAt (PathQueries.word base false) (orderAt base) I J
    let removed := orTest (andTest (eqNat u I) (eqNat v J)) (andTest (eqNat u J) (eqNat v I))
    exact andTest raw (notTest removed)

def test (p : Pair) := ∀ u : Fin (order p),∀ v : Fin (order p),adjacent p u.val v.val=true →
  WordArrays.bit (DepthSearch.fullBits net ⟨⟨p,u⟩,v⟩) u.val=true

noncomputable def check : FiniteTests.Check pairCode test := by
  let n := orderAt (BoardAccess.identity pairCode)
  let edge := adjAt (PathQueries.word root false) (orderAt root) leftCode rightCode
  let reached := WordLookup.bit (DepthSearch.search networkCode) leftCode
  let row := FiniteTests.implies (FiniteTests.ofTest edge (fun _ => Iff.rfl)) (FiniteTests.ofTest reached (fun _ => Iff.rfl))
  exact FiniteTests.everyN n (FiniteTests.everyN (lift order n) row)

theorem after_delete (p : Pair) (u v i j : Fin (order p)) :
    net.edge ⟨⟨p,u⟩,v⟩ i.val j.val=true ↔ (PathTranscript.deleteOne (graphAt p.1 (order p)) u v).Adj i j := by
  change (adj p.1 (order p) i.val j.val && kept u.val v.val i.val j.val)=true ↔ _
  simp only [Bool.and_eq_true,adj_correct,kept,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
    PathTranscript.deleteOne,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,Fin.ext_iff]
  by_cases h₁ : u.val=i.val <;> by_cases h₂ : v.val=j.val <;> by_cases h₃ : u.val=j.val <;> by_cases h₄ : v.val=i.val <;>
    simp_all [eq_comm]

theorem test_exact (p : Pair) : test p ↔ ∀ h∈(graphAt p.1 (order p)).edgeSet,¬(graphAt p.1 (order p)).IsBridge h := by
  classical
  let G := graphAt p.1 (order p)
  rw [←PathTranscript.bridge_correct G,PathTranscript.bridgeFree,decide_eq_true_eq]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  change (adj p.1 (order p) u.val v.val=true → _) ↔ _
  rw [adj_correct]
  apply imp_congr_right
  intro _
  rw [PathTranscript.ball_reachable]
  exact DepthSearch.search_reaches net ⟨⟨p,u⟩,v⟩ (PathTranscript.deleteOne G u v) u v rfl (after_delete p u v)

end PathExtension.BridgeSearch

