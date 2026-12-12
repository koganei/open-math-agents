import PathQueries
namespace PathExtension.PathQueries
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView PathTests FiniteTests

noncomputable def coversEdge {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {u v : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (U : Unary e u) (V : Unary e v) :
    Check e (fun d => ∃ j : Fin (count (s d) true),s(u d,v d)∈edgeSet (atPath (s d) true j.val) ∧
      ∀ k : Fin (count (s d) true),s(u d,v d)∈edgeSet (atPath (s d) true k.val) →
        edgeSet (atPath (s d) true k.val)=edgeSet (atPath (s d) true j.val)) := by
  let b := fun d => count (s d) true
  let bb := fun q : Ix b => b q.1
  let n := numAt S true
  let one := lift b S
  let i := counter e b
  let two := lift bb one
  let j := counter (BoundedRows.inner e b) bb
  let r := pathAccess one true i
  let r' := pathAccess two true (lift bb i)
  let t := pathAccess two true j
  let inside := covers r (lift b U) (lift b V)
  let other := covers t (lift bb (lift b U)) (lift bb (lift b V))
  let agrees := same t r'
  exact someN n (both inside (everyN (lift b n) (implies other agrees)))

noncomputable def coverage : Check pairCode good := by
  let S := BoardAccess.identity pairCode
  let b := fun d => count d false
  let p := fun d => count d true
  let left := everyN (numAt S false) (asked (outer pairCode b) (counter pairCode b))
  let paths := everyN (numAt S true) (route (outer pairCode p) true (counter pairCode p))
  let n := orderAt S
  let n' := fun q : Ix order => order q.1
  let one := outer pairCode order
  let two := lift n' one
  let u := lift n' (counter pairCode order)
  let v := counter (BoundedRows.inner pairCode order) n'
  let edge := adjAt (word two false) (orderAt two) u v
  let cover := implies (ofTest edge (fun _ => Iff.rfl)) (coversEdge two u v)
  exact both left (both paths (everyN n (everyN (lift order n) cover)))

def degree (d : Pair) (u : ℕ) := (List.finRange (order d)).countP (fun v => adjacent d u v.val)
def cubicCondition (d : Pair) := ∀ u : Fin (order d),degree d u.val=3

noncomputable def cubicCode : Check pairCode cubicCondition := by
  let S := BoardAccess.identity pairCode
  let n := orderAt S
  let n' := fun q : Ix order => order q.1
  let two := lift n' (outer pairCode order)
  let u := lift n' (counter pairCode order)
  let v := counter (BoundedRows.inner pairCode order) n'
  let has := adjAt (word two false) (orderAt two) u v
  let number := UnaryOps.count (lift order n) has
  exact everyN n (FiniteTests.eqNat number (constNat _ 3))

theorem degree_card {n : ℕ} (G : SimpleGraph (Fin n)) (E : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,E u.val v.val=true ↔ G.Adj u v) (u : Fin n) :
    (List.finRange n).countP (fun v => E u.val v.val)=(G.neighborSet u).ncard := by
  classical
  let xs := (List.finRange n).filter (fun v => E u.val v.val)
  have same : xs.toFinset=G.neighborFinset u := by ext v; simp [xs,ok]
  have nd : xs.Nodup := (List.nodup_finRange n).filter _
  rw [List.countP_eq_length_filter]
  change xs.length=_
  rw [←List.toFinset_card_of_nodup nd,same]
  have coe : G.neighborSet u=↑(G.neighborFinset u) := by ext; simp
  exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard coe.symm)

theorem cubic_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    cubicCondition (OMA.S_mo_267038.encode G xs,OMA.S_mo_267038.encode G ys) ↔
    ∀ u,(G.neighborSet u).ncard=3 := by
  let x := OMA.S_mo_267038.encode G xs
  change (∀ u : Fin (dimension x),(List.finRange (dimension x)).countP (fun v => adj x (dimension x) u.val v.val)=3) ↔ _
  rw [dimension_encoded]
  have ok (u v : Fin n) : adj x n u.val v.val=true ↔ G.Adj u v := by
    rw [adj_correct,graph_encoded]
  simp only [degree_card G _ ok]

end PathExtension.PathQueries

