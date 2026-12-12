import IndexedTranscript
namespace PathExtension.PathQueries
open Turing BoundedRows WordOps UnaryOps WordArrays GraphView PathTests FiniteTests
open OMA.S_mo_267038 (encode)

def source (d : Pair) (parts : Bool) := if parts then d.2 else d.1
def count (d : Pair) (parts : Bool) := requests (source d parts) (order d)
def atPath (d : Pair) (parts : Bool) (p : ℕ) (j : Fin 4) := chosen (source d parts) (order d) p j.val
def adjacent (d : Pair) := adj d.1 (order d)

def conditions (n x y : ℕ) (E : ℕ → ℕ → Bool) (A : Fin x → Fin 4 → ℕ) (B : Fin y → Fin 4 → ℕ) :=
  (∀ i,PathTests.valid E (A i) ∧ ∃ j,edgeSet (B j)=edgeSet (A i)) ∧
  (∀ j,PathTests.valid E (B j)) ∧
  ∀ u v : Fin n,E u.val v.val=true → ∃ j,s(u.val,v.val)∈edgeSet (B j) ∧
    ∀ k,s(u.val,v.val)∈edgeSet (B k) → edgeSet (B k)=edgeSet (B j)

def good (d : Pair) := conditions (order d) (count d false) (count d true) (adjacent d)
  (fun i => atPath d false i.val) (fun i => atPath d true i.val)

theorem typed_conditions {n : ℕ} (G : SimpleGraph (Fin n)) (E : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,E u.val v.val=true ↔ G.Adj u v) (xs ys : List (Fin 4 → Fin n)) :
    conditions n xs.length ys.length E (fun i => numbers (xs.get i)) (fun i => numbers (ys.get i)) ↔
      PathTranscript.transcript G xs ys := by
  rw [←IndexedTranscript.exact_transcript]
  simp only [conditions,IndexedTranscript.indexed,typed_valid G E ok,typed_same,typed_cover,ok]

theorem good_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    good (encode G xs,encode G ys) ↔ PathTranscript.transcript G xs ys := by
  let x := encode G xs
  let y := encode G ys
  have orderEq : order (x,y)=n := dimension_encoded G xs
  have countX : count (x,y) false=xs.length := by change requests x (order (x,y))=_; rw [orderEq,requests_encoded]
  have countY : count (x,y) true=ys.length := by change requests y (order (x,y))=_; rw [orderEq,requests_encoded]
  have ok (u v : Fin n) : adjacent (x,y) u.val v.val=true ↔ G.Adj u v := by
    change adj x (order (x,y)) u.val v.val=true ↔ _
    rw [orderEq,adj_correct,graph_encoded]
  change conditions (order (x,y)) (count (x,y) false) (count (x,y) true) _ _ _ ↔ _
  rw [orderEq,countX,countY]
  have a (i : Fin xs.length) : atPath (x,y) false i.val=numbers (xs.get i) := by
    funext j; change chosen x (order (x,y)) i.val j.val=_
    rw [orderEq]; exact chosen_encoded G xs i j
  have b (i : Fin ys.length) : atPath (x,y) true i.val=numbers (ys.get i) := by
    funext j; change chosen y (order (x,y)) i.val j.val=_
    rw [orderEq]; exact chosen_encoded G ys i j
  rw [funext a,funext b]
  exact typed_conditions G _ ok xs ys

noncomputable def word {D X : Type} {e : D → List X} {s : D → Pair} (S : TM2ComputableInPolyTime e pairCode s)
    (b : Bool) : TM2ComputableInPolyTime e id (fun d => source (s d) b) := by
  cases b
  · exact RectGrid.compose (f:=s) (h:=Prod.fst) S first
  · exact RectGrid.compose (f:=s) (h:=Prod.snd) S second

noncomputable def numAt {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) : Unary e (fun d => count (s d) b) :=
  requestCount (word S b) (orderAt S)

noncomputable def pathAccess {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) (P : Unary e p) : Access e (fun d => atPath (s d) b (p d)) :=
  fun j => readLabel (word S b) (orderAt S) P (constNat e j.val)

noncomputable def route {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (b : Bool) (P : Unary e p) :
    Check e (fun d => PathTests.valid (adjacent (s d)) (atPath (s d) b (p d))) := by
  let A := pathAccess S b P
  exact validCode A (fun j => adjAt (word S false) (orderAt S) (A j.castSucc) (A j.succ))

noncomputable def asked {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair} {p : D → ℕ}
    (S : TM2ComputableInPolyTime e pairCode s) (P : Unary e p) :
    Check e (fun d => PathTests.valid (adjacent (s d)) (atPath (s d) false (p d)) ∧ ∃ j : Fin (count (s d) true),
      edgeSet (atPath (s d) true j.val)=edgeSet (atPath (s d) false (p d))) := by
  let b := fun d => count (s d) true
  let root := lift b S
  let matchPath := same (pathAccess root true (counter e b)) (pathAccess root false (lift b P))
  exact both (route S false P) (someN (numAt S true) matchPath)

end PathExtension.PathQueries

