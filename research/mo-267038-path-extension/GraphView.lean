import ArrayProofs
namespace PathExtension.GraphView
open Turing BoundedRows WordOps UnaryOps WordArrays GraphLayout
open ThreeCNF.SharedNAE (uniform)
open OMA.S_mo_267038 (encode)

def adj (w : List Bool) (n u v : ℕ) : Bool :=
  !decide (u=v) && (matrixBit w n u v || matrixBit w n v u)

def graphAt (w : List Bool) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => matrixBit w n u.val v.val=true)

instance (w : List Bool) (n : ℕ) : DecidableRel (graphAt w n).Adj := by
  unfold graphAt
  infer_instance

theorem adj_correct (w : List Bool) (n : ℕ) (u v : Fin n) :
    adj w n u.val v.val=true ↔ (graphAt w n).Adj u v := by
  simp [adj,graphAt,SimpleGraph.fromRel_adj,Fin.ext_iff]

theorem graph_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) : graphAt (encode G xs) n=G := by
  classical
  ext u v
  rw [←adj_correct,adj,matrix_encoded,matrix_encoded]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Bool.or_eq_true,decide_eq_true_eq,←Fin.ext_iff]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,fun h => ⟨h.ne,Or.inl h⟩⟩

theorem chosen_lt (w : List Bool) (n p j : ℕ) (hn : 0<n) : chosen w n p j<n := by
  unfold chosen RankSelect.nth
  cases h : (RankSelect.indices (labelBit w n p j) n)[0]? with
  | none => exact hn
  | some q => exact (RankSelect.lookup_iff.mp h).1

def pathAt (w : List Bool) (n : ℕ) (p : Fin (requests w n)) (j : Fin 4) : Fin n :=
  ⟨chosen w n p.val j.val,chosen_lt w n p.val j.val (by
    by_contra! h
    have zero : n=0 := by omega
    subst n
    have := p.isLt
    simp [requests] at this)⟩

def pathsAt (w : List Bool) (n : ℕ) := (List.finRange (requests w n)).map (pathAt w n)

theorem paths_encoded {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin 4 → Fin n)) :
    pathsAt (encode G xs) n=xs := by
  apply List.ext_getElem
  · simp [pathsAt,requests_encoded]
  · intro i _ hi
    funext j
    apply Fin.ext
    simp only [pathsAt,List.getElem_map,List.getElem_finRange]
    exact chosen_encoded G xs ⟨i,hi⟩ j

def order (d : Pair) := dimension d.1
def countPaths (d : Pair) := requests d.2 (order d)
noncomputable def repr (d : Pair) := encode (graphAt d.1 (order d)) (pathsAt d.2 (order d))

def layout : Layout Pair where
  n := order
  vbound := order
  pbound := countPaths
  vertex _ i := some i
  vertex_order _ := by simp
  path d i := some (pathAt d.2 (order d) i)
  edge d u v := adj d.1 (order d) u.val v.val

noncomputable def orderAt {D X : Type} {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) : Unary e (fun d => order (s d)) :=
  RectGrid.compose (f:=fun d => (s d).1) (h:=dimension) (RectGrid.compose S first) dimensionCode

noncomputable def countAt {D X : Type} [Fintype X] {e : D → List X} {s : D → Pair}
    (S : TM2ComputableInPolyTime e pairCode s) : Unary e (fun d => countPaths (s d)) :=
  requestCount (RectGrid.compose S second) (orderAt S)

noncomputable def adjAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n u v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (U : Unary e u) (V : Unary e v) :
    Test e (fun d => adj (w d) (n d) (u d) (v d)) :=
  andTest (notTest (eqNat U V)) (orTest (matrixAt W N U V) (matrixAt W N V U))

noncomputable def queries : layout.Queries pairCode where
  vertices := orderAt (BoardAccess.identity pairCode)
  requests := countAt (BoardAccess.identity pairCode)
  header := constant (BoundedRows.inner pairCode order) [true]
  edge := by
    let fst := outer pairCode order
    let s := lift layout.afterV fst
    let u := lift layout.afterV (counter pairCode order)
    let v := counter (BoundedRows.inner pairCode order) layout.afterV
    exact adjAt (RectGrid.compose s first) (orderAt s) u v
  vertexLabel j := by
    let fst := outer pairCode countPaths
    let s := lift layout.afterP fst
    let u := lift layout.afterP (counter pairCode countPaths)
    let v := counter (BoundedRows.inner pairCode countPaths) layout.afterP
    let pos := readLabel (RectGrid.compose s second) (orderAt s) u (constNat _ j.val)
    refine uniform (eqNat v pos) (fun d => ?_)
    change [decide (d.2.val=chosen d.1.1.2 (order d.1.1) d.1.2.val j.val)]=[decide (d.2=pathAt d.1.1.2 (order d.1.1) d.1.2 j)]
    simp [Fin.ext_iff,pathAt]

noncomputable def render : TM2ComputableInPolyTime pairCode id repr := by
  let M := layout.registeredMachine pairCode queries (fun d => graphAt d.1 (order d)) (fun d => adj_correct d.1 (order d))
  refine uniform M (fun d => ?_)
  apply congrArg (encode (graphAt d.1 (order d)))
  change (List.finRange (countPaths d)).filterMap (fun p => some (pathAt d.2 (order d) p))=_
  rw [List.filterMap_eq_map']
  rfl

theorem prescribed_repr {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (Fin 4 → Fin n)) :
    repr (encode G xs,encode G ys)=encode G ys := by
  change encode (graphAt (encode G xs) (dimension (encode G xs))) (pathsAt (encode G ys) (dimension (encode G xs)))=_
  rw [dimension_encoded,graph_encoded,paths_encoded]

end PathExtension.GraphView

