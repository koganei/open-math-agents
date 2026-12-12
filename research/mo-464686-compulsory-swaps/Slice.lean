import Layers
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

def slice (layer : Fin (m+1)) (weights : Fin n → ℤ) : Slot m n → ℤ :=
  Sum.elim (fun p => if p.1=layer then weights p.2 else 0) (fun _ => 0)

theorem slice_stock (layer : Fin (m+1)) (weights : Fin n → ℤ)
    (q : Slot m n → ℤ) (s : Slot m n → Slot m n) :
    stock (slice layer weights) q s = ∑ j, weights j * q (s (reg layer j)) := by
  simp only [stock,Fintype.sum_sum_type,Fintype.sum_prod_type,slice,Sum.elim_inl,
    Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,reg]
  calc
    _ = ∑ i : Fin (m+1), if i=layer then ∑ j, weights j * q (s (Sum.inl (i,j))) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h:i=layer <;> simp [h]
    _ = _ := by simp

def rowWeight (weights : Fin n → ℤ) (q : Slot m n → ℤ) (row : Fin n → Slot m n) :=
  ∑ j, weights j * q (row j)

theorem sliced (R : Routing B start finish) (k : Fin (m+1)) (w : Fin n → ℤ)
    (q : Slot m n → ℤ)
    (zeroBridge : ∀ i s, q (R.left (bridge i s))=0 ∧ q (R.right (bridge i s))=0)
    (zeroReturn : ∀ i j, q (R.right (link i j))=0)
    (closed : ∀ i : Fin m, i.castSucc=k → w (B.a i)=w (B.b i)) :
    (∑ i : Fin m, if i.succ=k then rowWeight w q (fun j => R.left (link i j)) else 0) -
      (∑ i : Fin m, if i.castSucc=k then rowWeight w q (fun j => R.left (link i j)) else 0) =
      rowWeight w q (fun j => finish (reg k j)) - rowWeight w q (fun j => start (reg k j)) := by
  let f (e : Moves m n u) := B.regionDiff (slice k w) e * (q (R.left e)-q (R.right e))
  have linkEq (i : Fin m) : (∑ j, f (link i j)) =
      (if i.succ=k then rowWeight w q (fun j => R.left (link i j)) else 0) -
      (if i.castSucc=k then rowWeight w q (fun j => R.left (link i j)) else 0) := by
    have zr (j : Fin n) : q (R.right (Sum.inl (i,j)))=0 := zeroReturn i j
    simp only [f,Board.regionDiff,zr,sub_zero,Board.edge,link,slice,reg,Sum.elim_inl,rowWeight]
    by_cases h:i.succ=k <;> by_cases g:i.castSucc=k <;> simp [h,g]
  have turnEq (i : Fin m) : f (turn i)=0 := by
    by_cases h:i.castSucc=k
    · simp [f,turn,Board.regionDiff,Board.edge,slice,reg,h,closed i h]
    simp [f,turn,Board.regionDiff,Board.edge,slice,reg,h]
  have bridgeEq (i : Fin m) (b : Bool) : f (bridge i b)=0 := by
    simp [f,(zeroBridge i b).1,(zeroBridge i b).2]
  have auxEq (i : Fin u) : f (aux i)=0 := by simp [f,aux,Board.regionDiff,Board.edge,slice]
  have bal := R.balance (slice k w) q
  change (∑ e, f e) = _ at bal
  simpa only [moveSum f,linkEq,turnEq,bridgeEq,auxEq,zero_add,Finset.sum_const_zero,add_zero,
    Finset.sum_sub_distrib,slice_stock,rowWeight] using bal

theorem singleLayer (l : Fin (m+1)) (A : Fin (m+1) → ℤ) :
    (if (0 : Fin (m+1))=l then A 0 else 0) +
      (∑ i : Fin m, if i.succ=l then A i.succ else 0) = A l := by
  rw [←Fin.sum_univ_succ (fun i => if i=l then A i else 0)]
  simp

theorem singleLayerLast (l : Fin (m+1)) (A : Fin (m+1) → ℤ) :
    (∑ i : Fin m, if i.castSucc=l then A i.castSucc else 0) +
      (if Fin.last m=l then A (Fin.last m) else 0) = A l := by
  rw [←Fin.sum_univ_castSucc (fun i => if i=l then A i else 0)]
  simp

end OrderedSwaps.Network
