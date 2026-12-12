import NatWriter
namespace OrderedSwaps.Words
open Network
variable {m n : ℕ} {A : Type}

theorem nat_order (n : ℕ) : (List.finRange n).map Fin.val=List.range n := by
  rw [←List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  intro k h g
  simp

theorem ordered_map (f : ℕ → A) (n : ℕ) :
    (List.range n).map f=(List.finRange n).map (fun i => f i.val) := by
  rw [←nat_order,List.map_map]
  rfl
theorem ordered_flat (f : ℕ → List A) (n : ℕ) :
    (List.range n).flatMap f=(List.finRange n).flatMap (fun i => f i.val) := by
  rw [←nat_order,List.flatMap_map]

theorem enumerated_grid (f : Fin (m*n) → A) :
    List.ofFn f=(List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => f (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_mul,List.flatMap_def]
  simp only [←List.ofFn_eq_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  congr 1
  apply Fin.ext
  simp [add_comm,mul_comm]

theorem reg_number (k : Fin (m+1)) (j : Fin n) :
    (number m n (reg k j)).val=n*k.val+j.val := by
  change j.val+n*k.val=n*k.val+j.val
  omega
theorem clean_number (i : Fin m) (b : Bool) :
    (number m n (clean i b)).val=(m+1)*n+2*i.val+b.toNat := by
  cases b
  · change (m+1)*n+(0+2*i.val)=(m+1)*n+2*i.val+0
    omega
  · change (m+1)*n+(1+2*i.val)=(m+1)*n+2*i.val+1
    omega

theorem enumerate_slots (f : Slot m n → A) :
    List.ofFn (f ∘ (number m n).symm) =
    (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => f (reg i.castSucc j))) ++
    (List.finRange n).map (fun j => f (reg (Fin.last m) j)) ++
    (List.finRange m).flatMap (fun i => [f (clean i false),f (clean i true)]) := by
  change List.ofFn (n:=(m+1)*n+m*2) _=_
  rw [List.ofFn_add,enumerated_grid,enumerated_grid]
  have left (i : Fin (m+1)) (j : Fin n) :
      (number m n).symm (Fin.castLE (Nat.le_add_right _ _) (finProdFinEquiv (i,j)))=reg i j :=
    (number m n).symm_apply_apply (reg i j)
  have right (i : Fin m) (j : Fin 2) :
      (number m n).symm (Fin.natAdd ((m+1)*n) (finProdFinEquiv (i,j)))=clean i (boolIndex.symm j) := by
    apply (number m n).injective
    simp only [Equiv.apply_symm_apply]
    change Fin.natAdd _ (finProdFinEquiv (i,j))=Fin.natAdd _ (finProdFinEquiv (i,boolIndex (boolIndex.symm j)))
    rw [Equiv.apply_symm_apply]
  simp only [Function.comp_apply,left,right,List.finRange_succ_last (n:=m),List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end OrderedSwaps.Words
