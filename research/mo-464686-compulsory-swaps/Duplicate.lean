import Correction
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def sumSide (k : ℕ) : Bool × Fin k ≃ Fin k ⊕ Fin k where
  toFun p := if p.1 then Sum.inr p.2 else Sum.inl p.2
  invFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro (i|i) <;> rfl
def half (k : ℕ) : Bool × Fin k ≃ Fin (k+k) := (sumSide k).trans finSumFinEquiv

def copy (s : Bool) (i : Fin n) := half n (s,i)
@[simp] theorem copy_false (i : Fin n) : copy false i=Fin.castAdd n i := rfl
@[simp] theorem copy_true (i : Fin n) : copy true i=Fin.natAdd n i := rfl
@[simp] theorem copy_eq (s t : Bool) (i j : Fin n) : copy s i=copy t j ↔ s=t ∧ i=j := by
  change half _ (s,i)=half _ (t,j) ↔ _
  simp

def samePermutation (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+n)) :=
  (half n).symm.trans ((Equiv.prodCongr (Equiv.refl Bool) π).trans (half n))
theorem samePermutation_copy (π : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    samePermutation π (copy s i)=copy s (π i) := by simp [samePermutation,copy]
def pairedWire (a : Fin m → Fin n) (i : Fin (m+m)) : Fin (n+n) :=
  let p := (half m).symm i
  copy p.1 (a p.2)
theorem pairedWire_copy (a : Fin m → Fin n) (s : Bool) (i : Fin m) :
    pairedWire a (copy s i)=copy s (a i) := by simp [pairedWire,copy]
def pairClean (i : Fin m) (q : Quad) : Clean (m+m) := (copy q.1 i,q.2)
def pairSlot (n : ℕ) (i : Fin m) : Quad ↪ Slot (m+m) n where
  toFun q := Sum.inr (pairClean i q)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [pairClean,copy_eq] using h

def corrSix (j : Fin 6) : Quad × Quad := (correctionEdges false)[j.val]'(by decide +revert)
theorem corrSix_list : List.ofFn corrSix=correctionEdges false := by decide
def corrPair (v : Fin (m*6)) : Clean (m+m) × Clean (m+m) :=
  let p := finProdFinEquiv.symm v
  let e := corrSix p.2
  (pairClean p.1 e.1,pairClean p.1 e.2)

def Board.doubled (G : Board m n u) : Board (m+m) (n+n) (m*6) where
  a := pairedWire G.a
  b := pairedWire G.b
  distinct := by
    intro i h
    obtain ⟨⟨s,j⟩,rfl⟩ := (half m).surjective i
    change pairedWire G.a (copy s j)=pairedWire G.b (copy s j) at h
    rw [pairedWire_copy,pairedWire_copy,copy_eq] at h
    exact G.distinct j h.2
  correction := corrPair

def dupUse (use : Fin m → Bool) (i : Fin (m+m)) := use ((half m).symm i).2
theorem dupUse_copy (use : Fin m → Bool) (s : Bool) (i : Fin m) : dupUse use (copy s i)=use i := by
  simp [dupUse,copy]

theorem same_half (s : Bool) (a b j : Fin n) :
    Equiv.swap (copy s a) (copy s b) (copy s j) = copy s (Equiv.swap a b j) := by
  let emb : Fin n ↪ Fin (n+n) := ⟨copy s,fun _ _ h => (copy_eq _ _ _ _).mp h |>.2⟩
  exact embed_swap emb a b j

theorem other_half {s t : Bool} (ne : s≠t) (a b j : Fin n) :
    Equiv.swap (copy s a) (copy s b) (copy t j)=copy t j := by
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => ne ((copy_eq _ _ _ _).mp h).1.symm) (fun h => ne ((copy_eq _ _ _ _).mp h).1.symm)

end OrderedSwaps.Network
