import BoardBits
namespace PathExtension.BoardAccess
open Turing WordOps BoundedRows UnaryOps
open ThreeCNF.SharedNAE (uniform)

def request (d : Data) (i : Fin (numPaths d)) : Fin 4 → Fin (total d) :=
  let s := (ord d).symm i
  vertices (halves (side d)) (markTile (number d) s (givenColor d.table s.val))

def requestedPort (d : Data) (i : ℕ) (j : Fin 4) :=
  let c := colorNat d (picked d i)
  if j=1 then (c+1)%3 else if j=2 then (c+2)%3 else c

def labelNat (d : Data) (i : ℕ) (j : Fin 4) :=
  (if j=0 ∨ j=2 then side d else 0)+(d.n+(requestedPort d i j+3*i))

theorem color_picked (d : Data) (i : Fin (numPaths d)) :
    colorNat d (picked d i.val)=(givenColor d.table ((ord d).symm i).val).val := by
  let s := (ord d).symm i
  have eq : ord d s=i := (ord d).apply_symm_apply _
  have h := (facts d (finProdFinEquiv s.val)).2.2
  change colorNat d (picked d i.val)=_
  rw [←eq,edge_picked]
  simpa only [edgeAt,Equiv.symm_apply_apply] using h

theorem request_index (d : Data) (i : Fin (numPaths d)) (j : Fin 4) :
    (request d i j).val=labelNat d i.val j := by
  let s := (ord d).symm i
  let c := givenColor d.table s.val
  have eq : ord d s=i := (ord d).apply_symm_apply _
  have col : colorNat d (picked d i.val)=c.val := color_picked d i
  fin_cases j
  · change side d+(number d (.inr (s,c))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col]
  · change (number d (.inr (s,c+1))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col,Fin.add_def]
  · change side d+(number d (.inr (s,c+2))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col,Fin.add_def]
  · change (number d (.inr (s,c))).val=_
    rw [pin_number,eq]
    simp [labelNat,requestedPort,col]

noncomputable def labelAt {C A : Type} [Fintype A] {e : C → List A} {s : C → Data} {k : C → ℕ}
    (S : TM2ComputableInPolyTime e input s) (K : Unary e k) (j : Fin 4) :
    Unary e (fun q => labelNat (s q) (k q) j) := by
  let z := constNat e 0
  let three := constNat e 3
  let c := colorAt S (pickedAt S K)
  let port : Unary e (fun q => requestedPort (s q) (k q) j) := by
    by_cases h : j=1
    · simpa only [requestedPort,if_pos h] using mod (succ c) three
    · by_cases h' : j=2
      · simpa only [requestedPort,if_neg h,if_pos h'] using mod (add c (constNat e 2)) three
      · simpa only [requestedPort,if_neg h,if_neg h'] using c
  let offset : Unary e (fun q => if j=0 ∨ j=2 then side (s q) else 0) := by
    by_cases h : j=0 ∨ j=2
    · simpa only [if_pos h] using sideAt S
    · simpa only [if_neg h] using z
  exact add offset (add (dimAt S) (add port (mul three K)))

end PathExtension.BoardAccess

