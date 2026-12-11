import Mathlib

/-!
# Minimizing the number of lattice paths below a boundary of fixed area

The area s is the sum of the k increasing east-step heights, so the original
asker's n is s+a. The candidate construction enumerates short sparse column
histograms and computes the multiplicities at two remaining column heights
from the required width and area. The binomial-basis recurrence scores them.
Every candidate of minimum score is certified against every feasible path.

Source: https://mathoverflow.net/questions/331279
Proposed replacement for the former bounded determinant statement. Credit:
@koganei for the search and proof, and @Genbox for the original finite statement.
-/
namespace OMA.S_mo_331279
open Finset Classical
open scoped FinsetFamily
noncomputable section

/-- Monotone step heights lying under a prescribed height bound. -/
def paths {k : ℕ} (h : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun i => range (h i+1))).filter Monotone

def count {k} (h : Fin k → ℕ) := (paths h).card

abbrev Columns (k : ℕ) := Fin (k+1) → ℕ

def width {k} (c : Columns k) := ∑ d,c d

def area {k} (c : Columns k) := ∑ d,d.val*c d

def row {k} (c : Columns k) (i : Fin k) := ∑ d,if k ≤ i.val+d.val then c d else 0

def uniqueSubcolumns {k} (c : Columns k) := ∀ u v : Columns k, u ≤ c → v ≤ c →
  width u=width v → area u=area v → u=v

def used {k} (c : Columns k) := univ.filter (fun j => 0 < c j)

def oneSlot {k} (j : Fin (k+1)) (q : ℕ) : Columns k := fun i => if j=i then q else 0

/-- Fill the two currently empty column heights from the required width and area. -/
def complete {k} (a s : ℕ) (i j : Fin (k+1)) (base : Columns k) : Columns k :=
  let n := a-width base
  let m := s-area base
  let y := (m-i.val*n)/(j.val-i.val)
  base+oneSlot i (n-y)+oneSlot j y

def bases (k : ℕ) : Finset (Columns k) :=
  (Fintype.piFinset (fun _ => range k)).filter (fun b => 2^(used b).card ≤ (k+2)^3 ∧ uniqueSubcolumns b)

def pairs (k : ℕ) := (univ : Finset (Fin (k+1)×Fin (k+1))).filter (fun p => p.1<p.2)

/-- The base profiles depend only on k. Two residual linear equations
recover the multiplicities at the selected heights. -/
def candidates (k a s : ℕ) : Finset (Columns k) :=
  ((pairs k).biUnion (fun e => ((bases k).filter (fun b => b e.1=0 ∧ b e.2=0)).image
    (complete a s e.1 e.2))).filter (fun c => width c=a ∧ area c=s)

def primitive {l} (c : Fin l → ℤ) (t : ℕ) := ∑ j,c j*(t.choose (j.val+1) : ℤ)

def coeffs : (k : ℕ) → (Fin k → ℕ) → Fin (k+1) → ℤ
  | 0,_ => fun _ => 1
  | k+1,h =>
    let c := coeffs k (Fin.tail h)
    Fin.cons (primitive c (h 0+1)) (fun j => -c j)

theorem main (k a s : ℕ) (hk : 0<k) (hs : s ≤ a*k) :
    (candidates k a s).Nonempty ∧
    ∀ c ∈ candidates k a s, (∀ b ∈ candidates k a s,coeffs k (row c) 0 ≤ coeffs k (row b) 0) →
    Monotone (row c) ∧ (∀ i,row c i ≤ a) ∧ (∑ i,row c i)=s ∧
      ∀ h : Fin k → ℕ,Monotone h → (∀ i,h i ≤ a) → (∑ i,h i)=s → count (row c) ≤ count h := by
  sorry

end
end OMA.S_mo_331279
