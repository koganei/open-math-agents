import Mathlib

/-!
# Minimizing the number of paths below a fixed-area lattice path

Source: https://mathoverflow.net/questions/331279/minimize-number-of-lattice-paths-below-a-given-path

With endpoint (k,a), write S=n-a for the prescribed sum of step heights.
Read the k step heights in reverse order to obtain the weakly decreasing row
lengths of a Ferrers diagram. An equivalent description is its column-height
histogram q: there are q j columns of height j, including empty columns so
that the total is exactly a. A path below it is another weakly decreasing row
vector bounded by these row lengths. Empty rows and columns are allowed.

The minimization is over all shapes of the given size inside the rectangle.
The conclusion gives a smaller, explicitly enumerable family containing a
minimizer: within its histogram, the size and total height identify every
submultiset of columns uniquely. The final product bounds the size of that
family of submultisets. The recalled determinantal count in the earlier
formalization by @Genbox is a separate claim.
-/

namespace OMA.S_mo_331279

abbrev Hist (k : ℕ) := Fin (k+1) → ℕ

def columns {k : ℕ} (q : Hist k) := ∑ j, q j
def area {k : ℕ} (q : Hist k) := ∑ j, j.val * q j
def rows {k : ℕ} (q : Hist k) (i : Fin k) := ∑ j, if i.val < j.val then q j else 0

/-- Weakly decreasing paths below the given k row bounds, counted in the a-high box. -/
def pathCount {k : ℕ} (a : ℕ) (b : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → Fin (a+1) => Antitone x ∧ ∀ i, (x i).val ≤ b i)).card

def cost {k : ℕ} (a : ℕ) (q : Hist k) := pathCount a (rows q)

def rigid {k : ℕ} (q : Hist k) : Prop :=
  ∀ (p r : Hist k), (∀ i, p i ≤ q i) → (∀ i, r i ≤ q i) →
    columns p = columns r → area p = area r → p = r

end OMA.S_mo_331279

namespace OMA.FerrersMidpoint
abbrev Idx (a : ℕ) := Fin (a+1)
abbrev Box (k a : ℕ) := Fin k → Idx a


end OMA.FerrersMidpoint

namespace OMA.FerrersMin
open Finset OMA.S_mo_331279 OMA.FerrersMidpoint
/-- Column heights of a Ferrers diagram specified by its row lengths. -/
def transpose {k a : ℕ} (x : Box k a) (j : Fin a) : Idx k :=
  ⟨(univ.filter (fun i => j.val < (x i).val)).card,by
    apply Nat.lt_succ_of_le
    simpa using card_filter_le (s:=univ) (fun i => j.val < (x i).val)⟩

def histogram {k a : ℕ} (b : Box k a) (j : Fin (k+1)) :=
  (univ.filter (fun t => transpose b t = j)).card

def countBox {k a : ℕ} (b : Box k a) := pathCount a (fun i => (b i).val)
def sizeBox {k a : ℕ} (b : Box k a) := ∑ i, (b i).val

/-- Complete a small column histogram by solving its two linear equations at i and j.
The feasibility test discards out-of-range or nonintegral completions. -/
def complete {k : ℕ} (a s : ℕ) (i j : Fin (k+1)) (v : Fin (k+1) → Fin k) : Hist k :=
  let small : Hist k := fun t => if t=i ∨ t=j then 0 else (v t).val
  let c := a-columns small
  let n := (s-area small-i.val*c)/(j.val-i.val)
  fun t => if t=i then c-n else if t=j then n else small t


end OMA.FerrersMin

namespace OMA.S_mo_331279

open OMA.FerrersMidpoint OMA.FerrersMin

/-- A minimizing shape can be recovered from a template with two exceptional heights.
Its histogram also has distinct (column count, area) for all its subhistograms. -/
def structured {k a : ℕ} (b : Box k a) : Prop :=
  rigid (histogram b) ∧
  (∏ j, (histogram b j+1)) ≤ (a+1)*(sizeBox b+1) ∧
  (Finset.univ.filter (fun j => k ≤ histogram b j)).card ≤ 2 ∧
  (0<k → ∃ i j : Fin (k+1), i<j ∧ ∃ v : Fin (k+1) → Fin k,
    complete a (sizeBox b) i j v = histogram b)

/-- For every feasible input area there is an exact global minimizer with a finite
template on either axis. Choosing a source path simply supplies the feasibility witness. -/
theorem main : ∀ (k a : ℕ) (source : Box k a), Antitone source →
    ∃ b : Box k a, Antitone b ∧ sizeBox b=sizeBox source ∧
      (∀ z : Box k a, Antitone z → sizeBox z=sizeBox source → countBox b ≤ countBox z) ∧
      structured b ∧ structured (transpose b) := by
  sorry

end OMA.S_mo_331279
