import WireTable
namespace OrderedSwaps.Network
open OrderedSwaps.Words OMA.S_mo_464686
variable {m n u : ℕ}

def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i=1)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

abbrev size (m n : ℕ) := (m+1)*n + m*2
def number (m n : ℕ) : Slot m n ≃ Fin (size m n) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.prodCongr (Equiv.refl (Fin m)) boolIndex).trans finProdFinEquiv)).trans finSumFinEquiv

/-- This source retains the order of the supplied switches and may skip any occurrence. -/
def Board.sourceWord (G : Board m n u) (π : Equiv.Perm (Fin n)) :=
  encodeInstance (List.ofFn fun j => (π j).val) (List.ofFn fun i => ((G.a i).val,(G.b i).val))

def Board.emit (G : Board m n u) (π : Equiv.Perm (Fin n)) :=
  let e := number (m+m) (n+n)
  encodeInstance (table e (G.doubled.goal (samePermutation π) (fun _ => false)))
    (G.doubled.raw.map (pairCode e))

theorem encoded_reduction (G : Board m n u) (π : Equiv.Perm (Fin n)) :
    G.optional π ↔ swapLanguage (G.emit π) := by
  let D := G.doubled
  let target := D.goal (samePermutation π) (fun _ => false)
  have inv := goal_perm D (samePermutation π) (fun _ => false)
  have bij : Function.Bijective target := ⟨inv.1.injective,inv.2.surjective⟩
  exact (typed_reduction G π).trans (compiled_iff _ _ bij _).symm

end OrderedSwaps.Network
