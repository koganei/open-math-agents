import OMAStatements.S_mo_295408

/-! The accompanying checked H1 proof uses a simultaneous incidence transform.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. The single-color deletion bijection was recorded in project note 984890. -/
namespace OMA.R_mo_295408_R3
open OMA.S_mo_295408

/-- A color occurs in all but at most max(2n+1,m+1) positions. The alphabet and
all other multiplicities are unrestricted. -/
def H1 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length = n*m →
    (∃ c : ℕ, ((xs : Multiset ℕ).filter (· ≠ c)).card ≤ max (2*n+1) (m+1)) →
    countPartitions xs n m ≤ countPartitions xs m n

/-- The remaining case. Every color leaves more than both 2n+1 and m+1 other positions. -/
def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length = n*m →
    (∀ c : ℕ, max (2*n+1) (m+1) < ((xs : Multiset ℕ).filter (· ≠ c)).card) →
    countPartitions xs n m ≤ countPartitions xs m n

theorem main : H1 → H2 → type_of% @OMA.S_mo_295408.main := by
  intro boundary interior n m xs hn lt len
  by_cases e : ∃ c : ℕ, ((xs : Multiset ℕ).filter (· ≠ c)).card ≤ max (2*n+1) (m+1)
  · exact boundary n m xs hn lt len e
  · exact interior n m xs hn lt len (fun c => Nat.lt_of_not_ge (fun h => e ⟨c,h⟩))

end OMA.R_mo_295408_R3

