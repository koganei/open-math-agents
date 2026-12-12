import OMAReductions.R_mo_295408_R1

/-! A multiplicity bound in the repeated-entry branch of the weak Foulkes comparison.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei. The original statement is by @MBMMurad and the parent reduction by @alexbesp18. -/
namespace OMA.R_mo_295408_R1_H2_R1
open OMA.S_mo_295408

def H1 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length=n*m →
    (∀ x, xs.count x ≤ 2) → countPartitions xs n m ≤ countPartitions xs m n

def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length=n*m →
    (∃ x, 2 < xs.count x) → countPartitions xs n m ≤ countPartitions xs m n

theorem main : H1 → H2 → OMA.R_mo_295408_R1.H2 := by
  intro sparse residual n m xs _repeats hn lt len
  by_cases h : ∀ x, xs.count x ≤ 2
  · exact sparse n m xs hn lt len h
  · exact residual n m xs hn lt len (by simpa only [not_forall,not_le] using h)

end OMA.R_mo_295408_R1_H2_R1
