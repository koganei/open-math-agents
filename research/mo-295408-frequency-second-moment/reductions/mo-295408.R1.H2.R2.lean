import OMAReductions.R_mo_295408_R1

/-! Weak Foulkes for bounded color frequencies.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei, using the statement by @MBMMurad and first reduction by @alexbesp18. -/
namespace OMA.R_mo_295408_R1_H2_R2
open OMA.S_mo_295408

def H1 : Prop := ∀ (d n m : ℕ) (xs : List ℕ), 1 ≤ d → n < m → xs.length=n*m →
    (((∀ x, xs.count x ≤ d) ∧ (66+512*d ≤ n ∨ (2 ≤ n ∧ 2*d^4*n ≤ m))) ∨
  ((∑ x ∈ xs.toFinset,(xs.count x)^2) ≤ n*m*d ∧ 512+2048*d ≤ n) ∨
  (∏ x ∈ xs.toFinset,(xs.count x).factorial)*(m.factorial*n.factorial^m) ≤ n.factorial*m.factorial^n) → countPartitions xs n m ≤ countPartitions xs m n

def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), ¬ xs.Nodup → 0 < n → n < m → xs.length=n*m →
    (∀ d : ℕ, 1 ≤ d → ¬ (((∀ x, xs.count x ≤ d) ∧ (66+512*d ≤ n ∨ (2 ≤ n ∧ 2*d^4*n ≤ m))) ∨
  ((∑ x ∈ xs.toFinset,(xs.count x)^2) ≤ n*m*d ∧ 512+2048*d ≤ n) ∨
  (∏ x ∈ xs.toFinset,(xs.count x).factorial)*(m.factorial*n.factorial^m) ≤ n.factorial*m.factorial^n)) → countPartitions xs n m ≤ countPartitions xs m n

theorem main : H1 → H2 → OMA.R_mo_295408_R1.H2 := by
  intro sufficient rest n m xs rep hn lt len
  by_cases h : ∃ d : ℕ, 1 ≤ d ∧ (((∀ x, xs.count x ≤ d) ∧ (66+512*d ≤ n ∨ (2 ≤ n ∧ 2*d^4*n ≤ m))) ∨
  ((∑ x ∈ xs.toFinset,(xs.count x)^2) ≤ n*m*d ∧ 512+2048*d ≤ n) ∨
  (∏ x ∈ xs.toFinset,(xs.count x).factorial)*(m.factorial*n.factorial^m) ≤ n.factorial*m.factorial^n)
  · obtain ⟨d,hd,c⟩ := h
    exact sufficient d n m xs hd lt len c
  · exact rest n m xs rep hn lt len (fun d hd c => h ⟨d,hd,c⟩)

end OMA.R_mo_295408_R1_H2_R2
