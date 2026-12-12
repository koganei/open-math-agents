import OMAReductions.R_mo_295408_R1_H2_R1

/-! A factorial test on the color frequencies of the original multiset.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei, using the statement by @MBMMurad and the first reduction by @alexbesp18. -/
namespace OMA.R_mo_295408_R1_H2_R1_H2_R1
open OMA.S_mo_295408

def H1 : Prop := ∀ (k b : ℕ) (xs : List ℕ), 0 < b → xs.length=k*b →
    countPartitions xs k b * (k.factorial*b.factorial^k) ≤ xs.length.factorial ∧
    xs.length.factorial ≤ countPartitions xs k b * (k.factorial*b.factorial^k) *
      ∏ x ∈ xs.toFinset, (xs.count x).factorial

def H2 : Prop := ∀ (n m : ℕ) (xs : List ℕ), 0 < n → n < m → xs.length=n*m →
    (∃ x, 2 < xs.count x) →
    n.factorial*m.factorial^n < (∏ x ∈ xs.toFinset, (xs.count x).factorial)*(m.factorial*n.factorial^m) →
    countPartitions xs n m ≤ countPartitions xs m n

theorem main : H1 → H2 → OMA.R_mo_295408_R1_H2_R1.H2 := by
  intro sandwich residual n m xs hn lt len repeats
  let D := ∏ x ∈ xs.toFinset, (xs.count x).factorial
  by_cases test : D*(m.factorial*n.factorial^m) ≤ n.factorial*m.factorial^n
  · have up := (sandwich n m xs (by omega) len).1
    have lo := (sandwich m n xs hn (by simpa [Nat.mul_comm] using len)).2
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n.factorial*m.factorial^n by positivity)
    apply (up.trans lo).trans
    calc
      _ = countPartitions xs m n * (D*(m.factorial*n.factorial^m)) := by dsimp only [D]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ test
  · exact residual n m xs hn lt len repeats (Nat.lt_of_not_ge test)

end OMA.R_mo_295408_R1_H2_R1_H2_R1
