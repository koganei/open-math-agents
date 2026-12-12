import OMAReductions.R_mo_295408_R1
/-! Uniformly bounded color frequencies in the weak Foulkes question.
Source: https://mathoverflow.net/questions/295408
Credit: @koganei, using the statement by @MBMMurad and parent by @alexbesp18. -/
namespace OMA.R_mo_295408_R1_H2_R2
open OMA.S_mo_295408

def H1 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, ∀ xs : List ℕ,
    xs.length=n*m → (∀ x, xs.count x ≤ d) → countPartitions xs n m ≤ countPartitions xs m n

def H2 : Prop := ∀ d n m : ℕ, ∀ xs : List ℕ, 0 < n → n < m → xs.length=n*m →
    (∀ x, xs.count x ≤ d) → countPartitions xs m n < countPartitions xs n m →
    ∀ L : ℕ, ∃ r ≥ L, ∃ s > r, ∃ ys : List ℕ, ys.length=r*s ∧
      (∀ x, ys.count x ≤ d) ∧ countPartitions ys s r < countPartitions ys r s

theorem main : H1 → H2 → OMA.R_mo_295408_R1.H2 := by
  intro eventual lift n m xs _ hn lt len
  let d := xs.length+1
  have hd : 1 ≤ d := by dsimp [d]; omega
  have cap (x : ℕ) : xs.count x ≤ d := (List.count_le_length ..).trans (Nat.le_succ _)
  obtain ⟨N,hN⟩ := eventual d hd
  by_contra! failure
  obtain ⟨r,lr,s,ls,ys,sz,cy,bad⟩ := lift d n m xs hn lt len cap failure N
  exact (Nat.not_lt_of_ge (hN r lr s ls ys sz cy)) bad

end OMA.R_mo_295408_R1_H2_R2
