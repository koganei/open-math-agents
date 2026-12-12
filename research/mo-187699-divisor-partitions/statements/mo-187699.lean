import Mathlib

/-! Partitions into divisors, with an exact enumeration and an asymptotic product.
Source: https://mathoverflow.net/questions/187699
Prior work: Bowman, Erdős, Odlyzko and the Monthly editors (1992), OEIS A018818.
Proposed replacement for the prime-only statement by @Genbox. Formalization and proof by @koganei.
-/
namespace OMA.S_mo_187699
open Finset Filter
open scoped Topology
noncomputable section

def tau (n : ℕ) := n.divisors.card

def number (n : ℕ) := (Nat.Partition.restricted n (· ∣ n)).card

def inner (n : ℕ) := (n.divisors.erase 1).erase n

def ways : List ℕ → ℕ → ℕ
  | [],_ => 1
  | d::ds,m => ∑ i ∈ range (m/d+1),ways ds (m-d*i)

def rank (n : ℕ) := (inner n).card

def core (n : ℕ) := number n-1

noncomputable def excess (n : ℕ) := Real.log (core n)+Real.log (rank n).factorial-(rank n:ℝ)/2*Real.log n

/-- Sum over the possible multiplicities of a selected set of denominations. -/
def survey : List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [],_,f => f 0
  | d::ds,N,f => ∑ i ∈ range (N/d+1),survey ds N (fun a => f (d*i+a))

def unit (ls : List ℕ) (N : ℕ) : ℝ := (ls.length.factorial:ℝ)*ls.prod/(N:ℝ)^ls.length

def manyDivisors : Filter ℕ := comap tau atTop

def factor (a : ℝ) := 1/(1-Real.exp (-a))

def modelProduct (ws : List ℕ) (t : ℝ) := (ws.map (fun (d : ℕ) => factor (t*d))).prod

/-- The proposed main term uses all divisors strictly between one and n. -/
def mainTerm (n : ℕ) : ℝ :=
  (rank n:ℝ)^rank n/(rank n).factorial*
    modelProduct (inner n).toList ((rank n:ℝ)/n)

def shape (k N a : ℕ) : ℝ := if a ≤ N then (1-(a:ℝ)/N)^k else 0

def window (n : ℕ) := Nat.log 2 n+1

def budget (n : ℕ) := 2^(tau n)*((tau n)+1)^2

def coarse (n : ℕ) := (inner n).filter (fun d => n<window n*d)

def fine (n : ℕ) := (inner n).filter (fun d => ¬n<window n*d)

def mixedTerm (n : ℕ) :=
  1+survey (coarse n).toList n (shape (fine n).card n)/unit (fine n).toList n

def estimate (n : ℕ) := if (budget n)^2 ≤ window n then mixedTerm n else mainTerm n

/-- Count the actual partitions for every positive integer, bound the logarithmic error
uniformly in the divisor count and identify the asymptotic equivalent when this count grows. -/
theorem main :
    number 1 = 1 ∧
    (∀ n : ℕ, 1<n → number n=ways (inner n).toList n+1) ∧
    (∀ e : ℝ, 0<e → ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, 1<n →
      0 ≤ excess n ∧ excess n ≤ K*(n.divisors.card:ℝ)^e) ∧
    Tendsto (fun n => (number n:ℝ)/mainTerm n) manyDivisors (𝓝 1) ∧
    Tendsto (fun n => (number n:ℝ)/estimate n) atTop (𝓝 1) := by
  sorry
end
end OMA.S_mo_187699
