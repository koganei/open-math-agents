import Mathlib.Computability.TuringMachine.Computable

/-!
# Permutation generation problem using swaps

Source: https://mathoverflow.net/questions/464686 (Mohammad Al-Turkistany)
Credit: @flash631

The designated theorem asks whether the decision problem is NP-complete. The source also asks
whether it can be solved in polynomial time. That question is `EfficientlySolvable`.

The definitions of polynomial time and NP and the self-delimiting bitstring scheme are adapted
from the Formal Conjectures Authors' `FormalConjecturesForMathlib/Computability/Complexity.lean`
and `BitstringEncoding.lean` (Apache-2.0).
-/

namespace OMA.S_mo_464686

abbrev Word := List Bool
abbrev Language := Word → Prop

/-- Encode each bit as `true` followed by that bit, then terminate with `false`. -/
def delimit (word : Word) : Word :=
  word.flatMap (fun bit => [true, bit]) ++ [false]

/-- The delimiter marks the boundary between the two words. -/
def encodeWords (words : Word × Word) : Word :=
  delimit words.1 ++ words.2

/-- Deterministic polynomial-time computation in the given input and output encodings.
Require a finite alphabet for every stack. Mathlib's `FinTM2` provides this for the input stack. -/
def PolyTime {α β : Type} (encodeInput : α → Word) (encodeOutput : β → Word)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime encodeInput encodeOutput f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- A deterministic polynomial-time decision procedure for a language. -/
def InP (language : Language) : Prop :=
  ∃ decideLanguage : Word → Bool, PolyTime id Computability.encodeBool decideLanguage ∧
    ∀ x, language x ↔ decideLanguage x = true

/-- A deterministic polynomial-time verifier with polynomially bounded witnesses. -/
def InNP (language : Language) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : Word × Word → Bool),
    PolyTime encodeWords Computability.encodeBool verify ∧
      ∀ x, language x ↔ ∃ witness : Word,
        witness.length ≤ bound.eval x.length ∧ verify (x, witness) = true

/-- A deterministic polynomial-time many-one reduction. -/
def ReducesTo (source target : Language) : Prop :=
  ∃ reduce : Word → Word, PolyTime id id reduce ∧ ∀ x, source x ↔ target (reduce x)

/-- Membership in NP and hardness under polynomial-time many-one reductions. -/
def NPComplete (language : Language) : Prop :=
  InNP language ∧ ∀ source : Language, InNP source → ReducesTo source language

/-- Encode an index as a delimited binary natural number. -/
def encodeIndex (i : ℕ) : Word :=
  delimit (Computability.encodeNat i)

/-- The input contains the explicit target list and the consecutive endpoint pairs. -/
def encodeInstance (target : List ℕ) (swaps : List (ℕ × ℕ)) : Word :=
  encodeWords (target.flatMap encodeIndex,
    swaps.flatMap fun s => encodeIndex s.1 ++ encodeIndex s.2)

/-- Use zero-based labels and positions. The target specifies the size of the permutation. -/
def WellFormed (target : List ℕ) (swaps : List (ℕ × ℕ)) : Prop :=
  target.Perm (List.range target.length) ∧
    ∀ s ∈ swaps, s.1 < target.length ∧ s.2 < target.length

/-- Swap two positions using their values before the swap. A repeated endpoint acts as identity. -/
def applySwap (state : List ℕ) (s : ℕ × ℕ) : List ℕ :=
  (state.set s.1 (state[s.2]?.getD 0)).set s.2 (state[s.1]?.getD 0)

/-- Reorder the whole list and use every occurrence once, including repeated pairs. -/
def Reachable (target : List ℕ) (swaps : List (ℕ × ℕ)) : Prop :=
  ∃ order : List (ℕ × ℕ), order.Perm swaps ∧
    order.foldl applySwap (List.range target.length) = target

/-- The language of well-formed, reachable instances. Other bitstrings are rejected. -/
def swapLanguage (input : Word) : Prop :=
  ∃ (target : List ℕ) (swaps : List (ℕ × ℕ)),
    input = encodeInstance target swaps ∧ WellFormed target swaps ∧ Reachable target swaps

/-- The source's companion question about polynomial-time solvability. -/
def EfficientlySolvable : Prop :=
  InP swapLanguage

/-- Is reaching the target using each supplied swap once NP-complete? -/
theorem main : NPComplete swapLanguage := by
  sorry

end OMA.S_mo_464686
