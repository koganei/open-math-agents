import Mathlib

/-!
# Deciding whether an integral polytope has integer volume

Source: https://mathoverflow.net/questions/332490
Credit: @koganei

The input is a bounded nonempty polytope in half-space presentation, promised
to have integer vertices. Integer inequalities also encode rational inequalities
by clearing each row's denominators. The dimension varies, coefficients are in
binary, and volume is ordinary Lebesgue measure in the ambient space.

The broader question asks whether some fixed level of the polynomial hierarchy
decides the promise problem. A witness at level zero answers the polynomial-time
question in the source. Positive levels use alternating, polynomially bounded
binary witnesses, beginning with an existential block, followed by a deterministic
polynomial-time verifier. Behavior outside the promise is unrestricted.
-/

namespace OMA.S_mo_332490

open MeasureTheory

structure HInput where
  dim : ℕ
  rows : List ((Fin dim → ℤ) × ℤ)

def carrier (P : HInput) : Set (Fin P.dim → ℝ) :=
  {x | ∀ r ∈ P.rows, ∑ i, (r.1 i : ℝ)*x i ≤ (r.2:ℝ)}

def promised (P : HInput) : Prop :=
  (carrier P).Nonempty ∧ IsCompact (carrier P) ∧
    ∀ x ∈ (carrier P).extremePoints ℝ, ∀ i, ∃ z : ℤ, x i = z

def integerVolume (P : HInput) : Prop :=
  ∃ n : ℕ, volume.real (carrier P) = n

/-- A word prefixed by its length in unary and a separator. -/
def frame (w : List Bool) : List Bool := List.replicate w.length true ++ false :: w

def encodeNat (n : ℕ) := frame n.bits
def encodeInt (n : ℤ) := decide (n<0) :: encodeNat n.natAbs

def encode (P : HInput) : List Bool :=
  encodeNat P.dim ++ encodeNat P.rows.length ++ P.rows.flatMap fun r =>
    (List.ofFn r.1).flatMap encodeInt ++ encodeInt r.2

/-- A finite-alphabet polynomial-time verifier on binary strings. -/
def polyVerifier (V : List Bool → Bool) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun b : Bool => [b]) V,
    ∀ k : M.tm.K, Finite (M.tm.Γ k)

def blocks (V : List Bool → Bool) (bound : ℕ) : ℕ → Bool → List Bool → Prop
  | 0, _, input => V input = true
  | k+1, true, input => ∃ w : List Bool, w.length ≤ bound ∧ blocks V bound k false (input ++ frame w)
  | k+1, false, input => ∀ w : List Bool, w.length ≤ bound → blocks V bound k true (input ++ frame w)

def decidesAtLevel (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool → Bool), polyVerifier V ∧
    ∀ P : HInput, promised P →
      (blocks V (p.eval (encode P).length) k true (frame (encode P)) ↔ integerVolume P)

/-- Is there a polynomial-hierarchy decision procedure for the promised inputs? -/
theorem main : ∃ k : ℕ, decidesAtLevel k := by
  sorry

end OMA.S_mo_332490
