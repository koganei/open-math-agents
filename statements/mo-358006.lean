import Mathlib

/-!
# Generalized shifted Mellin transform of the Chebyshev function

Source: https://mathoverflow.net/questions/358006
Credit: @koganei. The root Dirichlet series, the k=1 evaluation, the finite-shift
expansion and the presence of poles at k=0 were described by @nickpon
in Left to Solve note 757710.

Let D be the negative logarithmic derivative of the Riemann zeta function.
The initial domain is Re(s)>max(1,k). For k different from 1 the formula
gives a meromorphic continuation and, on every indicated half-plane, an
explicit finite sum of shifts of D and a holomorphic remainder. The
remainder is a convergent series in the proof. A finite closed form for
general k is left open. At k=1 the exact value is 2^s D(s). At k=0 the
remainder F-D has a simple pole at every negative integer -L with L ≥ 3.
The punctured limit records the coefficient of (s+L)⁻¹ there.
-/

open Set Filter Topology Complex MeasureTheory Polynomial
namespace OMA.S_mo_358006

noncomputable def F (k : ℝ) (s : ℂ) :=
  s*∫ x : ℝ in Ioi 1, (Chebyshev.psi (x+x^k):ℂ)*(x:ℂ)^(-s-1)
noncomputable def D (s : ℂ) := -logDeriv riemannZeta s
noncomputable def a (k : ℝ) := max 1 k
noncomputable def b (k : ℝ) := min 1 k
noncomputable def d (k : ℝ) := 1-b k/a k

/-- c_j(v) = (v/j) binom(v+jd-1,j-1) for positive j, in rising-factorial form. -/
noncomputable def coeff (δ : ℝ) (n : ℕ) (v : ℂ) : ℂ :=
  match n with
  | 0 => 1
  | j+1 => v*(ascPochhammer ℂ j).eval (v+(j+1:ℕ)*δ-j)/((j+1).factorial:ℂ)
noncomputable def finitePart (k : ℝ) (N : ℕ) (s : ℂ) :=
  ∑ j ∈ Finset.range N, coeff (d k) j (s/a k) * D (s/a k+j*d k)
def poleCoefficient (f : ℂ→ℂ) (x r : ℂ) := Tendsto (fun s => (s-x)*f s) (𝓝[≠] x) (𝓝 r)
noncomputable def residue (L : ℕ) : ℂ :=
  (-1:ℂ)^L*(1-(2:ℂ)^L/2)+(1+(-1:ℂ)^L)/2

theorem main :
    (∀ s : ℂ, 1<s.re → F 1 s=(2:ℂ)^s * D s) ∧
    (∀ k : ℝ, k≠1 → ∃ M : ℂ→ℂ, Meromorphic M ∧
      (∀ s : ℂ, a k<s.re → M s=F k s) ∧
      (∀ N : ℕ, 0<N → ∀ s : ℂ, 1<(s/(a k)).re+N*d k →
        AnalyticAt ℂ (fun t => M t-finitePart k N t) s) ∧
      poleCoefficient (fun s => M s-D (s/a k)) (b k) (b k)) ∧
    (∃ R : ℂ→ℂ, Meromorphic R ∧ (∀ s : ℂ, 1<s.re → R s=F 0 s-D s) ∧
      (∀ L : ℕ, 0<L → poleCoefficient R (-(L:ℂ)) (residue L)) ∧
      (∀ L : ℕ, 3≤L → residue L ≠ 0)) ∧
    ¬∃ E : ℂ→ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 1<s.re → E s=F 0 s-D s := by
  sorry

end OMA.S_mo_358006
