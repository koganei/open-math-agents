import Mathlib

/-!
# The affine point count in MathOverflow 447507

Independent companion to the question in the author's fixed-dimension regime.
The project statement by @Genbox concerns dimension one over the field of seven
elements. This file and proof are for an isolated project-checker replay.

Source: https://mathoverflow.net/questions/447507
Formalization: @koganei, using Codex.
-/
namespace OMA.S_mo_447507
open Finset
noncomputable def N (p s : ℕ) [Fact p.Prime] (u : ZMod p) : ℕ := by
  classical exact (univ.filter (fun x : Fin s → ZMod p =>
    (∏ i, (1-x i))*(1-(∏ i,x i))=u*(∏ i,x i))).card
noncomputable def K {p : ℕ} [Fact p.Prime] (d : ℕ) (a : (ZMod p)ˣ) : ℂ := by
  classical exact ∑ z : Fin d → (ZMod p)ˣ, if ∏ i,z i=a then
    ZMod.stdAddChar (∑ i, ((z i):ZMod p)) else 0
noncomputable def R (p s : ℕ) : ℝ :=
  (p:ℝ)^s-2*(p-1)^s+(p-2)^s+((p-2)^(s+1)-(-1)^(s+1)/p^(s+1))/(p-1)^2
noncomputable def center (p s : ℕ) : ℝ :=
  (p:ℝ)^s-2*(p-1)^s+(p-2)^s+(p-2)^(s+1)/(p-1)^2
noncomputable def quartic {p : ℕ} (u x : ZMod p) :=
  (x^2-u*x-1)^2-4*(x*(1-x))*(1-x)

/-- Exact point-count and variance identities, an unconditional bound for
large dimension, and the complete one-variable and exceptional two-variable counts. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (u : (ZMod p)ˣ),
    (p:ℂ)^(s+1)*((N p s (u:ZMod p):ℂ)-(R p s:ℂ)) =
      (∑ t : (ZMod p)ˣ,K (s+1) t*K (s+1) ((-u)*t)*star (K (s+1) t)) ∧
    |(N p s (u:ZMod p):ℝ)-center p s|≤(Real.sqrt p)^(s+1) ∧
    (5≤ s → |(N p s (u:ZMod p):ℝ)-(p:ℝ)^(s-1)| ≤
      ((s:ℝ)^2+2*((s:ℝ)+1)+1)*(p:ℝ)^(s-2)) ∧
    (((p:ℝ)-1)*((p:ℝ)^(s+1))^2 *
       (∑ v : (ZMod p)ˣ, ((N p s (v:ZMod p):ℝ)-R p s)^2) =
      ((p:ℝ)-1)*p^(s+1)*(∑ t : (ZMod p)ˣ, ‖K (s+1) t‖^4) -
        (p^(s+1)-1)*(∑ t : (ZMod p)ˣ, ‖K (s+1) t‖^2)^2) ∧
    (p≠2 → (N p 1 (u:ZMod p):ℤ)=quadraticChar (ZMod p) ((u:ZMod p)*(u+4))+1) ∧
    (p≠2 → (N p 2 (u:ZMod p):ℤ)=(p:ℤ)-2+
       ∑ x : ZMod p,quadraticChar (ZMod p) (quartic (u:ZMod p) x)) ∧
    (p≠2 → (u:ZMod p)^2+27=0 → (N p 2 (u:ZMod p):ℤ)=(p:ℤ)-4) ∧
    (((p:ℂ)-1)*(∑ v : (ZMod p)ˣ,(N p s (v:ZMod p):ℂ)) =
      ((p:ℂ)-1)^2*((p:ℂ)^s-2*(p-1)^s+(p-2)^s) +
      ((p:ℂ)-2)^(s+1)+((p:ℂ)-2)*(-1)^(s+1)) := by
  sorry
end OMA.S_mo_447507
