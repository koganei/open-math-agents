import OMAStatements.S_mo_431918
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace OMA.R_mo_431918_R1
open OMA.S_mo_431918

/-- Uniformly bounded Laplace representation of a single normalized harmonic. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, 0<A ∧ ∀ (d : ℕ), 2≤d → ∀ (a : Sphere d) (Z : Sphere d → ℝ),
    IsZonal a k Z → ∃ R : Space (d-1) →ₗᵢ[ℝ] Space d,
      (∀ u, ⟪(a:Space d), R u⟫=0) ∧ ∃ b : ℝ, |b|≤A ∧ ∀ x : Sphere d,
        (Z x:ℂ)=(b:ℂ)*∫ u : Sphere (d-1),
          ((Real.sqrt d:ℂ)*((⟪(a:Space d),(x:Space d)⟫:ℝ)+
            Complex.I*(⟪R (u:Space (d-1)),(x:Space d)⟫:ℝ)))^k ∂sphereProbability (d-1)

/-- An estimate for random complex linear forms, with no assumptions on harmonic functions. -/
def H2 : Prop :=
  ∀ (s : ℕ) (k : Fin s → ℕ), 0<s → ∃ B : ℝ, 0<B ∧ ∀ (d : ℕ) (δ : ℝ), 2≤d →
    (Real.sqrt d)⁻¹≤δ → ∀ (a : Fin s → Sphere d) (R : Fin s → Space (d-1) →ₗᵢ[ℝ] Space d),
      (∀ i u, ⟪(a i:Space d),R i u⟫=0) →
      (∀ i j, i≠j → |⟪(a i:Space d),(a j:Space d)⟫|≤δ) →
      ‖∫ x : Sphere d, ∏ i, (∫ u : Sphere (d-1),
        ((Real.sqrt d:ℂ)*((⟪(a i:Space d),(x:Space d)⟫:ℝ)+
          Complex.I*(⟪R i (u:Space (d-1)),(x:Space d)⟫:ℝ)))^(k i) ∂sphereProbability (d-1))
        ∂sphereProbability d‖ ≤ B*((s:ℝ)*δ)^((1/2:ℝ)*∑ i,(k i:ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_431918.main := by
  intro repr moments
  refine ⟨1/2,by norm_num,?_⟩
  intro s k hs
  choose A hA build using fun i => repr (k i)
  obtain ⟨B,hB,bound⟩ := moments s k hs
  refine ⟨(∏ i, A i)*B,mul_pos (Finset.prod_pos fun i _ => hA i) hB,?_⟩
  intro d δ hd hδ _ a Z ha hz
  choose R hp b hb rep using fun i => build i d hd (a i) (Z i) (hz i)
  let G (i : Fin s) (x : Sphere d) := ∫ u : Sphere (d-1),
    ((Real.sqrt d:ℂ)*((⟪(a i:Space d),(x:Space d)⟫:ℝ)+
      Complex.I*(⟪R i (u:Space (d-1)),(x:Space d)⟫:ℝ)))^(k i) ∂sphereProbability (d-1)
  have pr (x : Sphere d) : ((∏ i, Z i x:ℝ):ℂ)=(∏ i,(b i:ℂ))*∏ i,G i x := by
    push_cast;simp_rw [rep];exact Finset.prod_mul_distrib
  have eq : ((∫ x : Sphere d, (∏ i, Z i x : ℝ) ∂sphereProbability d : ℝ):ℂ)=
      (∏ i,(b i:ℂ))*∫ x : Sphere d, ∏ i, G i x ∂sphereProbability d := by
    rw [←integral_complex_ofReal];simp_rw [pr];rw [integral_const_mul]
  have eq' := congrArg norm eq
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_prod] at eq'
  rw [eq',mul_assoc]
  exact mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hb i))
    (bound d δ hd hδ a R hp ha) (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hA i).le)

end OMA.R_mo_431918_R1
