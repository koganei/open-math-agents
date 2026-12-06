import OMAStatements.S_mo_224121

/- The source's single iterated word already fails at k = 1. Sudharsan
Rajendiran stated the two universal inequalities. Aiden Sidny (@s1dny,
#199737) refuted the other inequality at k = 15. We adapt the integer
determinant and positive-Gram verification from that proof. -/
open Matrix
open scoped ComplexOrder
namespace OMA.IteratedWord

abbrev M := Matrix (Fin 5) (Fin 5) ℤ
def A : M := diagonal ![19999999800000000000000, 199999998000000000000000000, 399999996000000000000000000, 599999994000000000000000000, 799999992000000000000000000]
def B : M := !![999999990000000000, -30000800080003, 72501200195008, -60000800180007, 17500200045002;
  -30000800080003, 2500000049999999250000, 2499999950000000250000, 2499999950000000250000, 2499999950000000250000;
  72501200195008, 2499999950000000250000, 2500000049999999250000, 2499999950000000250000, 2499999950000000250000;
  -60000800180007, 2499999950000000250000, 2499999950000000250000, 2500000049999999250000, 2499999950000000250000;
  17500200045002, 2499999950000000250000, 2499999950000000250000, 2499999950000000250000, 2500000049999999250000]
def links : M := !![1, -1, 0, 0, 0;
  1, 0, 1, 0, 0;
  1, 0, 0, -1, 0;
  1, 0, 0, 0, 1;
  0, 1, 1, 1, 1]
def weights : Fin 5 → ℤ := ![30000800080003, 72501200195008, 60000800180007, 17500200045002, 2499999950000000250000]
def diagonalPart : Fin 5 → ℤ := ![999819986999499980, 69999198919997, 27498798804992, 39999198819993, 82499798954998]
abbrev f := Int.castRingHom ℂ

lemma positiveDiagonal (d : Fin 5 → ℤ) (h : ∀ i, 0 < d i) :
    (f.mapMatrix (diagonal d)).PosDef := by
  change ((diagonal d).map f).PosDef
  rw [Matrix.diagonal_map (by simp)]
  apply PosDef.diagonal
  intro i
  change (0 : ℂ) < (d i : ℂ)
  have hi : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast h i
  exact ⟨by simpa only [Complex.zero_re, Complex.intCast_re] using hi, by simp⟩

lemma posA : (f.mapMatrix A).PosDef := by
  apply positiveDiagonal
  intro i
  fin_cases i <;> decide

lemma posB : (f.mapMatrix B).PosDef := by
  have he : B = diagonal diagonalPart + links.transpose * diagonal weights * links := by decide +kernel
  have hd := positiveDiagonal diagonalPart (by intro i; fin_cases i <;> decide)
  have hw := positiveDiagonal weights (by intro i; fin_cases i <;> decide)
  rw [he,map_add]
  apply hd.add_posSemidef
  change ((links.transpose * diagonal weights * links).map f).PosSemidef
  rw [Matrix.map_mul,Matrix.map_mul]
  have ht : links.transpose.map f = (links.map f)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply,f]
  rw [ht]
  exact hw.posSemidef.conjTranspose_mul_mul_same _

def C := A*B*B*A
def D := B*A*A*B

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8000000 in
lemma witness :
    (A ^ 16 + C*D*D*C + D*C*C*D + B ^ 16).det < (A ^ 8 + B ^ 8).det ^ 2 := by
  simp only [det_succ_row_zero (n := 4), det_succ_row_zero (n := 3), det_fin_three,
    Fin.sum_univ_five, Fin.sum_univ_four, submatrix_apply]
  decide +kernel

end OMA.IteratedWord


open Filter Finset Matrix
open scoped Topology

namespace OMA.WordVariation

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The linear coefficient of the determinant at a diagonal matrix. -/
def linearTerm {R : Type} [CommRing R] (a : I → R) (h : Matrix I I R) : R :=
  ∑ i, (∏ j ∈ univ.erase i, a j) * h i i

lemma moved_away (σ : Equiv.Perm I) (hn : σ ≠ 1) (i : I) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hn
  ext j
  by_cases hj : j=i
  · subst j
    by_contra hh
    have hne : σ i ≠ i := hh
    exact hne (σ.injective (h (σ i) hne))
  · exact h j hj

lemma det_derivative_at_diagonal (M : ℝ → Matrix I I ℝ) (a : I → ℝ)
    (H : Matrix I I ℝ) (hm : M 0 = diagonal a)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (H i j) 0) :
    HasDerivAt (fun t => (M t).det) (linearTerm a H) 0 := by
  classical
  let val (σ : Equiv.Perm I) := ∑ i : I,
    (∏ j ∈ univ.erase i, M 0 (σ j) j) * H (σ i) i
  have hp (σ : Equiv.Perm I) :
      HasDerivAt (fun t => ∏ i : I, M t (σ i) i) (val σ) 0 := by
    simpa [val,smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => hd (σ i) i))
  have hz (σ : Equiv.Perm I) (hn : σ ≠ 1) : val σ = 0 := by
    apply sum_eq_zero
    intro i _
    obtain ⟨j,hji,hj⟩ := moved_away σ hn i
    have hh : (∏ j ∈ univ.erase i, M 0 (σ j) j) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ j⟩) (by simp [hm,hj])
    rw [hh,zero_mul]
  have he : val (1 : Equiv.Perm I) = linearTerm a H := by simp [val,linearTerm,hm]
  let sign := fun σ : Equiv.Perm I => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)
  have hs (σ : Equiv.Perm I) :
      HasDerivAt (fun t => sign σ * ∏ i : I, M t (σ i) i) (sign σ * val σ) 0 :=
    (hp σ).const_mul _
  have hall := HasDerivAt.fun_sum (u:=univ) (fun σ _ => hs σ)
  have hsum : ∑ σ : Equiv.Perm I, sign σ * val σ = linearTerm a H := by
    rw [sum_eq_single 1]
    · simp [sign,he]
    · intro σ _ hn
      rw [hz σ hn,mul_zero]
    · simp
  rw [hsum] at hall
  simpa only [det_apply',sign] using hall

/-- A positive derivative of a determinant gap at an equality point gives
strict violations for every sufficiently small positive mixing parameter. -/
lemma positive_to_right {g : ℝ → ℝ} {a : ℝ} (h : HasDerivAt g a 0)
    (hz : g 0 = 0) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hpos => ne_of_gt hpos))
  filter_upwards [hs.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with t ht hpos
  change 0 < t at hpos
  simpa [slope_def_field,hz,div_pos_iff_of_pos_right hpos] using ht

end OMA.WordVariation
namespace OMA.WordVariation

open Matrix Finset Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def slopeGap {R : Type} [CommRing R] (a : I → R) (P E : Matrix I I R) : R :=
  2 * (∏ i, a i) * linearTerm a P - linearTerm (fun i => a i ^ 2) E

def gap (a : I → ℝ) (P E Q : Matrix I I ℝ) (x : ℝ) : ℝ :=
  (diagonal a + x • P).det ^ 2 -
    (diagonal (fun i => a i ^ 2) + x • E + x^2 • Q).det

lemma gap_derivative (a : I → ℝ) (P E Q : Matrix I I ℝ) :
    HasDerivAt (gap a P E Q) (slopeGap a P E) 0 := by
  have h (i j : I) : HasDerivAt (fun t : ℝ => (diagonal a + t • P) i j) (P i j) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (diagonal a i j)).fun_add ((hasDerivAt_id (0:ℝ)).mul_const (P i j))
  have h1 := det_derivative_at_diagonal (fun t : ℝ => diagonal a + t • P) a P (by simp) h
  have h (i j : I) : HasDerivAt
      (fun t : ℝ => (diagonal (fun j => a j^2) + t • E + t^2 • Q) i j) (E i j) 0 := by
    simpa using (((hasDerivAt_const (0:ℝ) (diagonal (fun j => a j^2) i j)).fun_add
      ((hasDerivAt_id (0:ℝ)).mul_const (E i j))).fun_add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (Q i j)))
  have h2 := det_derivative_at_diagonal
    (fun t : ℝ => diagonal (fun j => a j^2) + t • E + t^2 • Q)
    (fun j => a j^2) E (by simp) h
  unfold gap slopeGap
  convert! (h1.fun_pow 2).fun_sub h2 using 1
  simp [Matrix.det_diagonal]

lemma violation_of_positive_variation (a : I → ℝ) (P E Q : Matrix I I ℝ) (h : 0 < slopeGap a P E) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < gap a P E Q x := by
  apply positive_to_right (gap_derivative a P E Q) _ h
  simp [gap, Matrix.det_diagonal, Finset.prod_pow]

lemma cast_slopeGap (a : I → ℤ) (P E : Matrix I I ℤ) :
    ((slopeGap a P E : ℤ) : ℝ) = slopeGap (fun i => (a i : ℝ))
      (P.map (Int.castRingHom ℝ)) (E.map (Int.castRingHom ℝ)) := by
  simp [slopeGap,linearTerm,Int.cast_sum,Int.cast_prod]

end OMA.WordVariation

namespace OMA.IteratedWord

open Filter OMA.WordVariation
open scoped Topology

def diagEight (i : Fin 5) : ℤ := (A i i)^8

set_option maxRecDepth 120000 in
lemma slope_certificate :
    0 < slopeGap diagEight (B^8) (C*D*D*C+D*C*C*D) := by decide +kernel

/-- For the displayed matrices, the counterexample persists under every
sufficiently small positive scale of B, with x the eighth power of the scale. -/
lemma small_scales :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < gap (fun i => (diagEight i : ℝ))
      ((B^8).map (Int.castRingHom ℝ)) ((C*D*D*C+D*C*C*D).map (Int.castRingHom ℝ))
      ((B^16).map (Int.castRingHom ℝ)) x := by
  apply violation_of_positive_variation
  rw [← cast_slopeGap]
  exact_mod_cast slope_certificate

end OMA.IteratedWord


open OMA.IteratedWord in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224121.main) := by
  intro h
  have ht := (h 5 (f.mapMatrix A) (f.mapMatrix B) posA posB 1 (by decide)).2
  simp only [pow_one, ← map_pow, ← map_mul, ← map_add, ← RingHom.map_det] at ht
  change (↑((A^8+B^8).det ^ 2) : ℂ).re ≤
    (↑((A^16+C*D*D*C+D*C*C*D+B^16).det) : ℂ).re at ht
  rw [Complex.intCast_re,Complex.intCast_re,Int.cast_le] at ht
  exact (not_le_of_gt witness) ht
