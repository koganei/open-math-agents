import OMAStatements.S_mo_487157

/-!
# Congruent tiles in a prime square via directed coordinate profiles

Source: https://mathoverflow.net/questions/487157
Credit: @koganei

A tile at the southwest corner has four polynomials V giving its column and
row counts in both directions. Every orientation permutes these profiles.
In a tiling, M(X)V(X) is the constant vector with entry p Φ_p(X) X^p.
Here M sums the placement permutations weighted by the shifts of the
corresponding profiles. A factor X^p clears negative exponents.

For a nonbar the forward column profile is divisible by neither p nor Φ_p.
The adjugate identity therefore gives p² ∣ det M(1). On even and odd
functions of the directed axes this determinant factors as the product of
p, the difference in counts of swapped and unswapped placements, and
the determinant of the sum of the signed linear parts. The last factor
must vanish modulo p, after ruling out unmixed placements on two profiles.

This handles all four rotations for p ≡ 3 mod 4. More generally a nonbar
tiling must contain two copies related by a half-turn, and must mix axes
and diagonals. Moreover, the four directed row and column profiles admit
no pairwise relation U Vᵢ = W Vⱼ with p not dividing U(1). This follows by
replacing a row of the polynomial system by the proposed relation.
In particular, no one profile can be a translate of another. This rules
out palindromic row or column counts and congruent row and column counts
in either order. This standalone companion derives explicit symmetry and orientation corollaries.

The polynomial method builds on Vamshi Jandhyala, Prime squares and
half-turns, https://vamshij.com/research/prime-squares-half-turns/
and LTS notes #478583, #608094 and #906307 on restricted orientations.
The spanning argument from R1 is credited at its use.
-/

namespace OMA.R_mo_487157_R3

open OMA.S_mo_487157 Polynomial Matrix

/-- One coordinate of the adjugate equation. The content and the cyclotomic
factor of the board profile each force one factor of p in D(1). -/
lemma profile_divisibility {p : ℕ} (hp : p.Prime) (A D E : ℤ[X])
    (h : D * A = p * cyclotomic p ℤ * E)
    (ha : ¬ C (p : ℤ) ∣ A) (hs : A.natDegree < p - 1) : (p : ℤ)^2 ∣ D.eval 1 := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  have pc : Prime (C (p : ℤ)) := prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr (by simpa))
  have pd : C (p : ℤ) ∣ D * A := by
    rw [h, map_natCast, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨G, hg⟩ := (pc.dvd_or_dvd pd).resolve_right ha
  rw [hg, mul_assoc, mul_assoc (p : ℤ[X]), ← map_natCast (C : ℤ →+* ℤ[X]) p] at h
  have h' := mul_left_cancel₀ pc.ne_zero h
  have hA : A ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have nc : ¬ cyclotomic p ℤ ∣ A := by
    intro hdiv
    have hh := natDegree_le_of_dvd hdiv hA
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at hh
    exact hs.not_ge hh
  have pd' : cyclotomic p ℤ ∣ G * A := h'.symm ▸ dvd_mul_right _ E
  obtain ⟨W, hW⟩ :=
    ((cyclotomic.irreducible hp.pos).prime.dvd_or_dvd pd').resolve_right nc
  refine ⟨W.eval 1, ?_⟩
  rw [hg, hW, eval_mul, eval_C, eval_mul, eval_one_cyclotomic_prime]
  ring

theorem orientation_matrix {p : ℕ} (hp : p.Prime)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X]) (V : Fin n → ℤ[X]) (r : Fin n)
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V r) (hs : (V r).natDegree < p - 1) :
    (p : ℤ)^2 ∣ ((evalRingHom (1 : ℤ)).mapMatrix M).det := by
  rw [← RingHom.map_det]
  have h := congrArg (fun v => M.adjugate *ᵥ v) hm
  change M.adjugate *ᵥ (M *ᵥ V) = _ at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
  apply profile_divisibility hp (V r) M.det ((∑ j, M.adjugate r j) * X ^ p) _ ha hs
  have hr : M.det * V r = ∑ j, M.adjugate r j * ((p : ℤ[X]) * cyclotomic p ℤ * X ^ p) :=
    congrFun h r
  rw [hr, ← Finset.sum_mul]
  ring

/- The directed axes are ordered +x, -x, +y, -y. The factorisation
corresponds to functions constant on opposite pairs and functions odd on them. -/
set_option maxHeartbeats 1000000 in
lemma axis_det (a b c d e f g h : ℤ) :
    (!![a,b,c,d; b,a,d,c; e,f,g,h; f,e,h,g] : Matrix (Fin 4) (Fin 4) ℤ).det =
      ((a+b)*(g+h) - (c+d)*(e+f)) * ((a-b)*(g-h) - (c-d)*(e-f)) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  change (-1)^0 * a * (a*g*g - a*h*h - d*f*g + d*h*e + c*f*h - c*g*e) +
    (-1)^1 * b * (b*g*g - b*h*h - d*e*g + d*h*f + c*e*h - c*g*f) +
    (-1)^2 * c * (b*f*g - b*h*e - a*e*g + a*h*f + c*e*e - c*f*f) +
    (-1)^3 * d * (b*f*h - b*g*e - a*e*h + a*g*f + d*e*e - d*f*f) = _
  ring

lemma board_profiles (p : ℕ) (hp : p.Prime) (t : Fin p → Finset Cell)
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (hb : ∀ z : Cell, (∃ i, z ∈ t i) ↔
        0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) :
    let q := fun z : Cell => ![z.1,(p:ℤ)-1-z.1,z.2,(p:ℤ)-1-z.2]
    ∀ r : Fin 4, (∑ i, ∑ z ∈ t i, (X : ℤ[X]) ^ (q z r).toNat) =
      (p : ℤ[X]) * cyclotomic p ℤ := by
  intro q r
  let _ : Fact p.Prime := ⟨hp⟩
  let I := Finset.range p
  let f : ℕ × ℕ → Cell := fun z => ((z.1:ℤ),(z.2:ℤ))
  have fi : Function.Injective f := by
    intro x y h
    simpa [f, Prod.ext_iff] using h
  have uni : Finset.univ.biUnion t = (I ×ˢ I).image f := by
    ext z
    rw [Finset.mem_biUnion, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, hb, Finset.mem_product, I, Finset.mem_range]
    constructor
    · intro h
      refine ⟨(z.1.toNat,z.2.toNat), ?_, ?_⟩
      · dsimp; omega
      · ext <;> simp [f] <;> omega
    · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      dsimp [f] at *
      omega
  have disj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint t :=
    fun i _ j _ hij => hd i j hij
  rw [← Finset.sum_biUnion disj, uni, Finset.sum_image fi.injOn,
    Finset.sum_product, cyclotomic_prime]
  have mirror : (∑ i ∈ I, (X : ℤ[X]) ^ (p - 1 - i)) = ∑ i ∈ I, X ^ i :=
    Finset.sum_range_reflect (fun i => (X : ℤ[X]) ^ i) p
  have rev (i : ℕ) : ((p:ℤ)-1-i).toNat = p - 1 - i := by omega
  fin_cases r
  · rw [Finset.sum_comm]
    simp [q, f, I]
  · rw [Finset.sum_comm]
    change (∑ _ ∈ I, ∑ x ∈ I, (X : ℤ[X]) ^ ((p:ℤ)-1-x).toNat) = _
    simp_rw [rev, mirror]
    simp [I]
  · simp [q, f, I]
  · change (∑ _ ∈ I, ∑ y ∈ I, (X : ℤ[X]) ^ ((p:ℤ)-1-y).toNat) = _
    simp_rw [rev, mirror]
    simp [I]

lemma moved_profile (p : ℕ) (s t : Finset Cell)
    (f : Cell → Cell) (h : t = s.image f) (hc : t.card = s.card)
    (a b : Cell → ℤ) (d : ℤ)
    (hb : ∀ z ∈ s, 0 ≤ b z ∧ b z < p)
    (ha : ∀ z ∈ t, 0 ≤ a z) (shift : ∀ z ∈ s, a (f z) = d + b z) :
    (X : ℤ[X]) ^ (p + d).toNat * (∑ z ∈ s, X ^ (b z).toNat) =
      (∑ z ∈ t, X ^ (a z).toNat) * X ^ p := by
  have hinj : Set.InjOn f s := Finset.card_image_iff.mp (h ▸ hc)
  rw [h, Finset.sum_image hinj, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← pow_add, ← pow_add]
  have := ha (f z) (h.symm ▸ Finset.mem_image_of_mem f hz)
  have := hb z hz
  have := shift z hz
  congr 1
  omega

/-- Matrix entries enumerate shifts of directed profiles. Clearing the
negative shifts by X^p is harmless, since evaluation at one ignores it. -/
lemma motion_matrix {p : ℕ} (t : Fin p → Finset Cell) (s : Finset Cell)
    (q : Cell → Fin 4 → ℤ) (f : Fin p → Cell → Cell)
    (u : Fin p → Fin 4 → Fin 4) (d : Fin p → Fin 4 → ℤ)
    (h : ∀ i, t i = s.image (f i)) (hc : ∀ i, (t i).card = s.card)
    (hs : ∀ z ∈ s, ∀ j, 0 ≤ q z j ∧ q z j < p)
    (ht : ∀ i, ∀ z ∈ t i, ∀ r, 0 ≤ q z r)
    (shift : ∀ i z r, q (f i z) r = d i r + q z (u i r))
    (board : ∀ r, (∑ i, ∑ z ∈ t i, (X : ℤ[X]) ^ (q z r).toNat) =
      (p : ℤ[X]) * cyclotomic p ℤ) :
    let V := fun j => ∑ z ∈ s, (X : ℤ[X]) ^ (q z j).toNat
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ[X],
      M *ᵥ V = (fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p) ∧
      (∀ r j, (M r j).eval 1 = ∑ i, if u i r = j then 1 else 0) ∧
      (∀ r j, (∀ i, u i r ≠ j) → M r j = 0) := by
  intro V
  let M : Matrix (Fin 4) (Fin 4) ℤ[X] := Matrix.of fun r j =>
    ∑ i, if u i r = j then (X : ℤ[X]) ^ (p + d i r).toNat else 0
  refine ⟨M, ?_, ?_, ?_⟩
  · funext r
    change (∑ j, (∑ i, if u i r = j then (X : ℤ[X]) ^ (p + d i r).toNat else 0) * V j) = _
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, ← board r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin 4))]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact moved_profile p s (t i) (f i) (h i) (hc i)
      (fun z => q z r) (fun z => q z (u i r)) (d i r)
      (fun z hz => hs z hz _) (fun z hz => ht i z hz r) (fun z _ => shift i z r)
  · intro r j
    simp only [M, of_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  · intro r j hj
    simp [M, hj]

lemma no_single_profile {p : ℕ} (hp : p.Prime)
    (M : Matrix (Fin 4) (Fin 4) ℤ[X]) (V : Fin 4 → ℤ[X])
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1)
    (h0 : (M 0 0).eval 1 = p)
    (h1 : M 0 1 = 0) (h2 : M 0 2 = 0) (h3 : M 0 3 = 0) : False := by
  have hh : M 0 0 * V 0 = (p : ℤ[X]) * cyclotomic p ℤ * X ^ p := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3] using congrFun hm 0
  have dv := profile_divisibility hp _ _ _ hh ha hs
  rw [h0, ← Nat.cast_pow, Int.natCast_dvd_natCast] at dv
  have := Nat.le_of_dvd hp.pos dv
  nlinarith [hp.two_le]

lemma no_parallel_profiles {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (M : Matrix (Fin 4) (Fin 4) ℤ[X]) (V : Fin 4 → ℤ[X])
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0)
    {a b : ℤ} (h00 : (M 0 0).eval 1 = a) (h01 : (M 0 1).eval 1 = b)
    (h10 : (M 1 0).eval 1 = b) (h11 : (M 1 1).eval 1 = a)
    (hab : a + b = p) (ha0 : 0 < a) (hb0 : 0 < b) : False := by
  let N : Matrix (Fin 2) (Fin 2) ℤ[X] := !![M 0 0, M 0 1; M 1 0, M 1 1]
  let W := ![V 0, V 1]
  have hn : N *ᵥ W = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p := by
    funext i
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change M 0 0 * V 0 + M 0 1 * V 1 = _
      simpa [mulVec, dotProduct, Fin.sum_univ_four, h02, h03] using congrFun hm 0
    · change M 1 0 * V 0 + M 1 1 * V 1 = _
      simpa [mulVec, dotProduct, Fin.sum_univ_four, h12, h13] using congrFun hm 1
  have dv := orientation_matrix hp N W 0 hn ha hs
  rw [det_fin_two] at dv
  change (p : ℤ)^2 ∣ (M 0 0).eval 1 * (M 1 1).eval 1 - (M 0 1).eval 1 * (M 1 0).eval 1 at dv
  rw [h00,h11,h01,h10,show a*a-b*b=(p:ℤ)*(a-b) by rw [← hab]; ring, sq] at dv
  have diff := Int.dvd_of_mul_dvd_mul_left (by omega) dv
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs diff (by omega)
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := odd
  omega

lemma orientation_obstruction {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {a b c d e f g h : ℤ} (hs : a+b+c+d=p) (h₂ : e+f+g+h=p) (hm : a+b=g+h)
    (ht : 0 < a+b) (hu : a+b < p)
    (hd : (p : ℤ)^2 ∣ ((a+b)*(g+h)-(c+d)*(e+f))*((a-b)*(g-h)-(c-d)*(e-f))) :
    (p : ℤ) ∣ (a-b)*(g-h)-(c-d)*(e-f) := by
  have id : (a+b)*(g+h)-(c+d)*(e+f) = (p:ℤ)*(a+b-(c+d)) := by
    rw [← hm, show e+f=c+d by omega, ← hs]
    ring
  rw [id, sq, mul_assoc] at hd
  have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  apply (pp.dvd_or_dvd (Int.dvd_of_mul_dvd_mul_left pp.ne_zero hd)).resolve_left
  intro ht'
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht' (by omega)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

lemma row_counts {p : ℕ} (s : Fin p → ℤ) (w : Fin p → Bool)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (f g : Fin 4 → ℤ) :
    let k := fun (b : Bool) (a : ℤ) =>
      if b then (if a = 1 then (2 : Fin 4) else 3) else if a = 1 then 0 else 1
    (∀ j, f j = ∑ i, if k (w i) (s i) = j then 1 else 0) →
    (∀ j, g j = ∑ i, if k (w i) (-s i) = j then 1 else 0) →
    g 0 = f 1 ∧ g 1 = f 0 ∧ g 2 = f 3 ∧ g 3 = f 2 ∧
    f 0 + f 1 = ∑ i, (if w i then (0:ℤ) else 1) ∧
    f 2 + f 3 = ∑ i, (if w i then (1:ℤ) else 0) ∧
    f 0 - f 1 = ∑ i, (if w i then 0 else s i) ∧
    f 2 - f 3 = ∑ i, (if w i then s i else 0) := by
  intro k hf hg
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [hf, hg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl (fun i _ => ?_) <;>
    cases hw : w i <;> rcases hs i with h | h <;> norm_num [k, h] <;> decide

set_option maxHeartbeats 800000 in
lemma signed_matrix {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1)
    (M : Matrix (Fin 4) (Fin 4) ℤ[X]) (V : Fin 4 → ℤ[X])
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1) :
    let k := fun (b : Bool) (a : ℤ) =>
      if b then (if a = 1 then (2 : Fin 4) else 3) else if a = 1 then 0 else 1
    let u := fun i => ![k (sw i) (sx i), k (sw i) (-sx i),
      k (!sw i) (sy i), k (!sw i) (-sy i)]
    (∀ r j, (M r j).eval 1 = ∑ i, if u i r = j then 1 else 0) →
    (∀ r j, (∀ i, u i r ≠ j) → M r j = 0) →
    (∃ i, sw i = true) ∧
    (p : ℤ) ∣ (∑ i, if sw i then 0 else sx i) * (∑ i, if sw i then 0 else sy i) -
      (∑ i, if sw i then sx i else 0) * (∑ i, if sw i then sy i else 0) := by
  intro k u ev vanish
  let N := (evalRingHom (1:ℤ)).mapMatrix M
  have entry (r j : Fin 4) : N r j = ∑ i, if u i r = j then 1 else 0 := ev r j
  have pos (r : Fin 4) (i : Fin p) : 0 < N r (u i r) := by
    rw [entry, Finset.sum_boole]
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have nn (r j : Fin 4) : 0 ≤ N r j := by rw [entry, Finset.sum_boole]; positivity
  have vz (r j : Fin 4) (h : N r j = 0) : M r j = 0 := by
    apply vanish
    intro i hi
    exact (pos r i).ne' (hi ▸ h)
  have aa : 0 < N 0 0 := by
    have he : u i₀ 0 = 0 := by simp [u, k, h0, h1]
    simpa only [he] using pos 0 i₀
  obtain ⟨b,a,d,c,u₁,u₂,dx,dy⟩ := row_counts sx sw hx (N 0) (N 1) (entry 0) (entry 1)
  obtain ⟨f,e,h,g,v₁,v₂,ex,ey⟩ :=
    row_counts sy (fun i => !sw i) hy (N 2) (N 3) (entry 2) (entry 3)
  have flip (w : Bool) (x y : ℤ) : (if !w then x else y) = if w then y else x := by cases w <;> rfl
  simp only [flip] at v₁ v₂ ex ey
  have size : (∑ i, if sw i then (0:ℤ) else 1) + (∑ i, if sw i then (1:ℤ) else 0) = p := by
    rw [← Finset.sum_add_distrib]
    have hi (i : Fin p) : (if sw i then (0:ℤ) else 1) + (if sw i then 1 else 0) = 1 := by
      cases sw i <;> decide
    simp_rw [hi]
    simp
  have mixed : 0 < N 0 2 + N 0 3 := by
    by_contra! bad
    have l := nn 0 2
    have m := nn 0 3
    have h02 := vz 0 2 (by omega)
    have h03 := vz 0 3 (by omega)
    have s0 := nn 0 1
    by_cases hs0 : N 0 1 = 0
    · exact no_single_profile hp M V hm ha hs (show N 0 0 = p by omega) (vz 0 1 hs0) h02 h03
    exact no_parallel_profiles hp hp2 M V hm ha hs h02 h03
      (vz 1 2 (by omega)) (vz 1 3 (by omega)) (a:=N 0 0) (b:=N 0 1)
      rfl rfl b a (by omega) aa (by omega)
  refine ⟨?_,?_⟩
  · by_contra! bad
    simp [bad] at u₂
    omega
  · have det := orientation_matrix hp M V 0 hm ha hs
    change (p:ℤ)^2 ∣ N.det at det
    have showN : N = !![N 0 0,N 0 1,N 0 2,N 0 3; N 0 1,N 0 0,N 0 3,N 0 2;
                       N 2 0,N 2 1,N 2 2,N 2 3; N 2 1,N 2 0,N 2 3,N 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | assumption
    rw [showN, axis_det] at det
    rw [← dx, ← dy, ← ex, ← ey]
    have := nn 0 1
    exact orientation_obstruction hp hp2 (by omega) (by omega) (by omega) (by omega) (by omega) det

/- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/mo-487157.R1.lean (via LTS Wiki)
   The spanning and congruence arguments of @Venkat-RJ, using the path observation of @sarrazola. -/
-- uses note #483926
lemma step_bound (v : Bool) (x y : Cell)
    (h : |x.1 - y.1| + |x.2 - y.2| = 1) : |(if v then x.2 else x.1) - (if v then y.2 else y.1)| ≤ 1 := by
  have hx := abs_nonneg (x.1 - y.1)
  have hy := abs_nonneg (x.2 - y.2)
  cases v <;> simp <;> omega

/-- Projection of a side-connected path hits all integral levels between its endpoints. -/
private lemma hit_level (s : Finset Cell) (v : Bool) (hconn : SideConnected s)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) (m : ℤ)
    (hlo : (if v then a.2 else a.1) ≤ m) (hhi : m ≤ (if v then b.2 else b.1)) :
    ∃ z ∈ s, (if v then z.2 else z.1) = m := by
  have reach := hconn.2 a ha b hb
  have walk {z : Cell} (h : Relation.ReflTransGen
      (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ |x.1 - y.1| + |x.2 - y.2| = 1) a z) :
      (if v then z.2 else z.1) < m ∨ ∃ w ∈ s, (if v then w.2 else w.1) = m := by
    induction h with
    | refl => by_cases he : (if v then a.2 else a.1) = m; exact Or.inr ⟨a, ha, he⟩; exact Or.inl (by omega)
    | @tail x y _ edge ih =>
      rcases ih with hlt | hhit
      · have hbnd := (abs_le.mp (step_bound v x y edge.2.2)).1
        by_cases he : (if v then y.2 else y.1) = m
        · exact Or.inr ⟨y, edge.2.1, he⟩
        · exact Or.inl (by omega)
      · exact Or.inr hhit
  exact (walk reach).resolve_left (not_lt.mpr hhi)

/-- Reaching opposite edges uses every cell for a new coordinate; side
connectivity therefore forces the other coordinate to remain constant. -/
theorem straight_of_span (p : ℕ) (s : Finset Cell) (hc : s.card = p)
    (hconn : SideConnected s) (v : Bool) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (hlo : (if v then a.2 else a.1) = 0) (hhi : (if v then b.2 else b.1) = (p : ℤ) - 1) :
    Straight s := by
  have hall : Finset.Ico (0 : ℤ) p ⊆ s.image (fun z : Cell => if v then z.2 else z.1) := by
    intro m hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hm
    obtain ⟨z, hz, he⟩ := hit_level s v hconn a b ha hb m (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨z, hz, he⟩
  have hcard := Finset.card_le_card hall
  have hsize : (Finset.Ico (0 : ℤ) p).card = p := by simp
  rw [hsize, ← hc] at hcard
  have hinj : Set.InjOn (fun z : Cell => if v then z.2 else z.1) s :=
    Finset.card_image_iff.mp (le_antisymm Finset.card_image_le hcard)
  have edge_const (x y : Cell) (hx : x ∈ s) (hy : y ∈ s)
      (hstep : |x.1 - y.1| + |x.2 - y.2| = 1) : (if !v then x.2 else x.1) = (if !v then y.2 else y.1) := by
    have hcase : x.1 = y.1 ∨ x.2 = y.2 := by
      by_contra! h
      have h1 := abs_pos.mpr (sub_ne_zero.mpr h.1)
      have h2 := abs_pos.mpr (sub_ne_zero.mpr h.2)
      omega
    cases v <;> rcases hcase with h | h <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at *
    · exact congrArg Prod.snd (hinj hx hy h)
    · exact h
    · exact h
    · exact congrArg Prod.fst (hinj hx hy h)
  have hline (z : Cell) (hz : z ∈ s) : (if !v then z.2 else z.1) = (if !v then a.2 else a.1) := by
    have hw := hconn.2 a ha z hz
    induction hw with
    | refl => rfl
    | tail _ e ih => exact (edge_const _ _ e.1 e.2.1 e.2.2).symm.trans (ih e.1)
  cases v
  · exact Or.inr ⟨a.2, hline⟩
  · exact Or.inl ⟨a.1, hline⟩

lemma straight_congruent {s t : Finset Cell} (hs : Straight s)
    (h : Congruent s t) : Straight t := by
  obtain ⟨d, sx, sy, sw, _, _, ht⟩ := h
  rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩
  · cases sw
    · left; refine ⟨d.1 + sx * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
    · right; refine ⟨d.2 + sy * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
  · cases sw
    · right; refine ⟨d.2 + sy * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
    · left; refine ⟨d.1 + sx * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]

/-- The corner makes the first coordinate profile have nonzero constant
term and, for a nonbar, degree strictly below that of the cyclotomic factor. -/
lemma corner_profile {p : ℕ} (hp : p.Prime) (s : Finset Cell)
    (hc : s.card = p) (conn : SideConnected s) (corner : (0,0) ∈ s)
    (inside : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 < (p : ℤ)) (nb : ¬ Straight s) :
    let A := ∑ z ∈ s, (X : ℤ[X]) ^ z.1.toNat
    (¬ C (p : ℤ) ∣ A) ∧ A.natDegree < p - 1 := by
  intro A
  constructor
  · intro h
    have bad := (C_dvd_iff_dvd_coeff _ _).mp h 0
    simp only [A, finsetSum_coeff, coeff_X_pow, Finset.sum_boole, Int.natCast_dvd_natCast] at bad
    let S := s.filter fun z => 0 = z.1.toNat
    have pos : 0 < S.card := Finset.card_pos.mpr
      ⟨(0,0), Finset.mem_filter.mpr ⟨corner,rfl⟩⟩
    have eq : S = s := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (hc.symm ▸ Nat.le_of_dvd pos bad)
    apply nb
    left
    refine ⟨0,fun z hz => ?_⟩
    have h₁ := (Finset.mem_filter.mp (show z ∈ S from eq.symm ▸ hz)).2
    have h₂ := inside z hz
    omega
  · have h₂ := hp.two_le
    apply lt_of_le_of_lt _ (show p - 2 < p - 1 by omega)
    apply natDegree_sum_le_of_forall_le
    intro z hz
    rw [natDegree_X_pow]
    have hne : z.1 ≠ (p : ℤ)-1 := fun he =>
      nb (straight_of_span p s hc conn false (0,0) z corner hz rfl he)
    have := inside z hz
    omega

set_option maxHeartbeats 700000 in
lemma coordinate_shift (p : ℕ) (a : Cell) (s t : ℤ) (w : Bool)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    let q := fun z : Cell => ![z.1,(p:ℤ)-1-z.1,z.2,(p:ℤ)-1-z.2]
    let k := fun (b : Bool) (v : ℤ) =>
      if b then (if v = 1 then (2 : Fin 4) else 3) else if v = 1 then 0 else 1
    let u := ![k w s, k w (-s), k (!w) t, k (!w) (-t)]
    let f := fun z : Cell =>
      (a.1 + s * (if w then z.2 else z.1), a.2 + t * (if w then z.1 else z.2))
    ∃ d : Fin 4 → ℤ, ∀ z r, q (f z) r = d r + q z (u r) := by
  intro q k u f
  refine ⟨fun r => q (f (0,0)) r - q (0,0) (u r), ?_⟩
  intro z r
  cases w <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> fin_cases r <;>
    simp [f, q, u, k, Matrix.cons_val] <;> ring

lemma parallel_counts {p : ℕ} (sw : Fin p → Bool)
    (i₀ : Fin p) (h0 : sw i₀ = false) (mix : ∃ i, sw i = true) :
    let P := ∑ i, if sw i then (0:ℤ) else 1
    let Q := ∑ i, if sw i then (1:ℤ) else 0
    P+Q = p ∧ 0 < P ∧ 0 < Q := by
  intro P Q
  refine ⟨?_,?_,?_⟩
  · unfold P Q
    rw [← Finset.sum_add_distrib]
    have hi (i : Fin p) : (if sw i then (0:ℤ) else 1) + (if sw i then 1 else 0) = 1 := by
      cases sw i <;> decide
    simp_rw [hi]
    simp
  · apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨i₀, Finset.mem_univ _, by simp [h0]⟩
  · obtain ⟨j,hj⟩ := mix
    apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨j, Finset.mem_univ _, by simp [hj]⟩

lemma no_two_cycle {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sw : Fin p → Bool) (i₀ : Fin p) (h0 : sw i₀ = false) (mix : ∃ i, sw i = true)
    (M : Matrix (Fin 4) (Fin 4) ℤ[X]) (V : Fin 4 → ℤ[X])
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1)
    (u : Fin p → Fin 4 → Fin 4)
    (ev : ∀ r j, (M r j).eval 1 = ∑ i, if u i r = j then 1 else 0)
    (vz : ∀ r j, (∀ i, u i r ≠ j) → M r j = 0)
    (r : Fin 4) (hr : r ≠ 0)
    (h : ∀ i, u i 0 = if sw i then r else 0)
    (h' : ∀ i, u i r = if sw i then 0 else r) : False := by
  have row (t : Fin 4) (ht : ∀ i, u i t = 0 ∨ u i t = r) :
      M t 0 * V 0 + M t r * V r = (p : ℤ[X]) * cyclotomic p ℤ * X ^ p := by
    have eq : (∑ j ∈ ({0,r} : Finset (Fin 4)), M t j * V j) = ∑ j, M t j * V j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [vz t j (fun i eq => hj (eq ▸ ht i)), zero_mul]
    rw [Finset.sum_insert (by simpa using hr.symm), Finset.sum_singleton] at eq
    exact eq.trans (congrFun hm t)
  have m := row 0 (fun i => by rw [h]; split <;> simp)
  have n := row r (fun i => by rw [h']; split <;> simp)
  let D := M 0 0 * M r r - M 0 r * M r 0
  have cr : D * V 0 = (p:ℤ[X]) * cyclotomic p ℤ * (X ^ p * (M r r - M 0 r)) := by
    unfold D
    linear_combination M r r * m - M 0 r * n
  have dv := profile_divisibility hp _ _ _ cr ha hs
  let P := ∑ i, if sw i then (0:ℤ) else 1
  let Q := ∑ i, if sw i then (1:ℤ) else 0
  obtain ⟨hsum,hP,hQ⟩ := parallel_counts sw i₀ h0 mix
  have h00 : (M 0 0).eval 1 = P := by
    rw [ev]
    refine Finset.sum_congr rfl (fun i _ => ?_); rw [h]; cases sw i <;> simp [hr]
  have hrr : (M r r).eval 1 = P := by
    rw [ev]
    refine Finset.sum_congr rfl (fun i _ => ?_); rw [h']; cases sw i <;> simp [Ne.symm hr]
  have h0r : (M 0 r).eval 1 = Q := by
    rw [ev]
    refine Finset.sum_congr rfl (fun i _ => ?_); rw [h]; cases sw i <;> simp [Ne.symm hr]
  have hr0 : (M r 0).eval 1 = Q := by
    rw [ev]
    refine Finset.sum_congr rfl (fun i _ => ?_); rw [h']; cases sw i <;> simp [hr]
  unfold D at dv
  rw [eval_sub, eval_mul, eval_mul, h00, hrr, h0r, hr0,
    show P*P-Q*Q=(p:ℤ)*(P-Q) by rw [← hsum]; change P*P-Q*Q=(P+Q)*(P-Q); ring, sq] at dv
  have diff := Int.dvd_of_mul_dvd_mul_left (by omega) dv
  change P+Q = p at hsum
  change 0 < P at hP
  change 0 < Q at hQ
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs diff (by omega)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

lemma motion_witness {p : ℕ} (t : Fin p → Finset Cell) (i₀ : Fin p)
    (hg : ∀ i j, Congruent (t i) (t j)) :
    ∃ (a : Fin p → Cell) (sx sy : Fin p → ℤ) (sw : Fin p → Bool),
      (∀ i, sx i = 1 ∨ sx i = -1) ∧ (∀ i, sy i = 1 ∨ sy i = -1) ∧
      sw i₀ = false ∧ sx i₀ = 1 ∧ sy i₀ = 1 ∧
      ∀ i, t i = (t i₀).image fun z =>
        ((a i).1 + sx i * (if sw i then z.2 else z.1),
         (a i).2 + sy i * (if sw i then z.1 else z.2)) := by
  have ex (i : Fin p) : ∃ (a : Cell) (x y : ℤ) (w : Bool),
      (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∧
      (i = i₀ → w = false ∧ x = 1 ∧ y = 1) ∧
      t i = (t i₀).image fun z =>
        (a.1 + x * (if w then z.2 else z.1), a.2 + y * (if w then z.1 else z.2)) := by
    by_cases h : i = i₀
    · subst i
      refine ⟨(0,0),1,1,false, Or.inl rfl, Or.inl rfl, fun _ => ⟨rfl,rfl,rfl⟩, ?_⟩
      simp
    · obtain ⟨a,x,y,w,hx,hy,he⟩ := hg i₀ i
      refine ⟨a,x,y,w,hx,hy,fun hi => (h hi).elim,?_⟩
      ext z
      rw [he, Finset.mem_image]
      cases w <;> simp [eq_comm]
  choose a sx sy sw hx hy hi he using ex
  obtain ⟨h0,h1,h2⟩ := hi i₀ rfl
  exact ⟨a,sx,sy,sw,hx,hy,h0,h1,h2,he⟩

lemma modular_signs {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (s : Fin p → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (j : Fin p) (hj : s j = 1)
    (h : (p:ℤ) ∣ ∑ i, s i) : ∀ i, s i = 1 := by
  let A := Finset.univ.filter (fun i => s i = -1)
  have eq : (∑ i, s i) = p - 2 * (A.card : ℤ) := by
    calc
      _ = ∑ i, ((1:ℤ) - 2 * (if s i = -1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hs i with hi|hi <;> norm_num [hi]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp [A]
  have ha : A.card < p := by
    conv_rhs => rw [← Fintype.card_fin p, ← Finset.card_univ]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨j,Finset.mem_univ _,by simp [hj]⟩)
  have dv : (p:ℤ) ∣ 2 * (A.card:ℤ) := by
    rw [show 2 * (A.card:ℤ) = p - ∑ i, s i by omega]
    exact dvd_sub (dvd_refl _) h
  have pp := Int.prime_iff_natAbs_prime.mpr (show (p : ℤ).natAbs.Prime by simpa)
  have n2 : ¬ (p:ℤ) ∣ 2 := fun h' => by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h' (by omega)
    omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((pp.dvd_or_dvd dv).resolve_left n2) (by omega)
  intro i
  exact (hs i).resolve_right (fun hn => by
    have : 0 < A.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    omega)

/-- In the direct-isometry case the signed sum has determinant x²+y².
Neither x nor y can vanish modulo p. Otherwise all orientations agree, by
applying modular_signs to both sums and differences of the two coordinates. -/
lemma rotation_arithmetic {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1)
    (mix : ∃ i, sw i = true)
    (det : (p : ℤ) ∣ (∑ i, if sw i then 0 else sx i) * (∑ i, if sw i then 0 else sy i) -
      (∑ i, if sw i then sx i else 0) * (∑ i, if sw i then sy i else 0))
    (rot : ∀ i, sy i = if sw i then -sx i else sx i) :
    let x := ∑ i, if sw i then 0 else sx i
    let y := ∑ i, if sw i then sx i else 0
    p % 4 = 1 ∧ (p : ℤ) ∣ x^2+y^2 ∧ ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y := by
  intro x y
  let _ : Fact p.Prime := ⟨hp⟩
  have a : (∑ i, if sw i then 0 else sy i) = x := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rot i]
    cases sw i <;> simp
  have b : (∑ i, if sw i then sy i else 0) = -y := by
    unfold y
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rot i]
    cases sw i <;> simp
  rw [a,b] at det
  have dv : (p:ℤ) ∣ x^2+y^2 := by
    simpa only [mul_neg, sub_neg_eq_add, sq] using det
  have both (u : (p:ℤ) ∣ x) (v : (p:ℤ) ∣ y) : False := by
    have plus : x+y = ∑ i, sx i := by
      unfold x y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases sw i <;> simp
    have minus : x-y = ∑ i, if sw i then -sx i else sx i := by
      unfold x y
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases sw i <;> simp
    obtain ⟨j,hj⟩ := mix
    have r := modular_signs hp hp2 sx hx i₀ h1 (plus ▸ dvd_add u v) j
    have l := modular_signs hp hp2 (fun i => if sw i then -sx i else sx i)
      (fun i => by cases sw i <;> rcases hx i with e|e <;> simp [e])
      i₀ (by simp [h0,h1]) (minus ▸ dvd_sub u v) j
    simp [hj,r] at l
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h3 : p % 4 ≠ 3 := by
    intro hm
    have ne : legendreSym p (-1) = -1 :=
      (legendreSym.at_neg_one (by omega : p ≠ 2)).trans (ZMod.χ₄_nat_three_mod_four hm)
    have qq := legendreSym.prime_dvd_of_eq_neg_one ne (x:=x) (y:=y) (by simpa using dv)
    exact both qq.1 qq.2
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨by omega, dv, ?_, ?_⟩
  · intro u
    exact both u (pp.dvd_of_dvd_pow (n:=2) ((dvd_add_right (dvd_pow u (by decide : 2 ≠ 0))).mp dv))
  · intro v
    exact both (pp.dvd_of_dvd_pow (n:=2) ((dvd_add_left (dvd_pow v (by decide : 2 ≠ 0))).mp dv)) v

lemma sign_product {p : ℕ} (sx sy : Fin p → ℤ)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (B : Fin p → Prop) [DecidablePred B] (j : Fin p) (hj : B j)
    (no : ∀ i k, B i → B k → sx i = -sx k → sy i ≠ -sy k) :
    (∑ i, if B i then sx i else 0) * (∑ i, if B i then sy i else 0) =
      (∑ i, if B i then (1:ℤ) else 0) * (∑ i, if B i then sx i * sy i else 0) := by
  have h : (∀ i, B i → sx i = sx j) ∨ (∀ i, B i → sy i = sy j) := by
    by_contra! hh
    obtain ⟨⟨i,hi,xi⟩,⟨k,hk,yk⟩⟩ := hh
    have xij : sx i = -sx j := by have := hx i; have := hx j; omega
    have ykj : sy k = -sy j := by have := hy k; have := hy j; omega
    have yij := no i j hi hj xij
    have xkj : sx k ≠ -sx j := fun h' => no k j hk hj h' ykj
    exact no i k hi hk (by have := hx k; have := hx j; omega)
      (by have := hy i; have := hy j; omega)
  have fact (x y : Fin p → ℤ) (hf : ∀ i, B i → x i = x j) :
      (∑ i, if B i then x i else 0) * (∑ i, if B i then y i else 0) =
        (∑ i, if B i then (1:ℤ) else 0) * (∑ i, if B i then x i * y i else 0) := by
    have m (z : Fin p → ℤ) : (∑ i, if B i then x i * z i else 0) =
        x j * (∑ i, if B i then z i else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h' : B i
      · simp [h',hf i h']
      · simp [h']
    have e := m (fun _ => 1)
    simp only [mul_one] at e
    rw [m, e]
    ring
  rcases h with he|he
  · exact fact sx sy he
  · simpa only [mul_comm] using fact sy sx he

lemma not_diagonal {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1)
    (diag : ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ ∀ i, sx i = (if sw i then e else 1) ∧ sy i = sx i)
    (det : (p : ℤ) ∣ (∑ i, if sw i then 0 else sx i) * (∑ i, if sw i then 0 else sy i) -
      (∑ i, if sw i then sx i else 0) * (∑ i, if sw i then sy i else 0)) :
    ¬ ∀ i, sy i = sx i := by
  intro eq
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  let x := ∑ i, if sw i then 0 else sx i
  let y := ∑ i, if sw i then sx i else 0
  rw [funext eq] at det
  have dv : (p:ℤ) ∣ (x+y)*(x-y) := by rw [show (x+y)*(x-y)=x*x-y*y by ring]; exact det
  rcases pp.dvd_or_dvd dv with a|a
  · have plus : x+y = ∑ i, sx i := by
      unfold x y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases sw i <;> simp
    have r := modular_signs hp hp2 sx hx i₀ h1 (plus ▸ a)
    exact diag 1 (Or.inl rfl) (fun i => ⟨by simp [r],eq i⟩)
  · have minus : x-y = ∑ i, if sw i then -sx i else sx i := by
      unfold x y
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases sw i <;> simp
    have l := modular_signs hp hp2 (fun i => if sw i then -sx i else sx i)
      (fun i => by cases sw i <;> rcases hx i with e|e <;> simp [e])
      i₀ (by simp [h0,h1]) (minus ▸ a)
    apply diag (-1) (Or.inr rfl)
    intro i
    specialize l i
    exact ⟨by cases hw : sw i <;> simp [hw] at l ⊢ <;> omega,eq i⟩

lemma necessary_half_turn {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1) (h2 : sy i₀ = 1)
    (mix : ∃ i, sw i = true) (neq : ¬ ∀ i, sy i = sx i)
    (det : (p : ℤ) ∣ (∑ i, if sw i then 0 else sx i) * (∑ i, if sw i then 0 else sy i) -
      (∑ i, if sw i then sx i else 0) * (∑ i, if sw i then sy i else 0)) :
    ∃ i j, sw i = sw j ∧ sx i = -sx j ∧ sy i = -sy j := by
  by_contra! no
  let P := ∑ i, if sw i then (0:ℤ) else 1
  let Q := ∑ i, if sw i then (1:ℤ) else 0
  obtain ⟨hsum,hP,hQ⟩ := parallel_counts sw i₀ h0 mix
  change P+Q = p at hsum
  change 0 < P at hP
  change 0 < Q at hQ
  obtain ⟨j,hj⟩ := mix
  have a := sign_product sx sy hx hy (fun i => ¬ sw i = true) i₀ (by simp [h0])
    (fun i k hi hk => no i k (by cases hi' : sw i <;> cases hk' : sw k <;> simp_all))
  have b := sign_product sx sy hx hy (fun i => sw i = true) j hj
    (fun i k hi hk => no i k (hi.trans hk.symm))
  simp only [ite_not] at a
  rw [a,b] at det
  let u := ∑ i, if sw i then 0 else sx i * sy i
  let v := ∑ i, if sw i then sx i * sy i else 0
  have eq : P*(∑ i, sx i * sy i) = (P*u-Q*v) + p*v := by
    have e : (∑ i, sx i * sy i) = u+v := by
      unfold u v
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases sw i <;> simp
    rw [e, ← hsum]
    ring
  have dv : (p:ℤ) ∣ P * ∑ i, sx i * sy i := eq.symm ▸ dvd_add det (dvd_mul_right _ v)
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have pn : ¬ (p:ℤ) ∣ P := fun h => by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  have one := modular_signs hp hp2 (fun i => sx i * sy i)
    (fun i => by rcases hx i with h|h <;> rcases hy i with k|k <;> norm_num [h,k])
    i₀ (by simp [h1,h2]) ((pp.dvd_or_dvd dv).resolve_left pn)
  apply neq
  intro i
  specialize one i
  rcases hx i with h|h <;> rw [h] at one ⊢ <;> omega

set_option maxHeartbeats 800000 in
lemma relation_det (P Q x y a b c d : ℤ) :
    (!![P,P,Q,Q; Q,Q,P,P; x,-x,y,-y; a,b,c,d] : Matrix (Fin 4) (Fin 4) ℤ).det =
      2 * (P*P-Q*Q) * (y*(a-b) - x*(c-d)) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  change (-1)^0 * P * (Q*y*d - Q*(-y)*c - P*(-x)*d + P*(-y)*b + P*(-x)*c - P*y*b) +
    (-1)^1 * P * (Q*y*d - Q*(-y)*c - P*x*d + P*(-y)*a + P*x*c - P*y*a) +
    (-1)^2 * Q * (Q*(-x)*d - Q*(-y)*b - Q*x*d + Q*(-y)*a + P*x*b - P*(-x)*a) +
    (-1)^3 * Q * (Q*(-x)*c - Q*y*b - Q*x*c + Q*y*a + P*x*b - P*(-x)*a) = _
  ring

/- Every polynomial relation on the directed histograms imposes a relation
modulo p on the two excess counts of each board axis. -/
set_option maxHeartbeats 800000 in
lemma relation_minor {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (V A B D R : Fin 4 → ℤ[X])
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1)
    (ra : A ⬝ᵥ V = (p : ℤ[X]) * cyclotomic p ℤ * (2 * X ^ p))
    (rb : B ⬝ᵥ V = (p : ℤ[X]) * cyclotomic p ℤ * (2 * X ^ p))
    (rd : D ⬝ᵥ V = 0) (rr : R ⬝ᵥ V = 0)
    (P Q x y : ℤ) (pq : P+Q=p) (hP : 0 < P) (hQ : 0 < Q)
    (aa : (fun i => (A i).eval 1) = ![P,P,Q,Q])
    (bb : (fun i => (B i).eval 1) = ![Q,Q,P,P])
    (dd : (fun i => (D i).eval 1) = ![x,-x,y,-y]) :
    (p : ℤ) ∣ y * ((R 0).eval 1 - (R 1).eval 1) - x * ((R 2).eval 1 - (R 3).eval 1) := by
  let M : Matrix (Fin 4) (Fin 4) ℤ[X] := Matrix.of ![A,B,D,R]
  let F := (p : ℤ[X]) * cyclotomic p ℤ
  let L : Fin 4 → ℤ[X] := ![2 * X ^ p, 2 * X ^ p, 0, 0]
  have hm : M *ᵥ V = F • L := by
    funext i
    fin_cases i
    · exact ra
    · exact rb
    · change D ⬝ᵥ V = F * 0
      rw [rd,mul_zero]
    · change R ⬝ᵥ V = F * 0
      rw [rr,mul_zero]
  have h := congrArg (fun v => M.adjugate *ᵥ v) hm
  change M.adjugate *ᵥ (M *ᵥ V) = M.adjugate *ᵥ (F • L) at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at h
  have dv := profile_divisibility hp (V 0) M.det ((M.adjugate *ᵥ L) 0) (congrFun h 0) ha hs
  change (p:ℤ)^2 ∣ (evalRingHom (1:ℤ)) M.det at dv
  have mm : (evalRingHom (1:ℤ)).mapMatrix M =
      !![P,P,Q,Q; Q,Q,P,P; x,-x,y,-y; (R 0).eval 1,(R 1).eval 1,(R 2).eval 1,(R 3).eval 1] := by
    ext i j
    fin_cases i
    · exact congrFun aa j
    · exact congrFun bb j
    · exact congrFun dd j
    · fin_cases j <;> rfl
  rw [RingHom.map_det, mm, relation_det, show P*P-Q*Q=(p:ℤ)*(P-Q) by rw [← pq]; ring,
    mul_left_comm 2, sq, mul_assoc (p:ℤ)] at dv
  have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  apply (pp.dvd_or_dvd (Int.dvd_of_mul_dvd_mul_left pp.ne_zero dv)).resolve_left
  intro bad
  rcases pp.dvd_or_dvd bad with bad|bad
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs bad (by omega)
    omega
  · have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs bad (by omega)
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega

lemma relations_of_motion {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (mix : ∃ i, sw i = true)
    (M : Matrix (Fin 4) (Fin 4) ℤ[X]) (V : Fin 4 → ℤ[X])
    (hm : M *ᵥ V = fun _ => (p : ℤ[X]) * cyclotomic p ℤ * X ^ p)
    (ha : ¬ C (p : ℤ) ∣ V 0) (hs : (V 0).natDegree < p - 1) :
    let k := fun (b : Bool) (a : ℤ) =>
      if b then (if a = 1 then (2 : Fin 4) else 3) else if a = 1 then 0 else 1
    let u := fun i => ![k (sw i) (sx i), k (sw i) (-sx i),
      k (!sw i) (sy i), k (!sw i) (-sy i)]
    (∀ r j, (M r j).eval 1 = ∑ i, if u i r = j then 1 else 0) →
    ∀ R : Fin 4 → ℤ[X], R ⬝ᵥ V = 0 →
      let r := (R 0).eval 1 - (R 1).eval 1
      let s := (R 2).eval 1 - (R 3).eval 1
      (p : ℤ) ∣ (∑ i, if sw i then sx i else 0)*r - (∑ i, if sw i then 0 else sx i)*s ∧
      (p : ℤ) ∣ (∑ i, if sw i then 0 else sy i)*r - (∑ i, if sw i then sy i else 0)*s := by
  intro k u ev R rr r s
  let N := fun (i j : Fin 4) => (M i j).eval 1
  have row (i : Fin 4) : M i ⬝ᵥ V = (p : ℤ[X]) * cyclotomic p ℤ * X ^ p := congrFun hm i
  have add (i j : Fin 4) : (M i+M j) ⬝ᵥ V = (p : ℤ[X]) * cyclotomic p ℤ * (2 * X ^ p) := by
    rw [add_dotProduct,row,row]
    ring
  have sub (i j : Fin 4) : (M i-M j) ⬝ᵥ V = 0 := by rw [sub_dotProduct,row,row,sub_self]
  obtain ⟨b,a,d,c,u₁,u₂,dx,dy⟩ := row_counts sx sw hx (N 0) (N 1) (ev 0) (ev 1)
  obtain ⟨f,e,h,g,v₁,v₂,ex,ey⟩ :=
    row_counts sy (fun i => !sw i) hy (N 2) (N 3) (ev 2) (ev 3)
  have flip (w : Bool) (x y : ℤ) : (if !w then x else y) = if w then y else x := by cases w <;> rfl
  simp only [flip] at v₁ v₂ ex ey
  let P := ∑ i, if sw i then (0:ℤ) else 1
  let Q := ∑ i, if sw i then (1:ℤ) else 0
  obtain ⟨pq,hP,hQ⟩ := parallel_counts sw i₀ h0 mix
  have p1 : (fun i => ((M 0+M 1) i).eval 1) = ![P,P,Q,Q] := by
    funext i
    rw [Pi.add_apply, eval_add]
    change N 0 i + N 1 i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp only [Matrix.cons_val, P,Q] <;> omega
  have p2 : (fun i => ((M 2+M 3) i).eval 1) = ![Q,Q,P,P] := by
    funext i
    rw [Pi.add_apply, eval_add]
    change N 2 i + N 3 i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp only [Matrix.cons_val, P,Q] <;> omega
  constructor
  · apply relation_minor hp hp2 V _ _ _ R ha hs (add 0 1) (add 2 3) (sub 0 1) rr P Q _ _ pq hP hQ p1 p2
    funext i
    rw [Pi.sub_apply, eval_sub]
    change N 0 i - N 1 i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp only [Matrix.cons_val] <;> omega
  · apply relation_minor hp hp2 V _ _ _ R ha hs (add 0 1) (add 2 3) (sub 2 3) rr P Q _ _ pq hP hQ p1 p2
    funext i
    rw [Pi.sub_apply, eval_sub]
    change N 2 i - N 3 i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp only [Matrix.cons_val] <;> omega

lemma independent_axes {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (f g : Fin p → ℤ) (sw : Fin p → Bool)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : f i₀ = 1) (mix : ∃ i, sw i = true)
    (u : (p:ℤ) ∣ ∑ i, if sw i then 0 else f i)
    (v : (p:ℤ) ∣ ∑ i, if sw i then g i else 0) : False := by
  have plus := dvd_add u v
  have minus := dvd_sub u v
  rw [← Finset.sum_add_distrib] at plus
  rw [← Finset.sum_sub_distrib] at minus
  obtain ⟨j,hj⟩ := mix
  have a := modular_signs hp hp2 _ (fun i => by
    cases sw i <;> rcases hf i with hi|hi <;> rcases hg i with hk|hk <;> norm_num [hi,hk])
    i₀ (by simp [h0,h1]) plus j
  have b := modular_signs hp hp2 _ (fun i => by
    cases sw i <;> rcases hf i with hi|hi <;> rcases hg i with hk|hk <;> norm_num [hi,hk])
    i₀ (by simp [h0,h1]) minus j
  simp [hj] at a b
  omega

lemma independent_diagonals {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (f : Fin p → ℤ) (sw : Fin p → Bool)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : f i₀ = 1)
    (e : ℤ) (he : e = 1 ∨ e = -1)
    (u : (p:ℤ) ∣ (∑ i, if sw i then 0 else f i) + e * ∑ i, if sw i then f i else 0) :
    ∀ i, f i = if sw i then e else 1 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at u
  have hh := modular_signs hp hp2 _ (fun i => by
    cases sw i <;> rcases hf i with hi|hi <;> rcases he with hk|hk <;> norm_num [hi,hk])
    i₀ (by simp [h0,h1]) u
  intro i
  specialize hh i
  cases h : sw i <;> rcases he with hk|hk <;> simp [h,hk] at hh ⊢ <;> omega

lemma no_special_direction {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1) (h2 : sy i₀ = 1)
    (mix : ∃ i, sw i = true) (neq : ¬ ∀ i, sy i = sx i) :
    let x := ∑ i, if sw i then 0 else sx i
    let z := ∑ i, if sw i then sx i else 0
    let w := ∑ i, if sw i then sy i else 0
    let y := ∑ i, if sw i then 0 else sy i
    (¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ w)) ∧ (¬ ((p:ℤ) ∣ z ∧ (p:ℤ) ∣ y)) ∧
    (¬ ((p:ℤ) ∣ (x+z) ∧ (p:ℤ) ∣ (w+y))) ∧ (¬ ((p:ℤ) ∣ (x-z) ∧ (p:ℤ) ∣ (w-y))) := by
  intro x z w y
  refine ⟨fun h => independent_axes hp hp2 sx sy sw hx hy i₀ h0 h1 mix h.1 h.2,
    fun h => independent_axes hp hp2 sy sx sw hy hx i₀ h0 h2 mix h.2 h.1,?_,?_⟩
  · rintro ⟨u,v⟩
    have a := independent_diagonals hp hp2 sx sw hx i₀ h0 h1 1 (Or.inl rfl) (by simpa using u)
    have b := independent_diagonals hp hp2 sy sw hy i₀ h0 h2 1 (Or.inl rfl) (by simpa [add_comm] using v)
    exact neq (fun i => (b i).trans (a i).symm)
  · rintro ⟨u,v⟩
    have a := independent_diagonals hp hp2 sx sw hx i₀ h0 h1 (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using u)
    have b := independent_diagonals hp hp2 sy sw hy i₀ h0 h2 (-1) (Or.inr rfl) (by
      simpa [sub_eq_add_neg] using dvd_sub_comm.mp v)
    exact neq (fun i => (b i).trans (a i).symm)

lemma separate_pair {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (x z w y r s t : ℤ)
    (n : (¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ w)) ∧ (¬ ((p:ℤ) ∣ z ∧ (p:ℤ) ∣ y)) ∧
       (¬ ((p:ℤ) ∣ (x+z) ∧ (p:ℤ) ∣ (w+y))) ∧ (¬ ((p:ℤ) ∣ (x-z) ∧ (p:ℤ) ∣ (w-y))))
    (a : (p:ℤ) ∣ z*r-x*s) (b : (p:ℤ) ∣ y*r-w*s)
    (shape : (r = 2*t ∧ s = 0) ∨ (r = 0 ∧ s = 2*t) ∨
      ((r=t ∨ r= -t) ∧ (s=r ∨ s= -r))) : (p:ℤ) ∣ t := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  by_contra bad
  have two : ¬ (p:ℤ) ∣ 2*t := by
    intro h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((pp.dvd_or_dvd h).resolve_right bad) (by omega)
    omega
  obtain ⟨n₁,n₂,n₃,n₄⟩ := n
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨he,hf⟩
  · simp only [mul_zero,sub_zero] at a b
    exact n₂ ⟨(pp.dvd_or_dvd a).resolve_right two,(pp.dvd_or_dvd b).resolve_right two⟩
  · simp only [mul_zero,zero_sub,Int.dvd_neg] at a b
    exact n₁ ⟨(pp.dvd_or_dvd a).resolve_right two,(pp.dvd_or_dvd b).resolve_right two⟩
  · have nr : ¬ (p:ℤ) ∣ r := by rcases he with he|he <;> simpa only [he,Int.dvd_neg] using bad
    rcases hf with rfl|rfl
    · rw [← sub_mul] at a b
      exact n₄ ⟨dvd_sub_comm.mp ((pp.dvd_or_dvd a).resolve_right nr),
        dvd_sub_comm.mp ((pp.dvd_or_dvd b).resolve_right nr)⟩
    · rw [mul_neg, sub_neg_eq_add, ← add_mul, add_comm] at a b
      exact n₃ ⟨(pp.dvd_or_dvd a).resolve_right nr,(pp.dvd_or_dvd b).resolve_right nr⟩

/-- Distinct directed profiles cannot even agree after multiplication by
polynomials with masses prime to p. In particular this rules out translated
equal profiles, e.g. a palindromic sequence of row or column lengths. -/
theorem profile_separation {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (V : Fin 4 → ℤ[X]) (v1 : ∀ i, (V i).eval 1 = p) (x z w y : ℤ)
    (n : (¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ w)) ∧ (¬ ((p:ℤ) ∣ z ∧ (p:ℤ) ∣ y)) ∧
       (¬ ((p:ℤ) ∣ (x+z) ∧ (p:ℤ) ∣ (w+y))) ∧ (¬ ((p:ℤ) ∣ (x-z) ∧ (p:ℤ) ∣ (w-y))))
    (rel : ∀ R : Fin 4 → ℤ[X], R ⬝ᵥ V = 0 →
      let r := (R 0).eval 1 - (R 1).eval 1
      let s := (R 2).eval 1 - (R 3).eval 1
      (p : ℤ) ∣ z*r - x*s ∧ (p : ℤ) ∣ y*r - w*s) :
    ∀ i j : Fin 4, i < j → ∀ U W : ℤ[X], U * V i = W * V j → (p:ℤ) ∣ U.eval 1 := by
  intro i j hij U W eq
  let R : Fin 4 → ℤ[X] := fun k => (if i = k then U else 0) - (if j = k then W else 0)
  have rv : R ⬝ᵥ V = 0 := by
    simp only [R, dotProduct, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Fintype.sum_ite_eq]
    exact sub_eq_zero.mpr eq
  obtain ⟨a,b⟩ := rel R rv
  have e := congrArg (eval (1:ℤ)) eq
  simp only [eval_mul, v1] at e
  have eu : W.eval 1 = U.eval 1 := mul_right_cancel₀ (by omega) e.symm
  apply separate_pair hp hp2 x z w y _ _ _ n a b
  have cases4 (k : Fin 4) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    first | (exfalso; omega) |
      (simp [R, eu, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide,
        show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide,
        show (3:Fin 4) ≠ 2 by decide, show (0:Fin 4) ≠ 2 by decide, show (1:Fin 4) ≠ 2 by decide,
        show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 3 by decide, show (2:Fin 4) ≠ 3 by decide] <;> omega)

/-- For any placement witnesses based at the corner, a nonbar tiling uses
both types of axes and its sum of signed permutation matrices is singular
modulo the side length. -/
theorem strengthened_tiling {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (t : Fin p → Finset Cell) (hc : ∀ i, (t i).card = p ∧ SideConnected (t i))
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (hb : ∀ z : Cell, (∃ i, z ∈ t i) ↔
        0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))
    (i₀ : Fin p) (corner : (0,0) ∈ t i₀) (nb : ¬ Straight (t i₀))
    (a : Fin p → Cell) (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (h0 : sw i₀ = false) (h1 : sx i₀ = 1) (h2 : sy i₀ = 1)
    (place : ∀ i, t i = (t i₀).image fun z =>
      ( (a i).1 + sx i * (if sw i then z.2 else z.1),
        (a i).2 + sy i * (if sw i then z.1 else z.2))) :
    let q := fun z : Cell => ![z.1,(p:ℤ)-1-z.1,z.2,(p:ℤ)-1-z.2]
    let V := fun j => ∑ z ∈ t i₀, (X : ℤ[X]) ^ (q z j).toNat
    (∀ i j : Fin 4, i < j → ∀ U W : ℤ[X], U * V i = W * V j → (p:ℤ) ∣ U.eval 1) ∧
    (∃ i, sw i = true) ∧ (¬ ∀ i, sy i = sx i) ∧
    (∃ i j, sw i = sw j ∧ sx i = -sx j ∧ sy i = -sy j) ∧
    (p : ℤ) ∣ (∑ i, if sw i then 0 else sx i) * (∑ i, if sw i then 0 else sy i) -
      (∑ i, if sw i then sx i else 0) * (∑ i, if sw i then sy i else 0) := by
  intro q V
  let k := fun (b : Bool) (v : ℤ) =>
    if b then (if v = 1 then (2 : Fin 4) else 3) else if v = 1 then 0 else 1
  let u := fun i => ![k (sw i) (sx i), k (sw i) (-sx i),
      k (!sw i) (sy i), k (!sw i) (-sy i)]
  let f := fun (i : Fin p) (z : Cell) =>
    ( (a i).1 + sx i * (if sw i then z.2 else z.1),
      (a i).2 + sy i * (if sw i then z.1 else z.2))
  have shift : ∀ i, ∃ d : Fin 4 → ℤ, ∀ z r, q (f i z) r = d r + q z (u i r) :=
    fun i => coordinate_shift p (a i) (sx i) (sy i) (sw i) (hx i) (hy i)
  choose d hd' using shift
  have inside (i : Fin p) (z : Cell) (hz : z ∈ t i) (r : Fin 4) :
      0 ≤ q z r ∧ q z r < p := by
    have := (hb z).mp ⟨i,hz⟩
    fin_cases r <;> simp [q, Matrix.cons_val] <;> omega
  obtain ⟨M,hm,ev,vz⟩ := motion_matrix t (t i₀) q f u d place
    (fun i => (hc i).1.trans (hc i₀).1.symm) (inside i₀)
    (fun i z hz r => (inside i z hz r).1) hd' (board_profiles p hp t hd hb)
  obtain ⟨ha,hs⟩ := corner_profile hp (t i₀) (hc i₀).1 (hc i₀).2 corner
    (fun z hz => inside i₀ z hz 0) nb
  obtain ⟨mix, dv⟩ := signed_matrix hp hp2 sx sy sw hx hy i₀ h0 h1 M _ hm ha hs ev vz
  have diag : ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ ∀ i, sx i = (if sw i then e else 1) ∧ sy i = sx i := by
    intro ε he diag
    rcases he with rfl | rfl
    · apply no_two_cycle hp hp2 sw i₀ h0 mix M _ hm ha hs u ev vz 2 (by decide)
      · intro i; simp only [u, k, Matrix.cons_val, (diag i).1]; cases sw i <;> rfl
      · intro i; simp only [u, k, Matrix.cons_val, (diag i).2, (diag i).1]; cases sw i <;> rfl
    · apply no_two_cycle hp hp2 sw i₀ h0 mix M _ hm ha hs u ev vz 3 (by decide)
      · intro i; simp only [u, k, Matrix.cons_val, (diag i).1]; cases sw i <;> rfl
      · intro i; simp only [u, k, Matrix.cons_val, (diag i).2, (diag i).1]; cases sw i <;> rfl

  have nd := not_diagonal hp hp2 sx sy sw hx i₀ h0 h1 diag dv
  have pair := necessary_half_turn hp hp2 sx sy sw hx hy i₀ h0 h1 h2 mix nd dv
  refine ⟨?_,mix,nd,pair,dv⟩
  have mass (i) : (V i).eval 1 = p := by
    simp [V, eval_finsetSum, (hc i₀).1]
  exact profile_separation hp hp2 V mass _ _ _ _
    (no_special_direction hp hp2 sx sy sw hx hy i₀ h0 h1 h2 mix nd)
    (relations_of_motion hp hp2 sx sy sw hx hy i₀ h0 mix M V hm ha hs ev)

/-- Four separated directed profiles force all linear parts in the shape
stabilizer to be the identity. -/
theorem rigid_profile {p : ℕ} (hp : p.Prime) (s : Finset Cell)
    (inside : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) :
    let q := fun z : Cell => ![z.1,(p:ℤ)-1-z.1,z.2,(p:ℤ)-1-z.2]
    let V := fun j => ∑ z ∈ s, (X : ℤ[X]) ^ (q z j).toNat
    (∀ i j : Fin 4, i < j → ∀ U W : ℤ[X], U * V i = W * V j → (p:ℤ) ∣ U.eval 1) →
    ∀ (b : Cell) (x y : ℤ) (w : Bool), (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      s = s.image (fun z => (b.1 + x * (if w then z.2 else z.1),
        b.2 + y * (if w then z.1 else z.2))) → w = false ∧ x = 1 ∧ y = 1 := by
  intro q V sep b x y w hx hy symm
  let k := fun (u : Bool) (a : ℤ) => if u then (if a = 1 then (2:Fin 4) else 3) else if a = 1 then 0 else 1
  let u := ![k w x, k w (-x), k (!w) y, k (!w) (-y)]
  let f := fun z : Cell => (b.1 + x * (if w then z.2 else z.1), b.2 + y * (if w then z.1 else z.2))
  have bounds (z : Cell) (hz : z ∈ s) (r : Fin 4) : 0 ≤ q z r ∧ q z r < p := by
    have := inside z hz
    fin_cases r <;> simp [q, Matrix.cons_val] <;> omega
  obtain ⟨d,hd⟩ := coordinate_shift p b x y w hx hy
  have fixed (r : Fin 4) : u r = r := by
    have e : (X:ℤ[X]) ^ ((p:ℤ) + d r).toNat * V (u r) = V r * X ^ p :=
      moved_profile p s s f symm rfl (fun z => q z r) (fun z => q z (u r)) (d r)
        (fun z hz => bounds z hz _) (fun z hz => (bounds z hz _).1) (fun z _ => hd z r)
    rw [mul_comm (V r)] at e
    have bad : ¬ (p:ℤ) ∣ 1 := fun h => by
      have := hp.two_le
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    rcases lt_trichotomy (u r) r with lt|eq|gt
    · exact (bad (by simpa using sep _ _ lt _ _ e)).elim
    · exact eq
    · exact (bad (by simpa using sep _ _ gt _ _ e.symm)).elim
  have e₀ := fixed 0
  have e₂ := fixed 2
  cases w <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [u,k,Matrix.cons_val] at e₀ e₂ ⊢

/-- Every prime-square tiling with a nontrivial symmetry of the corner tile is a bar tiling. -/
theorem symmetric_square {p : ℕ} (hp : p.Prime)
    (t : Fin p → Finset Cell) (hc : ∀ i, (t i).card = p ∧ SideConnected (t i))
    (hg : ∀ i j, Congruent (t i) (t j))
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (hb : ∀ z : Cell, (∃ i, z ∈ t i) ↔
        0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))
    (i₀ : Fin p) (corner : (0,0) ∈ t i₀)
    (b : Cell) (x y : ℤ) (w : Bool) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (ntriv : ¬ (w = false ∧ x = 1 ∧ y = 1))
    (symm : t i₀ = (t i₀).image (fun z => (b.1 + x * (if w then z.2 else z.1),
        b.2 + y * (if w then z.1 else z.2)))) : ∀ i, Straight (t i) := by
  suffices Straight (t i₀) from fun i => straight_congruent this (hg i₀ i)
  by_contra nb
  have hp2 : 2 < p := by
    have he := hp.two_le
    by_contra! bad
    obtain ⟨z,hz,hn⟩ := Finset.exists_mem_ne
      (show 1 < (t i₀).card by rw [(hc i₀).1]; omega) (0,0)
    have bounds := (hb z).mp ⟨i₀,hz⟩
    by_cases h : z.1 = 0
    · have hn' : z.2 ≠ 0 := fun h' => hn (Prod.ext h h')
      exact nb (straight_of_span p (t i₀) (hc i₀).1 (hc i₀).2 true (0,0) z corner hz rfl
        (show z.2 = (p : ℤ)-1 by omega))
    · exact nb (straight_of_span p (t i₀) (hc i₀).1 (hc i₀).2 false (0,0) z corner hz rfl
        (show z.1 = (p : ℤ)-1 by omega))
  obtain ⟨a,sx,sy,sw,hx',hy',h0,h1,h2,place⟩ := motion_witness t i₀ hg
  obtain ⟨sep,_⟩ := strengthened_tiling hp hp2 t hc hd hb i₀ corner nb a sx sy sw hx' hy' h0 h1 h2 place
  exact ntriv (rigid_profile hp (t i₀) (fun z hz => (hb z).mp ⟨i₀,hz⟩) sep b x y w hx hy symm)

theorem orientation_count {p : ℕ} (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (i₀ : Fin p) (h0 : sw i₀ = false) (h1 : sx i₀ = 1) (h2 : sy i₀ = 1)
    (mix : ∃ i, sw i = true) (ne : ¬ ∀ i, sy i = sx i)
    (pair : ∃ i j, sw i = sw j ∧ sx i = -sx j ∧ sy i = -sy j) :
    let count := (Finset.univ.image fun i => (sw i,sx i,sy i)).card
    3 ≤ count ∧ (count = 3 → ∀ i, sy i = if sw i then -sx i else sx i) := by
  intro count
  let f := fun i => (sw i,sx i,sy i)
  obtain ⟨i,j,hij,xij,yij⟩ := pair
  obtain ⟨l,hl⟩ := mix
  have kind : ∃ k, sw k ≠ sw i := by
    cases he : sw i
    · exact ⟨l,by simp [hl]⟩
    · exact ⟨i₀,by simp [h0]⟩
  obtain ⟨k,hk⟩ := kind
  have diff : f i ≠ f j := by
    intro eq
    have he : sx i = sx j := congrArg (fun t => t.2.1) eq
    have := hx i
    omega
  have dik : f i ≠ f k := fun h => hk (congrArg Prod.fst h.symm)
  have djk : f j ≠ f k := fun h => hk ((congrArg Prod.fst h.symm).trans hij.symm)
  let S := ({f i, f j, f k} : Finset (Bool × ℤ × ℤ))
  have small : S ⊆ Finset.univ.image f := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  have three : S.card = 3 := by simp [S,diff,dik,djk]
  refine ⟨three ▸ Finset.card_le_card small,?_⟩
  intro eq
  have all : S = Finset.univ.image f := Finset.eq_of_subset_of_card_le small (eq.trans three.symm).le
  have cases3 (a) : f a = f i ∨ f a = f j ∨ f a = f k := by
    have hm : f a ∈ S := all.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)
    simpa [S] using hm
  have agree (a b) (eqs : sw a = sw b) : (sy a = sx a ↔ sy b = sx b) := by
    have ca := cases3 a
    have cb := cases3 b
    simp only [f,Prod.mk.injEq] at ca cb
    rcases ca with ⟨ha,hx',hy'⟩|⟨ha,hx',hy'⟩|⟨ha,hx',hy'⟩ <;>
      rcases cb with ⟨hb,hx'',hy''⟩|⟨hb,hx'',hy''⟩|⟨hb,hx'',hy''⟩ <;>
      first | omega | (exfalso; apply hk; grind)
  have base (a) (ha : sw a = false) : sy a = sx a :=
    (agree a i₀ (ha.trans h0.symm)).mpr (h2.trans h1.symm)
  obtain ⟨b,hb⟩ := not_forall.mp ne
  have sb : sw b = true := by cases hh : sw b; exact (hb (base b hh)).elim; rfl
  intro a
  cases ha : sw a
  · exact base a ha
  · have bad : sy a ≠ sx a := fun h => hb ((agree a b (ha.trans sb.symm)).mp h)
    have := hx a
    have := hy a
    simp only [↓reduceIte]
    omega

theorem orientation_barrier {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (t : Fin p → Finset Cell) (hc : ∀ i, (t i).card = p ∧ SideConnected (t i))
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (hb : ∀ z : Cell, (∃ i, z ∈ t i) ↔
        0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))
    (i₀ : Fin p) (corner : (0,0) ∈ t i₀)
    (a : Fin p → Cell) (sx sy : Fin p → ℤ) (sw : Fin p → Bool)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1) (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (h0 : sw i₀ = false) (h1 : sx i₀ = 1) (h2 : sy i₀ = 1)
    (place : ∀ i, t i = (t i₀).image fun z =>
      ( (a i).1 + sx i * (if sw i then z.2 else z.1),
        (a i).2 + sy i * (if sw i then z.1 else z.2))) :

    let count := (Finset.univ.image fun i => (sw i,sx i,sy i)).card
    ¬ Straight (t i₀) →
    3 ≤ count ∧
    (count = 3 → ∀ i, sy i = if sw i then -sx i else sx i) ∧
    ((∀ i, sy i = if sw i then -sx i else sx i) → p % 4 = 1) := by
  intro count nb
  obtain ⟨_,mix,ne,pair,det⟩ := strengthened_tiling hp hp2 t hc hd hb i₀ corner nb a sx sy sw hx hy h0 h1 h2 place
  obtain ⟨lo,rot⟩ := orientation_count sx sy sw hx hy i₀ h0 h1 h2 mix ne pair
  exact ⟨lo,rot,fun hr => (rotation_arithmetic hp hp2 sx sy sw hx i₀ h0 h1 mix det hr).1⟩

end OMA.R_mo_487157_R3
