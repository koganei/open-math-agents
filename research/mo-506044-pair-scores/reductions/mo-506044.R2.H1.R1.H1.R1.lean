import OMAReductions.R_mo_506044_R2_H1_R1

/-!
# The single-edge bound for v ≥ 32k and bounded support for v ≥ 9k

Source: https://mathoverflow.net/questions/506044 (Brendan McKay)
Credit: @koganei
Uses: the variational setup of @gearashi in the parent reduction.
The bounded support question was inspired by the parent board compactness
discussion by @yuka30240 (#2453837, #2453871, #2453950). The linear
threshold and the small edge correlation strategy were inspired by
@DoyeonKim3604 (#2405012, a paper argument for v ≥ 64k) and the
compressed projection of @bobjones523 (cited there as #914229). The
transposition argument below uses no unverified mathematical input.
The lower bound uses single_moment from the first reduction R2.

We use unnormalized moments. The difference between a pair score and its
image under a transposition is a linear score on each of two oriented
subslices. We compute its exact fourth moment. Cubic stationarity gives
a lower bound on this moment and also bounds the sum of the linear
score over each event that marks an additional vertex. These bounds can
contradict each other, forcing invariance under that transposition.

For v ≥ 32k we compute the exact least constant and characterize all
equality cases on the original pair weights. Compare two blocks containing
a prescribed edge. When its
endpoints are replaced by two new vertices, the mixed second difference
is independent of the rest of the block. Averaging the squared difference
over replacements gives a projection estimate on the edge event. If a
global maximizer attained at least the single-edge ratio without being
proportional to a single edge indicator, every edge event would have
small second moment. Selecting a vertex with small weighted second and fourth moments
then forces every transposition through it to preserve the score. A
constant score has strictly smaller ratio. The score map determines
all weights on pairs, so this also characterizes equality in the original
variables, including the all-zero case.

For v ≥ 9k, even at a stationary point, the transposition bounds rule out
changes away from a bounded set of vertices. To bound the size of that
set, compute the transposition Laplacian of the score, then bound the
total variation of the marginal second and fourth moments. This leaves
only the ranges 2k ≤ v < 9k and 9k ≤ v < 32k. In the latter range scores
depend on a bounded set, with at most 94 vertices once v ≥ 24k.
-/

namespace OMA.R_mo_506044_R2_H1_R1_H1_R1

open Finset
open OMA.S_mo_506044

section Linear

variable {α : Type} [DecidableEq α]

lemma star_step (V : Finset α) (k : ℕ) (A : Finset α) (a : α → ℝ)
    (f : Finset α → ℝ) :
    (∑ T ∈ (V.powersetCard k).filter (A ⊆ ·), (∑ i ∈ T, a i) * f T) =
    ∑ i ∈ V, a i * ∑ T ∈ (V.powersetCard k).filter (insert i A ⊆ ·), f T := by
  calc
    _ = ∑ T ∈ V.powersetCard k, ∑ i ∈ V,
        a i * (if insert i A ⊆ T then f T else 0) := by
      rw [sum_filter]
      refine sum_congr rfl (fun T hT => ?_)
      by_cases h : A ⊆ T
      · simp only [insert_subset_iff,h,and_true,if_true,mul_ite,mul_zero,← sum_filter,
          sum_mul]
        rw [filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
      · simp [insert_subset_iff,h]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_filter,mul_sum]

omit [DecidableEq α] in
lemma replace_subsum {V A : Finset α} (hA : A ⊆ V) (f g : α → ℝ)
    (G : α → ℝ) (hf : ∀ i ∈ A, G i = f i) (hg : ∀ i ∈ V, i ∉ A → G i = g i) :
    (∑ i ∈ V, G i) = (∑ i ∈ V, g i) + ∑ i ∈ A, (f i - g i) := by
  have he : ∑ i ∈ V, (G i - g i) = ∑ i ∈ A, (f i - g i) := calc
    _ = ∑ i ∈ A, (G i - g i) := (sum_subset hA (by
          intro i hi ha
          rw [hg i hi ha, sub_self])).symm
    _ = _ := sum_congr rfl (fun i hi => by rw [hf i hi])
  rw [sum_sub_distrib] at he
  linarith

lemma star_linear {V : Finset α} {k : ℕ} {N : ℕ → ℝ}
    (hN : ∀ A ⊆ V, A.card ≤ 4 →
      (((V.powersetCard k).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (a : α → ℝ) {A : Finset α} (hA : A ⊆ V) (hd : A.card ≤ 3) :
    (∑ T ∈ (V.powersetCard k).filter (A ⊆ ·), ∑ i ∈ T, a i) =
      N (A.card+1) * (∑ i ∈ V, a i) +
      (N A.card - N (A.card+1)) * (∑ i ∈ A, a i) := by
  have hstep := star_step V k A a (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hstep
  rw [hstep, replace_subsum hA (fun i => a i * N A.card) (fun i => a i * N (A.card+1))]
  · rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
    ring
  · intro i hi
    rw [insert_eq_of_mem hi,hN A hA (by omega)]
  · intro i hi hn
    rw [hN _ (insert_subset hi hA) (by rw [card_insert_of_notMem hn]; omega),
      card_insert_of_notMem hn]

lemma star_square {V : Finset α} {k : ℕ} {N : ℕ → ℝ}
    (hN : ∀ A ⊆ V, A.card ≤ 4 →
      (((V.powersetCard k).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (a : α → ℝ) {A : Finset α} (hA : A ⊆ V) (hd : A.card ≤ 2) :
    (∑ T ∈ (V.powersetCard k).filter (A ⊆ ·), (∑ i ∈ T, a i)^2) =
      N (A.card+2) * (∑ i ∈ V, a i)^2 +
      (N (A.card+1) - N (A.card+2)) * ((∑ i ∈ V, a i^2) -
        (∑ i ∈ A, a i^2) + 2*(∑ i ∈ V, a i)*(∑ i ∈ A, a i)) +
      (N A.card - 2*N (A.card+1) + N (A.card+2)) * (∑ i ∈ A, a i)^2 := by
  let x := ∑ i ∈ V, a i
  let y := ∑ i ∈ A, a i
  let c := N A.card
  let d := N (A.card+1)
  let e := N (A.card+2)
  let f := fun i => a i * (d*x+(c-d)*y)
  let g := fun i => a i * (e*x+(d-e)*y) + a i^2*(d-e)
  have hstep := star_step V k A a (fun T => ∑ i ∈ T, a i)
  simp only [← sq] at hstep
  rw [hstep, replace_subsum hA f g]
  · unfold f g
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]
    simp only [← sum_mul]
    unfold x y c d e
    ring
  · intro i hi
    rw [insert_eq_of_mem hi,star_linear hN a hA (by omega)]
  · intro i hi hn
    rw [star_linear hN a (insert_subset hi hA) (by rw [card_insert_of_notMem hn]; omega),
      card_insert_of_notMem hn, sum_insert hn]
    unfold g x d y e
    ring

lemma lin_second {V : Finset α} {k : ℕ} {N : ℕ → ℝ}
    (hN : ∀ A ⊆ V, A.card ≤ 4 →
      (((V.powersetCard k).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (a : α → ℝ) :
    (∑ T ∈ V.powersetCard k, (∑ i ∈ T, a i)^2) =
      (N 1-N 2) * (∑ i ∈ V, a i^2) + N 2 * (∑ i ∈ V, a i)^2 := by
  simpa [add_comm] using star_square hN a (empty_subset V) (by simp)

end Linear

section Fourth

variable {α : Type} [DecidableEq α]

lemma double_star (V : Finset α) (k : ℕ) (a : α → ℝ) :
    (∑ T ∈ V.powersetCard k, (∑ i ∈ T, a i)^4) =
      ∑ i ∈ V, ∑ j ∈ V, (a i * a j) *
        (∑ T ∈ (V.powersetCard k).filter ({i,j} ⊆ ·), (∑ u ∈ T, a u)^2) := by
  have h := star_step V k ∅ a (fun T => (∑ i ∈ T, a i)*(∑ i ∈ T, a i)^2)
  have he (x : ℝ) : x*(x*x^2) = x^4 := by ring
  simp only [he,empty_subset,filter_true] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  rw [star_step, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [insert_empty_eq, mul_assoc, show ({i,j} : Finset α) = {j,i} by ext; simp [or_comm]]

/-- Expand a fourth power by marking two vertices, then taking the remaining
second moment on their common star. The two marks may coincide. -/
lemma raw_fourth {V : Finset α} {k : ℕ} {N : ℕ → ℝ}
    (hN : ∀ A ⊆ V, A.card ≤ 4 →
      (((V.powersetCard k).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (a : α → ℝ) :
    let A := ∑ i ∈ V, a i
    let B := ∑ i ∈ V, a i^2
    let C := ∑ i ∈ V, a i^3
    let D := ∑ i ∈ V, a i^4
    (∑ T ∈ V.powersetCard k, (∑ i ∈ T, a i)^4) =
      (N 1-7*N 2+12*N 3-6*N 4)*D + 4*(N 2-3*N 3+2*N 4)*A*C +
      3*(N 2-2*N 3+N 4)*B^2 + 6*(N 3-N 4)*A^2*B + N 4*A^4 := by
  intro A B C D
  let u := N 4*A^2+(N 3-N 4)*B
  let v := 2*(N 3-N 4)*A
  let w := N 2-3*N 3+2*N 4
  let z := 2*(N 2-2*N 3+N 4)
  let d := (N 3-N 4)*A^2+(N 2-2*N 3+N 4)*B
  let e := 2*(N 2-3*N 3+2*N 4)*A
  let f := N 1-7*N 2+12*N 3-6*N 4
  let G := fun i j => a i * a j * u + a i^2 * a j * v + a i * a j^2 * v +
    a i^3 * a j * w + a i * a j^3 * w + a i^2 * a j^2 * z
  let H := fun i => a i^2*d + a i^3*e + a i^4*f
  have ht : ∀ i ∈ V, ∀ j ∈ V, (a i * a j) *
      (∑ T ∈ (V.powersetCard k).filter ({i,j} ⊆ ·), (∑ r ∈ T, a r)^2) =
      G i j + (if i = j then H i else 0) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      rw [insert_eq_of_mem (mem_singleton_self i),
        star_square hN a (singleton_subset_iff.mpr hi) (by simp)]
      simp only [card_singleton, sum_singleton, if_true]
      unfold G H u v w z d e f A B
      norm_num
      ring
    · have hsub : ({i,j} : Finset α) ⊆ V := insert_subset hi (singleton_subset_iff.mpr hj)
      have hn : i ∉ ({j} : Finset α) := by simpa
      rw [star_square hN a hsub (by simp [hn])]
      simp only [card_insert_of_notMem hn, card_singleton, sum_insert hn,
        sum_singleton, if_neg hij, add_zero]
      unfold G u v w z A B
      norm_num
      ring
  rw [double_star]
  have heq : (∑ i ∈ V, ∑ j ∈ V, (a i * a j) *
        (∑ T ∈ (V.powersetCard k).filter ({i,j} ⊆ ·), (∑ r ∈ T, a r)^2)) =
      (∑ i ∈ V, ∑ j ∈ V, G i j) + (∑ i ∈ V, H i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [sum_congr rfl (ht i hi),sum_add_distrib]
    simp [hi]
  rw [heq]
  have hG : (∑ i ∈ V, ∑ j ∈ V, G i j) =
      A*A*u+B*A*v+A*B*v+C*A*w+A*C*w+B*B*z := by
    unfold G A B C
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
  have hH : (∑ i ∈ V, H i) = B*d+C*e+D*f := by
    unfold H B C D
    simp only [sum_add_distrib, ← sum_mul]
  rw [hG,hH]
  unfold u v w z d e f
  ring

end Fourth

section Choose

variable {α : Type} [DecidableEq α]

lemma subset_count {A V : Finset α} (k : ℕ) (hA : A ⊆ V) :
    (((V.powersetCard k).filter (A ⊆ ·)).card : ℝ) =
      if A.card ≤ k then ((V.card-A.card).choose (k-A.card) : ℝ) else 0 := by
  split_ifs with h
  · rw [card_filter_powersetCard_subset A V k hA h]
  · have he : (V.powersetCard k).filter (A ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro T hT hsub
      apply h
      rw [← (mem_powersetCard.mp hT).2]
      exact card_le_card hsub
    rw [he,card_empty,Nat.cast_zero]

lemma slice_rec {n m : ℕ} (hmn : m ≤ n) (d : ℕ) :
    let N := fun d => if d ≤ m then ((n-d).choose (m-d) : ℝ) else 0
    ((n-d : ℕ) : ℝ) * N (d+1) = ((m-d : ℕ) : ℝ) * N d := by
  intro N
  by_cases h : d+1 ≤ m
  · have he := Nat.add_one_mul_choose_eq (n-(d+1)) (m-(d+1))
    rw [show n-(d+1)+1 = n-d by omega,show m-(d+1)+1 = m-d by omega] at he
    simp only [N,if_pos h,if_pos (show d ≤ m by omega)]
    exact_mod_cast he.trans (mul_comm _ _)
  · simp [N,h,show m-d = 0 by omega]

lemma slice_rates {u : ℕ} (hu : 5 ≤ u) {n m : ℕ} (hm : 2 ≤ m) (hv : u*m ≤ n) :
    let N := fun d => if d ≤ m then ((n-d).choose (m-d) : ℝ) else 0
    (u:ℝ)*N 2 ≤ N 1 ∧ (u:ℝ)*N 3 ≤ N 2 ∧ (u:ℝ)*N 4 ≤ N 3 ∧ N 1*N 3 ≤ N 2^2 := by
  intro N
  have hnm : 5*m ≤ n := (Nat.mul_le_mul_right _ hu).trans hv
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hn (d : ℕ) : 0 ≤ N d := by unfold N; split <;> positivity
  have hrec (d : ℕ) : ((n-d : ℕ) : ℝ) * N (d+1) = ((m-d : ℕ) : ℝ) * N d :=
    slice_rec (by omega) _
  have hmono (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) : (u:ℝ)*N (d+1) ≤ N d := by
    have hpos : 0 < ((n-d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-d by omega)
    apply le_of_mul_le_mul_left _ hpos
    have hc : (u:ℝ)*((m-d : ℕ) : ℝ) ≤ ((n-d : ℕ) : ℝ) := by
      have hd0 : d ≤ u*d := by
        simpa using Nat.mul_le_mul_right d (show 1 ≤ u by omega)
      exact_mod_cast (show u*(m-d) ≤ n-d by rw [Nat.mul_sub]; omega)
    linarith only [mul_le_mul_of_nonneg_right hc (hn d),congrArg (fun x : ℝ => (u:ℝ)*x) (hrec d)]
  refine ⟨hmono 1 le_rfl (by decide),hmono 2 (by decide) (by decide),
    hmono 3 (by decide) le_rfl,?_⟩
  have hpos : 0 < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
  have he : ((n-1 : ℕ) : ℝ) * N 3 ≤ ((m-1 : ℕ) : ℝ) * N 2 := by
    rw [show n-1 = n-2+1 by omega, show m-1 = m-2+1 by omega,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,add_mul,hrec 2]
    linarith only [hmono 2 (by decide) (by decide),mul_le_mul_of_nonneg_right hu1 (hn 3)]
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,← hrec 1,mul_right_comm]
  linarith only [mul_le_mul_of_nonneg_right he (hn 2)]

end Choose

section Swap

variable {α : Type} [DecidableEq α]

lemma score_insert (W : Finset α → ℝ) (T : Finset α) {i : α} (hi : i ∉ T) :
    (∑ e ∈ (insert i T).powersetCard 2, W e) =
      (∑ e ∈ T.powersetCard 2, W e) + (∑ r ∈ T, W {i,r}) := by
  rw [powersetCard_succ_insert hi 1,powersetCard_one,map_eq_image,
    image_image,sum_union]
  · rw [sum_image]
    · rfl
    · intro a ha b hb hab
      change insert i ({a} : Finset α) = insert i ({b} : Finset α) at hab
      have hai : a ≠ i := by rintro rfl; exact hi ha
      have h : a ∈ ({i,b} : Finset α) := hab ▸ mem_insert_of_mem (mem_singleton_self a)
      simpa [hai] using h
  · apply disjoint_left.mpr
    intro e he h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact hi ((mem_powersetCard.mp he).1 (mem_insert_self _ _))

lemma swap_mem (T : Finset α) (i j r : α) :
    r ∈ T.map (Equiv.swap i j).toEmbedding ↔ Equiv.swap i j r ∈ T := by
  rw [mem_map_equiv,Equiv.symm_swap]

lemma swap_twice (T : Finset α) (i j : α) :
    (T.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = T := by
  ext r
  rw [swap_mem,swap_mem,Equiv.swap_apply_self]

lemma swap_fixed (T : Finset α) (i j : α) (h : i ∈ T ↔ j ∈ T) :
    T.map (Equiv.swap i j).toEmbedding = T := by
  ext r
  rw [swap_mem]
  by_cases hi : r = i
  · subst r
    rwa [Equiv.swap_apply_left,iff_comm]
  by_cases hj : r = j
  · subst r
    rwa [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma swap_insert (T : Finset α) (i j : α) (hi : i ∉ T) (hj : j ∉ T) :
    (insert i T).map (Equiv.swap i j).toEmbedding = insert j T := by
  rw [map_insert,swap_fixed T i j (by simp [hi,hj])]
  simp

variable [Fintype α]

lemma swap_sum (k : ℕ) (i j : α) (G : Finset α → ℝ) :
    (∑ T ∈ (univ : Finset α).powersetCard k, G (T.map (Equiv.swap i j).toEmbedding)) =
    ∑ T ∈ (univ : Finset α).powersetCard k, G T := by
  have hm (T : Finset α) (hT : T ∈ (univ : Finset α).powersetCard k) :
      T.map (Equiv.swap i j).toEmbedding ∈ (univ : Finset α).powersetCard k := by
    simp [mem_powersetCard, (mem_powersetCard.mp hT).2]
  refine sum_bij (fun T _ => T.map (Equiv.swap i j).toEmbedding) hm ?_ ?_ (by intros; rfl)
  · intro T _ U _ he
    simpa only [swap_twice] using congrArg (Finset.map (Equiv.swap i j).toEmbedding) he
  · exact fun U hU => ⟨_,hm U hU,swap_twice U i j⟩

lemma side_sum {k : ℕ} (hk : 1 ≤ k) {i j : α} (hij : i ≠ j) (G : Finset α → ℝ) :
    (∑ T ∈ ((univ : Finset α).powersetCard k).filter (fun T => i ∈ T ∧ j ∉ T), G T) =
    ∑ T ∈ ((univ.erase i).erase j).powersetCard (k-1), G (insert i T) := by
  symm
  have hx (T : Finset α) (h : T ∈ ((univ.erase i).erase j).powersetCard (k-1)) :
      i ∉ T ∧ j ∉ T := by
    exact ⟨fun hi => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp h).1 hi)).2).1 rfl,
      fun hj => (mem_erase.mp ((mem_powersetCard.mp h).1 hj)).1 rfl⟩
  refine sum_bij (fun T _ => insert i T) ?_ ?_ ?_ (by intros; rfl)
  · intro T h
    obtain ⟨hi,hj⟩ := hx T h
    simp [mem_powersetCard,card_insert_of_notMem hi,(mem_powersetCard.mp h).2,hij.symm,hj,
      Nat.sub_add_cancel hk]
  · intro T hT U hU he
    simpa only [erase_insert (hx T hT).1,erase_insert (hx U hU).1] using
      congrArg (fun T : Finset α => T.erase i) he
  · intro T hT
    obtain ⟨hc,hi,hj⟩ := mem_filter.mp hT
    refine ⟨T.erase i,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase hi⟩
    · intro r hr
      obtain ⟨hri,hrT⟩ := mem_erase.mp hr
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨hri,mem_univ _⟩⟩
    · rw [card_erase_of_mem hi,(mem_powersetCard.mp hc).2]

end Swap

section SwapDifference

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Each orientation contributes one copy of the moment of a linear score. -/
lemma derivative_moment {k : ℕ} (hk : 1 ≤ k) {i j : α} (hij : i ≠ j)
    (W : Finset α → ℝ) {p : ℕ} (hp : 0 < p) (hev : Even p) :
    let S := (univ : Finset α).powersetCard k
    let V := (univ.erase i).erase j
    let F := fun T : Finset α => ∑ e ∈ T.powersetCard 2, W e
    let D := fun T => F T - F (Finset.map (Equiv.swap i j).toEmbedding T)
    let a := fun r => W {i,r} - W {j,r}
    (∑ T ∈ S, D T ^ p) = 2*(∑ T ∈ V.powersetCard (k-1), (∑ r ∈ T, a r)^p) := by
  intro S V F D a
  let G := fun T => if i ∈ T ∧ j ∉ T then D T ^ p else 0
  have h (T : Finset α) :
      D T ^ p = G T + G (T.map (Equiv.swap i j).toEmbedding) := by
    have hneg : D (T.map (Equiv.swap i j).toEmbedding) = -(D T) := by
      unfold D
      rw [swap_twice,neg_sub]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp only [G,swap_mem,Equiv.swap_apply_left,Equiv.swap_apply_right,hneg,hev.neg_pow] <;>
      simp [hi,hj]
    all_goals simp [D,swap_fixed T i j (by simp [hi,hj]),hp.ne']
  rw [sum_congr rfl (fun T _ => h T),sum_add_distrib,swap_sum,← two_mul]
  congr 1
  unfold G
  rw [← sum_filter,side_sum hk hij]
  apply sum_congr rfl
  intro T hT
  have hsub := (mem_powersetCard.mp hT).1
  have hti : i ∉ T := fun hi => (mem_erase.mp (mem_erase.mp (hsub hi)).2).1 rfl
  have htj : j ∉ T := fun hj => (mem_erase.mp (hsub hj)).1 rfl
  unfold D F a
  rw [swap_insert T i j hti htj,score_insert W T hti,score_insert W T htj,
    add_sub_add_left_eq_sub,sum_sub_distrib]

end SwapDifference

section Critical

variable {α : Type} [DecidableEq α] [Fintype α]

lemma critical_identity {k : ℕ} (F : Finset α → ℝ) (i j : α) (M : ℝ) :
    let S := (univ : Finset α).powersetCard k
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    (∑ T ∈ S, (F T^3 - M * F T) * G T) = 0 →
    (∑ T ∈ S, (F T^3 - M * F T) * F T) = 0 →
    M*(∑ T ∈ S, (F T - G T)^2) = ∑ T ∈ S, (F T^3-G T^3)*(F T-G T) := by
  intro S G hfg hff
  let u := fun T => (F T^3-M*F T)*(F T-G T)
  have hu : (∑ T ∈ S, u T) = 0 := by
    simp only [u,mul_sub,sum_sub_distrib] at *
    linarith only [hff,hfg]
  apply sub_eq_zero.mp
  rw [mul_sum,← sum_sub_distrib]
  calc
    _ = ∑ T ∈ S, (-u T - u (T.map (Equiv.swap i j).toEmbedding)) := by
      refine sum_congr rfl (fun T _ => ?_)
      unfold u G
      rw [swap_twice]; ring
    _ = 0 := by rw [sum_sub_distrib,sum_neg_distrib,swap_sum,hu]; ring

lemma energy_compare (x y : ℝ) : 3*(x^2-y^2)^2 ≤ 4*(x^3-y^3)*(x-y) := by
  linarith only [sq_nonneg ((x-y)^2)]

lemma moment_triangle (x y : ℝ) : 2*(x^2+x*y+y^2) ≤ 3*(x^2+y^2) := by
  linarith only [sq_nonneg (x-y)]

lemma critical_bounds {k : ℕ} (F : Finset α → ℝ) (i j : α) (M : ℝ) :
    let S := (univ : Finset α).powersetCard k
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let E := ∑ T ∈ S, (F T - G T)^2
    M*E = (∑ T ∈ S, (F T^3-G T^3)*(F T-G T)) →
      3*(∑ T ∈ S, (F T^2-G T^2)^2) ≤ 4*M*E ∧
      M*E ≤ 3*(∑ T ∈ S, (F T-G T)^2*F T^2) := by
  intro S G E h
  constructor
  · rw [mul_assoc,h,mul_sum,mul_sum]
    exact sum_le_sum fun T _ => by simpa only [mul_assoc] using energy_compare (F T) (G T)
  · let u := fun T => (F T-G T)^2*F T^2
    have hu : 2*(M*E) ≤ 3*((∑ T ∈ S, u T)+(∑ T ∈ S, u (T.map (Equiv.swap i j).toEmbedding))) := by
      rw [h, ← sum_add_distrib,mul_sum,mul_sum]
      apply sum_le_sum
      intro T _
      have ht := mul_le_mul_of_nonneg_left (moment_triangle (F T) (G T))
        (sq_nonneg (F T-G T))
      unfold u G at *
      rw [swap_twice]
      linarith only [ht]
    rw [swap_sum] at hu
    unfold u at hu
    linarith only [hu]

end Critical

section Matrix

variable {α : Type} [DecidableEq α]

lemma pair_sum (W : Finset α → ℝ) (T : Finset α) :
    let c := fun i j => if i = j then (0:ℝ) else W {i,j}
    (∑ i ∈ T, ∑ j ∈ T, c i j) = 2 * (∑ e ∈ T.powersetCard 2, W e) := by
  intro c
  induction T using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.mpr (show (∅ : Finset α).card < 2 by simp)]
  | @insert i T hi ih =>
    rw [score_insert W T hi,sum_insert hi,sum_insert hi]
    have hu : (∑ r ∈ T, c i r) = ∑ r ∈ T, W {i,r} :=
      sum_congr rfl (fun r hr => if_neg (by rintro rfl; contradiction))
    have hv : ∀ r ∈ T, c r i = W {i,r} := by
      intro r hr
      have hri : r ≠ i := by rintro rfl; contradiction
      simp [c,hri,show ({r,i} : Finset α) = {i,r} by ext; simp [or_comm]]
    simp only [sum_insert hi,sum_add_distrib,ih,sum_congr rfl hv,hu,
      show c i i = 0 by simp [c]]
    ring

lemma pair_derivative (W : Finset α → ℝ) (T : Finset α) (i j : α)
    (hi : i ∈ T) (hj : j ∉ T) :
    let c := fun i j => if i = j then (0:ℝ) else W {i,j}
    let F := fun U : Finset α => ∑ e ∈ U.powersetCard 2, W e
    F T - F (T.map (Equiv.swap i j).toEmbedding) =
       (∑ r ∈ T, c i r) - (∑ r ∈ T, c j r) + c j i := by
  intro c F
  have hti := notMem_erase i T
  have htj : j ∉ T.erase i := fun h => hj (mem_of_mem_erase h)
  have hi' : ∀ r ∈ T.erase i, c i r = W {i,r} :=
    fun r hr => if_neg (mem_erase.mp hr).1.symm
  have hj' : ∀ r ∈ T.erase i, c j r = W {j,r} :=
    fun r hr => if_neg (by rintro rfl; contradiction)
  conv_lhs => rw [← insert_erase hi]
  unfold F
  rw [swap_insert (T.erase i) i j hti htj,score_insert W _ hti,score_insert W _ htj,
    ← add_sum_erase _ _ hi,← add_sum_erase _ (c j) hi,
    sum_congr rfl hi',sum_congr rfl hj',show c i i = 0 by simp [c]]
  ring

variable [Fintype α]

lemma orient_swaps (F : Finset α → ℝ) (T : Finset α) :
    let D := fun i j => F T - F (T.map (Equiv.swap i j).toEmbedding)
    (∑ i, ∑ j, D i j) = 2 * (∑ i ∈ T, ∑ j ∈ univ \ T, D i j) := by
  intro D
  let X := fun i j => if i ∈ T ∧ j ∉ T then D i j else 0
  have he (i j : α) : D i j = X i j + X j i := by
    have hd : D j i = D i j := by unfold D; rw [Equiv.swap_comm j i]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [X,hi,hj,hd]
    all_goals simp [D,swap_fixed T i j (by simp [hi,hj])]
  have hx : (∑ i, ∑ j, X i j) = ∑ i ∈ T, ∑ j ∈ univ \ T, D i j := by
    calc
      _ = ∑ i ∈ T, ∑ j, X i j := by
        symm
        apply sum_subset (subset_univ T)
        intro i _ hi
        simp [X,hi]
      _ = _ := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [← filter_notMem_eq_sdiff,sum_filter]
        simp [X,hi]
  calc
    _ = ∑ i, ∑ j, (X i j + X j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => X j i),hx,two_mul]

end Matrix

section Laplace

variable {v k : ℕ}

/-- The sum over ordered transpositions acts on the score by a scalar
plus a linear term coming from the row sums of the weight matrix. -/
lemma pair_laplace (W : Finset (Fin v) → ℝ) (T : Finset (Fin v)) (hT : T.card = k) :
    let c := fun i j => if i = j then (0:ℝ) else W {i,j}
    let F := fun U : Finset (Fin v) => ∑ e ∈ U.powersetCard 2, W e
    let b := fun i => ∑ j, c j i
    (∑ i, ∑ j, (F T - F (T.map (Equiv.swap i j).toEmbedding))) =
      4*((v:ℝ)-1)*F T - 2*((k:ℝ)-1)*(∑ r ∈ T, b r) := by
  intro c F b
  let C := fun i => ∑ r ∈ T, c i r
  have hCT : (∑ i ∈ T, C i) = 2*F T := pair_sum W T
  have hCV : (∑ i, C i) = ∑ r ∈ T, b r := by unfold C b; rw [sum_comm]
  have hCD : (∑ j ∈ univ \ T, C j) = (∑ r ∈ T, b r)-2*F T := by
    rw [← hCT,← hCV,eq_sub_iff_add_eq,sum_sdiff (subset_univ T)]
  have hK : k ≤ v := by simpa [hT] using card_le_univ T
  have hU : ((univ \ T).card : ℝ) = v - (k:ℝ) := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin,hT,Nat.cast_sub hK]
  rw [orient_swaps F T]
  have ht : (∑ i ∈ T, ∑ j ∈ univ \ T, (F T-F (T.map (Equiv.swap i j).toEmbedding))) =
      (∑ i ∈ T, ∑ _j ∈ univ \ T, C i) - (∑ _i ∈ T, ∑ j ∈ univ \ T, C j) +
      (∑ i ∈ T, ∑ j ∈ univ \ T, c j i) := by
    simp only [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    refine sum_congr rfl fun j hj => pair_derivative W T i j hi (mem_sdiff.mp hj).2
  have hflip : (∑ i ∈ T, ∑ j ∈ univ \ T, c j i) = ∑ j ∈ univ \ T,C j := by
    rw [sum_comm]
  rw [ht,hflip]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,hCT,hCD,hT,hU]
  ring

lemma pair_star (S : Finset (Finset (Fin v))) (W : Finset (Fin v) → ℝ)
    (G : Finset (Fin v) → ℝ) :
    let c := fun i j => if i = j then (0:ℝ) else W {i,j}
    let F := fun U : Finset (Fin v) => ∑ e ∈ U.powersetCard 2, W e
    2*(∑ T ∈ S, F T * G T) =
      ∑ i, ∑ j, c i j * (∑ T ∈ S.filter ({i,j} ⊆ ·), G T) := by
  intro c F
  rw [mul_sum]
  have hh (T : Finset (Fin v)) :
      2*(F T*G T) = ∑ i, ∑ j, c i j * (if {i,j} ⊆ T then G T else 0) := by
    rw [← mul_assoc,← pair_sum W T,sum_mul]
    calc
      _ = ∑ i ∈ T, ∑ j, c i j * (if {i,j} ⊆ T then G T else 0) := by
        apply sum_congr rfl
        intro i hi
        simp only [insert_subset_iff,singleton_subset_iff,hi,true_and,mul_ite,mul_zero,
          ← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
        rfl
      _ = _ := by
        apply sum_subset (subset_univ T)
        intro i _ hi
        simp [insert_subset_iff,hi]
  rw [sum_congr rfl fun T _ => hh T,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [sum_filter,mul_sum]

lemma pair_positive (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 9*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let c := fun i j => if i = j then (0:ℝ) else W {i,j}
    let F := fun U : Finset (Fin v) => ∑ e ∈ U.powersetCard 2, W e
    let b := fun i => ∑ j, c j i
    0 ≤ (∑ T ∈ S, F T * (∑ r ∈ T, b r)) := by
  intro S c F b
  let N := fun d => if d ≤ k then ((v-d).choose (k-d) : ℝ) else 0
  have hN : ∀ A ⊆ (univ : Finset (Fin v)), A.card ≤ 4 →
      (((univ.powersetCard k).filter (A ⊆ ·)).card : ℝ) = N A.card := by
    intro A h _
    rw [subset_count k h,card_univ,Fintype.card_fin]
  have hn (d : ℕ) : 0 ≤ N d := by unfold N; split <;> positivity
  have h23 : 5*N 3 ≤ N 2 := (slice_rates (u:=5) (by decide) (by omega : 2 ≤ k) (by omega : 5*k ≤ v)).2.1
  have hd : 0 ≤ N 2-N 3 := by linarith only [hn 3,h23]
  have hc (i j : Fin v) : c i j = c j i := by
    simp only [c,eq_comm (a:=i) (b:=j),show ({i,j} : Finset (Fin v)) = {j,i} by
      ext; simp [or_comm]]
  have hb (i : Fin v) : ∑ j, c i j = b i := sum_congr rfl (fun j _ => hc i j)
  let B := ∑ j,b j
  have he (i j : Fin v) : c i j * (∑ T ∈ S.filter ({i,j} ⊆ ·), ∑ r ∈ T, b r) =
      c i j * (N 3*B) + c i j * b i * (N 2-N 3) + c i j * b j * (N 2-N 3) := by
    by_cases hij : i = j
    · simp [c,hij]
    have hi : i ∉ ({j} : Finset (Fin v)) := by simpa
    rw [star_linear hN b (subset_univ {i,j}) (by simp [hi]),
      sum_insert hi,sum_singleton,card_insert_of_notMem hi,card_singleton]
    unfold B
    norm_num
    ring
  have hp : (∑ i, ∑ j, c i j * b j) = ∑ j, b j ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul,b,sq]
  have hq : (∑ i, ∑ j, c i j * b i) = ∑ j, b j ^ 2 := by
    simp only [← sum_mul,hb,sq]
  have hx : 2*(∑ T ∈ S, F T * (∑ r ∈ T, b r)) =
      N 3*B^2 + 2*(N 2-N 3)*(∑ i,b i^2) := by
    rw [pair_star S W (fun T => ∑ r ∈ T, b r)]
    change (∑ i, ∑ j, c i j * (∑ T ∈ S.filter ({i,j} ⊆ ·), ∑ r ∈ T,b r)) = _
    simp only [he,sum_add_distrib,← sum_mul]
    rw [hp]
    have hr : (∑ i, (∑ j,c i j)*b i) = ∑ i,b i^2 := by
      simp only [hb,sq]
    rw [hr]
    simp only [hb]
    unfold B
    ring
  have hz : 0 ≤ N 3*B^2 + 2*(N 2-N 3)*(∑ i,b i^2) := by
    have h3 := hn 3
    positivity
  linarith only [hx,hz]

end Laplace

section Energy

variable {v k : ℕ}

lemma energy_swap (F : Finset (Fin v) → ℝ) (k : ℕ) (i j : Fin v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    (∑ T ∈ S,(F T-G T)^2) = ∑ T ∈ S, 2*F T*(F T-G T) := by
  intro S G
  have h : ∑ T ∈ S,G T^2 = ∑ T ∈ S,F T^2 := swap_sum k i j (fun T => F T^2)
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ T ∈ S, (G T^2-F T^2) := sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [sum_sub_distrib,h,sub_self]

/-- The total squared change of a unit pair score is at most eight times
the number of vertices. -/
lemma energy_bound (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 9*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun U : Finset (Fin v) => ∑ e ∈ U.powersetCard 2, W e
    (∑ T ∈ S,F T^2) = 1 →
    (∑ i, ∑ j, ∑ T ∈ S,(F T - F (T.map (Equiv.swap i j).toEmbedding))^2) ≤ 8*(v:ℝ) := by
  intro S F hnorm
  let c := fun i j => if i = j then (0:ℝ) else W {i,j}
  let b := fun i => ∑ j,c j i
  let D := fun i j (T : Finset (Fin v)) => F T-F (T.map (Equiv.swap i j).toEmbedding)
  have hp : 0 ≤ (∑ T ∈ S,F T*(∑ r ∈ T,b r)) := pair_positive W hk hv
  calc
    _ = ∑ i, ∑ j, ∑ T ∈ S, 2*F T*D i j T :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => energy_swap F k i j
    _ = ∑ T ∈ S, 2*F T * (∑ i, ∑ j,D i j T) := by
      simp only [mul_sum]
      rw [sum_comm (s:=S)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ T ∈ S, (8*((v:ℝ)-1)*F T^2 - 4*((k:ℝ)-1)*(F T*(∑ r ∈ T,b r))) := by
      apply sum_congr rfl
      intro T hT
      have he : (∑ i, ∑ j,D i j T) =
          4*((v:ℝ)-1)*F T-2*((k:ℝ)-1)*(∑ r ∈ T,b r) :=
        pair_laplace W T (mem_powersetCard.mp hT).2
      rw [he]; ring
    _ ≤ _ := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,hnorm]
      have h1 : 0 ≤ (k:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
      linarith only [mul_nonneg h1 hp]

end Energy

section Invariance

variable {v k : ℕ}

/-- Invariance under swaps outside B implies dependence only on the intersection with B. -/
lemma same_trace {B : Finset (Fin v)} (F : Finset (Fin v) → ℝ)
    (hF : ∀ i ∉ B, ∀ j ∉ B, ∀ T ∈ (univ : Finset (Fin v)).powersetCard k,
      F T = F (T.map (Equiv.swap i j).toEmbedding))
    {T U : Finset (Fin v)} (hT : T.card = k) (hU : U.card = k)
    (hs : T ∩ B = U ∩ B) : F T = F U := by
  suffices ∀ n : ℕ, ∀ R : Finset (Fin v), R.card = k → R ∩ B = U ∩ B →
      (R \ U).card = n → F R = F U by exact this _ T hT hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hR hB hn
    by_cases he : R = U
    · rw [he]
    have h₁ : ¬ R ⊆ U := fun h => he (eq_of_subset_of_card_le h (by omega))
    have h₂ : ¬ U ⊆ R := fun h => he (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr h₁
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr h₂
    obtain ⟨hiR,hiU⟩ := mem_sdiff.mp hi
    obtain ⟨hjU,hjR⟩ := mem_sdiff.mp hj
    have hbi : i ∉ B := fun h =>
      hiU (mem_inter.mp (hB ▸ (mem_inter.mpr ⟨hiR,h⟩) : i ∈ U ∩ B)).1
    have hbj : j ∉ B := fun h =>
      hjR (mem_inter.mp (hB.symm ▸ (mem_inter.mpr ⟨hjU,h⟩) : j ∈ R ∩ B)).1
    have hje : j ∉ R.erase i := fun h => hjR (mem_of_mem_erase h)
    have heq : R.map (Equiv.swap i j).toEmbedding = insert j (R.erase i) := by
      conv_lhs => rw [← insert_erase hiR]
      exact swap_insert _ i j (notMem_erase i R) hje
    rw [hF i hbi j hbj R (mem_powersetCard.mpr ⟨subset_univ _,hR⟩),heq]
    have hd : (insert j (R.erase i) \ U) = (R \ U).erase i := by
      ext r
      simp only [mem_sdiff,mem_erase,mem_insert]
      by_cases hrj : r = j
      · subst r; simp [hjU]
      · simp [hrj,and_assoc]
    apply ih (insert j (R.erase i) \ U).card _ _ _ _ rfl
    rotate_left
    · rw [card_insert_of_notMem hje,card_erase_of_mem hiR]
      have := card_pos.mpr ⟨i,hiR⟩
      omega
    · rw [insert_inter_of_notMem hbj,erase_inter,erase_eq_of_notMem (by simp [hbi]),hB]
    · rw [← hn,hd]
      exact card_erase_lt_of_mem hi

end Invariance

section CriticalScores

variable {v k : ℕ}

lemma stationarity_on_range {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (x : ι → ℝ) (hx : x ∈ V) (h1 : (∑ t,x t^2) = 1)
    (ht : ∀ y ∈ V, (∑ t,x t*y t) = 0 → (∑ t,x t^3*y t) = 0)
    (y : ι → ℝ) (hy : y ∈ V) :
    (∑ t,(x t^3 - (∑ s,x s^4)*x t) * y t) = 0 := by
  let a := ∑ t,x t*y t
  have hp : y - a • x ∈ V := V.sub_mem hy (V.smul_mem a hx)
  have hd : (∑ t,x t*(y-a • x) t) = 0 := by
    have he (t) : x t*(y-a • x) t = x t*y t - a*x t^2 := by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [sum_congr rfl (fun t _ => he t),sum_sub_distrib,← mul_sum,h1,mul_one]
    exact sub_self a
  have hs := ht _ hp hd
  have he (t) : x t^3*(y-a • x) t = x t^3*y t - a*x t^4 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [sum_congr rfl (fun t _ => he t),sum_sub_distrib,← mul_sum,mul_comm a] at hs
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  exact hs

lemma raw_stationarity (W : Finset (Fin v) → ℝ) (k : ℕ) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2,
        LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
    let x := L W
    (∑ t,x t^2) = 1 →
    (∀ y ∈ L.range, (∑ t,x t*y t) = 0 → (∑ t,x t^3*y t) = 0) →
    (∑ T ∈ S,F T^2) = 1 ∧ (∑ T ∈ S,F T^4) = (∑ t,x t^4) ∧
    (∀ U : Finset (Fin v) → ℝ, (∑ T ∈ S,
      (F T^3 - (∑ T ∈ S,F T^4)*F T) * (∑ e ∈ T.powersetCard 2,U e)) = 0) := by
  intro S F L x h1 ht
  have hu (U : Finset (Fin v) → ℝ) (t : ↥S) :
      L U t = ∑ e ∈ t.val.powersetCard 2,U e := by
    simp [L,LinearMap.sum_apply]
  have hs (p : ℕ) : (∑ T ∈ S,F T^p) = ∑ t,x t^p := by
    rw [← sum_attach S,attach_eq_univ]
    simp only [x,hu,F]
  refine ⟨(hs 2).trans h1,hs 4,?_⟩
  intro U
  have hh := stationarity_on_range L.range x ⟨W,rfl⟩ h1 ht (L U) ⟨U,rfl⟩
  rw [hs 4,← sum_attach S,attach_eq_univ]
  simp only [x,hu,F] at *
  exact hh

end CriticalScores

section IncidenceCounts

variable {v k : ℕ}

lemma sparse_counts {d : ℕ} (hk : 3 ≤ k) (hv : (d+1)*k ≤ v) :
    let Z : ℝ := (v-2).choose (k-2)
    let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
    (d:ℝ)*(Z-N 1) ≤ N 1 ∧ 0 < Z := by
  intro Z N
  have hkv : k ≤ v := by rw [Nat.add_mul,one_mul] at hv; omega
  have h1 : N 1 = ((v-3).choose (k-2):ℝ) := by
    simp [N,show 1 ≤ k-1 by omega,show v-2-1=v-3 by omega,show k-1-1=k-2 by omega]
  unfold Z
  rw [h1]
  refine ⟨?_,?_⟩
  · have h := Nat.choose_mul_succ_eq (v-3) (k-2)
    rw [show v-3+1=v-2 by omega,show v-2-(k-2)=v-k by omega] at h
    have ha : d*(v-2) ≤ (d+1)*(v-k) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
      rw [Nat.add_mul,one_mul] at hv
      omega
    have hb : d*(v-2).choose (k-2) ≤ (d+1)*(v-3).choose (k-2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < v-2 by omega)
      rw [mul_assoc,mul_assoc (d+1),h]
      linarith only [Nat.mul_le_mul_left ((v-2).choose (k-2)) ha]
    linarith only [show (d:ℝ)*((v-2).choose (k-2):ℝ) ≤ (d+1:ℝ)*((v-3).choose (k-2):ℝ)
      by exact_mod_cast hb]
  · exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)

lemma oriented_counts {i j : Fin v} (hij : i ≠ j) (k : ℕ) :
    let V := (univ.erase i).erase j
    let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
    ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard (k-1)).filter (A ⊆ ·)).card : ℝ) = N A.card := by
  intro V N A h _
  have hc : V.card = v-2 := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  rw [subset_count _ h,hc]

end IncidenceCounts

section OrientedSlices

variable {v k : ℕ}

lemma edge_count (hk : 2 ≤ k) {i r : Fin v} (hir : i ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    ((S.filter ({i,r} ⊆ ·)).card : ℝ) = ((v-2).choose (k-2):ℝ) := by
  intro S
  have he : ({i,r} : Finset (Fin v)).card = 2 := by simp [hir]
  rw [subset_count _ (subset_univ _),he,if_pos hk,card_univ,Fintype.card_fin]

lemma edge_swap (k : ℕ) (F : Finset (Fin v) → ℝ) {i j r : Fin v}
    (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∑ T ∈ S.filter ({i,r} ⊆ ·),F (T.map (Equiv.swap i j).toEmbedding)) =
    ∑ T ∈ S.filter ({j,r} ⊆ ·),F T := by
  intro S
  have he := swap_sum k i j (fun T => if {j,r} ⊆ T then F T else 0)
  simp only [insert_subset_iff,singleton_subset_iff,swap_mem,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hir.symm hjr.symm] at he
  simpa only [S,sum_filter,insert_subset_iff,singleton_subset_iff] using he

lemma edge_derivative (W : Finset (Fin v) → ℝ) (h : ℝ → ℝ) (hk : 3 ≤ k)
    {i j r : Fin v} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let V := (univ.erase i).erase j
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let D := fun T => F T-F (Finset.map (Equiv.swap i j).toEmbedding T)
    let a := fun x => W {i,x}-W {j,x}
    let Z : ℝ := (v-2).choose (k-2)
    let R : ℝ := (v-3).choose (k-2)
    (∑ T ∈ S.filter ({i,r} ⊆ ·),h (D T)) =
    (∑ U ∈ (V.powersetCard (k-1)).filter ({r} ⊆ ·), h (∑ x ∈ U,a x))+(Z-R)*h 0 := by
  intro S V F D a Z R
  have hr : r ∈ V := mem_erase.mpr ⟨hjr.symm,mem_erase.mpr ⟨hir.symm,mem_univ _⟩⟩
  have hc : (((V.powersetCard (k-1)).filter ({r} ⊆ ·)).card : ℝ) = R := by
    rw [oriented_counts hij k _ (singleton_subset_iff.mpr hr) (by simp),card_singleton]
    simp [R,show 1 ≤ k-1 by omega,show v-2-1=v-3 by omega,show k-1-1=k-2 by omega]
  have hd : (∑ T ∈ S.filter ({i,r} ⊆ ·), (h (D T)-h 0)) =
      ∑ U ∈ (V.powersetCard (k-1)).filter ({r} ⊆ ·), (h (∑ x ∈ U,a x)-h 0) := by
    calc
      _ = ∑ T ∈ S.filter (fun T => i ∈ T ∧ j ∉ T),
          if r ∈ T then h (D T)-h 0 else 0 := by
        rw [sum_filter,sum_filter]
        apply sum_congr rfl
        intro T _
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
          simp [insert_subset_iff,hi,hj]
        simp [D,swap_fixed T i j (by simp [hi,hj])]
      _ = _ := by
        rw [side_sum (k:=k) (by omega) hij,sum_filter]
        refine sum_congr rfl (fun T hT => ?_)
        have hsub := (mem_powersetCard.mp hT).1
        have hti : i ∉ T := fun hi => (mem_erase.mp (mem_erase.mp (hsub hi)).2).1 rfl
        have htj : j ∉ T := fun hj => (mem_erase.mp (hsub hj)).1 rfl
        simp only [D,F,a,swap_insert T i j hti htj,score_insert W T hti,
          score_insert W T htj,add_sub_add_left_eq_sub,sum_sub_distrib,
          mem_insert,hir.symm,false_or,singleton_subset_iff]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc,
    edge_count (by omega : 2 ≤ k) hir] at hd
  unfold Z
  linarith only [hd]

lemma edge_mean (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k)
    {i j r : Fin v} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let D := fun T => F T-F (Finset.map (Equiv.swap i j).toEmbedding T)
    let V := (univ.erase i).erase j
    let a := fun x => W {i,x}-W {j,x}
    let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
    (∑ T ∈ S.filter ({i,r} ⊆ ·),D T) = N 2*(∑ x ∈ V,a x)+(N 1-N 2)*a r := by
  intro S F D V a N
  have hr : r ∈ V := mem_erase.mpr ⟨hjr.symm,mem_erase.mpr ⟨hir.symm,mem_univ _⟩⟩
  have ht := edge_derivative W (fun x => x) hk hij hir hjr
  dsimp only at ht
  rw [ht,star_linear (N:=N) (oriented_counts hij k) a (singleton_subset_iff.mpr hr) (by simp),
    card_singleton,sum_singleton,mul_zero,add_zero]

lemma incidence_total (F : Finset (Fin v) → ℝ) (k : ℕ) :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∑ i, ∑ T ∈ S.filter (i ∈ ·),F T) = k*(∑ T ∈ S,F T) := by
  intro S
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp hT).2]

lemma side_half (k : ℕ) (i j : Fin v) (f : Finset (Fin v) → ℝ)
    (hsym : ∀ T, f (T.map (Equiv.swap i j).toEmbedding) = f T)
    (hz : ∀ T,(i ∈ T ↔ j ∈ T) → f T = 0) :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∑ T ∈ S,f T) = 2*(∑ T ∈ S.filter (fun T => i ∈ T ∧ j ∉ T),f T) := by
  intro S
  let g := fun T => if i ∈ T ∧ j ∉ T then f T else 0
  have hh (T : Finset (Fin v)) : f T = g T + g (T.map (Equiv.swap i j).toEmbedding) := by
    simp only [g,swap_mem,Equiv.swap_apply_left,Equiv.swap_apply_right,hsym]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi,hj]
    all_goals exact hz T (by simp [hi,hj])
  rw [sum_congr rfl (fun T _ => hh T),sum_add_distrib,swap_sum,two_mul,sum_filter]

lemma side_energy (F : Finset (Fin v) → ℝ) (k : ℕ) (i j : Fin v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let D := fun T => F T-F (Finset.map (Equiv.swap i j).toEmbedding T)
    (∑ T ∈ S,D T^2) = 2*(∑ T ∈ S.filter (fun T => i ∈ T ∧ j ∉ T),D T^2) := by
  intro S D
  apply side_half
  · intro T
    unfold D
    rw [swap_twice,sub_sq_comm]
  · intro T h
    simp [D,swap_fixed T i j h]

lemma side_masses (F : Finset (Fin v) → ℝ) (k p : ℕ) (i j : Fin v)
    (hf : ∀ T,0 ≤ (F T)^p) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    (∑ T ∈ I,F T^p) ≤ (∑ T ∈ S.filter (i ∈ ·),F T^p) ∧
    (∑ T ∈ I,G T^p) ≤ (∑ T ∈ S.filter (j ∈ ·),F T^p) := by
  intro S I G
  have hs : I ⊆ S.filter (i ∈ ·) := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hh : (∑ T ∈ S.filter (i ∈ ·),G T^p) = ∑ T ∈ S.filter (j ∈ ·),F T^p := by
    have hx := swap_sum k i j (fun T => if j ∈ T then F T^p else 0)
    simpa only [S,G,sum_filter,swap_mem,Equiv.swap_apply_right] using hx
  rw [← hh]
  exact ⟨sum_le_sum_of_subset_of_nonneg hs (fun T _ _ => hf T),
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)⟩

end OrientedSlices

section MixedDifferences

variable {v k : ℕ}

lemma swap_sum_diff (g : Fin v → ℝ) {T : Finset (Fin v)} {i a : Fin v}
    (hi : i ∈ T) (ha : a ∉ T) :
    (∑ r ∈ T,g r) - (∑ r ∈ T.map (Equiv.swap i a).toEmbedding,g r) = g i-g a := by
  have he : a ∉ T.erase i := fun h => ha (mem_of_mem_erase h)
  conv_lhs => rw [← insert_erase hi]
  rw [swap_insert _ _ _ (notMem_erase _ _) he,sum_insert (notMem_erase _ _),
    sum_insert he]
  ring

/-- The mixed difference of two disjoint replacements depends only on the
four named vertices, so it cancels when two blocks are compared. -/
lemma mixed_increment (W : Finset (Fin v) → ℝ) {i j a b : Fin v}
    (hij : i ≠ j) (hab : a ≠ b) {T : Finset (Fin v)} (hi : i ∈ T)
    (hj : j ∈ T) (ha : a ∉ T) (hb : b ∉ T) :
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let U := T.map (Equiv.swap i a).toEmbedding
    let V := T.map (Equiv.swap j b).toEmbedding
    let c := fun i j => if i=j then (0:ℝ) else W {i,j}
    F T - (F U+F V-F (U.map (Equiv.swap j b).toEmbedding)) =
    c j i - c b i - c j a + c b a := by
  intro F U V c
  have hja : j ≠ a := by rintro rfl; contradiction
  have hbi : b ≠ i := by rintro rfl; contradiction
  have hju : j ∈ U := by
    unfold U
    rwa [swap_mem,Equiv.swap_apply_of_ne_of_ne hij.symm hja]
  have hbu : b ∉ U := by
    unfold U
    rwa [swap_mem,Equiv.swap_apply_of_ne_of_ne hbi hab.symm]
  have hi1 := pair_derivative W T j b hj hb
  have hi2 := pair_derivative W U j b hju hbu
  have hs1 := swap_sum_diff (c j) hi ha
  have hs2 := swap_sum_diff (c b) hi ha
  dsimp only at hi1 hi2
  unfold U V c F at *
  linarith only [hi1,hi2,hs1,hs2]

lemma outside_pairs {T U : Finset (Fin v)} (ht : T.card=k) (hu : U.card=k)
    {i : Fin v} (hi : i ∈ T) (hi' : i ∈ U) (hv : 2*k ≤ v) :
    let A := (univ : Finset (Fin v)) ×ˢ univ
    let ok := fun (p : Fin v × Fin v) (T : Finset (Fin v)) => p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2
    ((v:ℝ)-2*k)^2 ≤ ((A.filter (fun p => ok p T ∧ ok p U)).card:ℝ) := by
  intro A ok
  let V := univ \ (T ∪ U)
  have hV : v-2*k+1 ≤ V.card := by
    have h1 := card_union_add_card_inter T U
    have h2 := card_pos.mpr (show (T ∩ U).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩)
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have he : (V ×ˢ V).filter (fun p => p.1 ≠ p.2) =
      A.filter (fun p => ok p T ∧ ok p U) := by
    ext p
    simp only [mem_filter,mem_product,A,V,ok,mem_sdiff,mem_union,mem_univ]
    tauto
  have hc : ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).card = V.card*(V.card-1) := by
    have hx : (V ×ˢ V).filter (fun p => p.1 ≠ p.2) = V.offDiag := by
      ext p; simp [mem_offDiag,and_assoc]
    rw [hx,offDiag_card,Nat.mul_sub_one]
  rw [← he,hc,show (v:ℝ)-2*k=((v-2*k:ℕ):ℝ) by rw [Nat.cast_sub hv]; push_cast; rfl,sq]
  exact_mod_cast Nat.mul_le_mul (show v-2*k ≤ V.card by omega)
    (show v-2*k ≤ V.card-1 by omega)

end MixedDifferences

section Variance

lemma difference_sum {α : Type} (C : Finset α) (f : α → ℝ) :
    (∑ x ∈ C,∑ y ∈ C,(f x-f y)^2) =
    2*(C.card:ℝ)*(∑ x ∈ C,f x^2)-2*(∑ x ∈ C,f x)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_mul,← mul_sum]
  ring

/-- Control the variance by comparing pairs on every domain where both
points are admissible, then summing over the admissible parameters. -/
lemma mixed_variance {α β : Type} (C : Finset α) (A : Finset β)
    (ok : β → α → Prop) [∀ b,DecidablePred (ok b)] (f : α → ℝ) (g : β → α → ℝ)
    (L : ℝ) (hC : 0 < (C.card:ℝ)) (h0 : (∑ x ∈ C,f x)=0)
    (hc : ∀ x ∈ C,∀ y ∈ C,L ≤ ((A.filter (fun b => ok b x ∧ ok b y)).card:ℝ))
    (hg : ∀ b,∀ x ∈ C,∀ y ∈ C,ok b x → ok b y → f x-f y=g b x-g b y) :
    L*(∑ x ∈ C,f x^2) ≤ ∑ x ∈ C,∑ b ∈ A,if ok b x then g b x^2 else 0 := by
  let D := fun b => C.filter (ok b)
  have hi (b) : (∑ x ∈ D b,∑ y ∈ D b,(g b x-g b y)^2) ≤
      2*(C.card:ℝ)*(∑ x ∈ D b,g b x^2) := by
    rw [difference_sum]
    apply le_trans (sub_le_self _ (by positivity))
    have hd : ((D b).card:ℝ) ≤ C.card := by exact_mod_cast card_le_card (filter_subset (ok b) C)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hh (x) (hx : x ∈ C) (y) (hy : y ∈ C) : L*(f x-f y)^2 ≤
      ∑ b ∈ A,if ok b x ∧ ok b y then (g b x-g b y)^2 else 0 := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ _b ∈ A.filter (fun b => ok b x ∧ ok b y),(f x-f y)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hc x hx y hy) (sq_nonneg _)
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨h1,h2⟩ := (mem_filter.mp hb).2
        rw [hg b x hx y hy h1 h2]
  have hd (b) : (∑ x ∈ C,∑ y ∈ C,
      if ok b x ∧ ok b y then (g b x-g b y)^2 else 0) =
      ∑ x ∈ D b,∑ y ∈ D b,(g b x-g b y)^2 := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ok b x <;> simp [hx,sum_filter]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(C.card:ℝ) by positivity)
  calc
    _ = ∑ x ∈ C,∑ y ∈ C,L*(f x-f y)^2 := by
      simp only [← mul_sum,difference_sum,h0]
      ring
    _ ≤ ∑ x ∈ C,∑ y ∈ C,∑ b ∈ A,if ok b x ∧ ok b y then (g b x-g b y)^2 else 0 :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hh x hx y hy
    _ = ∑ b ∈ A,∑ x ∈ D b,∑ y ∈ D b,(g b x-g b y)^2 := by
      simp only [← hd]
      rw [sum_comm (s:=A)]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ b ∈ A,2*(C.card:ℝ)*(∑ x ∈ D b,g b x^2) := sum_le_sum fun b _ => hi b
    _ = _ := by
      rw [← mul_sum,sum_comm (s:=C)]
      simp only [D,sum_filter]

end Variance

section ReplacementCounts

variable {v k : ℕ}

lemma one_displacement (C B : Finset (Finset (Fin v))) (i : Fin v)
    (f : Finset (Fin v) → ℝ) (hf : ∀ T,0 ≤ f T) (hc : ∀ T ∈ C,i ∈ T)
    (hb : ∀ T ∈ B,T.card=k)
    (hd : ∀ T ∈ C,∀ a ∉ T,T.map (Equiv.swap i a).toEmbedding ∈ B) :
    (∑ T ∈ C,∑ a ∈ univ \ T,f (T.map (Equiv.swap i a).toEmbedding)) ≤ k*(∑ T ∈ B,f T) := by
  have hh (T : Finset (Fin v)) : univ \ T = univ.filter (fun a => a ∉ T) := by
    ext; simp
  simp only [hh,sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ a,∑ U ∈ B.filter (a ∈ ·),f U := by
      apply sum_le_sum
      intro a _
      rw [← sum_filter]
      let g := fun T => Finset.map (Equiv.swap i a).toEmbedding T
      have hi : Function.Injective g := by
        intro T U he
        have h := congrArg g he
        simpa only [g,swap_twice] using h
      have hs : (C.filter (fun T => a ∉ T)).image g ⊆ B.filter (a ∈ ·) := by
        intro U hU
        obtain ⟨T,hT,rfl⟩ := mem_image.mp hU
        obtain ⟨hT',ha⟩ := mem_filter.mp hT
        refine mem_filter.mpr ⟨hd T hT' a ha,?_⟩
        unfold g
        rw [swap_mem,Equiv.swap_apply_right]
        exact hc T hT'
      have hu := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun T _ _ => hf T)
      rw [sum_image hi.injOn] at hu
      exact hu
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun T hT => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,hb T hT]

lemma displace_first (k : ℕ) {i j : Fin v} (hij : i ≠ j) (f : Finset (Fin v) → ℝ)
    (hf : ∀ T,0 ≤ f T) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,j} ⊆ ·)
    let B := S.filter (fun T => i ∉ T ∧ j ∈ T)
    (∑ T ∈ C,∑ a ∈ univ \ T,f (T.map (Equiv.swap i a).toEmbedding)) ≤ k*(∑ T ∈ B,f T) := by
  intro S C B
  apply one_displacement C B i f hf
  · exact fun _ h => (mem_filter.mp h).2 (mem_insert_self _ _)
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  · intro T hT a ha
    obtain ⟨ht,hs⟩ := mem_filter.mp hT
    have hj : j ∈ T := hs (mem_insert_of_mem (mem_singleton_self _))
    have hja : j ≠ a := by rintro rfl; contradiction
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_,?_⟩
    · rw [card_map,(mem_powersetCard.mp ht).2]
    · rwa [swap_mem,Equiv.swap_apply_left]
    · rwa [swap_mem,Equiv.swap_apply_of_ne_of_ne hij.symm hja]

lemma displace_both (k : ℕ) {i j : Fin v} (hij : i ≠ j) (f : Finset (Fin v) → ℝ)
    (hf : ∀ T,0 ≤ f T) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,j} ⊆ ·)
    let D := S.filter (fun T => i ∉ T ∧ j ∉ T)
    (∑ T ∈ C,∑ a ∈ univ \ T,∑ b ∈ (univ \ T).erase a,
      f ((T.map (Equiv.swap i a).toEmbedding).map (Equiv.swap j b).toEmbedding)) ≤
      (k:ℝ)^2*(∑ T ∈ D,f T) := by
  intro S C D
  let B := S.filter (fun T => i ∉ T ∧ j ∈ T)
  let g := fun T : Finset (Fin v) => ∑ b ∈ (univ \ T).erase i,
    f (T.map (Equiv.swap j b).toEmbedding)
  have hg (T) : 0 ≤ g T := sum_nonneg fun _ _ => hf _
  have h₂ : (∑ T ∈ B,g T) ≤ k*(∑ T ∈ D,f T) := by
    let f' := fun T : Finset (Fin v) => if i ∉ T then f T else 0
    let B' := S.filter (fun T => j ∉ T)
    have hh : (∑ T ∈ B,∑ b ∈ univ \ T,f' (T.map (Equiv.swap j b).toEmbedding)) ≤
        k*(∑ T ∈ B',f' T) := by
      apply one_displacement B B' j f' (fun T => by unfold f'; split; exact hf _; exact le_rfl)
      · exact fun _ h => (mem_filter.mp h).2.2
      · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
      · intro T hT b hb
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
        · rw [card_map,(mem_powersetCard.mp (mem_filter.mp hT).1).2]
        · rwa [swap_mem,Equiv.swap_apply_left]
    have he : (∑ T ∈ B',f' T) = ∑ T ∈ D,f T := by
      unfold B' f' D
      simp only [sum_filter,ite_and,and_comm (a:=i ∉ _) (b:=j ∉ _)]
    rw [he] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro T hT
    unfold g
    have heq : ∀ b ∈ (univ \ T).erase i,
        f (T.map (Equiv.swap j b).toEmbedding) = f' (T.map (Equiv.swap j b).toEmbedding) := by
      intro b hb
      have hib : i ≠ b := (mem_erase.mp hb).1.symm
      have hi := (mem_filter.mp hT).2.1
      simp only [f',swap_mem,Equiv.swap_apply_of_ne_of_ne hij hib,if_pos hi]
    rw [sum_congr rfl heq]
    apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    intro U _ _
    unfold f'; split; exact hf _; exact le_rfl
  calc
    _ = ∑ T ∈ C,∑ a ∈ univ \ T,g (T.map (Equiv.swap i a).toEmbedding) := by
      apply sum_congr rfl
      intro T hT
      have hi : i ∈ T := (mem_filter.mp hT).2 (mem_insert_self _ _)
      apply sum_congr rfl
      intro a ha
      have ha' := (mem_sdiff.mp ha).2
      have he : (univ \ T).erase a =
          (univ \ T.map (Equiv.swap i a).toEmbedding).erase i := by
        ext b
        by_cases hbi : b = i
        · subst b; simp [hi]
        by_cases hba : b = a
        · subst b; simp [hi]
        simp [Equiv.swap_apply_of_ne_of_ne hbi hba,hbi,hba]
      unfold g
      rw [he]
    _ ≤ k*(∑ T ∈ B,g T) := displace_first k hij g hg
    _ ≤ _ := by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end ReplacementCounts

section ReplacementSums

variable {v k : ℕ}

lemma double_outside (T : Finset (Fin v)) (g : Fin v → Fin v → ℝ) :
    (∑ p ∈ (univ : Finset (Fin v)) ×ˢ univ,
      if p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2 then g p.1 p.2 else 0) =
    ∑ a ∈ univ \ T,∑ b ∈ (univ \ T).erase a,g a b := by
  rw [sum_product]
  symm
  calc
    _ = ∑ a ∈ univ \ T,∑ b,if a ∉ T ∧ b ∉ T ∧ a ≠ b then g a b else 0 := by
      apply sum_congr rfl
      intro a ha
      have ht := (mem_sdiff.mp ha).2
      rw [← sum_filter]
      apply sum_congr _ (by intros; rfl)
      ext b
      simp [ht,and_comm,ne_comm]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      simp at ha
      simp [ha]

lemma mixed_young (x y z : ℝ) :
    31*(x+y-z)^2 ≤ 63*x^2+63*y^2+1953*z^2 := by
  linarith only [sq_nonneg (x-y),sq_nonneg (x+y+62*z)]

lemma mixed_pointwise (T : Finset (Fin v)) (hT : T.card=k) (x y : Fin v → ℝ)
    (z : Fin v → Fin v → ℝ) :
    31*(∑ p ∈ (univ : Finset (Fin v)) ×ˢ univ,
      if p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2 then (x p.1+y p.2-z p.1 p.2)^2 else 0) ≤
    63*((v:ℝ)-k)*(∑ a ∈ univ \ T,x a^2) + 63*((v:ℝ)-k)*(∑ b ∈ univ \ T,y b^2) +
    1953*(∑ a ∈ univ \ T,∑ b ∈ (univ \ T).erase a,z a b^2) := by
  let V := univ \ T
  have hv : k ≤ v := by simpa [hT] using card_le_univ T
  have hc : (V.card:ℝ)=(v:ℝ)-k := by
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hT,Nat.cast_sub hv]
  rw [double_outside T (fun a b => (x a+y b-z a b)^2)]
  calc
    _ ≤ ∑ a ∈ V,∑ b ∈ V.erase a,(63*x a^2+63*y b^2+1953*z a b^2) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun b _ => mixed_young _ _ _
    _ = (∑ a ∈ V,∑ b ∈ V.erase a,(63*x a^2+63*y b^2)) +
        1953*(∑ a ∈ V,∑ b ∈ V.erase a,z a b^2) := by
      simp only [sum_add_distrib,← mul_sum]
    _ ≤ (∑ a ∈ V,∑ b ∈ V,(63*x a^2+63*y b^2)) +
        1953*(∑ a ∈ V,∑ b ∈ V.erase a,z a b^2) := by
      exact add_le_add_left (sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)) _
    _ = _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hc]
      unfold V
      ring

lemma mixed_total (F : Finset (Fin v) → ℝ) {i j : Fin v} (hij : i ≠ j)
    (hv : 32*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,j} ⊆ ·)
    let G := fun (p : Fin v × Fin v) (T : Finset (Fin v)) =>
      F (T.map (Equiv.swap i p.1).toEmbedding)+F (T.map (Equiv.swap j p.2).toEmbedding)-
      F ((T.map (Equiv.swap i p.1).toEmbedding).map (Equiv.swap j p.2).toEmbedding)
    31*(∑ T ∈ C,∑ p ∈ (univ : Finset (Fin v)) ×ˢ univ,
      if p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2 then G p T^2 else 0) ≤
    63*((v:ℝ)-k)*k*((∑ T ∈ S,F T^2)-(∑ T ∈ C,F T^2)) := by
  intro S C G
  let B₁ := S.filter (fun T => i ∉ T ∧ j ∈ T)
  let B₂ := S.filter (fun T => j ∉ T ∧ i ∈ T)
  let D := S.filter (fun T => i ∉ T ∧ j ∉ T)
  let X := fun T : Finset (Fin v) => ∑ a ∈ univ \ T,F (T.map (Equiv.swap i a).toEmbedding)^2
  let Y := fun T : Finset (Fin v) => ∑ b ∈ univ \ T,F (T.map (Equiv.swap j b).toEmbedding)^2
  let Z := fun T : Finset (Fin v) => ∑ a ∈ univ \ T,∑ b ∈ (univ \ T).erase a,
    F ((T.map (Equiv.swap i a).toEmbedding).map (Equiv.swap j b).toEmbedding)^2
  have hx : (∑ T ∈ C,X T) ≤ k*(∑ T ∈ B₁,F T^2) :=
    displace_first k hij (fun T => F T^2) (fun _ => sq_nonneg _)
  have hy : (∑ T ∈ C,Y T) ≤ k*(∑ T ∈ B₂,F T^2) := by
    unfold C
    rw [show ({i,j} : Finset (Fin v)) = {j,i} by ext; simp [or_comm]]
    exact displace_first k hij.symm (fun T => F T^2) (fun _ => sq_nonneg _)
  have hz : (∑ T ∈ C,Z T) ≤ (k:ℝ)^2*(∑ T ∈ D,F T^2) :=
    displace_both k hij (fun T => F T^2) (fun _ => sq_nonneg _)
  have he : (∑ T ∈ S,F T^2)-(∑ T ∈ C,F T^2) =
      (∑ T ∈ B₁,F T^2)+(∑ T ∈ B₂,F T^2)+(∑ T ∈ D,F T^2) := by
    unfold C B₁ B₂ D
    simp only [sum_filter,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [insert_subset_iff,hi,hj]
  have hv' : 32*(k:ℝ) ≤ v := by exact_mod_cast hv
  have hp : 0 ≤ (v:ℝ)-k := by linarith
  calc
    _ ≤ ∑ T ∈ C,(63*((v:ℝ)-k)*X T+63*((v:ℝ)-k)*Y T+1953*Z T) := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => mixed_pointwise T (mem_powersetCard.mp (mem_filter.mp hT).1).2
        (fun a => F (T.map (Equiv.swap i a).toEmbedding))
        (fun b => F (T.map (Equiv.swap j b).toEmbedding))
        (fun a b => F ((T.map (Equiv.swap i a).toEmbedding).map (Equiv.swap j b).toEmbedding))
    _ ≤ _ := by
      rw [he,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
      have hd : 0 ≤ (k:ℝ)*(∑ T ∈ D,F T^2) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hp,
        hz,mul_le_mul_of_nonneg_right hv' hd]

end ReplacementSums

section EdgeProjection

variable {v k : ℕ}

/-- On a prescribed edge event, any score centered there has at most
7/107 of its total squared mass when v ≥ 32k. -/
lemma edge_projection (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v)
    {i j : Fin v} (hij : i ≠ j) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,j} ⊆ ·)
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    (∑ T ∈ C,F T) = 0 → 107*(∑ T ∈ C,F T^2) ≤ 7*(∑ T ∈ S,F T^2) := by
  intro S C F h0
  let G := fun (p : Fin v × Fin v) (T : Finset (Fin v)) =>
    F (T.map (Equiv.swap i p.1).toEmbedding)+F (T.map (Equiv.swap j p.2).toEmbedding)-
    F ((T.map (Equiv.swap i p.1).toEmbedding).map (Equiv.swap j p.2).toEmbedding)
  let A := (univ : Finset (Fin v)) ×ˢ (univ : Finset (Fin v))
  let ok := fun (p : Fin v × Fin v) (T : Finset (Fin v)) => p.1 ∉ T ∧ p.2 ∉ T ∧ p.1 ≠ p.2
  let L := ((v:ℝ)-2*k)^2
  have hC : 0 < (C.card:ℝ) := by
    unfold C
    rw [edge_count (by omega : 2 ≤ k) hij]
    exact (sparse_counts (d:=31) hk hv).2
  have hh (T) (hT : T ∈ C) : T.card=k ∧ i ∈ T ∧ j ∈ T := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hT
    exact ⟨(mem_powersetCard.mp h1).2,h2 (mem_insert_self _ _),
      h2 (mem_insert_of_mem (mem_singleton_self _))⟩
  have hc : ∀ T ∈ C,∀ U ∈ C,L ≤ ((A.filter (fun p => ok p T ∧ ok p U)).card:ℝ) := by
    intro T hT U hU
    exact outside_pairs (hh T hT).1 (hh U hU).1 (hh T hT).2.1 (hh U hU).2.1 (by omega)
  have hg : ∀ p,∀ T ∈ C,∀ U ∈ C,ok p T → ok p U → F T-F U=G p T-G p U := by
    intro p T hT U hU ht hu
    have h1 := mixed_increment W hij ht.2.2 (hh T hT).2.1 (hh T hT).2.2 ht.1 ht.2.1
    have h2 := mixed_increment W hij hu.2.2 (hh U hU).2.1 (hh U hU).2.2 hu.1 hu.2.1
    dsimp only at h1 h2
    unfold G F
    linarith only [h1,h2]
  have hd := mixed_variance C A ok F G L hC h0 hc hg
  have hb : 31*L*(∑ T ∈ C,F T^2) ≤ 63*((v:ℝ)-k)*k*((∑ T ∈ S,F T^2)-(∑ T ∈ C,F T^2)) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 31)).trans (mixed_total F hij hv)
  have hv' : 32*(k:ℝ) ≤ v := by exact_mod_cast hv
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hl : 900*((v:ℝ)-k)*k ≤ 31*L := by
    unfold L
    linarith only [mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 31*(v:ℝ)-32*k by linarith)]
  have hp : 0 < ((v:ℝ)-k)*k := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb,mul_le_mul_of_nonneg_right hl (sum_nonneg (s:=C)
    (f:=fun T => F T^2) (fun _ _ => sq_nonneg _))]

end EdgeProjection

section Maximizers

lemma max_projection_arithmetic {Z M b q V C : ℝ} (hZ : 0 < Z) (hM : 1 ≤ Z*M)
    (hqp : 0 < q) (h1 : q + Z*b^2 = 1)
    (hproj : 107*V ≤ 7*q) (hcs : C^2 ≤ V*(M*q^2))
    (hcrit : Z*M*b = Z*b^3+3*b*V+C) :
    125*(V+Z*b^2) ≤ 19 := by
  have hm : 0 < M := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hM) hZ.le
  have hz : 0 ≤ Z*b^2 := by positivity
  have hq1 : q ≤ 1 := by linarith only [h1,hz]
  have he : C = (Z*M-Z*b^2-3*V)*b := by linarith only [hcrit]
  have hq := hqp.le
  have hlow : 86*(Z*M*q) ≤ 107*(Z*M-Z*b^2-3*V) := by
    linarith only [congrArg (fun x => Z*M*x) h1,hproj,hq,
      mul_le_mul_of_nonneg_right hM hz,mul_le_mul_of_nonneg_right hM hq]
  have hsq := pow_le_pow_left₀ (show 0 ≤ 86*(Z*M*q) by positivity) hlow 2
  have hc : 107*C^2 ≤ 7*M*q^3 := by
    linarith only [hcs,mul_le_mul_of_nonneg_right hproj (show 0 ≤ M*q^2 by positivity)]
  rw [he] at hc
  have hb : 107*7396*(Z*M)*(Z*b^2) ≤ 80143*q := by
    apply le_of_mul_le_mul_right _ (show 0 < M*q^2 by positivity)
    linarith only [hc,mul_le_mul_of_nonneg_right hsq (sq_nonneg b)]
  linarith only [hb,hproj,h1,hq1,mul_le_mul_of_nonneg_right hM hz]

lemma mask_score {v : ℕ} {e : Finset (Fin v)} (he : e.card = 2)
    (T : Finset (Fin v)) :
    (∑ a ∈ T.powersetCard 2, if a = e then (1:ℝ) else 0) = if e ⊆ T then 1 else 0 := by
  simp [mem_powersetCard,he]

lemma indicator_stationary {v k : ℕ} {F : Finset (Fin v) → ℝ} {M : ℝ}
    (hstat : ∀ W : Finset (Fin v) → ℝ,
      (∑ T ∈ (univ : Finset (Fin v)).powersetCard k,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,W e)) = 0)
    {i r : Fin v} (hir : i ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,r} ⊆ ·)
    (∑ T ∈ C,F T^3) = M*(∑ T ∈ C,F T) := by
  intro S C
  have he : ({i,r} : Finset (Fin v)).card = 2 := by simp [hir]
  have hh := hstat (fun e => if e = {i,r} then 1 else 0)
  simp only [mask_score he,mul_ite,mul_one,mul_zero,← sum_filter,sum_sub_distrib,← mul_sum] at hh
  exact sub_eq_zero.mp hh

lemma shift_score {v : ℕ} (W : Finset (Fin v) → ℝ) {i r : Fin v} (hir : i ≠ r) (b : ℝ)
    (T : Finset (Fin v)) :
    (∑ e ∈ T.powersetCard 2,(W e - b*(if e={i,r} then (1:ℝ) else 0))) =
    (∑ e ∈ T.powersetCard 2,W e) - (if {i,r} ⊆ T then b else 0) := by
  rw [sum_sub_distrib,← mul_sum,mask_score (show ({i,r} : Finset (Fin v)).card=2 by simp [hir])]
  simp [mul_ite]

variable {v k : ℕ}

lemma shift_moments (S : Finset (Finset (Fin v))) (F Y : Finset (Fin v) → ℝ)
    (e : Finset (Fin v)) (b Z M : ℝ) :
    let C := S.filter (e ⊆ ·)
    (∀ T,F T = Y T + (if e ⊆ T then b else 0)) →
    (C.card:ℝ) = Z → (∑ T ∈ C,Y T)=0 → (∑ T ∈ S,F T^2)=1 →
    (∑ T ∈ C,F T^3) = M*(∑ T ∈ C,F T) →
    (∑ T ∈ S,Y T^2) + Z*b^2 = 1 ∧
    (∑ T ∈ C,F T^2) = (∑ T ∈ C,Y T^2) + Z*b^2 ∧
    Z*M*b = Z*b^3 + 3*b*(∑ T ∈ C,Y T^2) + (∑ T ∈ C,Y T^3) := by
  intro C hY hZ h0 h1 hcrit
  have hh (T) : F T^2 - Y T^2 = if e ⊆ T then 2*b*Y T+b^2 else 0 := by
    rw [hY]
    split <;> ring
  have he : (∑ T ∈ S,F T^2)-(∑ T ∈ S,Y T^2) = Z*b^2 := by
    rw [← sum_sub_distrib,sum_congr rfl (fun T _ => hh T),← sum_filter,
      sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h0,hZ]; ring
  have hf (T) (hT : T ∈ C) : F T = Y T+b := by
    rw [hY,if_pos (mem_filter.mp hT).2]
  have h2 (T) (hT : T ∈ C) : F T^2 = Y T^2+2*b*Y T+b^2 := by rw [hf T hT]; ring
  have h3 (T) (hT : T ∈ C) :
      F T^3 = Y T^3+3*b*Y T^2+3*b^2*Y T+b^3 := by rw [hf T hT]; ring
  refine ⟨by linarith only [he,h1],?_,?_⟩
  · rw [sum_congr rfl h2,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h0,hZ]
    ring
  · rw [sum_congr rfl h3,sum_congr rfl hf] at hcrit
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h0,hZ] at hcrit
    linarith only [hcrit]

/-- Subtract the orthogonal projection onto the edge indicator. Apply the
projection estimate to the remainder and use the global fourth-moment bound. -/
lemma max_edge_projection (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let M := ∑ T ∈ S,F T^4
    (∑ T ∈ S,F T^2) = 1 →
    1 ≤ ((v-2).choose (k-2):ℝ)*M →
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∀ U : Finset (Fin v) → ℝ,moment k 4 U ≤ M * moment k 2 U ^ 2) →
    (∀ i r : Fin v,i ≠ r → ∀ b : ℝ,∃ T ∈ S,F T ≠ if {i,r} ⊆ T then b else 0) →
    ∀ i r : Fin v,i ≠ r → 125*(∑ T ∈ S.filter ({i,r} ⊆ ·),F T^2) ≤ 19 := by
  intro S F M hn hm hstat hmax hne i r hir
  let C := S.filter ({i,r} ⊆ ·)
  let Z : ℝ := (v-2).choose (k-2)
  have hc : (C.card:ℝ) = Z := edge_count (by omega : 2 ≤ k) hir
  have hz : 0 < Z := (sparse_counts (d:=31) hk hv).2
  let b := (∑ T ∈ C,F T)/Z
  let U := fun e => W e-b*(if e={i,r} then (1:ℝ) else 0)
  let Y := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,U e
  have hy (T) : F T = Y T+(if {i,r} ⊆ T then b else 0) := by
    unfold Y F U
    rw [shift_score W hir b,sub_add_cancel]
  have hyc (T) (hT : T ∈ C) : Y T = F T-b := by
    rw [hy,if_pos (mem_filter.mp hT).2,add_sub_cancel_right]
  have h0 : (∑ T ∈ C,Y T)=0 := by
    rw [sum_congr rfl hyc,sum_sub_distrib,sum_const,nsmul_eq_mul,hc]
    unfold b
    rw [mul_div_cancel₀ _ hz.ne',sub_self]
  have hp : 107*(∑ T ∈ C,Y T^2) ≤ 7*(∑ T ∈ S,Y T^2) :=
    edge_projection U hk hv hir h0
  obtain ⟨hq,hV,h3⟩ := shift_moments S F Y {i,r} b Z M hy hc h0 hn
    (indicator_stationary (F:=F) (k:=k) hstat hir)
  have hcs : (∑ T ∈ C,Y T^3)^2 ≤ (∑ T ∈ C,Y T^2)*(M*(∑ T ∈ S,Y T^2)^2) := by
    have h4 : (∑ T ∈ C,Y T^4) ≤ (∑ T ∈ S,Y T^4) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    have hh := sum_mul_sq_le_sq_mul_sq C Y (fun T => Y T^2)
    simp only [show ∀ x : ℝ,x*x^2=x^3 from fun x => by ring,
      show ∀ x : ℝ,(x^2)^2=x^4 from fun x => by ring] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (h4.trans (hmax U))
      (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hV]
  obtain ⟨T,hT,hneT⟩ := hne i r hir b
  have hyT : Y T ≠ 0 := by
    intro he
    apply hneT
    rw [hy,he,zero_add]
  have hpos : 0 < ∑ T ∈ S,Y T^2 := lt_of_lt_of_le (sq_pos_of_ne_zero hyT)
    (single_le_sum (f:=fun T => Y T^2) (fun _ _ => sq_nonneg _) hT)
  exact max_projection_arithmetic hz hm hpos hq hp hcs h3

end Maximizers

section MarkedSums

lemma weighted_cauchy {α : Type} (C : Finset α) (f w : α → ℝ)
    (hw : ∀ i,0 ≤ w i) :
    (∑ i ∈ C,f i*w i)^2 ≤ (∑ i ∈ C,f i^2*w i)*(∑ i ∈ C,w i) := by
  have ht := sum_mul_sq_le_sq_mul_sq C (fun i => f i*Real.sqrt (w i)) (fun i => Real.sqrt (w i))
  simpa only [mul_assoc,← sq,mul_pow,Real.sq_sqrt (hw _)] using ht

variable {v k : ℕ}

lemma oriented_critical (F : Finset (Fin v) → ℝ) (M : ℝ) (k : ℕ) (i j : Fin v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    M*(∑ T ∈ S,D T^2) = (∑ T ∈ S,(F T^3-G T^3)*D T) →
    (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*(∑ T ∈ I,D T^2) := by
  intro S G D I hcrit
  have hh : (∑ T ∈ S,(F T^3-G T^3)*D T) = 2*(∑ T ∈ I,(F T^3-G T^3)*D T) := by
    apply side_half
    · intro T
      unfold D G
      rw [swap_twice]; ring
    · intro T h
      simp [D,G,swap_fixed T i j h]
  have hs : (∑ T ∈ S,D T^2) = 2*(∑ T ∈ I,D T^2) := side_energy F k i j
  calc
    _ = ∑ T ∈ I,(F T^3-G T^3)*D T := sum_congr rfl fun _ _ => by unfold D; ring
    _ = _ := by rw [hh,hs] at hcrit; linarith only [hcrit]

/-- For a marked vertex r, apply the stationary equation to the two
edge indicators and use weighted Cauchy on the oriented subslice. -/
lemma coordinate_variation (F : Finset (Fin v) → ℝ) (M : ℝ) (hm : 0 < M) {i j r : Fin v} (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,r} ⊆ ·)
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    let s := ∑ T ∈ I,D T^2
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*s →
    M*(∑ T ∈ C,D T)^2 ≤ s*(∑ T ∈ C,(F T^2+F T*G T+G T^2)) := by
  intro S C I G D s hstat hcrit
  let Q := fun T => F T^2+F T*G T+G T^2
  have hq (T) : 0 ≤ Q T := by
    unfold Q
    linarith only [sq_nonneg (F T),sq_nonneg (G T),sq_nonneg (F T+G T)]
  have hG : (∑ T ∈ C,G T^3) = M*(∑ T ∈ C,G T) := by
    unfold G C
    rw [edge_swap k (fun T => F T^3) hir hjr,edge_swap k F hir hjr]
    exact indicator_stationary (F:=F) (k:=k) hstat hjr
  have hDQ : (∑ T ∈ C,D T * Q T) = M*(∑ T ∈ C,D T) := by
    have h (T) : D T * Q T = F T^3-G T^3 := by unfold D Q; ring
    rw [sum_congr rfl (fun T _ => h T),sum_sub_distrib,hG,
      indicator_stationary (F:=F) (k:=k) hstat hir,← mul_sub,← sum_sub_distrib]
  have hE : (∑ T ∈ C,D T^2*Q T) ≤ M*s := by
    rw [← hcrit]
    unfold C I
    rw [sum_filter,sum_filter]
    apply sum_le_sum
    intro T _
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [insert_subset_iff,hi,hj]
    · simp [D,G,swap_fixed T i j (by simp [hi,hj])]
    · split
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _) (hq T)
  have hs := weighted_cauchy C D Q hq
  rw [hDQ] at hs
  apply le_of_mul_le_mul_left _ hm
  linarith only [hs,mul_le_mul_of_nonneg_right hE (sum_nonneg (s:=C) (fun T _ => hq T))]

lemma edge_coordinate (F : Finset (Fin v) → ℝ) (M R : ℝ) (hm : 0 < M) (hr : 0 ≤ R)
    (hrm : 31 ≤ 32*R*M) {i j r : Fin v} (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,r} ⊆ ·)
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    let s := ∑ T ∈ I,D T^2
    let p := ∑ T ∈ S.filter (j ∈ ·),F T^2
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∀ a b : Fin v,a ≠ b → 125*(∑ T ∈ S.filter ({a,b} ⊆ ·),F T^2) ≤ 19) →
    (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*s →
    (∑ T ∈ C,D T)^2 ≤ R*s*(97/500+(11/5)*p) := by
  intro S C I G D s p hstat hmax hcrit
  let Q := fun T => F T^2+F T*G T+G T^2
  have hQ : 32*(∑ T ∈ C,Q T) ≤ 31*(97/500+(11/5)*p) := by
    have hg : (∑ T ∈ C,G T^2) ≤ p := by
      unfold G C
      rw [edge_swap k (fun T => F T^2) hir hjr]
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro T hT
      exact mem_filter.mpr ⟨(mem_filter.mp hT).1,(mem_filter.mp hT).2 (mem_insert_self _ _)⟩
    have hf : 125*(∑ T ∈ C,F T^2) ≤ 19 := hmax i r hir
    have hx : 360*(∑ T ∈ C,Q T) ≤ 441*(∑ T ∈ C,F T^2)+760*(∑ T ∈ C,G T^2) := by
      rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro T _
      unfold Q
      linarith only [sq_nonneg (9*F T-20*G T)]
    linarith only [hg,hf,hx,show 0 ≤ p by unfold p; positivity]
  have hp : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hupper : M*(∑ T ∈ C,D T)^2 ≤ s*(∑ T ∈ C,Q T) :=
    coordinate_variation (k:=k) F M hm hir hjr hstat hcrit
  linarith only [mul_le_mul_of_nonneg_left hupper hr,
    mul_le_mul_of_nonneg_left hQ (mul_nonneg hr hp),
    mul_le_mul_of_nonneg_right hrm (sq_nonneg (∑ T ∈ C,D T))]

end MarkedSums

section FourthMoment

/-- Complete a square in the marked sum L A + (R − L) a. Here R, L, P, T
count blocks through one, two, three and four specified vertices. -/
lemma shifted_square {R L P T : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (h1 : 9*L ≤ R) (h2 : 9*P ≤ L) (h3 : 9*T ≤ P) (A a : ℝ) :
    R*((R-7*L+12*P-6*T)*a^2+4*(L-3*P+2*T)*A*a) ≤
    (L*A+(R-L)*a)^2+(R*L/4-L^2)*A^2 := by
  have hR : 0 ≤ R := by linarith only [hL,h1]
  let c := 4*R*(L-3*P+2*T)-2*(R-L)*L
  have hc0 : 0 ≤ c := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left h2 hR,mul_nonneg hR hP,mul_nonneg hR hT,
      sq_nonneg L]
  have hc1 : 9*c ≤ 20*R*L := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left h1 hL,mul_le_mul_of_nonneg_left h3 hR,
      mul_nonneg hR hT,sq_nonneg L]
  have hd : R*(R-7*L+12*P-6*T) ≤ (R-L)^2-(20/9)*c := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left h1 hL,mul_le_mul_of_nonneg_left h3 hR,
      mul_nonneg hR hT,sq_nonneg L]
  have hx : c*a*A ≤ (20/9)*c*a^2+(1/4)*R*L*A^2 := by
    linarith only [mul_nonneg hc0 (sq_nonneg (40*a-9*A)),
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg A)]
  unfold c at hx hd
  linarith only [hx,mul_le_mul_of_nonneg_right hd (sq_nonneg a)]

lemma shifted_sum {α : Type} (V : Finset α) (a : α → ℝ)
    {R L P T A u : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (h1 : 9*L ≤ R) (h2 : 9*P ≤ L) (h3 : 9*T ≤ P)
    (ha : ∀ r ∈ V,(L*A+(R-L)*a r)^2 ≤ u) :
    R*((R-7*L+12*P-6*T)*(∑ r ∈ V,a r^4)+4*(L-3*P+2*T)*A*(∑ r ∈ V,a r^3)) ≤
    (u+(R*L/4-L^2)*A^2)*(∑ r ∈ V,a r^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro r hr
  linarith only [mul_le_mul_of_nonneg_right (shifted_square hL hP hT h1 h2 h3 A (a r))
    (sq_nonneg (a r)),mul_le_mul_of_nonneg_right (ha r hr) (sq_nonneg (a r))]

lemma upper_numeric {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (32/31)*(97/500+(11/5)*p)*(x+y)*x + (13/31)*x*y + (96/961)*x^2+(1/32)*y^2 ≤
      (303/1000+(23/10)*p)*(x+y)^2 := by
  linarith only [sq_nonneg (x-20*y),sq_nonneg x,sq_nonneg y,mul_nonneg hx hy,
    mul_nonneg hp (sq_nonneg x),mul_nonneg hp (sq_nonneg y),mul_nonneg hp (mul_nonneg hx hy)]

lemma upper_arithmetic {R L P T B A s p z : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hp : 0 ≤ p) (h1 : 32*L ≤ R) (h3 : 32*T ≤ P) (h4 : R*P ≤ L^2)
    (hz : R*z ≤ (R*s*(97/500+(11/5)*p)+(R*L/4-L^2)*A^2)*B)
    (hs : s = (R-L)*B+L*A^2) :
    R*(z + 3*(L-2*P+T)*B^2+6*(P-T)*A^2*B+T*A^4) ≤
      (303/1000+(23/10)*p)*s^2 := by
  let x := (R-L)*B
  let y := L*A^2
  let W := (97/500+(11/5)*p)
  have hw : 0 ≤ W := by unfold W; positivity
  have hR : 0 ≤ R := by linarith only [hL,h1]
  have hx : 0 ≤ x := mul_nonneg (by linarith only [h1,hL]) hB
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : s=x+y := hs
  have hs0 : 0 ≤ s := by rw [hxy]; positivity
  have hb : 31*(R*B) ≤ 32*x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right h1 hB]
  have hl : 31*(L*B) ≤ x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right h1 hB]
  have hd : 32*R*T ≤ L^2 := by
    linarith only [h4,mul_le_mul_of_nonneg_left h3 hR]
  have hu : R*(z+3*(L-2*P+T)*B^2+6*(P-T)*A^2*B+T*A^4) ≤
      W*s*(R*B) + (1/4)*(R*B)*y+5*(L*B)*y + 3*(R*B)*(L*B)+(1/32)*y^2 := by
    have h2 : R*(P-T) ≤ L^2 := by linarith only [h4,mul_nonneg hR hT]
    have h5 : L-2*P+T ≤ L := by linarith only [h3,hT]
    unfold W y
    linarith only [hz,mul_le_mul_of_nonneg_right hd (show 0 ≤ A^4 by positivity),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg A) hB),
      mul_le_mul_of_nonneg_right h5 (mul_nonneg hR (sq_nonneg B))]
  apply hu.trans
  have he : (32/31)*W*s*x+(13/31)*x*y+(96/961)*x^2+(1/32)*y^2 ≤
      (303/1000+(23/10)*p)*s^2 := by rw [hxy]; exact upper_numeric hp hx hy
  linarith only [he,mul_le_mul_of_nonneg_left hb (mul_nonneg hw hs0),
    mul_le_mul_of_nonneg_right hb hy,mul_le_mul_of_nonneg_right hl hy,mul_le_mul hb hl (by positivity) (by positivity)]

lemma suppressed_fourth {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    {N : ℕ → ℝ} (hN : ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard m).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (hn : ∀ d, 0 ≤ N d)
    (hr : 32*N 2 ≤ N 1 ∧ 32*N 3 ≤ N 2 ∧ 32*N 4 ≤ N 3 ∧ N 1*N 3 ≤ N 2^2)
    (a : α → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    let s := ∑ U ∈ V.powersetCard m,(∑ x ∈ U,a x)^2
    (∀ r ∈ V,(N 2*(∑ x ∈ V,a x)+(N 1-N 2)*a r)^2 ≤ N 1*s*(97/500+(11/5)*p)) →
    N 1*(∑ U ∈ V.powersetCard m,(∑ x ∈ U,a x)^4) ≤ (303/1000+(23/10)*p)*s^2 := by
  intro s ha
  rw [raw_fourth hN a]
  obtain ⟨h1,h2,h3,h4⟩ := hr
  exact upper_arithmetic (sum_nonneg fun _ _ => sq_nonneg _) (hn 2) (hn 4) hp h1 h3 h4
    (shifted_sum V a (hn 2) (hn 3) (hn 4) (by linarith only [h1,hn 2]) (by linarith only [h2,hn 3])
      (by linarith only [h3,hn 4]) ha) (lin_second hN a)

end FourthMoment

section LowerBound

lemma side_lower {α : Type} (I : Finset α) (F G D : α → ℝ)
    {M τ s q : ℝ} (hm : 0 < M) (hf : (∑ T ∈ I,F T^4) ≤ M)
    (hg : (∑ T ∈ I,G T^4) ≤ τ*M) (hq : (∑ T ∈ I,D T^4) = q)
    (hcrit : (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*s) :
    M*s^2 ≤ (48/25+(81/4)*τ)*q := by
  let a := ∑ T ∈ I,D T^2*F T^2
  let b := ∑ T ∈ I,D T^2*G T^2
  have hn : 0 ≤ q := by rw [← hq]; positivity
  have hcs (U : α → ℝ) : (∑ T ∈ I,D T^2*U T^2)^2 ≤ q*(∑ T ∈ I,U T^4) := by
    have hh := sum_mul_sq_le_sq_mul_sq I (fun T => D T^2) (fun T => U T^2)
    simpa only [show ∀ x : ℝ,(x^2)^2=x^4 from fun x => by ring,hq] using hh
  have ha : a^2 ≤ q*M := (hcs F).trans (mul_le_mul_of_nonneg_left hf hn)
  have hb : b^2 ≤ q*(τ*M) := (hcs G).trans (mul_le_mul_of_nonneg_left hg hn)
  have hx : 20*(M*s) ≤ 24*a+45*b := by
    rw [← hcrit]
    unfold a b
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro T _
    linarith only [mul_nonneg (sq_nonneg (D T)) (sq_nonneg (2*F T-5*G T))]
  have hs0 : 0 ≤ s := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [← hcrit]
    apply sum_nonneg
    intro T _
    apply mul_nonneg (sq_nonneg _)
    linarith only [sq_nonneg (F T),sq_nonneg (G T),sq_nonneg (F T+G T)]
  have hs := pow_le_pow_left₀ (show 0 ≤ 20*(M*s) by positivity) hx 2
  apply le_of_mul_le_mul_left _ hm
  linarith only [hs,ha,hb,sq_nonneg (8*a-45*b),sq_nonneg a,sq_nonneg b]

lemma clash {M R s q p τ : ℝ} (hr : 0 ≤ R) (hRM : 31 ≤ 32*R*M)
    (ht : 0 ≤ τ) (hp : 0 ≤ p) (hsel : (161/10)*p+(81/4)*τ ≤ 57/50)
    (hup : R*q ≤ (303/1000+(23/10)*p)*s^2)
    (hlo : M*s^2 ≤ (48/25+(81/4)*τ)*q) : s = 0 := by
  let X := 303/1000+(23/10)*p
  let Y := 48/25+(81/4)*τ
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h1 : 7*X+Y ≤ 519/100 := by unfold X Y; linarith only [hsel]
  have h2 := pow_le_pow_left₀ (show 0 ≤ 7*X+Y by positivity) h1 2
  have h3 : X*Y ≤ 963/1000 := by linarith only [h2,sq_nonneg (7*X-Y)]
  change R*q ≤ X*s^2 at hup
  change M*s^2 ≤ Y*q at hlo
  have hs : s^2 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hRM (sq_nonneg s),
      mul_le_mul_of_nonneg_left hup hY,mul_le_mul_of_nonneg_left hlo hr,
      mul_le_mul_of_nonneg_right h3 (sq_nonneg s)]
  nlinarith only [hs]

variable {v k : ℕ}

lemma selector (F : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let M := ∑ T ∈ S,F T^4
    let p := fun i => ∑ T ∈ S.filter (i ∈ ·),F T^2
    let τ := fun i => (∑ T ∈ S.filter (i ∈ ·),F T^4)/M
    (∑ T ∈ S,F T^2) = 1 → 0 < M → ∃ j,(161/10)*p j+(81/4)*τ j ≤ 57/50 := by
  intro S M p τ hnorm hm
  have hp : (∑ j,p j) = k := by
    unfold p
    rw [incidence_total (fun T => F T^2) k,hnorm,mul_one]
  have ht : (∑ j,τ j) = k := by
    unfold τ
    rw [← sum_div,incidence_total (fun T => F T^4) k]
    exact mul_div_cancel_right₀ _ hm.ne'
  by_contra! h
  have hu : (univ : Finset (Fin v)).Nonempty := card_pos.mp (by
    rw [card_univ,Fintype.card_fin]
    omega)
  have hx := sum_lt_sum_of_nonempty hu fun j _ => h j
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    ← mul_sum,← mul_sum,hp,ht] at hx
  linarith only [hx,show (32:ℝ)*k ≤ v by exact_mod_cast hv]

end LowerBound

section SparseInvariance

variable {v k : ℕ}

lemma outside_from_star (F : Finset (Fin v) → ℝ) (k : ℕ) (j : Fin v) (B : Finset (Fin v)) :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∀ i ∉ B, i ≠ j → ∀ T ∈ S,F T = F (T.map (Equiv.swap i j).toEmbedding)) →
    ∀ i ∉ B,∀ r ∉ B,∀ T ∈ S,F T = F (T.map (Equiv.swap i r).toEmbedding) := by
  intro S h i hBi r hBr T hT
  by_cases hri : r = i
  · subst r
    rw [swap_fixed T i i Iff.rfl]
  by_cases hrj : r = j
  · subst r
    exact h _ hBi (Ne.symm hri) _ hT
  by_cases hij : i = j
  · subst i
    rw [Equiv.swap_comm]
    exact h _ hBr hrj _ hT
  let V := T.map (Equiv.swap i j).toEmbedding
  let U := V.map (Equiv.swap r j).toEmbedding
  have hV : V ∈ S := mem_powersetCard.mpr
    ⟨subset_univ _,by unfold V; rw [card_map,(mem_powersetCard.mp hT).2]⟩
  have hU : U ∈ S := mem_powersetCard.mpr
    ⟨subset_univ _,by unfold U; rw [card_map,(mem_powersetCard.mp hV).2]⟩
  have he : U.map (Equiv.swap i j).toEmbedding = T.map (Equiv.swap i r).toEmbedding := by
    ext x
    unfold U V
    rw [swap_mem,swap_mem,swap_mem,swap_mem,Equiv.swap_comm i j]
    have hh := congrArg (fun e : Equiv.Perm (Fin v) => e x)
      (Equiv.swap_mul_swap_mul_swap hrj hri)
    simp only [Equiv.Perm.mul_apply] at hh
    rw [hh]
  exact (h i hBi hij _ hT).trans ((h r hBr hrj _ hV).trans ((h i hBi hij _ hU).trans (congrArg F he)))

lemma critical_for_swap (W : Finset (Fin v) → ℝ) (i j : Fin v) (k : ℕ) (M : ℝ) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    M*(∑ T ∈ S,D T^2) = (∑ T ∈ S,(F T^3-G T^3)*D T) := by
  intro S F G D hstat
  apply critical_identity F i j M _ (hstat W)
  have h (T : Finset (Fin v)) : F (T.map (Equiv.swap i j).toEmbedding) =
      ∑ e ∈ T.powersetCard 2,W (e.map (Equiv.swap i j).toEmbedding) := by
    unfold F
    rw [powersetCard_map,sum_map]
    rfl
  simp only [h]
  exact hstat (fun e => W (e.map (Equiv.swap i j).toEmbedding))

lemma oriented_moments (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) {i j : Fin v} (he : i ≠ j)
    (M : ℝ) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    let V := (univ.erase i).erase j
    let a := fun x => W {i,x}-W {j,x}
    let s := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^2
    let q := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^4
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∑ U ∈ S,D U^2) = 2*s ∧ (∑ U ∈ I,D U^2) = s ∧
    (∑ U ∈ I,D U^4) = q ∧
    (∑ U ∈ I,D U^2*(F U^2+F U*G U+G U^2)) = M*(∑ U ∈ I,D U^2) := by
  intro S F G D V a s q I hstat
  have hs : (∑ U ∈ S,D U^2) = 2*s :=
    derivative_moment (k:=k) (by omega) he W (p:=2) (by decide) (by decide)
  have hq : (∑ U ∈ S,D U^4) = 2*q :=
    derivative_moment (k:=k) (by omega) he W (p:=4) (by decide) (by decide)
  have hs' : (∑ U ∈ I,D U^2) = s := by
    have h : (∑ U ∈ S,D U^2) = 2*(∑ U ∈ I,D U^2) := side_energy F k i j
    linarith only [hs,h]
  have hq' : (∑ U ∈ I,D U^4) = q := by
    have h : (∑ U ∈ S,D U^4) = 2*(∑ U ∈ I,D U^4) := by
      apply side_half
      · intro U
        unfold D G
        rw [swap_twice]; ring
      · intro U hU
        simp [D,G,swap_fixed U i j hU]
    linarith only [hq,h]
  exact ⟨hs,hs',hq',oriented_critical F M k i j (critical_for_swap W i j k M hstat)⟩

/-- Choose one vertex using the combined second and fourth marginal masses.
The upper and lower fourth-moment bounds force all swaps through it to
fix the score, under the assumption that it is not a single edge score. -/
lemma sparse_invariant (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let M := ∑ T ∈ S,F T^4
    (∑ T ∈ S,F T^2) = 1 →
    1 ≤ ((v-2).choose (k-2):ℝ)*M →
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∀ U : Finset (Fin v) → ℝ,moment k 4 U ≤ M * moment k 2 U ^ 2) →
    (∀ i r : Fin v,i ≠ r → ∀ b : ℝ,∃ T ∈ S,F T ≠ if {i,r} ⊆ T then b else 0) →
    ∀ i j : Fin v,∀ T ∈ S,F T = F (T.map (Equiv.swap i j).toEmbedding) := by
  intro S F M hnorm hbeat hstat hmax hne
  have hm : 0 < M := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hbeat) (by positivity)
  obtain ⟨j,hj⟩ := selector F hk hv hnorm hm
  let p := ∑ T ∈ S.filter (j ∈ ·),F T^2
  let τ := (∑ T ∈ S.filter (j ∈ ·),F T^4)/M
  have hp : 0 ≤ p := by unfold p; positivity
  have ht : 0 ≤ τ := by unfold τ; positivity
  refine fun x y => outside_from_star F k j ∅ ?_ x (notMem_empty _) y (notMem_empty _)
  intro i _ he T hT
  let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
  let D := fun T => F T-G T
  let V := (univ.erase i).erase j
  let a := fun x => W {i,x}-W {j,x}
  let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
  let s := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^2
  let q := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^4
  let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
  have hN : ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard (k-1)).filter (A ⊆ ·)).card : ℝ) = N A.card :=
    oriented_counts he k
  have hn (d : ℕ) : 0 ≤ N d := by unfold N; split <;> positivity
  have hZ : 31*(((v-2).choose (k-2):ℝ)-N 1) ≤ N 1 := (sparse_counts (d:=31) hk hv).1
  have hM : 31 ≤ 32*N 1*M := by
    linarith only [hbeat,mul_le_mul_of_nonneg_right hZ hm.le]
  obtain ⟨hs,hs',hq',hc⟩ := oriented_moments W hk he M hstat
  change (∑ U ∈ S,D U^2) = 2*s at hs
  change (∑ U ∈ I,D U^2) = s at hs'
  change (∑ U ∈ I,D U^4) = q at hq'
  change (∑ U ∈ I,D U^2*(F U^2+F U*G U+G U^2)) = M*(∑ U ∈ I,D U^2) at hc
  have hb := max_edge_projection W hk hv hnorm hbeat hstat hmax hne
  have ha : ∀ r ∈ V,(N 2*(∑ x ∈ V,a x)+(N 1-N 2)*a r)^2 ≤
      N 1*s*(97/500+(11/5)*p) := by
    intro r hr
    have hjr := (mem_erase.mp hr).1.symm
    have hir := (mem_erase.mp (mem_erase.mp hr).2).1.symm
    rw [← edge_mean W hk he hir hjr,← hs']
    exact edge_coordinate (k:=k) F M (N 1) hm (hn 1) hM hir hjr hstat hb hc
  have hsup : N 1*q ≤ (303/1000+(23/10)*p)*s^2 := suppressed_fourth hN hn
    (slice_rates (u:=32) (by decide) (n:=v-2) (m:=k-1) (by omega) (by omega)) a hp ha
  have hf : (∑ U ∈ I,F U^4) ≤ M :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hg : (∑ U ∈ I,G U^4) ≤ τ*M := by
    unfold τ
    rw [div_mul_cancel₀ _ hm.ne']
    exact (side_masses F k 4 i j (fun _ => by positivity)).2
  rw [hs'] at hc
  have hinf : M*s^2 ≤ (48/25+(81/4)*τ)*q := side_lower I F G D hm hf hg hq' hc
  have hz : s=0 := clash (hn 1) hM ht hp hj hsup hinf
  have hT' : D T^2 ≤ ∑ U ∈ S,D U^2 := single_le_sum
    (f:=fun U => D U^2) (fun _ _ => sq_nonneg _) hT
  rw [hs,hz,mul_zero] at hT'
  unfold D at hT'
  change F T = G T
  nlinarith only [hT']

end SparseInvariance

section Sharp

variable {v k : ℕ}

lemma invariant_bound (F : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : k < v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∑ T ∈ S,F T^2) = 1 →
    (∀ i j : Fin v,∀ T ∈ S,F T = F (T.map (Equiv.swap i j).toEmbedding)) →
    0 < (∑ T ∈ S,F T^4) → ((v-2).choose (k-2):ℝ)*(∑ T ∈ S,F T^4) < 1 := by
  intro S hn hfix hpos
  have he (T U : Finset (Fin v)) (hT : T ∈ S) (hU : U ∈ S) : F T = F U := by
    apply same_trace (B:=∅) F (fun i _ j _ => hfix i j) (mem_powersetCard.mp hT).2
      (mem_powersetCard.mp hU).2
    simp
  have hm (T) (hT : T ∈ S) : F T^2 = ∑ U ∈ S,F U^4 := by
    calc
      _ = F T^2*(∑ U ∈ S,F U^2) := by rw [hn,mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun U hU => ?_
        rw [he T U hT hU]; ring
  let i : Fin v := ⟨0,by omega⟩
  let r : Fin v := ⟨1,by omega⟩
  have hir : i ≠ r := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let C := S.filter ({i,r} ⊆ ·)
  have hc : (C.card:ℝ) = ((v-2).choose (k-2):ℝ) := edge_count (by omega : 2 ≤ k) hir
  have hcard : k ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega
  obtain ⟨T,hT,hkT⟩ := exists_subset_card_eq hcard
  have ht : T ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hkT⟩
  have hnc : T ∉ C := by
    intro h
    exact (mem_erase.mp (hT ((mem_filter.mp h).2 (mem_insert_self _ _)))).1 rfl
  have hsmall : C.card < S.card := card_lt_card
    ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨T,ht,hnc⟩)
  rw [← hc]
  calc
    _ < (S.card:ℝ)*(∑ T ∈ S,F T^4) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hsmall) hpos
    _ = ∑ T ∈ S,F T^2 := by rw [sum_congr rfl hm,sum_const,nsmul_eq_mul]
    _ = _ := hn

/-- Any global unit maximizer attaining at least the one-edge ratio
has score proportional to the indicator of some edge event. -/
lemma sparse_maximizer (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let M := ∑ T ∈ S,F T^4
    (∑ T ∈ S,F T^2) = 1 →
    1 ≤ ((v-2).choose (k-2):ℝ)*M →
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∀ U : Finset (Fin v) → ℝ,moment k 4 U ≤ M * moment k 2 U ^ 2) →
    ∃ i r : Fin v,i ≠ r ∧ ∃ b : ℝ,∀ T ∈ S,F T = if {i,r} ⊆ T then b else 0 := by
  intro S F M hnorm hbeat hstat hmax
  by_contra! hne
  have hm : 0 < M := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hbeat) (by positivity)
  have hfix := sparse_invariant W hk hv hnorm hbeat hstat hmax hne
  exact hbeat.not_gt (invariant_bound F hk (by omega) hnorm hfix hm)

lemma one_edge_equality (hk : 3 ≤ k) (F : Finset (Fin v) → ℝ)
    {i r : Fin v} (hir : i ≠ r) {b : ℝ} :
    let S := (univ : Finset (Fin v)).powersetCard k
    (∀ T ∈ S,F T = if {i,r} ⊆ T then b else 0) →
    ((v-2).choose (k-2):ℝ)*(∑ T ∈ S,F T^4) = (∑ T ∈ S,F T^2)^2 := by
  intro S he
  have h (p : ℕ) (hp : p ≠ 0) : (∑ T ∈ S,F T^p) = ((v-2).choose (k-2):ℝ)*b^p := by
    calc
      _ = ∑ T ∈ S,if {i,r} ⊆ T then b^p else 0 := by
        refine sum_congr rfl fun T hT => ?_
        rw [he T hT]; split <;> simp [hp]
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,edge_count (by omega : 2 ≤ k) hir]
  rw [h 4 (by decide),h 2 (by decide)]; ring

/-- A linear sufficient threshold for McKay's sharp single-edge bound. -/
theorem sparse_sharp (hk : 3 ≤ k) (hv : 32*k ≤ v) (W : Finset (Fin v) → ℝ) :
    ((v-2).choose (k-2):ℝ) * moment k 4 W ≤ moment k 2 W ^ 2 := by
  let S := (univ : Finset (Fin v)).powersetCard k
  let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2,
      LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
  have hs (U : Finset (Fin v) → ℝ) (p : ℕ) :
      moment k p U = ∑ t,L U t^p := by
    unfold moment
    rw [← sum_attach S,attach_eq_univ]
    simp [L,LinearMap.sum_apply]
  by_contra! hbad
  have hpos : 0 < ∑ t,L W t^2 := by
    by_contra! hn
    have hz (t : ↥S) : L W t = 0 := by
      have ht : L W t^2 ≤ ∑ u,L W u^2 :=
        single_le_sum (f:=fun u => L W u^2) (fun _ _ => sq_nonneg _) (mem_univ _)
      nlinarith only [ht,hn]
    simp [hs,hz] at hbad
  obtain ⟨x,hx,h1,hmax⟩ := OMA.R_mo_506044_R2_H1_R1.attain L.range
    ⟨L W,⟨W,rfl⟩,hpos⟩
  have ht := OMA.R_mo_506044_R2_H1_R1.stationary_of_max hx h1 hmax
  have hm : 1 < ((v-2).choose (k-2):ℝ)*(∑ t,x t^4) := by
    have hu := hmax (L W) ⟨W,rfl⟩
    rw [hs W 4,hs W 2] at hbad
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (∑ t,L W t^2))
    linarith only [hbad,mul_le_mul_of_nonneg_left hu (show 0 ≤ ((v-2).choose (k-2):ℝ)
      by positivity)]
  obtain ⟨U,rfl⟩ := hx
  obtain ⟨h2,h4,hstat⟩ := raw_stationarity U k h1 (fun y hy h => (ht y hy h).1)
  have hmax' : ∀ V : Finset (Fin v) → ℝ,moment k 4 V ≤ (∑ t,L U t^4)*moment k 2 V^2 := by
    intro V
    rw [hs V 4,hs V 2]
    exact hmax (L V) ⟨V,rfl⟩
  rw [← h4] at hm
  rw [← h4] at hmax'
  obtain ⟨i,r,hir,b,he⟩ := sparse_maximizer U hk hv h2 hm.le hstat hmax'
  have heq := one_edge_equality hk (fun T => ∑ e ∈ T.powersetCard 2,U e) hir he
  rw [h2,one_pow] at heq
  exact hm.ne heq.symm

end Sharp

section Injective

variable {v k : ℕ}

lemma zero_rows (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v)
    (hf : ∀ T ∈ (univ : Finset (Fin v)).powersetCard k,(∑ e ∈ T.powersetCard 2,W e)=0)
    {i j r : Fin v} (hir : i ≠ r) (hjr : j ≠ r) : W {i,r} = W {j,r} := by
  by_cases he : i = j
  · rw [he]
  let S := (univ : Finset (Fin v)).powersetCard k
  let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
  let V := (univ.erase i).erase j
  let a := fun x => W {i,x}-W {j,x}
  let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
  have hN : ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard (k-1)).filter (A ⊆ ·)).card : ℝ) = N A.card :=
    oriented_counts he k
  have h0 : (∑ T ∈ S,(F T-F (T.map (Equiv.swap i j).toEmbedding))^2) = 0 := by
    apply sum_eq_zero
    intro T hT
    have hT' : T.map (Equiv.swap i j).toEmbedding ∈ S :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp hT).2]⟩
    unfold F
    rw [hf T hT,hf _ hT',sub_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [derivative_moment (k:=k) (by omega) he W (p:=2) (by decide) (by decide),
    lin_second hN a] at h0
  have hR : 0 < N 1 := by
    unfold N
    rw [if_pos (by omega : 1 ≤ k-1)]
    exact_mod_cast Nat.choose_pos (show k-1-1 ≤ v-2-1 by omega)
  have hL : 0 ≤ N 2 := by unfold N; split <;> positivity
  have hd : 32*N 2 ≤ N 1 :=
    (slice_rates (u:=32) (by decide) (n:=v-2) (m:=k-1) (by omega) (by omega)).1
  have hp : 0 < N 1-N 2 := by linarith only [hR,hd]
  have hr : r ∈ V := mem_erase.mpr ⟨hjr.symm,mem_erase.mpr ⟨hir.symm,mem_univ _⟩⟩
  have hs : a r^2 ≤ ∑ x ∈ V,a x^2 :=
    single_le_sum (f:=fun x => a x^2) (fun _ _ => sq_nonneg _) hr
  have h2 : a r^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h0,mul_le_mul_of_nonneg_left hs hp.le,
      mul_nonneg hL (sq_nonneg (∑ x ∈ V,a x))]
  unfold a at h2
  nlinarith only [h2]

/-- On this range the score map determines all weights on pairs. -/
lemma zero_score (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v)
    (hf : ∀ T ∈ (univ : Finset (Fin v)).powersetCard k,(∑ e ∈ T.powersetCard 2,W e)=0) :
    ∀ e : Finset (Fin v),e.card=2 → W e=0 := by
  intro e he
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  have hc (x y : Fin v) : ({x,y} : Finset (Fin v)) = {y,x} := by ext; simp [or_comm]
  have hw (d : Finset (Fin v)) (hd : d.card=2) : W d = W {i,j} := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hd
    by_cases hai : a=i
    · subst a
      rw [hc i b,hc i j]
      exact zero_rows W hk hv hf hab.symm hij.symm
    rw [hc a b,zero_rows W hk hv hf hab.symm (Ne.symm hai),hc i a,hc i j]
    exact zero_rows W hk hv hf hai hij.symm
  obtain ⟨T,hT,hkT⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin v)).card by rw [card_univ,Fintype.card_fin]; omega)
  have hh := hf T (mem_powersetCard.mpr ⟨hT,hkT⟩)
  rw [sum_congr rfl (fun d hd => hw d (mem_powersetCard.mp hd).2),
    sum_const,nsmul_eq_mul,card_powersetCard,hkT] at hh
  have hp : 0 < (k.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k)
  exact (mul_eq_zero.mp hh).resolve_left hp.ne'

end Injective

section Equality

variable {v k : ℕ}

lemma extremal_unit (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v)
    (hn : moment k 2 W = 1) (heq : ((v-2).choose (k-2):ℝ)*moment k 4 W = 1) :
    ∃ e : Finset (Fin v),e.card=2 ∧ ∃ b : ℝ,
      ∀ d : Finset (Fin v),d.card=2 → W d = if d=e then b else 0 := by
  let S := (univ : Finset (Fin v)).powersetCard k
  let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2,
      LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
  have hs (U : Finset (Fin v) → ℝ) (p : ℕ) :
      moment k p U = ∑ t,L U t^p := by
    unfold moment
    rw [← sum_attach S,attach_eq_univ]
    simp [L,LinearMap.sum_apply]
  have hmax (U : Finset (Fin v) → ℝ) : moment k 4 U ≤ moment k 4 W * moment k 2 U^2 := by
    apply le_of_mul_le_mul_left _ (sparse_counts (d:=31) hk hv).2
    rw [← mul_assoc,heq,one_mul]
    exact sparse_sharp hk hv U
  have hmax' : ∀ x ∈ L.range,(∑ t,x t^4) ≤ (∑ t,L W t^4)*(∑ t,x t^2)^2 := by
    intro x hx
    obtain ⟨U,rfl⟩ := hx
    simpa only [hs] using hmax U
  have h1 := (hs W 2).symm.trans hn
  have ht := OMA.R_mo_506044_R2_H1_R1.stationary_of_max
    (U:=L.range) (x:=L W) ⟨W,rfl⟩ h1 hmax'
  have hstat := (raw_stationarity W k h1 (fun y hy h => (ht y hy h).1)).2.2
  obtain ⟨i,r,hir,b,hb⟩ := sparse_maximizer W hk hv hn heq.ge hstat hmax
  let U := fun d => W d-b*(if d={i,r} then (1:ℝ) else 0)
  have hu (T) (hT : T ∈ S) : (∑ d ∈ T.powersetCard 2,U d)=0 := by
    unfold U
    rw [shift_score W hir b]
    exact sub_eq_zero.mpr (hb T hT)
  refine ⟨{i,r},by simp [hir],b,?_⟩
  intro d hd
  have hh := zero_score U hk hv hu d hd
  simpa only [mul_ite,mul_one,mul_zero] using sub_eq_zero.mp hh

/-- The sparse equality cases on the original pair weights, including zero.
Weights on subsets of other sizes play no role. -/
theorem sparse_equality (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    ((v-2).choose (k-2):ℝ)*moment k 4 W = moment k 2 W^2 ↔
    ∃ e : Finset (Fin v),e.card=2 ∧ ∃ b : ℝ,
      ∀ d : Finset (Fin v),d.card=2 → W d = if d=e then b else 0 := by
  constructor
  · intro heq
    by_cases hp : 0 < moment k 2 W
    · let r := Real.sqrt (moment k 2 W)
      let U := fun e => r⁻¹*W e
      have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hr2 : r^2=moment k 2 W := Real.sq_sqrt hp.le
      have hs (p : ℕ) : moment k p U = (r⁻¹)^p*moment k p W := by
        simp only [moment,U,← mul_sum,mul_pow]
      have h2 : moment k 2 U = 1 := by
        rw [hs,← hr2,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr)]
      have h4 : ((v-2).choose (k-2):ℝ)*moment k 4 U = 1 := by
        rw [hs,mul_left_comm,heq,← hr2,← pow_mul,inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero _ hr)
      obtain ⟨e,he,b,hb⟩ := extremal_unit U hk hv h2 h4
      refine ⟨e,he,r*b,?_⟩
      intro d hd
      have hh := congrArg (fun x => r*x) (hb d hd)
      simpa only [U,mul_inv_cancel_left₀ hr,mul_ite,mul_zero] using hh
    · let i : Fin v := ⟨0,by omega⟩
      let j : Fin v := ⟨1,by omega⟩
      have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
      refine ⟨{i,j},by simp [hij],0,?_⟩
      have hz (T) (hT : T ∈ (univ : Finset (Fin v)).powersetCard k) :
          (∑ d ∈ T.powersetCard 2,W d)=0 := by
        have hh : (∑ d ∈ T.powersetCard 2,W d)^2 ≤ moment k 2 W :=
          single_le_sum (f:=fun T : Finset (Fin v) => (∑ d ∈ T.powersetCard 2,W d)^2)
            (fun _ _ => sq_nonneg _) hT
        nlinarith only [hh,le_of_not_gt hp]
      exact fun d hd => by simp [zero_score W hk hv hz d hd]
  · rintro ⟨e,he,b,hb⟩
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    apply one_edge_equality hk (fun T => ∑ e ∈ T.powersetCard 2,W e) hij (b:=b)
    intro T _
    rw [sum_congr rfl (fun d hd => hb d (mem_powersetCard.mp hd).2)]
    simp [mem_powersetCard,show ({i,j} : Finset (Fin v)).card=2 by simp [hij]]

/-- McKay's least constant when the number of vertices is at least 32k. -/
theorem sparse_constant (hk : 3 ≤ k) (hv : 32*k ≤ v) :
    IsLeast (admissible v k) (1/((v-2).choose (k-2):ℝ)) := by
  let Z : ℝ := (v-2).choose (k-2)
  have hz : 0 < Z := (sparse_counts (d:=31) hk hv).2
  constructor
  · intro W
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hz,mul_comm]
    exact sparse_sharp hk hv W
  · intro c hc
    let i : Fin v := ⟨0,by omega⟩
    let j : Fin v := ⟨1,by omega⟩
    have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have he : ({i,j} : Finset (Fin v)).card=2 := by simp [hij]
    have hh := hc (twoClass {i,j} 0 0)
    have hs := OMA.R_mo_506044_R2.single_moment {i,j} he (by omega : 2 ≤ k)
    rw [hs 4 (by decide),hs 2 (by decide)] at hh
    rw [div_le_iff₀ hz]
    apply le_of_mul_le_mul_right _ hz
    unfold Z
    linarith only [hh]

end Equality

section StationaryUpper

lemma soft_arithmetic {R L P T B A s W z : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (h1 : 9*L ≤ R) (h3 : 9*T ≤ P) (h4 : R*P ≤ L^2)
    (hz : R*z ≤ (R*s*W+(R*L/4-L^2)*A^2)*B)
    (hs : s = (R-L)*B+L*A^2) :
    R*(z + 3*(L-2*P+T)*B^2+6*(P-T)*A^2*B+T*A^4) ≤
      ((9/8)*W+27/64)*s^2 := by
  let x := (R-L)*B
  let y := L*A^2
  have hR : 0 ≤ R := by linarith only [hL,h1]
  have hP : 0 ≤ P := by linarith only [h3,hT]
  have hx : 0 ≤ x := mul_nonneg (by linarith only [h1,hL]) hB
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : s=x+y := hs
  have hs0 : 0 ≤ s := by rw [hxy]; positivity
  have hb : 8*(R*B) ≤ 9*x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right h1 hB]
  have hl : 8*(L*B) ≤ x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right h1 hB]
  have hd : 9*R*T ≤ L^2 := by
    linarith only [h4,mul_le_mul_of_nonneg_left h3 hR]
  have hu : R*(z+3*(L-2*P+T)*B^2+6*(P-T)*A^2*B+T*A^4) ≤
      W*s*(R*B) + (1/4)*(R*B)*y+3*(L*B)*y + 3*(R*B)*(L*B)+(14/45)*y^2 := by
    have h2 : 6*R*(P-T)*A^2*B ≤ 4*L^2*A^2*B+5*R*P*B^2+(1/5)*L^2*A^4 := by
      have hh : 0 ≤ A^2*B := by positivity
      linarith only [mul_nonneg (mul_nonneg hR hP) (sq_nonneg (5*B-A^2)),
        mul_le_mul_of_nonneg_right h4 hh,
        mul_le_mul_of_nonneg_right h4 (show 0 ≤ A^4 by positivity),
        mul_nonneg (mul_nonneg hR hT) hh]
    have h5 : 3*(L-2*P+T)+5*P ≤ 3*L := by linarith only [h3,hT]
    unfold y
    linarith only [hz,h2,mul_le_mul_of_nonneg_right hd (show 0 ≤ A^4 by positivity),
      mul_le_mul_of_nonneg_right h5 (mul_nonneg hR (sq_nonneg B))]
  apply hu.trans
  have he : (9/8)*W*s*x+(21/32)*x*y+(27/64)*x^2+(14/45)*y^2 ≤
      ((9/8)*W+27/64)*s^2 := by
    rw [hxy]
    linarith only [sq_nonneg y,mul_nonneg hx hy,mul_nonneg hW (sq_nonneg y),
      mul_nonneg hW (mul_nonneg hx hy)]
  linarith only [he,mul_le_mul_of_nonneg_left hb (mul_nonneg hW hs0),
    mul_le_mul_of_nonneg_right hb hy,mul_le_mul_of_nonneg_right hl hy,
    mul_le_mul hb hl (by positivity) (by positivity)]

lemma soft_fourth {α : Type} [DecidableEq α] {V : Finset α} {m : ℕ}
    {N : ℕ → ℝ} (hN : ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard m).filter (A ⊆ ·)).card : ℝ) = N A.card)
    (hn : ∀ d, 0 ≤ N d)
    (hr : 9*N 2 ≤ N 1 ∧ 9*N 3 ≤ N 2 ∧ 9*N 4 ≤ N 3 ∧ N 1*N 3 ≤ N 2^2)
    (a : α → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    let s := ∑ U ∈ V.powersetCard m,(∑ x ∈ U,a x)^2
    (∀ r ∈ V,(N 2*(∑ x ∈ V,a x)+(N 1-N 2)*a r)^2 ≤ N 1*s*W) →
    N 1*(∑ U ∈ V.powersetCard m,(∑ x ∈ U,a x)^4) ≤ ((9/8)*W+27/64)*s^2 := by
  intro s ha
  rw [raw_fourth hN a]
  obtain ⟨h1,h2,h3,h4⟩ := hr
  exact soft_arithmetic (sum_nonneg fun _ _ => sq_nonneg _) (hn 2) (hn 4) hW h1 h3 h4
    (shifted_sum V a (hn 2) (hn 3) (hn 4) h1 h2 h3 ha) (lin_second hN a)

lemma soft_clash {M R s q p τ : ℝ} (hr : 0 ≤ R) (hRM : 8 ≤ 9*R*M)
    (ht : 0 ≤ τ) (hp : 0 ≤ p) (hsel : p+2*τ ≤ 86/125)
    (hup : R*q ≤ ((9/8)*((27/16)*p)+27/64)*s^2)
    (hlo : M*s^2 ≤ ((9/2)*τ)*q) : s = 0 := by
  let X := (9/8)*((27/16)*p)+27/64
  let Y := (9/2)*τ
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h1 : p+2*τ+2/9 ≤ (86/125+2/9:ℝ) := by linarith only [hsel]
  have h2 := pow_le_pow_left₀ (show 0 ≤ p+2*τ+2/9 by positivity) h1 2
  have h3 : X*Y ≤ 887/1000 := by
    unfold X Y
    linarith only [h2,sq_nonneg (p+2/9-2*τ)]
  change R*q ≤ X*s^2 at hup
  change M*s^2 ≤ Y*q at hlo
  have hs : s^2 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hRM (sq_nonneg s),
      mul_le_mul_of_nonneg_left hup hY,mul_le_mul_of_nonneg_left hlo hr,
      mul_le_mul_of_nonneg_right h3 (sq_nonneg s)]
  nlinarith only [hs]

end StationaryUpper

section StationaryBounds

variable {v k : ℕ}

lemma soft_coordinate (F : Finset (Fin v) → ℝ) (M R : ℝ) (hm : 0 < M) (hr : 0 ≤ R)
    (hrm : 8 ≤ 9*R*M) {i j r : Fin v} (hir : i ≠ r) (hjr : j ≠ r) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let C := S.filter ({i,r} ⊆ ·)
    let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let D := fun T => F T-G T
    let s := ∑ T ∈ I,D T^2
    let p := fun i => ∑ T ∈ S.filter (i ∈ ·),F T^2
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*s →
    (∑ T ∈ C,D T)^2 ≤ R*s*((27/16)*(p i+p j)) := by
  intro S C I G D s p hstat hcrit
  let Q := fun T => F T^2+F T*G T+G T^2
  have hQ : 2*(∑ T ∈ C,Q T) ≤ 3*(p i+p j) := by
    have hf : (∑ T ∈ C,F T^2) ≤ p i := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro T hT
      exact mem_filter.mpr ⟨(mem_filter.mp hT).1,(mem_filter.mp hT).2 (mem_insert_self _ _)⟩
    have hg : (∑ T ∈ C,G T^2) ≤ p j := by
      unfold G C
      rw [edge_swap k (fun T => F T^2) hir hjr]
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro T hT
      exact mem_filter.mpr ⟨(mem_filter.mp hT).1,(mem_filter.mp hT).2 (mem_insert_self _ _)⟩
    have hx : 2*(∑ T ∈ C,Q T) ≤ 3*((∑ T ∈ C,F T^2)+(∑ T ∈ C,G T^2)) := by
      rw [← sum_add_distrib,mul_sum,mul_sum]
      exact sum_le_sum fun _ _ => moment_triangle _ _
    linarith only [hx,hf,hg]
  have hU : M*(∑ T ∈ C,D T)^2 ≤ s*(∑ T ∈ C,Q T) :=
    coordinate_variation (k:=k) F M hm hir hjr hstat hcrit
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hU hr,mul_le_mul_of_nonneg_left hQ (mul_nonneg hr hs),
    mul_le_mul_of_nonneg_right hrm (sq_nonneg (∑ T ∈ C,D T))]

lemma soft_lower {α : Type} (I : Finset α) (F G D : α → ℝ)
    {M u w s q : ℝ} (hm : 0 < M) (hf : (∑ T ∈ I,F T^4) ≤ u*M)
    (hg : (∑ T ∈ I,G T^4) ≤ w*M) (hq : (∑ T ∈ I,D T^4) = q)
    (hcrit : (∑ T ∈ I,D T^2*(F T^2+F T*G T+G T^2)) = M*s) :
    M*s^2 ≤ ((9/2)*(u+w))*q := by
  let a := ∑ T ∈ I,D T^2*F T^2
  let b := ∑ T ∈ I,D T^2*G T^2
  have hn : 0 ≤ q := by rw [← hq]; positivity
  have hcs (U : α → ℝ) : (∑ T ∈ I,D T^2*U T^2)^2 ≤ q*(∑ T ∈ I,U T^4) := by
    have hh := sum_mul_sq_le_sq_mul_sq I (fun T => D T^2) (fun T => U T^2)
    simpa only [show ∀ x : ℝ,(x^2)^2=x^4 from fun x => by ring,hq] using hh
  have ha : a^2 ≤ q*(u*M) := (hcs F).trans (mul_le_mul_of_nonneg_left hf hn)
  have hb : b^2 ≤ q*(w*M) := (hcs G).trans (mul_le_mul_of_nonneg_left hg hn)
  have hx : 2*(M*s) ≤ 3*a+3*b := by
    rw [← hcrit]
    unfold a b
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro T _
    linarith only [mul_nonneg (sq_nonneg (D T)) (sq_nonneg (F T-G T))]
  have hs0 : 0 ≤ s := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [← hcrit]
    apply sum_nonneg
    intro T _
    apply mul_nonneg (sq_nonneg _)
    linarith only [sq_nonneg (F T),sq_nonneg (G T),sq_nonneg (F T+G T)]
  have hs := pow_le_pow_left₀ (show 0 ≤ 2*(M*s) by positivity) hx 2
  apply le_of_mul_le_mul_left _ hm
  linarith only [hs,ha,hb,sq_nonneg (a-b)]

end StationaryBounds

section LightVertices

variable {v k : ℕ}

/-- At a stationary score above the edge threshold, two vertices whose
combined marginal weight is at most 86/125 are interchangeable. -/
lemma low_swap (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 9*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun T : Finset (Fin v) => ∑ e ∈ T.powersetCard 2,W e
    let M := ∑ T ∈ S,F T^4
    1 < ((v-2).choose (k-2):ℝ)*M →
    (∀ U : Finset (Fin v) → ℝ,(∑ T ∈ S,(F T^3-M*F T)*(∑ e ∈ T.powersetCard 2,U e))=0) →
    let p := fun i => ∑ T ∈ S.filter (i ∈ ·),F T^2
    let τ := fun i => (∑ T ∈ S.filter (i ∈ ·),F T^4)/M
    ∀ i j : Fin v,p i+2*τ i+(p j+2*τ j) ≤ 86/125 →
      ∀ T ∈ S,F T = F (T.map (Equiv.swap i j).toEmbedding) := by
  intro S F M hbeat hstat p τ i j hsel T hT
  have hm : 0 < M := pos_of_mul_pos_right (lt_trans zero_lt_one hbeat) (by positivity)
  have hp : 0 ≤ p i+p j := by unfold p; positivity
  have ht : 0 ≤ τ i+τ j := by unfold τ; positivity
  by_cases he : i = j
  · subst j
    rw [swap_fixed T i i Iff.rfl]
  let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
  let D := fun T => F T-G T
  let V := (univ.erase i).erase j
  let a := fun x => W {i,x}-W {j,x}
  let N := fun d => if d ≤ k-1 then (((v-2)-d).choose ((k-1)-d) : ℝ) else 0
  let s := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^2
  let q := ∑ U ∈ V.powersetCard (k-1),(∑ x ∈ U,a x)^4
  let I := S.filter (fun T => i ∈ T ∧ j ∉ T)
  have hN : ∀ A ⊆ V,A.card ≤ 4 →
      (((V.powersetCard (k-1)).filter (A ⊆ ·)).card : ℝ) = N A.card :=
    oriented_counts he k
  have hn (d : ℕ) : 0 ≤ N d := by unfold N; split <;> positivity
  have hZ : 8*(((v-2).choose (k-2):ℝ)-N 1) ≤ N 1 := (sparse_counts (d:=8) hk hv).1
  have hM : 8 ≤ 9*N 1*M := by
    linarith only [hbeat,mul_le_mul_of_nonneg_right hZ hm.le]
  obtain ⟨hs,hs',hq',hc⟩ := oriented_moments W hk he M hstat
  change (∑ U ∈ S,D U^2) = 2*s at hs
  change (∑ U ∈ I,D U^2) = s at hs'
  change (∑ U ∈ I,D U^4) = q at hq'
  change (∑ U ∈ I,D U^2*(F U^2+F U*G U+G U^2)) = M*(∑ U ∈ I,D U^2) at hc
  have ha : ∀ r ∈ V,(N 2*(∑ x ∈ V,a x)+(N 1-N 2)*a r)^2 ≤
      N 1*s*((27/16)*(p i+p j)) := by
    intro r hr
    have hjr := (mem_erase.mp hr).1.symm
    have hir := (mem_erase.mp (mem_erase.mp hr).2).1.symm
    rw [← edge_mean W hk he hir hjr,← hs']
    exact soft_coordinate (k:=k) F M (N 1) hm (hn 1) hM hir hjr hstat hc
  have hsup : N 1*q ≤ ((9/8)*((27/16)*(p i+p j))+27/64)*s^2 := soft_fourth hN hn
    (slice_rates (u:=9) (by decide) (n:=v-2) (m:=k-1) (by omega) (by omega)) a
    (by positivity) ha
  have hf : (∑ U ∈ I,F U^4) ≤ τ i*M := by
    unfold τ
    rw [div_mul_cancel₀ _ hm.ne']
    exact (side_masses F k 4 i j (fun _ => by positivity)).1
  have hg : (∑ U ∈ I,G U^4) ≤ τ j*M := by
    unfold τ
    rw [div_mul_cancel₀ _ hm.ne']
    exact (side_masses F k 4 i j (fun _ => by positivity)).2
  rw [hs'] at hc
  have hinf : M*s^2 ≤ ((9/2)*(τ i+τ j))*q := soft_lower I F G D hm hf hg hq' hc
  have hz : s=0 := soft_clash (hn 1) hM ht hp (by linarith only [hsel]) hsup hinf
  have hT' : D T^2 ≤ ∑ U ∈ S,D U^2 := single_le_sum
    (f:=fun U => D U^2) (fun _ _ => sq_nonneg _) hT
  rw [hs,hz,mul_zero] at hT'
  unfold D at hT'
  change F T = G T
  nlinarith only [hT']

end LightVertices

section MarginalMoments

variable {v k : ℕ}

lemma incidence_shift (F : Finset (Fin v) → ℝ) (k : ℕ) (i j : Fin v) (h : ℝ) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let p := fun i => ∑ T ∈ S.filter (i ∈ ·),F T^2
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    2*(h-1)*p i ≤ 2*h*p j+h*(h-1)*(∑ T ∈ S,(F T-G T)^2) := by
  intro S p G
  have hG : (∑ T ∈ S.filter (i ∈ ·),G T^2) = p j := by
    have hh := swap_sum k i j (fun T => if j ∈ T then F T^2 else 0)
    simpa only [G,p,S,sum_filter,swap_mem,Equiv.swap_apply_right] using hh
  have he : (∑ T ∈ S,(F T-G T)^2) =
      2*(∑ T ∈ S.filter (i ∈ ·),(F T-G T)^2) := by
    rw [side_energy F k i j]
    congr 1
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [G,hi,hj]
    simp [swap_fixed T i j (by simp [hi,hj])]
  rw [← hG,he]
  unfold p
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  linarith only [sq_nonneg ((h-1)*F T-h*G T)]

lemma weighted_shift (F : Finset (Fin v) → ℝ) (k : ℕ) (i j : Fin v)
    {M h : ℝ} (hm : 0 < M) (hh : 1 ≤ h) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let G := fun T => F (Finset.map (Equiv.swap i j).toEmbedding T)
    let E := ∑ T ∈ S,(F T-G T)^2
    let b := fun i => (∑ T ∈ S.filter (i ∈ ·),F T^2)+2*((∑ T ∈ S.filter (i ∈ ·),F T^4)/M)
    3*(∑ T ∈ S,(F T^2-G T^2)^2) ≤ 4*M*E →
    6*(h-1)*b i ≤ 6*h*b j+11*h*(h-1)*E := by
  intro S G E b he
  have h₂ := incidence_shift F k i j h
  have h₄ := incidence_shift (fun T => F T^2) k i j h
  dsimp only at h₂ h₄
  simp only [show ∀ x : ℝ,(x^2)^2=x^4 from fun x => by ring] at h₄
  have hpos : 0 ≤ h*(h-1) := mul_nonneg (by linarith only [hh]) (sub_nonneg.mpr hh)
  unfold b E G S at *
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ hm.le,h₄,mul_le_mul_of_nonneg_left he hpos]

/-- Select a vertex of small marginal weight, then sum the variation
bound over all vertices whose swap with it may be nontrivial. -/
lemma weighted_count (b : Fin v → ℝ) (E : Fin v → Fin v → ℝ)
    (hv : 0 < v) (hb : (∑ i,b i)=3*(k:ℝ)) (he : (∑ i,∑ j,E i j) ≤ 8*(v:ℝ))
    (hen : ∀ i j,0 ≤ E i j)
    (hs : ∀ h : ℝ,1 ≤ h → ∀ i j,6*(h-1)*b i ≤ 6*h*b j+11*h*(h-1)*E i j) :
    ∃ j,
      ∀ h : ℝ,1 ≤ h →
        let B := univ.filter (fun i => 86/125 < b i+b j)
        3*((h-1)*(86/125)*(v:ℝ)-(6*h-3)*k)*B.card ≤ 44*h*(h-1)*v := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have hmin : ∃ j,(v:ℝ)*b j ≤ 3*k := by
    by_contra! ht
    have hu := sum_lt_sum_of_nonempty
      (card_pos.mp (show 0 < (univ : Finset (Fin v)).card by simpa using hv))
      (fun j _ => ht j)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,hb] at hu
    exact lt_irrefl _ hu
  obtain ⟨j,hj⟩ := hmin
  refine ⟨j,?_⟩
  intro h hh B
  have hpos : 0 ≤ h*(h-1) := mul_nonneg (by linarith only [hh]) (sub_nonneg.mpr hh)
  have hi (i) (hiB : i ∈ B) :
      6*((h-1)*(86/125)*(v:ℝ)-(6*h-3)*k) ≤ 11*h*(h-1)*(∑ r,E i r) := by
    have ht : 86/125 < b i+b j := (mem_filter.mp hiB).2
    have hx := sum_le_sum (s:=(univ : Finset (Fin v))) (fun r _ => hs h hh i r)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,← mul_sum,hb] at hx
    have hu : (86/125)*(v:ℝ)-3*k ≤ (v:ℝ)*b i := by
      linarith only [hj,mul_lt_mul_of_pos_left ht hp]
    linarith only [hx,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hh)]
  have hx := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hx
  have hu : (∑ i ∈ B,∑ r,E i r) ≤ 8*(v:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun i _ _ => sum_nonneg fun r _ => hen i r)).trans he
  linarith only [hx,mul_le_mul_of_nonneg_left hu hpos]

end MarginalMoments

section Support

variable {v k : ℕ}

lemma explicit_cap {n : ℕ} (hk : 3 ≤ k) (hv : 9*k ≤ v)
    (hc : ∀ h : ℝ,1 ≤ h → 3*((h-1)*(86/125)*(v:ℝ)-(6*h-3)*k)*n ≤ 44*h*(h-1)*v) :
    n ≤ (if 24*k ≤ v then 94 else if 16*k ≤ v then 201 else if 11*k ≤ v then 1000 else
        if 10*k ≤ v then 2600 else 45000) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hn : 0 ≤ (n:ℝ) := by positivity
  by_cases h24 : 24*k ≤ v
  · rw [if_pos h24]
    have hx : (24:ℝ)*k ≤ v := by exact_mod_cast h24
    suffices (n:ℝ) ≤ 94 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc 2 (by norm_num),hp.le,mul_le_mul_of_nonneg_right hx hn]
  rw [if_neg h24]
  by_cases h16 : 16*k ≤ v
  · rw [if_pos h16]
    have hx : (16:ℝ)*k ≤ v := by exact_mod_cast h16
    suffices (n:ℝ) ≤ 201 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc 3 (by norm_num),hp.le,mul_le_mul_of_nonneg_right hx hn]
  rw [if_neg h16]
  by_cases h11 : 11*k ≤ v
  · rw [if_pos h11]
    have hx : (11:ℝ)*k ≤ v := by exact_mod_cast h11
    suffices (n:ℝ) ≤ 1000 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc 5 (by norm_num),hp.le,mul_le_mul_of_nonneg_right hx hn]
  rw [if_neg h11]
  by_cases h10 : 10*k ≤ v
  · rw [if_pos h10]
    have hx : (10:ℝ)*k ≤ v := by exact_mod_cast h10
    suffices (n:ℝ) ≤ 2600 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc 8 (by norm_num),hp.le,mul_le_mul_of_nonneg_right hx hn]
  rw [if_neg h10]
  have hx : (9:ℝ)*k ≤ v := by exact_mod_cast hv
  suffices (n:ℝ) ≤ 45000 by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hp
  linarith only [hc 32 (by norm_num),hp.le,mul_le_mul_of_nonneg_right hx hn]

/-- An explicit bound on active vertices for every stationary score beating
the edge example. This part does not assume global maximality. -/
lemma core_support (W : Finset (Fin v) → ℝ) (hk : 3 ≤ k) (hv : 9*k ≤ v) :
    let S := (univ : Finset (Fin v)).powersetCard k
    let F := fun U : Finset (Fin v) => ∑ e ∈ U.powersetCard 2, W e
    let M := ∑ T ∈ S, F T^4
    (∑ T ∈ S,F T^2) = 1 →
    1 < ((v-2).choose (k-2):ℝ) * M →
    (∀ U : Finset (Fin v) → ℝ,
      (∑ T ∈ S,(F T^3 - M*F T) * (∑ e ∈ T.powersetCard 2,U e)) = 0) →
    ∃ B : Finset (Fin v), B.card ≤ (if 24*k ≤ v then 94 else if 16*k ≤ v then 201 else if 11*k ≤ v then 1000 else
        if 10*k ≤ v then 2600 else 45000) ∧
      ∀ i ∉ B, ∀ j ∉ B, ∀ T ∈ S,F T = F (T.map (Equiv.swap i j).toEmbedding) := by
  intro S F M hnorm hbeat hstat
  have hm : 0 < M := pos_of_mul_pos_right (lt_trans zero_lt_one hbeat) (by positivity)
  let p := fun i => ∑ T ∈ S.filter (i ∈ ·),F T^2
  let τ := fun i => (∑ T ∈ S.filter (i ∈ ·),F T^4)/M
  let b := fun i => p i+2*τ i
  let G := fun i j T => F (Finset.map (Equiv.swap i j).toEmbedding T)
  let E := fun i j => ∑ T ∈ S,(F T-G i j T)^2
  have hen (i j) : 0 ≤ E i j := sum_nonneg fun _ _ => sq_nonneg _
  have hb : (∑ i,b i) = 3*(k:ℝ) := by
    unfold b p τ
    rw [sum_add_distrib,← mul_sum,← sum_div,incidence_total (fun T => F T^2) k,
      incidence_total (fun T => F T^4) k,hnorm,mul_div_cancel_right₀ _ hm.ne']
    ring
  have hs : ∀ h : ℝ,1 ≤ h → ∀ i j,6*(h-1)*b i ≤ 6*h*b j+11*h*(h-1)*E i j := by
    intro h hh i j
    apply weighted_shift F k i j hm hh
    exact (critical_bounds (k:=k) F i j M (critical_for_swap W i j k M hstat)).1
  obtain ⟨j,hc⟩ := weighted_count (k:=k) b E (by omega) hb
    (energy_bound W hk hv hnorm) hen hs
  let B := univ.filter (fun i => 86/125 < b i+b j)
  refine ⟨B,explicit_cap hk hv hc,?_⟩
  apply outside_from_star F k j B
  intro i hi _
  have h : b i + b j ≤ 86/125 := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact low_swap W hk hv hbeat hstat i j h

end Support

/-- Denser slices. -/
def H1 : Prop := ∀ v k : ℕ, 3 ≤ k → 2*k ≤ v → v < 9*k →
    v - 2 < 4096 * (k-2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 →
    let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2, LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
    ∀ x ∈ L.range, (∑ i, x i ^ 2) = 1 →
    (∀ y ∈ L.range, (∑ i, x i*y i) = 0 → (∑ i, x i^3*y i) = 0 ∧
      3*(∑ i, x i^2*y i^2) ≤ (∑ i, x i^4)*(∑ i, y i^2)) →
    1 < ((v-2).choose (k-2) : ℝ) * (∑ i, x i^4) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i^4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β)

/-- The intermediate range needs only scores depending on a bounded set of vertices. -/
def H2 : Prop := ∀ v k : ℕ, 3 ≤ k → 9*k ≤ v → v < 32*k →
    v - 2 < 4096 * (k-2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 →
    let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2, LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
    ∀ x ∈ L.range, (∑ i, x i ^ 2) = 1 →
    (∀ y ∈ L.range, (∑ i, x i*y i) = 0 → (∑ i, x i^3*y i) = 0 ∧
      3*(∑ i, x i^2*y i^2) ≤ (∑ i, x i^4)*(∑ i, y i^2)) →
    1 < ((v-2).choose (k-2) : ℝ) * (∑ i, x i^4) →
    (∃ B : Finset (Fin v), B.card ≤ (if 24*k ≤ v then 94 else if 16*k ≤ v then 201 else
        if 11*k ≤ v then 1000 else if 10*k ≤ v then 2600 else 45000) ∧
      ∀ T U : ↥((univ : Finset (Fin v)).powersetCard k),
      T.val ∩ B = U.val ∩ B → x T = x U) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i^4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β)

theorem main : H1 → H2 → OMA.R_mo_506044_R2_H1_R1.H1 := by
  intro hd hs v k hk hv ht L x hx hn hcrit hbeat
  by_cases h : v < 9*k
  · exact hd v k hk hv h ht x hx hn hcrit hbeat
  have hsp : 9*k ≤ v := le_of_not_gt h
  obtain ⟨W,rfl⟩ := hx
  have hstat := raw_stationarity W k hn (fun y hy hprop => (hcrit y hy hprop).1)
  obtain ⟨he,hf,hg⟩ := hstat
  rw [← hf] at hbeat
  have hw : v < 32*k := by
    by_contra! hh
    have h2 : moment k 2 W = 1 := he
    have hu := sparse_sharp hk hh W
    rw [h2,one_pow] at hu
    exact hbeat.not_ge hu
  obtain ⟨B,hB,hU⟩ := core_support W hk hsp he hbeat hg
  rw [hf] at hbeat
  apply hs v k hk hsp hw ht (L W) ⟨W,rfl⟩ hn hcrit hbeat
  refine ⟨B,hB,?_⟩
  intro T U hTU
  have htrace := same_trace _ hU (mem_powersetCard.mp T.property).2
    (mem_powersetCard.mp U.property).2 hTU
  simpa only [L,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply] using htrace

end OMA.R_mo_506044_R2_H1_R1_H1_R1
