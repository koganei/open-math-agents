import Mathlib

/-!
# Recovering a height-two poset's number of linear extensions from volume integrality

MathOverflow 332490 (https://mathoverflow.net/questions/332490). This file gives
an explicit polynomial-query reduction to the promise problem for a bounded
lattice polytope specified by integer half-spaces in binary. The ambient
dimension is part of the input. The oracle answers whether ordinary Lebesgue
volume is an integer.

For a bipartite strict relation on d labels, the unit order polytope has
volume e/d!, where e counts the compatible permutations. Set M=d!+1.
Reflect the upper coordinates after scaling by M. The resulting inequalities
are 0 ≤ z_i ≤ M and z_i+z_j ≤ M at the edges, with a full orthant corner at
zero. Use each divisor m of d! to test one residue c of e−1:
remove the corner whose intercepts are c+1,1,...,1 and multiply the
remainder by [0,d!/m]. The result has integral vertices and volume
(M^d e−(c+1))/m. Its volume is integral exactly when (e−1) mod m = c.

The Lean development reconstructs the volumes from Lebesgue measure, proves
the vertex promise even after truncation, constructs the exact H-input,
bounds the length of its binary encoding, and proves the correctness of the
factorial-base oracle algorithm. The recursive schedule uses d(d+1)/2 tests.
The correctness theorem quantifies over *every* oracle correct on the promise.

Dittmer and Pak, Theorem 1.1 (https://arxiv.org/abs/1802.06312), prove that
counting height-two linear extensions is #P-complete. Applying their external
complexity theorem gives #P-hardness under polynomial-time Turing reductions.
The whole decision problem is in P^#P by Ehrhart interpolation: the d-th
forward difference of k -> |kP intersect Z^d| at zero equals d! vol(P).
These d+1 counts are #P functions by a polynomial-bit vertex bound from
Cramer's rule. Thus the decision problem is P^#P-complete under those
reductions. An oracle in a fixed level of PH would collapse PH by Toda's theorem
(https://doi.org/10.1137/0220053). The external complexity theorems and the
Ehrhart upper bound in this paragraph are stated as conventional arguments.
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

end OMA.S_mo_332490

section
open Set MeasureTheory
namespace OrderPolytope

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Perm (d : ℕ) := Equiv.Perm (Fin d)
def cube (d : ℕ) : Set (Vec d) := Icc 0 1
def chamber {d : ℕ} (p : Perm d) : Set (Vec d) := {x | x∈cube d ∧ StrictMono (x ∘ p)}

lemma ae_injective (d : ℕ) : ∀ᵐ x : Vec d ∂volume, Function.Injective x := by
  classical
  have pair (i j : Fin d) : ∀ᵐ x : Vec d ∂volume, x i = x j → i=j := by
    by_cases h : i=j
    · exact .of_forall fun _ _ => h
    let S : Submodule ℝ (Vec d) := LinearMap.ker ((LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) - LinearMap.proj j)
    have hh : S ≠ ⊤ := by
      intro ht
      have m : Pi.single i (1:ℝ) ∈ S := ht ▸ Submodule.mem_top
      simpa [S,LinearMap.mem_ker,Pi.single_apply,h,Ne.symm h] using m
    have hz := Measure.addHaar_submodule volume S hh
    have he : ∀ᵐ x : Vec d ∂volume, x ∉ S := by simpa [ae_iff] using hz
    filter_upwards [he] with x hx
    intro eq
    exact False.elim (hx (by simpa [S,LinearMap.mem_ker,eq]))
  have he := ae_all_iff.mpr fun i => ae_all_iff.mpr (pair i)
  filter_upwards [he] with x hx using fun i j => hx i j

lemma chamber_meas {d : ℕ} (p : Perm d) : MeasurableSet (chamber p) := by
  refine measurableSet_Icc.inter ?_
  change MeasurableSet {x : Vec d | ∀ i j : Fin d, i<j → x (p i)<x (p j)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun (i : Fin d) => MeasurableSet.iInter fun (j : Fin d) => MeasurableSet.iInter fun _ : i<j =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

lemma chamber_disjoint {d : ℕ} : Pairwise (fun p q : Perm d => Disjoint (chamber p) (chamber q)) := by
  intro p q hp
  apply Set.disjoint_left.mpr
  intro x a b
  have eq := Tuple.unique_monotone a.2.monotone b.2.monotone
  have inj : Function.Injective x := by
    intro i j h
    obtain ⟨u,rfl⟩ := p.surjective i
    obtain ⟨v,rfl⟩ := p.surjective j
    exact congrArg p (a.2.injective h)
  apply hp
  exact Equiv.ext fun i => inj (congrFun eq i)

lemma ordered_perm {d : ℕ} {x : Vec d} (hx : Function.Injective x) :
    StrictMono (x ∘ Tuple.sort x) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

lemma chamber_volume {d : ℕ} (p : Perm d) : volume (chamber p) = volume (chamber (Equiv.refl (Fin d))) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) p.symm
  have eq (x : Vec d) (i : Fin d) : e x i = x (p i) := by
    change Equiv.piCongrLeft (fun _ : Fin d => ℝ) p.symm x i = x (p i)
    simpa using Equiv.piCongrLeft_apply_apply (P:=fun _ : Fin d => ℝ) p.symm x (p i)
  have seteq : e ⁻¹' chamber (Equiv.refl (Fin d)) = chamber p := by
    ext x
    simp only [mem_preimage,chamber,mem_ofPred_eq,cube,mem_Icc]
    have low : (0:Vec d) ≤ e x ↔ 0 ≤ x := by
      change (∀ i, 0 ≤ e x i) ↔ ∀ i, 0≤x i
      simpa only [eq] using (p.surjective.forall (p:=fun i => 0≤x i)).symm
    have high : e x ≤ (1:Vec d) ↔ x ≤ 1 := by
      change (∀ i, e x i ≤ 1) ↔ ∀ i, x i≤1
      simpa only [eq] using (p.surjective.forall (p:=fun i => x i≤1)).symm
    rw [low,high]
    have ee : e x ∘ Equiv.refl _ = x ∘ p := funext (eq x)
    rw [ee]
  rw [←seteq]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) p.symm).measure_preimage (chamber_meas _).nullMeasurableSet

lemma all_chambers {d : ℕ} : (⋃ p : Perm d, chamber p) =ᵐ[volume] cube d := by
  filter_upwards [ae_injective d] with x hx
  apply propext
  constructor
  · intro h; obtain ⟨p,hp⟩ := mem_iUnion.mp h;exact hp.1
  · intro h;exact mem_iUnion.mpr ⟨Tuple.sort x,h,ordered_perm hx⟩

lemma cube_volume (d : ℕ) : volume (cube d) = 1 := by
  simp [cube,Real.volume_Icc_pi]

lemma normalized_chamber (d : ℕ) :
    (d.factorial:ℝ)*volume.real (chamber (Equiv.refl (Fin d)))=1 := by
  have h := measure_iUnion (μ:=volume) chamber_disjoint (chamber_meas (d:=d))
  rw [measure_congr all_chambers,cube_volume] at h
  simp only [funext (chamber_volume (d:=d))] at h
  simpa [Perm,measureReal_def,Fintype.card_perm] using congrArg ENNReal.toReal h.symm

end OrderPolytope
end

section
open Set MeasureTheory
namespace OrderPolytope

def region {d : ℕ} (R : Fin d → Fin d → Prop) : Set (Vec d) :=
  {x | x∈cube d ∧ ∀ i j, R i j → x i ≤ x j}

def Compatible {d : ℕ} (R : Fin d → Fin d → Prop) (p : Perm d) : Prop :=
  ∀ i j, R (p i) (p j) → i≤j

noncomputable def extensions {d : ℕ} (R : Fin d → Fin d → Prop) : ℕ :=
  Nat.card {p : Perm d // Compatible R p}

lemma region_closed {d : ℕ} (R : Fin d → Fin d → Prop) : IsClosed (region R) := by
  refine isClosed_Icc.inter ?_
  change IsClosed {x : Vec d | ∀ i j, R i j → x i ≤ x j}
  simp only [ofPred_forall]
  exact isClosed_iInter fun (i : Fin d) => isClosed_iInter fun (j : Fin d) => isClosed_iInter fun _ : R i j =>
    isClosed_le (continuous_apply i) (continuous_apply j)

lemma region_chambers {d : ℕ} (R : Fin d→Fin d→Prop) :
    (⋃ p : {q : Perm d // Compatible R q}, chamber p.val) =ᵐ[volume] region R := by
  filter_upwards [ae_injective d] with x hx
  apply propext
  constructor
  · intro h;obtain ⟨p,hp⟩ := mem_iUnion.mp h
    refine ⟨hp.1,fun i j hij => ?_⟩
    have h := p.property (p.val.symm i) (p.val.symm j) (by simpa using hij)
    simpa [Function.comp_def] using hp.2.monotone h
  · intro h
    let p := Tuple.sort x
    have strict : StrictMono (x ∘ p) := ordered_perm hx
    refine mem_iUnion.mpr ⟨⟨p,fun i j hij => strict.le_iff_le.mp (h.2 (p i) (p j) hij)⟩,h.1,strict⟩

lemma region_volume {d : ℕ} (R : Fin d → Fin d → Prop) :
    volume.real (region R) = (extensions R:ℝ)/(d.factorial:ℝ) := by
  classical
  let T := {p : Perm d // Compatible R p}
  letI : Fintype T := Fintype.ofFinite _
  have disj : Pairwise (fun p q : T => Disjoint (chamber p.val) (chamber q.val)) :=
    fun _ _ h => chamber_disjoint (Subtype.val_injective.ne h)
  have h := measure_iUnion (μ:=volume) disj (fun p : T => chamber_meas p.val)
  rw [measure_congr (region_chambers R)] at h
  have uniform : (fun p : T => volume (chamber p.val)) = fun _ : T => volume (chamber (Equiv.refl (Fin d))) :=
    funext fun p => chamber_volume p.val
  rw [uniform,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hr
  have c := normalized_chamber d
  have ec : extensions R = Fintype.card T := Nat.card_eq_fintype_card
  rw [ec,eq_div_iff (by positivity)]
  change (volume (region R)).toReal * (d.factorial:ℝ)=_
  rw [hr,mul_assoc,mul_comm _ (d.factorial:ℝ)]
  change _ * ((d.factorial:ℝ)*volume.real (chamber (Equiv.refl (Fin d))))=_
  rw [c,mul_one]

end OrderPolytope
end

section
open Set MeasureTheory OMA.S_mo_332490
namespace OrderPolytope

abbrev Row (D : ℕ) := (Fin D → ℤ) × ℤ
def unitRow {D : ℕ} (i : Fin D) : Fin D → ℤ := Pi.single i 1
def cap (m : ℕ) : Fin ((m+2)+m) → ℕ := Fin.addCases (fun _ => 1) (fun j => j.val+3)

def lowerRow {D : ℕ} (i : Fin D) : Row D := (-unitRow i,0)
def upperRow {D : ℕ} (c : Fin D → ℕ) (i : Fin D) : Row D := (unitRow i,c i)
def cmpRow {D : ℕ} (i j : Fin D) : Row D := (unitRow i-unitRow j,0)

def allRows (m : ℕ) (R : Fin (m+2) → Fin (m+2) → Prop) [DecidableRel R] : List (Row ((m+2)+m)) :=
    (List.finRange _).map lowerRow ++ (List.finRange _).map (upperRow (cap m)) ++
      (List.finRange (m+2)).flatMap fun i => (List.finRange (m+2)).map fun j =>
        if R i j then cmpRow (Fin.castAdd m i) (Fin.castAdd m j) else (0,0)

def polyInput (m : ℕ) (R : Fin (m+2) → Fin (m+2) → Prop) [DecidableRel R] : HInput :=
  ⟨(m+2)+m,allRows m R⟩

def allowed {D : ℕ} (x : Vec D) (r : Row D) := ∑ i, (r.1 i:ℝ)*x i ≤ (r.2:ℝ)

lemma dot_unit {D : ℕ} (i : Fin D) (x : Vec D) : ∑ k, (unitRow i k:ℝ)*x k = x i := by
  classical
  simp [unitRow,Pi.single_apply,ite_mul]

lemma lower_iff {D : ℕ} (i : Fin D) (x : Vec D) : allowed x (lowerRow i) ↔ 0≤x i := by
  simp [allowed,lowerRow,Finset.sum_neg_distrib,dot_unit]

lemma upper_iff {D : ℕ} (c : Fin D → ℕ) (i : Fin D) (x : Vec D) :
    allowed x (upperRow c i) ↔ x i ≤ (c i:ℝ) := by simp [allowed,upperRow,dot_unit]

lemma cmp_iff {D : ℕ} (i j : Fin D) (x : Vec D) : allowed x (cmpRow i j) ↔ x i ≤ x j := by
  simp [allowed,cmpRow,sub_mul,Finset.sum_sub_distrib,dot_unit]

lemma carrier_iff {m : ℕ} {R : Fin (m+2)→Fin (m+2)→Prop} [DecidableRel R] {x : Vec ((m+2)+m)} :
    x∈carrier (polyInput m R) ↔ (∀ i, 0≤x i) ∧ (∀ i, x i ≤ (cap m i:ℝ)) ∧
      (∀ i j, R i j → x (Fin.castAdd m i) ≤ x (Fin.castAdd m j)) := by
  change (∀ r : Row ((m+2)+m), r∈allRows m R → allowed x r) ↔ _
  dsimp only [allRows]
  rw [List.forall_mem_append (p:=fun r => allowed x r),List.forall_mem_append (p:=fun r => allowed x r)]
  simp only [List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,true_implies,lower_iff,upper_iff,and_assoc]
  apply and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => ?_
  split_ifs with h
  · simp [h,cmp_iff]
  · simp [h,allowed]

lemma cap_left (m : ℕ) (i : Fin (m+2)) : cap m (Fin.castAdd m i) = 1 := by simp [cap]
lemma cap_right (m : ℕ) (j : Fin m) : cap m (Fin.natAdd (m+2) j) = j.val+3 := by simp [cap]

lemma row_count (m : ℕ) (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    (polyInput m R).rows.length = 2*((m+2)+m)+(m+2)^2 := by
  simp [polyInput,allRows,List.length_flatMap];ring

end OrderPolytope
end

section
open OMA.S_mo_332490
namespace OrderPolytope

lemma cap_bound (m : ℕ) (i : Fin ((m+2)+m)) : cap m i ≤ m+2 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [cap_left];omega
  · rw [cap_right];omega

def smallRow {D : ℕ} (d : ℕ) (r : Row D) : Prop :=
  (∀ k, (r.1 k).natAbs ≤ 1) ∧ r.2.natAbs ≤ d

lemma rows_small (m : ℕ) (R : Fin (m+2) → Fin (m+2) → Prop) [DecidableRel R] :
    ∀ r ∈ allRows m R, smallRow (m+2) r := by
  unfold allRows
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,List.mem_finRange,true_implies]
  refine ⟨⟨fun i => ⟨fun k => ?_,by simp [lowerRow]⟩,fun i => ⟨fun k => ?_,by simpa [upperRow] using cap_bound m i⟩⟩,fun i j => ?_⟩
  · simp [lowerRow,unitRow,Pi.single_apply]; split_ifs <;> decide
  · simp [upperRow,unitRow,Pi.single_apply]; split_ifs <;> decide
  · split_ifs
    · refine ⟨fun k => ?_,by simp [cmpRow]⟩
      simp only [cmpRow,Pi.sub_apply,unitRow,Pi.single_apply]
      split_ifs <;> decide
    · exact ⟨fun _ => by simp,by simp⟩

lemma frame_length (w : List Bool) : (frame w).length = 2*w.length+1 := by simp [frame];omega

lemma nat_length (n : ℕ) : (encodeNat n).length ≤ 2*n+1 := by
  rw [encodeNat,frame_length,Nat.size_eq_bits_len]
  have h : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  omega

lemma int_length (n : ℤ) : (encodeInt n).length ≤ 2*n.natAbs+2 := by
  have := nat_length n.natAbs
  simp only [encodeInt,List.length_cons]
  omega

lemma flatMap_bound {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x∈xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simpa [Nat.succ_mul,add_comm] using Nat.add_le_add a b

lemma code_length (m : ℕ) (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    (encode (polyInput m R)).length ≤
      let d := m+2
      let D := d+m
      let q := 2*D+d^2
      (2*D+1)+(2*q+1)+q*(4*D+2*d+2) := by
  let d := m+2
  let D := d+m
  let rows := allRows m R
  have cert : ∀ r∈rows, ((List.ofFn r.1).flatMap encodeInt ++ encodeInt r.2).length ≤ 4*D+2*d+2 := by
    intro r hr
    have bounds := rows_small m R r hr
    have a := flatMap_bound (List.ofFn r.1) encodeInt 4 (by
      intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      have := int_length (r.1 i); have := bounds.1 i;omega)
    have b := int_length r.2
    have c := bounds.2
    simp only [List.length_ofFn] at a
    rw [List.length_append]
    dsimp [D,d] at *
    omega
  have body := flatMap_bound rows _ _ cert
  have n := nat_length D
  have q := nat_length rows.length
  have length : rows.length = 2*D+d^2 := row_count m R
  change ((encodeNat D ++ encodeNat rows.length) ++ rows.flatMap _).length ≤ _
  simp only [List.length_append]
  rw [←length]
  exact Nat.add_le_add (Nat.add_le_add n q) body

end OrderPolytope
end

section
open Set MeasureTheory Matrix Finset
namespace VolumeGadget
open OrderPolytope

def simplex (d : ℕ) : Set (Vec d) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def weakChamber (d : ℕ) : Set (Vec d) := {x | x ∈ cube d ∧ Monotone x}
def cumulative (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i j => if j ≤ i then 1 else 0

lemma det_cumulative (d : ℕ) : (cumulative d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [cumulative]
  · intro i j hij
    exact if_neg (not_le_of_gt hij)

lemma cum_apply {d : ℕ} (x : Vec d) (i : Fin d) :
    Matrix.toLin' (cumulative d) x i = ∑ j ∈ univ.filter (· ≤ i), x j := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cumulative, Finset.sum_filter, ite_mul]

lemma cum_zero {n : ℕ} (x : Vec (n+1)) : Matrix.toLin' (cumulative _) x 0 = x 0 := by
  rw [cum_apply]
  have eq : (Finset.univ.filter (· ≤ (0:Fin (n+1)))) = ({0} : Finset _) := by ext i; simp
  rw [eq,Finset.sum_singleton]

lemma cum_last {n : ℕ} (x : Vec (n+1)) : Matrix.toLin' (cumulative _) x (Fin.last n) = ∑ i, x i := by
  rw [cum_apply]
  simp [Fin.le_last]

lemma cum_step {n : ℕ} (x : Vec (n+1)) (i : Fin n) :
    Matrix.toLin' (cumulative _) x i.succ = x i.succ + Matrix.toLin' (cumulative _) x i.castSucc := by
  rw [cum_apply,cum_apply]
  have eq : Finset.univ.filter (· ≤ i.succ) = insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    simp only [Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rw [eq,sum_insert]
  simp

lemma preimage_chamber (n : ℕ) :
    Matrix.toLin' (cumulative (n+1)) ⁻¹' weakChamber _ = simplex _ := by
  ext x
  let y := Matrix.toLin' (cumulative _) x
  change (y ∈ cube _ ∧ Monotone y) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
  constructor
  · rintro ⟨⟨lo,hi⟩,inc⟩
    refine ⟨?_,(cum_last x) ▸ hi (Fin.last n)⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [←cum_zero x]; exact lo 0
    · have := Fin.monotone_iff_le_succ.mp inc j
      change Matrix.toLin' _ x j.castSucc ≤ Matrix.toLin' _ x j.succ at this
      rw [cum_step] at this
      linarith
  · rintro ⟨lo,hi⟩
    have inc : Monotone y := Fin.monotone_iff_le_succ.mpr fun i => by
      change Matrix.toLin' _ x i.castSucc ≤ Matrix.toLin' _ x i.succ
      rw [cum_step]
      linarith [lo i.succ]
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,inc⟩
    · calc 0 ≤ x 0 := lo 0
           _ = y 0 := (cum_zero x).symm
           _ ≤ y i := inc (Fin.zero_le _)
    · calc y i ≤ y (Fin.last n) := inc (Fin.le_last _)
           _ = _ := cum_last x
           _ ≤ 1 := hi

lemma weak_meas (d : ℕ) : MeasurableSet (weakChamber d) := by
  refine measurableSet_Icc.inter ?_
  change MeasurableSet {x : Vec d | ∀ i j, i ≤ j → x i ≤ x j}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : i≤j =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

lemma simplex_volume (n : ℕ) : ((n+1).factorial:ℝ)*volume.real (simplex (n+1))=1 := by
  have hp : MeasurePreserving (Matrix.toLin' (cumulative (n+1))) volume volume := by
    refine ⟨(Matrix.toLin' (cumulative (n+1))).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det_cumulative];norm_num),det_cumulative]
    simp
  have he := hp.measure_preimage (weak_meas _).nullMeasurableSet
  rw [preimage_chamber] at he
  have ae : weakChamber (n+1) =ᵐ[volume] chamber (Equiv.refl _) := by
    filter_upwards [ae_injective (n+1)] with x inj
    apply propext
    change (x∈cube _ ∧ Monotone x) ↔ x∈cube _ ∧ StrictMono x
    exact and_congr_right fun _ => ⟨fun h => h.strictMono_of_injective inj,StrictMono.monotone⟩
  simpa only [measureReal_def,he,measure_congr ae] using normalized_chamber (n+1)

end VolumeGadget
end

section
open Set MeasureTheory Matrix Finset
namespace VolumeGadget
open OrderPolytope

def rescale {d : ℕ} (c : Fin d → ℝ) (s : Set (Vec d)) : Set (Vec d) :=
  (fun x i => x i / c i) ⁻¹' s

lemma rescale_volume {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) {s : Set (Vec d)}
    (hs : MeasurableSet s) : volume.real (rescale c s) = (∏ i, c i) * volume.real s := by
  classical
  let A := Matrix.diagonal (fun i => (c i)⁻¹)
  have hd : A.det = (∏ i, c i)⁻¹ := by simp [A,Matrix.det_diagonal]
  have pos : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=A) (by rw [hd];positivity)
  have e := congrArg (fun μ : Measure (Vec d) => μ s) h
  change (Measure.map (Matrix.toLin' A) volume) s = _ at e
  rw [Measure.map_apply (Matrix.toLin' A).continuous_of_finiteDimensional.measurable hs] at e
  have eq : (fun x i => x i / c i) = (Matrix.toLin' A : Vec d → Vec d) := by
    funext x i
    rw [Matrix.toLin'_apply]
    simp [A,Matrix.mulVec_diagonal,div_eq_mul_inv,mul_comm]
  rw [rescale,eq,measureReal_def,e,Measure.smul_apply,hd,inv_inv,abs_of_pos pos]
  simp [ENNReal.toReal_mul,ENNReal.toReal_ofReal pos.le,measureReal_def]

noncomputable def depth {d : ℕ} (c : Fin d → ℝ) (x : Vec d) := ∑ i, x i / c i

def closedCorner {d : ℕ} (c : Fin d → ℝ) : Set (Vec d) :=
  {x | (∀ i, 0 ≤ x i) ∧ depth c x ≤ 1}

def openCorner {d : ℕ} (c : Fin d → ℝ) : Set (Vec d) :=
  {x | (∀ i, 0 ≤ x i) ∧ depth c x < 1}

lemma continuous_depth {d : ℕ} (c : Fin d → ℝ) : Continuous (depth c) := by
  unfold depth
  fun_prop

lemma simplex_closed (d : ℕ) : IsClosed (simplex d) := by
  apply IsClosed.inter
  · change IsClosed {x : Vec d | ∀ i, 0 ≤ x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (f:=fun x : Vec d => ∑ i, x i) (g:=fun _ => (1:ℝ)) (by fun_prop) continuous_const

lemma corner_volume {n : ℕ} (c : Fin (n+1) → ℝ) (hc : ∀ i, 0 < c i) :
    volume.real (closedCorner c) = (∏ i, c i) / ((n+1).factorial:ℝ) := by
  have eq : closedCorner c = rescale c (simplex _) := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ depth c x ≤ 1) ↔ ((∀ i, 0 ≤ x i / c i) ∧ ∑ i, x i / c i ≤ 1)
    refine and_congr (forall_congr' fun i => ?_) Iff.rfl
    exact ⟨fun h => div_nonneg h (hc i).le, fun h => by simpa [div_mul_cancel₀ _ (hc i).ne'] using mul_nonneg h (hc i).le⟩
  rw [eq,rescale_volume c hc (simplex_closed _).measurableSet,eq_div_iff (by positivity)]
  have h := simplex_volume n
  linear_combination (∏ i, c i) * h

lemma depth_eq_one_null {d : ℕ} (c : Fin d → ℝ) : volume {x : Vec d | depth c x = 1} = 0 := by
  let f : Vec d →ₗ[ℝ] ℝ :=
    { toFun := depth c
      map_add' := fun x y => by simp [depth,add_div,Finset.sum_add_distrib]
      map_smul' := fun t x => by simp [depth,Finset.mul_sum,mul_div_assoc] }
  let s := (affineSpan ℝ ({1}:Set ℝ)).comap f.toAffineMap
  have mem (x : Vec d) : x ∈ s ↔ depth c x = 1 :=
    AffineSubspace.mem_comap.trans (AffineSubspace.mem_affineSpan_singleton _ _)
  have proper : s ≠ ⊤ := by
    intro et
    have bad := (mem 0).mp (et ▸ AffineSubspace.mem_top ℝ (Vec d) 0)
    simp [depth] at bad
  have eq : {x : Vec d | depth c x = 1} = (s:Set (Vec d)) :=
    Set.ext fun x => (mem x).symm
  rw [eq]
  exact Measure.addHaar_affineSubspace volume s proper

lemma open_corner_volume {n : ℕ} (c : Fin (n+1) → ℝ) (hc : ∀ i, 0 < c i) :
    volume.real (openCorner c) = (∏ i, c i) / ((n+1).factorial:ℝ) := by
  have ae : openCorner c =ᵐ[volume] closedCorner c := by
    have h : ∀ᵐ x : Vec (n+1) ∂volume, depth c x ≠ 1 := by
      simpa [ae_iff] using depth_eq_one_null c
    filter_upwards [h] with x hx
    apply propext
    change (_ ∧ depth c x < 1) ↔ (_ ∧ depth c x ≤ 1)
    exact and_congr_right fun _ => ⟨le_of_lt,fun h => lt_of_le_of_ne h hx⟩
  simpa only [measureReal_def,measure_congr ae] using corner_volume c hc

end VolumeGadget
end

section
open Set MeasureTheory
namespace VolumeGadget
open OrderPolytope

def base {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) : Set (Vec d) :=
  {z | (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ M) ∧ ∀ i j, R i j → z i + z j ≤ M}

def flip {d : ℕ} (M : ℝ) (u : Fin d → Bool) (x : Vec d) : Vec d :=
  fun i => if u i then M-x i else x i

def shores {d : ℕ} (R : Fin d → Fin d → Prop) (u : Fin d → Bool) :=
  ∀ i j, R i j → u i = false ∧ u j = true

lemma flip_preserves {d : ℕ} (M : ℝ) (u : Fin d → Bool) : MeasurePreserving (flip M u) := by
  let f (i : Fin d) (x : ℝ) := if u i then M-x else x
  have each (i : Fin d) : MeasurePreserving (f i) (volume:Measure ℝ) (volume:Measure ℝ) := by
    cases eq : u i
    · have e : f i = id := funext fun t => by simp [f,eq]
      rw [e];exact MeasurePreserving.id volume
    · have e : f i = (fun t => M-t) := funext fun t => by simp [f,eq]
      rw [e];exact volume.measurePreserving_sub_left M
  exact measurePreserving_pi (fun _ => (volume:Measure ℝ)) (fun _ => (volume:Measure ℝ)) each

lemma scaled_order {d : ℕ} {M : ℝ} (hp : 0<M) (R : Fin d → Fin d → Prop)
    (u : Fin d → Bool) (h : shores R u) :
    flip M u ⁻¹' rescale (fun _ => M) (region R) = base M R := by
  ext x
  change (((∀ i, 0 ≤ flip M u x i / M) ∧ (∀ i, flip M u x i / M ≤ 1)) ∧
    (∀ i j, R i j → flip M u x i / M ≤ flip M u x j / M)) ↔ _
  have lo (i : Fin d) : 0 ≤ flip M u x i / M ↔ 0 ≤ flip M u x i := by
    simpa using (le_div_iff₀ hp : (0:ℝ) ≤ flip M u x i / M ↔ _)
  simp only [lo,div_le_iff₀ hp,one_mul,div_mul_cancel₀ _ hp.ne']
  change (((∀ i, 0 ≤ flip M u x i) ∧ (∀ i, flip M u x i ≤ M)) ∧ _) ↔
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ M) ∧ _
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    refine ⟨fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
    · have h1 := a i; have h2 := b i
      cases eq : u i <;> simp [flip,eq] at h1 h2 <;> linarith
    · have h1 := a i; have h2 := b i
      cases eq : u i <;> simp [flip,eq] at h1 h2 <;> linarith
    · obtain ⟨hi,hj⟩ := h i j hij
      have he := e i j hij
      simp [flip,hi,hj] at he
      linarith
  · rintro ⟨a,b,e⟩
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i j hij => ?_⟩
    · cases eq : u i <;> simp [flip,eq] <;> linarith [a i,b i]
    · cases eq : u i <;> simp [flip,eq] <;> linarith [a i,b i]
    · obtain ⟨hi,hj⟩ := h i j hij
      simp [flip,hi,hj]; linarith [e i j hij]

lemma base_volume {d : ℕ} {M : ℝ} (hp : 0<M) (R : Fin d → Fin d → Prop)
    (u : Fin d → Bool) (h : shores R u) :
    volume.real (base M R) = M^d * ((extensions R:ℝ) / d.factorial) := by
  have meas : MeasurableSet (rescale (fun _ => M) (region R)) :=
    (region_closed R).measurableSet.preimage (by
      apply measurable_pi_iff.mpr
      intro i
      exact (show Measurable (fun x : Vec d => x i) from measurable_pi_apply i).div_const M)
  have eq := (flip_preserves M u).measure_preimage meas.nullMeasurableSet
  rw [scaled_order hp R u h] at eq
  change (volume (base M R)).toReal = _
  rw [eq,←measureReal_def,rescale_volume _ (fun _ => hp) (region_closed R).measurableSet,region_volume]
  simp

lemma base_closed {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) : IsClosed (base M R) := by
  have box : IsClosed (Icc (0:Vec d) (fun _ => M)) := isClosed_Icc
  have edges : IsClosed {x : Vec d | ∀ i j, R i j → x i+x j ≤ M} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ : R i j =>
      isClosed_le ((continuous_apply i).add (continuous_apply j)) continuous_const
  have eq : base M R = Icc (0:Vec d) (fun _ => M) ∩ {x : Vec d | ∀ i j, R i j → x i+x j ≤ M} := Set.ext fun _ => and_assoc.symm
  rw [eq];exact box.inter edges

lemma base_compact {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) : IsCompact (base M R) :=
  (isCompact_Icc (a:=(0:Vec d)) (b:=fun _ => M)).of_isClosed_subset (base_closed M R) fun _ h => ⟨h.1,h.2.1⟩

lemma base_convex {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) : Convex ℝ (base M R) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, 0 ≤ a*x i+b*y i) ∧ (∀ i, a*x i+b*y i ≤ M) ∧ ∀ i j, R i j →
    a*x i+b*y i+(a*x j+b*y j) ≤ M
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),fun i => ?_,fun i j ij => ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.2.1 i)),mul_nonneg hb (sub_nonneg.mpr (hy.2.1 i)),congrArg (·*M) hab]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.2.2 i j ij)),mul_nonneg hb (sub_nonneg.mpr (hy.2.2 i j ij)),congrArg (·*M) hab]

end VolumeGadget
end

section
open Set MeasureTheory
namespace VolumeGadget
open OrderPolytope

/-- An inactive inequality cannot create an extreme point where it is locally strict. -/
lemma extreme_of_neighborhood {d : ℕ} {B A U : Set (Vec d)} (conv : Convex ℝ B)
    (op : IsOpen U) (sub : B ∩ U ⊆ A) {x : Vec d} (hx : x ∈ A.extremePoints ℝ)
    (xb : x∈B) (xu : x∈U) : x ∈ B.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨xb,fun y hy z hz mid => ?_⟩
  rw [openSegment_eq_image_lineMap] at mid
  obtain ⟨t,ht,et⟩ := mid
  by_cases e : y=z
  · subst z
    simpa using et
  let f := AffineMap.lineMap (k:=ℝ) y z
  have ft : f t = x := et
  have V : IsOpen (Ioo (0:ℝ) 1 ∩ f ⁻¹' U) := isOpen_Ioo.inter (op.preimage AffineMap.lineMap_continuous)
  have tv : t ∈ Ioo (0:ℝ) 1 ∩ f ⁻¹' U := ⟨ht,show f t ∈ U from ft.symm ▸ xu⟩
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp V t tv
  have left : t-δ/2 ∈ Ioo (0:ℝ) 1 ∩ f ⁻¹' U := ball (by rw [Metric.mem_ball,Real.dist_eq]; rw [abs_of_nonpos (by linarith)];linarith)
  have right : t+δ/2 ∈ Ioo (0:ℝ) 1 ∩ f ⁻¹' U := ball (by rw [Metric.mem_ball,Real.dist_eq]; rw [abs_of_nonneg (by linarith)];linarith)
  have inside (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1 ∩ f ⁻¹' U) : f s ∈ A :=
    sub ⟨conv.segment_subset hy hz (lineMap_mem_segment ℝ y z ⟨hs.1.1.le,hs.1.2.le⟩), hs.2⟩
  have between : x ∈ openSegment ℝ (f (t-δ/2)) (f (t+δ/2)) := by
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo (by linarith)]
    exact ⟨t,⟨by linarith,by linarith⟩,ft⟩
  have eq := (mem_extremePoints_iff_left.mp hx).2 _ (inside _ left) _ (inside _ right) between
  have bad : t-δ/2=t := AffineMap.lineMap_injective ℝ e (eq.trans ft.symm)
  linarith

lemma base_endpoints {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (R : Fin d → Fin d → Prop)
    (u : Fin d → Bool) (sh : shores R u) {x : Vec d} (hx : x ∈ (base M R).extremePoints ℝ) :
    ∀ i, x i = 0 ∨ x i = M := by
  let bump (t : ℝ) := min (2*t) M
  let drop (t : ℝ) := max (2*t-M) 0
  have bound {t : ℝ} (lo : 0≤t) (hi : t≤M) :
      (0≤bump t ∧ bump t ≤ M) ∧ (0≤drop t ∧ drop t≤M) := by
    exact ⟨⟨le_min (by linarith) hM,min_le_right ..⟩,⟨le_max_right ..,max_le (by linarith) hM⟩⟩
  have cross {a b : ℝ} (h : a+b ≤ M) : bump a+drop b ≤ M := by
    change min (2*a) M + max (2*b-M) 0 ≤ M
    rcases le_total (2*b-M) 0 with q|q
    · rw [max_eq_right q,add_zero]; exact min_le_right .. 
    · rw [max_eq_left q]; linarith [min_le_left (2*a) M]
  have total (t : ℝ) : bump t + drop t = 2*t := by
    dsimp [bump,drop]
    rcases le_total (2*t) M with q|q
    · rw [min_eq_left q,max_eq_right (by linarith)];ring
    · rw [min_eq_right q,max_eq_left (by linarith)];ring
  let y : Vec d := fun i => if u i then drop (x i) else bump (x i)
  let z : Vec d := fun i => if u i then bump (x i) else drop (x i)
  have inside := (mem_extremePoints_iff_left.mp hx).1
  have bounds (i : Fin d) := bound (inside.1 i) (inside.2.1 i)
  have hy : y∈base M R := by
    refine ⟨fun i => ?_,fun i => ?_,fun i j h => ?_⟩
    · cases eq : u i <;> simp [y,eq,(bounds i).1.1,(bounds i).2.1]
    · cases eq : u i <;> simp [y,eq,(bounds i).1.2,(bounds i).2.2]
    · obtain ⟨hi,hj⟩ := sh i j h
      simpa [y,hi,hj] using cross (inside.2.2 i j h)
  have hz : z∈base M R := by
    refine ⟨fun i => ?_,fun i => ?_,fun i j h => ?_⟩
    · cases eq : u i <;> simp [z,eq,(bounds i).1.1,(bounds i).2.1]
    · cases eq : u i <;> simp [z,eq,(bounds i).1.2,(bounds i).2.2]
    · obtain ⟨hi,hj⟩ := sh i j h
      simpa [z,hi,hj,add_comm] using cross (a:=x j) (b:=x i) (by linarith [inside.2.2 i j h])
  have mid : x ∈ openSegment ℝ y z := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    change 1/2*y i+1/2*z i=x i
    cases eq : u i <;> simp [y,z,eq] <;> linarith [total (x i)]
  obtain ⟨ey,ez⟩ := (mem_extremePoints.mp hx).2 y hy z hz mid
  intro i
  have bu : bump (x i) = x i := by
    cases eq : u i
    · simpa [y,eq] using congrFun ey i
    · simpa [z,eq] using congrFun ez i
  change min (2*x i) M = x i at bu
  rcases min_choice (2*x i) M with q|q
  · left;linarith
  · right;linarith

end VolumeGadget
end

section
open Set MeasureTheory Finset
namespace VolumeGadget
open OrderPolytope

def cut {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) (c : Fin d → ℝ) : Set (Vec d) :=
  base M R ∩ {x | 1 ≤ depth c x}

def axis {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : Vec d := Pi.single i (c i)

lemma axis_depth {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) (i : Fin d) :
    depth c (axis c i) = 1 := by
  classical
  simp [depth,axis,Pi.single_apply,ite_div,Finset.sum_ite_eq, (hc i).ne']

lemma axis_base {d : ℕ} {M : ℝ} (c : Fin d → ℝ) (hc : ∀ i, 0<c i)
    (bound : ∀ i, c i ≤ M) (R : Fin d → Fin d → Prop) (ir : ∀ i, ¬R i i) (i : Fin d) :
    axis c i ∈ base M R := by
  have hM := (hc i).le.trans (bound i)
  refine ⟨fun j => ?_,fun j => ?_,fun j k h => ?_⟩
  · by_cases e : j=i <;> simp [axis,Pi.single_apply,e,(hc i).le]
  · by_cases e : j=i <;> simp [axis,Pi.single_apply,e,bound,hM]
  · have ne : j≠k := fun e => ir k (e ▸ h)
    by_cases e : j=i
    · subst j
      simp [axis,Pi.single_apply,ne.symm,bound]
    · by_cases f : k=i <;> simp [axis,Pi.single_apply,e,f,bound,hM]

lemma cut_convex {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) (c : Fin d → ℝ) : Convex ℝ (cut M R c) := by
  apply (base_convex M R).inter
  intro x hx y hy a b ha hb hab
  change 1 ≤ depth c x at hx
  change 1 ≤ depth c y at hy
  have e : depth c (a • x + b • y) = a*depth c x + b*depth c y := by
    simp [depth,add_div,mul_div_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  change 1 ≤ depth c (a • x + b • y)
  rw [e]; nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy)]

lemma face_hull {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0<c i) {x : Vec d}
    (lo : ∀ i, 0 ≤ x i) (h : depth c x=1) : x ∈ convexHull ℝ (Set.range (axis c)) := by
  classical
  let w (i : Fin d) := x i / c i
  have hs : ∑ i, w i=1 := h
  have he := Finset.centerMass_mem_convexHull (s:=Set.range (axis c)) univ
    (w:=w) (fun i _ => div_nonneg (lo i) (hc i).le) (by rw [hs];norm_num)
    (fun i _ => Set.mem_range_self i)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hs] at he
  have eq : ∑ i, w i • axis c i = x := by
    ext j
    simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite,w,div_mul_cancel₀ _ (hc j).ne']
  rwa [eq] at he

lemma cut_endpoints {d : ℕ} {M : ℝ} (hM : 0≤M) (R : Fin d → Fin d → Prop)
    (u : Fin d → Bool) (sh : shores R u) (c : Fin d → ℝ) (hc : ∀ i, 0<c i)
    (bound : ∀ i, c i≤M) {x : Vec d} (hx : x ∈ (cut M R c).extremePoints ℝ) :
    (∀ i, x i=0 ∨ x i=M) ∨ ∃ i, x=axis c i := by
  have inside := (mem_extremePoints_iff_left.mp hx).1
  rcases eq_or_lt_of_le (show 1≤depth c x from inside.2) with he|hs
  · right
    have ir (i : Fin d) : ¬R i i := fun h => by
      obtain ⟨a,b⟩ := sh i i h
      simp_all
    have subset : convexHull ℝ (Set.range (axis c)) ⊆ cut M R c := by
      refine convexHull_min ?_ (cut_convex M R c)
      rintro _ ⟨i,rfl⟩
      exact ⟨axis_base c hc bound R ir i,(axis_depth c hc i).ge⟩
    have e := inter_extremePoints_subset_extremePoints_of_subset subset ⟨face_hull c hc inside.1.1 he.symm,hx⟩
    obtain ⟨i,ei⟩ := extremePoints_convexHull_subset e
    exact ⟨i,ei.symm⟩
  · left
    apply base_endpoints hM R u sh
    apply extreme_of_neighborhood (U:={y | 1<depth c y}) (base_convex M R)
      (isOpen_lt continuous_const (continuous_depth c)) _ hx inside.1 hs
    exact fun y h => ⟨h.1,(show 1<depth c y from h.2).le⟩

end VolumeGadget
end

section
open Set MeasureTheory Finset
namespace VolumeGadget
open OrderPolytope

lemma open_subset_base {d : ℕ} {M : ℝ} (hM : 0≤M) (R : Fin d → Fin d → Prop)
    (ir : ∀ i, ¬R i i) (c : Fin d → ℝ) (hc : ∀ i, 0<c i) (bound : ∀ i, c i≤M) :
    openCorner c ⊆ base M R := by
  intro x hx
  have term (i : Fin d) : x i ≤ M * (x i / c i) := by
    calc x i = c i * (x i / c i) := by field_simp [(hc i).ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right (bound i) (div_nonneg (hx.1 i) (hc i).le)
  have total : ∑ i, x i ≤ M := by
    calc ∑ i, x i ≤ ∑ i, M * (x i/c i) := sum_le_sum fun i _ => term i
         _ = M * depth c x := (Finset.mul_sum ..).symm
         _ ≤ M := by simpa using mul_le_mul_of_nonneg_left hx.2.le hM
  refine ⟨hx.1,fun i => (Finset.single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans total,?_⟩
  intro i j hij
  have ne : i≠j := fun e => ir j (e ▸ hij)
  have e := Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ) (f:=x) (Finset.subset_univ _) (fun k _ _ => hx.1 k)
  exact (by simpa [Finset.sum_pair ne] using e : x i + x j ≤ ∑ k, x k) |>.trans total

lemma open_corner_meas {d : ℕ} (c : Fin d → ℝ) : MeasurableSet (openCorner c) := by
  change MeasurableSet (Set.Ici (0:Vec d) ∩ {x : Vec d | depth c x < 1})
  exact measurableSet_Ici.inter (measurableSet_lt (continuous_depth c).measurable measurable_const)

lemma cut_closed {d : ℕ} (M : ℝ) (R : Fin d → Fin d → Prop) (c : Fin d → ℝ) : IsClosed (cut M R c) :=
  (base_closed M R).inter (isClosed_le continuous_const (continuous_depth c))

lemma cut_volume {n : ℕ} {M : ℝ} (hM : 0<M) (R : Fin (n+1) → Fin (n+1) → Prop)
    (u : Fin (n+1) → Bool) (sh : shores R u) (c : Fin (n+1) → ℝ) (hc : ∀ i, 0<c i)
    (bound : ∀ i, c i≤M) : volume.real (cut M R c) =
      (M^(n+1) * (extensions R:ℝ) - ∏ i, c i) / ((n+1).factorial:ℝ) := by
  have ir (i : Fin (n+1)) : ¬R i i := fun h => by
    obtain ⟨a,b⟩ := sh i i h
    simp_all
  have eq : cut M R c = base M R \ openCorner c := by
    ext x
    change (x∈base M R ∧ 1≤depth c x) ↔ x∈base M R ∧ ¬((∀ i,0≤x i) ∧ depth c x < 1)
    refine and_congr_right fun hx => ?_
    simp [hx.1]
  rw [eq,measureReal_sdiff (open_subset_base hM.le R ir c hc bound)
    (open_corner_meas c) (base_compact M R).measure_ne_top,base_volume hM R u sh,open_corner_volume c hc]
  ring

end VolumeGadget
end

section
open Set MeasureTheory Finset OMA.S_mo_332490
namespace VolumeGadget
open OrderPolytope

def widths (n r : ℕ) : Fin (n+1) → ℝ := Fin.cons (r:ℝ) (fun _ => 1)
def caps (n M q : ℕ) : Fin ((n+1)+1) → ℕ := Fin.cons q (fun _ => M)

def edgeRow {n : ℕ} (M : ℕ) (i j : Fin (n+1)) : Row ((n+1)+1) :=
  (unitRow i.succ + unitRow j.succ, M)

def slant (n r : ℕ) : Row ((n+1)+1) :=
  (Fin.cons 0 (Fin.cons (-1) (fun _ => -(r:ℤ))),-(r:ℤ))

def gadgetRows {n : ℕ} (M r q : ℕ) (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    List (Row ((n+1)+1)) :=
  ((List.finRange _).map lowerRow ++ (List.finRange _).map (upperRow (caps n M q))) ++
  ((List.finRange _).flatMap fun i => (List.finRange _).map fun j =>
    if R i j then edgeRow M i j else (0,0)) ++ [slant n r]

def gadget {n : ℕ} (M r q : ℕ) (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] : HInput :=
  ⟨(n+1)+1,gadgetRows M r q R⟩

lemma edge_allowed {n : ℕ} (M : ℕ) (i j : Fin (n+1)) (x : Vec ((n+1)+1)) :
    allowed x (edgeRow M i j) ↔ x i.succ+x j.succ ≤ (M:ℝ) := by
  simp [allowed,edgeRow,add_mul,Finset.sum_add_distrib,dot_unit]

lemma widths_prod (n r : ℕ) : ∏ i, widths n r i = (r:ℝ) := by
  rw [Fin.prod_univ_succ];simp [widths]

lemma slant_allowed {n r : ℕ} (hr : 0<r) (x : Vec ((n+1)+1)) :
    allowed x (slant n r) ↔ 1 ≤ depth (widths n r) (fun i => x i.succ) := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  simp only [allowed,slant,depth,widths,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_natCast,zero_mul,zero_add,neg_one_mul,div_one,
    neg_mul,Finset.sum_neg_distrib,←Finset.mul_sum]
  field_simp
  constructor <;> intro h <;> linarith

lemma gadget_carrier {n r : ℕ} (M q : ℕ) (hr : 0<r) (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R]
    (x : Vec ((n+1)+1)) : x ∈ carrier (gadget M r q R) ↔
    x 0 ∈ Icc (0:ℝ) q ∧ (fun i => x i.succ) ∈ cut M R (widths n r) := by
  change (∀ row ∈ gadgetRows M r q R, allowed x row) ↔ _
  unfold gadgetRows
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,List.mem_finRange,
    true_implies,List.mem_singleton,forall_eq,lower_iff,upper_iff]
  have edges : (∀ i j, allowed x (if R i j then edgeRow M i j else (0,0))) ↔
      (∀ i j, R i j → x i.succ+x j.succ ≤ (M:ℝ)) := by
    refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : R i j
    · simp [h,edge_allowed]
    · simp [h,allowed]
  rw [edges,slant_allowed hr]
  change ((((∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ (caps n M q i:ℝ))) ∧ _) ∧ _) ↔
    (0 ≤ x 0 ∧ x 0 ≤ (q:ℝ)) ∧ ((∀ i : Fin (n+1),0 ≤ x i.succ) ∧ (∀ i : Fin (n+1),x i.succ ≤ (M:ℝ)) ∧ _) ∧ _
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,ed⟩,ct⟩
    exact ⟨⟨lo 0,hi 0⟩,⟨fun i => lo i.succ,fun i => hi i.succ,ed⟩,ct⟩
  · rintro ⟨⟨l,h⟩,⟨lo,hi,ed⟩,ct⟩
    exact ⟨⟨⟨Fin.cases l lo,Fin.cases h hi⟩,ed⟩,ct⟩

lemma gadget_volume {n r : ℕ} (M q : ℕ) (hM : 0<M) (hr : 0<r) (bound : r≤M)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (u : Fin (n+1) → Bool) (sh : shores R u) :
    volume.real (carrier (gadget M r q R)) =
    (q:ℝ)*(((M:ℝ)^(n+1)*(extensions R:ℝ)-r)/((n+1).factorial:ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n+1)+1) => ℝ) 0
  have eq : e ⁻¹' (Icc (0:ℝ) q ×ˢ cut M R (widths n r)) = (carrier (gadget M r q R):Set (Vec ((n+1)+1))) := by
    ext x
    exact (gadget_carrier M q hr R x).symm
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin ((n+1)+1) => ℝ) 0
  have h := hp.measure_preimage (s:=Icc (0:ℝ) q ×ˢ cut (M:ℝ) R (widths n r)) (measurableSet_Icc.prod (cut_closed (M:ℝ) R (widths n r)).measurableSet).nullMeasurableSet
  change volume (e ⁻¹' (Icc (0:ℝ) q ×ˢ cut M R (widths n r))) = _ at h
  rw [eq] at h
  have re := congrArg ENNReal.toReal h
  change volume.real (carrier (gadget M r q R)) = (volume.prod volume).real (Icc (0:ℝ) q ×ˢ cut M R (widths n r)) at re
  rw [re,measureReal_prod_prod,Real.volume_real_Icc_of_le (Nat.cast_nonneg _),sub_zero,cut_volume (by exact_mod_cast hM) R u sh]
  · rw [widths_prod]
  · exact Fin.cases (by change (0:ℝ)<(r:ℝ);exact_mod_cast hr) (fun _ => zero_lt_one)
  · exact Fin.cases (by change (r:ℝ)≤M;exact_mod_cast bound) (fun _ => by change (1:ℝ)≤M;exact_mod_cast Nat.succ_le_of_lt hM)

end VolumeGadget
end

section
open Set MeasureTheory Finset OMA.S_mo_332490
namespace VolumeGadget
open OrderPolytope

def coordinates (d : ℕ) : Vec (d+1) ≃ₗ[ℝ] ℝ × Vec d where
  toEquiv := (Fin.insertNthEquiv (fun _ : Fin (d+1) => ℝ) 0).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma carrier_image {n r : ℕ} (M q : ℕ) (hr : 0<r) (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    coordinates (n+1) '' (carrier (gadget M r q R):Set (Vec ((n+1)+1))) =
    Icc (0:ℝ) q ×ˢ cut M R (widths n r) := by
  ext w
  obtain ⟨x,rfl⟩ := (coordinates (n+1)).surjective w
  erw [(coordinates (n+1)).injective.mem_set_image]
  exact gadget_carrier M q hr R x

lemma gadget_promised {n r : ℕ} (M q : ℕ) (hM : 0<M) (hr : 0<r) (bound : r≤M)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (u : Fin (n+1) → Bool) (sh : shores R u) :
    promised (gadget M r q R) := by
  let e := coordinates (n+1)
  let T := cut (M:ℝ) R (widths n r)
  let P := gadget M r q R
  have ec : e '' (carrier P:Set (Vec ((n+1)+1))) = Icc (0:ℝ) q ×ˢ T := carrier_image M q hr R
  have ir (i : Fin (n+1)) : ¬R i i := fun h => by
    obtain ⟨a,b⟩ := sh i i h; simp_all
  have pos : ∀ i, 0 < widths n r i := Fin.cases (by change (0:ℝ)<(r:ℝ);exact_mod_cast hr) (fun _ => zero_lt_one)
  have bnd : ∀ i, widths n r i ≤ (M:ℝ) := Fin.cases (by change (r:ℝ)≤M;exact_mod_cast bound) (fun _ => by change (1:ℝ)≤M;exact_mod_cast Nat.succ_le_of_lt hM)
  have tc : IsCompact T := (base_compact (M:ℝ) R).of_isClosed_subset (cut_closed _ _ _) inter_subset_left
  have tn : T.Nonempty := ⟨axis (widths n r) 0,axis_base _ pos bnd R ir 0,(axis_depth _ pos 0).ge⟩
  have back : e.symm '' (Icc (0:ℝ) q ×ˢ T) = (carrier P:Set (Vec ((n+1)+1))) := by
    rw [←ec];exact e.toEquiv.symm_image_image _
  refine ⟨?_,?_,?_⟩
  · rw [←back]
    exact ((Set.nonempty_Icc.mpr (Nat.cast_nonneg q)).prod tn).image _
  · rw [←back]
    exact (isCompact_Icc.prod tc).image e.symm.toLinearMap.continuous_of_finiteDimensional
  · intro x hx
    change Vec ((n+1)+1) at x
    have eh : e x ∈ (e '' (carrier P:Set (Vec ((n+1)+1)))).extremePoints ℝ := by
      erw [←image_extremePoints e]
      exact mem_image_of_mem e hx
    rw [ec,extremePoints_prod,Set.extremePoints_Icc (Nat.cast_nonneg q)] at eh
    have top : x 0 ∈ ({0,(q:ℝ)} : Set ℝ) := eh.1
    have bottom : (fun i => x i.succ) ∈ T.extremePoints ℝ := eh.2
    refine Fin.cases ?_ (fun j => ?_)
    · rcases top with z|z
      · exact ⟨0,by simpa using z⟩
      · exact ⟨(q:ℤ),by simpa using z⟩
    · rcases cut_endpoints (Nat.cast_nonneg M) R u sh _ pos bnd bottom with ep|⟨i,ei⟩
      · rcases ep j with h|h
        · exact ⟨0,by simpa using h⟩
        · exact ⟨(M:ℤ),by simpa using h⟩
      · have ej := congrFun ei j
        by_cases eij : j=i
        · subst j
          simp only [axis,Pi.single_eq_same] at ej
          refine Fin.cases (motive:=fun k => (fun j => x j.succ) k=widths n r k → ∃ z : ℤ,x k.succ=z)
            (fun h => ⟨(r:ℤ),by simpa [widths] using h⟩)
            (fun k h => ⟨1,by simpa [widths] using h⟩) i ej
        · exact ⟨0,by simpa [axis,Pi.single_apply,eij] using ej⟩

lemma extension_bounds {d : ℕ} (R : Fin d → Fin d → Prop) (u : Fin d → Bool) (sh : shores R u) :
    1 ≤ extensions R ∧ extensions R ≤ d.factorial := by
  classical
  let k (i : Fin d) := if u i then d+i.val else i.val
  let p := Tuple.sort k
  have comp : Compatible R p := by
    intro i j edge
    obtain ⟨lo,hi⟩ := sh _ _ edge
    have strict : k (p i) < k (p j) := by
      simp [k,lo,hi];omega
    by_contra! e
    exact strict.not_ge (Tuple.monotone_sort k e.le)
  letI : Nonempty {p : Perm d // Compatible R p} := ⟨⟨p,comp⟩⟩
  letI : Fintype {p : Perm d // Compatible R p} := Fintype.ofFinite _
  rw [extensions,Nat.card_eq_fintype_card]
  have bound := Fintype.card_le_of_injective (Subtype.val : {p : Perm d // Compatible R p} → Perm d) Subtype.val_injective
  exact ⟨Fintype.card_pos,by simpa [Perm,Fintype.card_perm] using bound⟩

end VolumeGadget
end

section
open OMA.S_mo_332490
namespace VolumeGadget
open OrderPolytope

lemma gadget_rows_length {n : ℕ} (M r q : ℕ) (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    (gadgetRows M r q R).length = 2*((n+1)+1)+(n+1)^2+1 := by
  simp [gadgetRows,List.length_flatMap];ring

lemma gadget_rows_bound {n M r q : ℕ} (hM : 2≤M) (hr : r≤M) (hq : q≤M)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    ∀ v ∈ gadgetRows M r q R, (∀ i, (v.1 i).natAbs ≤ M) ∧ v.2.natAbs ≤ M := by
  unfold gadgetRows
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,List.mem_finRange,true_implies,
    List.mem_singleton,forall_eq]
  have one : 1≤M := by omega
  refine ⟨⟨⟨fun i => ⟨fun k => ?_,by simp [lowerRow]⟩,fun i => ⟨fun k => ?_,?_⟩⟩,fun i j => ?_⟩,⟨?_,?_⟩⟩
  · simp [lowerRow,unitRow,Pi.single_apply];split_ifs <;> simp [one]
  · simp [upperRow,unitRow,Pi.single_apply];split_ifs <;> simp [one]
  · change caps n M q i ≤ M
    exact Fin.cases hq (fun _ => le_rfl) i
  · split_ifs
    · refine ⟨fun k => ?_,by simp [edgeRow]⟩
      simp only [edgeRow,Pi.add_apply,unitRow,Pi.single_apply]
      split_ifs <;> norm_num <;> omega
    · exact ⟨fun _ => by simp,by simp⟩
  · refine Fin.cases (by simp [slant]) (fun j => ?_)
    exact Fin.cases (by simpa [slant] using one) (fun _ => by simpa [slant] using hr) j
  · simpa [slant] using hr

lemma factorial_bit_bound (d : ℕ) : d.factorial+1 < 2^(d^2+2) := by
  have e : d.factorial ≤ 2^(d^2) := by
    calc d.factorial ≤ d^d := Nat.factorial_le_pow d
         _ ≤ (2^d)^d := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
         _ = _ := by rw [←pow_mul];congr 1;ring
  rw [pow_add]; have pos : 0 < 2^(d^2) := by positivity
  norm_num;omega

lemma gadget_code_length {n r q : ℕ} (hr : r ≤ (n+1).factorial+1) (hq : q ≤ (n+1).factorial+1)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    let d := n+1
    let D := d+1
    let rows := 2*D+d^2+1
    let w := 2*(d^2+2)+2
    (encode (gadget (d.factorial+1) r q R)).length ≤ (2*D+1)+(2*rows+1)+rows*((D+1)*w) := by
  let d := n+1
  let D := d+1
  let M := d.factorial+1
  let rows := gadgetRows M r q R
  let w := 2*(d^2+2)+2
  have hM : 2 ≤ M := by dsimp [M]; have := Nat.factorial_pos d;omega
  have enc (v : ℤ) (hv : v.natAbs ≤ M) : (encodeInt v).length ≤ w := by
    have sz : v.natAbs.size ≤ d^2+2 := Nat.size_le.mpr (hv.trans_lt (factorial_bit_bound d))
    simp only [encodeInt,encodeNat,List.length_cons,frame_length,Nat.size_eq_bits_len]
    dsimp [w];omega
  have bounds (v : Row D) (hv : v∈rows) := gadget_rows_bound hM hr hq R v hv
  have row (v : Row D) (hv : v∈rows) : ((List.ofFn v.1).flatMap encodeInt ++ encodeInt v.2).length ≤ (D+1)*w := by
    have b := flatMap_bound (List.ofFn v.1) encodeInt w (by
      intro z hz;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact enc _ ((bounds v hv).1 i))
    have e := enc _ (bounds v hv).2
    rw [List.length_append,Nat.add_mul,one_mul];simp only [List.length_ofFn] at b
    exact Nat.add_le_add b e
  have body := flatMap_bound rows _ _ row
  have nr := nat_length rows.length
  have nd := nat_length D
  have len : rows.length=2*D+d^2+1 := gadget_rows_length M r q R
  change ((encodeNat D ++ encodeNat rows.length) ++ rows.flatMap _).length ≤ _
  simp only [List.length_append]
  rw [←show rows.length=2*(n+1+1)+(n+1)^2+1 from len]
  exact Nat.add_le_add (Nat.add_le_add nd nr) body

end VolumeGadget
end

section
open OMA.S_mo_332490 MeasureTheory
namespace VolumeGadget
open OrderPolytope

def queryInput {n : ℕ} (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (m c : ℕ) : HInput :=
  gadget ((n+1).factorial+1) (c+1) ((n+1).factorial/m) R

lemma query_volume {n m c : ℕ} (hm : 0 < m) (dvd : m ∣ (n+1).factorial) (hc : c < m)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (u : Fin (n+1) → Bool) (sh : shores R u) :
    volume.real (carrier (queryInput R m c)) =
    (((((n+1).factorial+1)^(n+1)*extensions R:ℕ):ℝ) - (c+1:ℕ)) / (m:ℝ) := by
  have fac := Nat.factorial_pos (n+1)
  have mb := Nat.le_of_dvd fac dvd
  have vol := gadget_volume ((n+1).factorial+1) ((n+1).factorial/m) (Nat.succ_pos _) (Nat.succ_pos c)
    (show c+1≤(n+1).factorial+1 by omega) R u sh
  rw [queryInput,vol]
  have eq : ((((n+1).factorial/m:ℕ):ℝ)*(m:ℝ)) = ((n+1).factorial:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel dvd
  push_cast
  field_simp
  linear_combination (((n+1).factorial+1:ℝ)^(n+1)*extensions R-(c+1))*eq

lemma query_promise {n m c : ℕ} (hm : 0 < m) (dvd : m ∣ (n+1).factorial) (hc : c < m)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (u : Fin (n+1) → Bool) (sh : shores R u) :
    promised (queryInput R m c) := by
  have mb := Nat.le_of_dvd (Nat.factorial_pos _) dvd
  exact gadget_promised _ _ (Nat.succ_pos _) (Nat.succ_pos _) (by omega) R u sh

lemma query_iff {n m c : ℕ} (hm : 0 < m) (dvd : m ∣ (n+1).factorial) (hc : c < m)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (u : Fin (n+1) → Bool) (sh : shores R u) :
    integerVolume (queryInput R m c) ↔ (extensions R-1)%m = c := by
  let M := (n+1).factorial+1
  let e := extensions R
  let A := M^(n+1)*e
  have he : 1≤e := (extension_bounds R u sh).1
  have mb : m ≤ (n+1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
  have Mp : 1 ≤ M := Nat.succ_pos _
  have A1 : M ≤ A := (le_self_pow₀ Mp (Nat.succ_ne_zero n)).trans (Nat.le_mul_of_pos_right _ he)
  have ar : c+1 ≤ A := by dsimp [M] at A1;omega
  have v := query_volume hm dvd hc R u sh
  change volume.real (carrier (queryInput R m c)) = ((A:ℝ)-(c+1:ℕ))/(m:ℝ) at v
  have integral : integerVolume (queryInput R m c) ↔ m ∣ A-(c+1) := by
    unfold integerVolume
    rw [v,← Nat.cast_sub ar]
    constructor
    · rintro ⟨k,hk⟩
      rw [div_eq_iff (by positivity)] at hk
      exact ⟨k,by simpa [mul_comm] using (show A-(c+1)=k*m by exact_mod_cast hk)⟩
    · rintro ⟨k,eq⟩
      refine ⟨k,?_⟩
      rw [eq,Nat.cast_mul,div_eq_iff (by positivity)];ring
  have eM : M ≡ 1 [MOD m] := by
    simpa [M] using (Nat.modEq_zero_iff_dvd.mpr dvd).add_right 1
  have ma : A ≡ e [MOD m] := by simpa [A] using (eM.pow (n+1)).mul_right e
  rw [integral,←Nat.modEq_iff_dvd' ar]
  have sub : e-1+1=e := by omega
  have h1 : c+1 ≡ A [MOD m] ↔ c ≡ e-1 [MOD m] := by
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' 1 (sub.symm ▸ h.trans ma)
    · intro h
      exact ((sub ▸ h.add_right 1):c+1 ≡ e [MOD m]).trans ma.symm
  rw [h1]
  change c%m = (e-1)%m ↔ _
  rw [Nat.mod_eq_of_lt hc];exact eq_comm

end VolumeGadget
end

section
open Finset
namespace VolumeGadget

/-- At stage t+1 there are t+1 possible lifts of the residue modulo t!. -/
def liftResidues (ask : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let c := liftResidues ask t
    ∑ j ∈ range (t+1), if ask (t+1).factorial (c+j*t.factorial) then c+j*t.factorial else 0

def totalQueries : ℕ → ℕ
  | 0 => 0
  | t+1 => totalQueries t+(t+1)

lemma totalQueries_eq (d : ℕ) : 2*totalQueries d = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ t ih => rw [totalQueries];nlinarith

lemma liftResidues_correct (x d : ℕ) (ask : ℕ → ℕ → Bool)
    (h : ∀ t ≤ d, ∀ c < t.factorial, (ask t.factorial c = true ↔ x%t.factorial=c)) :
    ∀ t≤d, liftResidues ask t = x%t.factorial := by
  intro t
  induction t with
  | zero => intro _; change 0=x%1; rw [Nat.mod_one]
  | succ t ih =>
    intro td
    let f := t.factorial
    let m := (t+1).factorial
    let c := x%f
    let y := x%m
    let j0 := y/f
    have fp : 0<f := Nat.factorial_pos t
    have mm : m=(t+1)*f := Nat.factorial_succ t
    have cb : c<f := Nat.mod_lt _ fp
    have yb : y < m := Nat.mod_lt _ (Nat.factorial_pos _)
    have jb : j0<t+1 := (Nat.div_lt_iff_lt_mul fp).mpr (mm ▸ yb)
    have cm : y%f=c := Nat.mod_mod_of_dvd _ (Nat.factorial_dvd_factorial (Nat.le_succ t))
    have ey : c+j0*f=y := by
      rw [←cm,mul_comm j0];exact Nat.mod_add_div y f
    have first : liftResidues ask t=c := ih (Nat.le_trans (Nat.le_succ _) td)
    rw [liftResidues,first]
    change (∑ j ∈ range (t+1), if ask m (c+j*f) then c+j*f else 0)=y
    calc
      _ = ∑ j ∈ range (t+1), if j=j0 then y else 0 := by
        refine sum_congr rfl fun j hj => ?_
        have lj := mem_range.mp hj
        have lim : c+j*f < m := by
          rw [mm]
          calc c+j*f < f+j*f := by omega
               _ = (j+1)*f := by ring
               _ ≤ _ := Nat.mul_le_mul_right f lj
        have spec := h (t+1) td (c+j*f) lim
        by_cases eq : j=j0
        · subst j
          rw [if_pos (spec.mpr ey.symm),if_pos rfl,ey]
        · have no : ask m (c+j*f) ≠ true := by
            intro pos
            have both : c+j*f=c+j0*f := (spec.mp pos).symm.trans ey.symm
            exact eq (Nat.eq_of_mul_eq_mul_right fp (Nat.add_left_cancel both))
          rw [if_neg no,if_neg eq]
      _ = y := by simp [jb]

end VolumeGadget
end

section
open OMA.S_mo_332490 MeasureTheory
namespace VolumeGadget
open OrderPolytope

/-- Recover the extension count by asking an integrality oracle about explicit
integer half-space inputs. Only the given relation and the oracle are used. -/
def recover {n : ℕ} (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] (oracle : HInput → Bool) : ℕ :=
  liftResidues (fun m c => oracle (queryInput R m c)) (n+1) + 1

theorem recover_correct {n : ℕ} (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R]
    (u : Fin (n+1) → Bool) (sh : shores R u) (oracle : HInput → Bool)
    (ok : ∀ P, promised P → (oracle P = true ↔ integerVolume P)) :
    recover R oracle = extensions R := by
  let e := extensions R
  have bounds := extension_bounds R u sh
  have small : e-1 < (n+1).factorial := by dsimp [e];omega
  have lift := liftResidues_correct (e-1) (n+1) (fun m c => oracle (queryInput R m c))
    (fun t ht c hc => (ok _ (query_promise (Nat.factorial_pos t) (Nat.factorial_dvd_factorial ht) hc R u sh)).trans
      (query_iff (Nat.factorial_pos t) (Nat.factorial_dvd_factorial ht) hc R u sh))
  rw [recover,lift _ le_rfl,Nat.mod_eq_of_lt small]
  dsimp [e];omega

theorem query_bounds {n m c : ℕ} (hm : 0 < m) (dv : m ∣ (n+1).factorial) (hc : c < m)
    (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R] :
    let d := n+1
    let D := d+1
    let rows := 2*D+d^2+1
    let w := 2*(d^2+2)+2
    let P := queryInput R m c
    P.dim=D ∧ P.rows.length=rows ∧ (encode P).length ≤ (2*D+1)+(2*rows+1)+rows*((D+1)*w) := by
  have mb := Nat.le_of_dvd (Nat.factorial_pos _) dv
  have q := Nat.div_le_self (n+1).factorial m
  exact ⟨rfl,gadget_rows_length _ _ _ R,gadget_code_length (by omega) (by omega) R⟩

end VolumeGadget
end

#print axioms VolumeGadget.query_promise
#print axioms VolumeGadget.query_volume
#print axioms VolumeGadget.query_bounds
#print axioms VolumeGadget.query_iff
#print axioms VolumeGadget.totalQueries_eq
#print axioms VolumeGadget.recover_correct
