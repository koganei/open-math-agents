import Mathlib

/-!
# From parity of linear extensions to integrality of polytope volume

MathOverflow 332490 (https://mathoverflow.net/questions/332490).
For d=m+2 labeled coordinates, take Stanley's order polytope for a relation
and its Cartesian product with intervals of lengths 3,4,...,d. Its ordinary
volume is e(P)/2, where e(P) is the number of compatible orderings.
Every vertex is integral. All coefficients are -1, 0 or 1, right sides are
between zero and d, and the dense binary encoding has polynomial length.

The proof reconstructs the order-polytope volume by partitioning the cube
outside ties into equal-measure ordered chambers. It supplies the H-input
instead of assuming Stanley's volume formula or the vertex description.

Together with Samuel Dittmer, Counting Linear Extensions and Contingency
Tables, Theorem 1.1.2 (https://www.math.ucla.edu/~pak/papers/Dittmer-thesis.pdf),
the explicit construction gives parity-P hardness on promised inputs.
The Lean theorems below verify the geometric reduction, bounds on its encoding,
and the oracle equivalence. The cited complexity completeness theorem is external.
See also R. P. Stanley, Two poset polytopes, Cor. 4.2
(https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf).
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
open Set MeasureTheory OMA.S_mo_332490
namespace OrderPolytope

variable {m : ℕ} {R : Fin (m+2)→Fin (m+2)→Prop} [DecidableRel R]

lemma carrier_nonempty : (carrier (polyInput m R)).Nonempty := by
  refine ⟨0,carrier_iff.mpr ⟨fun _ => le_rfl,fun i => ?_,fun _ _ _ => le_rfl⟩⟩
  exact Nat.cast_nonneg _

lemma carrier_compact : IsCompact (carrier (polyInput m R)) := by
  let c : Vec ((m+2)+m) := fun i => cap m i
  let H := {x : Vec ((m+2)+m) | ∀ i j, R i j → x (Fin.castAdd m i) ≤ x (Fin.castAdd m j)}
  have closed : IsClosed H := by
    dsimp only [H]
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ : R i j =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  have eq : (carrier (polyInput m R) : Set (Vec ((m+2)+m))) = Icc 0 c ∩ H := by
    refine Set.ext fun (x : Vec ((m+2)+m)) => (carrier_iff (R:=R) (x:=x)).trans ?_
    exact and_assoc.symm
  have hc : IsCompact (Icc 0 c ∩ H) := (isCompact_Icc (α:=Vec ((m+2)+m))).inter_right closed
  exact eq.symm ▸ hc

lemma vertex_endpoints {x : Vec ((m+2)+m)} (hx : x ∈ (carrier (polyInput m R)).extremePoints ℝ) :
    ∀ i, x i = 0 ∨ x i = (cap m i : ℝ) := by
  have ex := mem_extremePoints_iff_left.mp hx
  obtain ⟨lo,hi,ordered⟩ := carrier_iff.mp ex.1
  let c (i : Fin ((m+2)+m)) : ℝ := cap m i
  let y : Vec ((m+2)+m) := fun i => min (2*x i) (c i)
  let z : Vec ((m+2)+m) := fun i => max (2*x i-c i) 0
  have hy : y ∈ carrier (polyInput m R) := by
    apply carrier_iff.mpr
    refine ⟨fun i => le_min (by linarith [lo i]) (Nat.cast_nonneg _), fun i => min_le_right .., ?_⟩
    intro i j h
    dsimp [y,c];simp only [cap_left,Nat.cast_one]
    exact min_le_min (by linarith [ordered i j h]) le_rfl
  have hz : z ∈ carrier (polyInput m R) := by
    apply carrier_iff.mpr
    refine ⟨fun i => le_max_right ..,fun i => max_le (by dsimp [c];linarith [hi i]) (Nat.cast_nonneg _),?_⟩
    intro i j h
    dsimp [z,c];simp only [cap_left,Nat.cast_one]
    exact max_le_max (by linarith [ordered i j h]) le_rfl
  have avg : x ∈ openSegment ℝ y z := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    change (1/2:ℝ)*min (2*x i) (c i) + (1/2:ℝ)*max (2*x i-c i) 0 = x i
    rcases le_total (2*x i) (c i) with h|h
    · rw [min_eq_left h,max_eq_right (by linarith)];ring
    · rw [min_eq_right h,max_eq_left (by linarith)];ring
  have e := ex.2 y hy z hz avg
  intro i
  have v := congrFun e i
  change min (2*x i) (c i) = x i at v
  rcases min_choice (2*x i) (c i) with h|h
  · left;linarith
  · right;exact v.symm.trans h

lemma input_promised : promised (polyInput m R) := by
  refine ⟨carrier_nonempty,carrier_compact,fun x hx i => ?_⟩
  rcases vertex_endpoints hx i with h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨(cap m i:ℤ),by simpa using h⟩

end OrderPolytope
end

section
open Set MeasureTheory OMA.S_mo_332490
namespace OrderPolytope

noncomputable def split (m : ℕ) : Vec ((m+2)+m) ≃ᵐ Vec (m+2) × Vec m :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+2) ⊕ Fin m => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

lemma split_preserves (m : ℕ) : MeasurePreserving (split m) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (m+2) ⊕ Fin m => ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ finSumFinEquiv.symm)

lemma split_left (m : ℕ) (x : Vec ((m+2)+m)) (i : Fin (m+2)) :
    (split m x).1 i = x (Fin.castAdd m i) := by
  change Equiv.piCongrLeft (fun _ : Fin (m+2) ⊕ Fin m => ℝ) finSumFinEquiv.symm x (.inl i) = _
  simpa using Equiv.piCongrLeft_apply_apply (P:=fun _ : Fin (m+2) ⊕ Fin m => ℝ) finSumFinEquiv.symm x (finSumFinEquiv (.inl i))

lemma split_right (m : ℕ) (x : Vec ((m+2)+m)) (j : Fin m) :
    (split m x).2 j = x (Fin.natAdd (m+2) j) := by
  change Equiv.piCongrLeft (fun _ : Fin (m+2) ⊕ Fin m => ℝ) finSumFinEquiv.symm x (.inr j) = _
  simpa using Equiv.piCongrLeft_apply_apply (P:=fun _ : Fin (m+2) ⊕ Fin m => ℝ) finSumFinEquiv.symm x (finSumFinEquiv (.inr j))

def box (m : ℕ) : Set (Vec m) := Icc 0 fun j => (j.val:ℝ)+3

lemma split_carrier (m : ℕ) (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    (split m) ⁻¹' (region R ×ˢ box m) = (carrier (polyInput m R) : Set (Vec ((m+2)+m))) := by
  refine Set.ext fun (x : Vec ((m+2)+m)) => ?_
  apply Iff.trans _ (carrier_iff (R:=R) (x:=x)).symm
  change (((∀ i,0≤(split m x).1 i) ∧ (∀ i,(split m x).1 i ≤ 1)) ∧
    (∀ i j, R i j → (split m x).1 i ≤ (split m x).1 j)) ∧
    ((∀ j,0≤(split m x).2 j) ∧ (∀ j,(split m x).2 j ≤ (j.val:ℝ)+3)) ↔ _
  simp only [split_left,split_right]
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,cmp⟩,bl,bh⟩
    refine ⟨Fin.addCases lo bl,Fin.addCases ?_ ?_,cmp⟩
    · simpa only [cap_left,Nat.cast_one] using hi
    · simpa only [cap_right,Nat.cast_add,Nat.cast_ofNat] using bh
  · rintro ⟨lo,hi,cmp⟩
    exact ⟨⟨⟨fun i => lo _,fun i => by simpa only [cap_left,Nat.cast_one] using hi (Fin.castAdd m i)⟩,cmp⟩,
      fun i => lo _,fun j => by simpa only [cap_right,Nat.cast_add,Nat.cast_ofNat] using hi (Fin.natAdd (m+2) j)⟩

lemma box_volume (m : ℕ) : volume.real (box m) = ((m+2).factorial:ℝ)/2 := by
  change (volume (Icc (0:Vec m) (fun j => (j.val:ℝ)+3))).toReal = _
  rw [Real.volume_Icc_pi_toReal (by intro j;change 0≤(j.val:ℝ)+3;positivity)]
  simp only [Pi.zero_apply,sub_zero]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Fin.prod_univ_castSucc,show (m+1+2).factorial = (m+2+1)*(m+2).factorial by rw [←Nat.factorial_succ],Nat.cast_mul]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    push_cast;ring

lemma input_volume (m : ℕ) (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    volume.real (carrier (polyInput m R)) = (extensions R:ℝ)/2 := by
  have bmeas : MeasurableSet (box m) := measurableSet_Icc
  have he := (split_preserves m).measure_preimage ((region_closed R).measurableSet.prod bmeas).nullMeasurableSet
  rw [split_carrier] at he
  have re := congrArg ENNReal.toReal he
  change volume.real (carrier (polyInput m R)) = volume.real (region R ×ˢ box m) at re
  rw [re]
  change (volume.prod volume).real (region R ×ˢ box m) = _
  rw [measureReal_prod_prod,region_volume,box_volume]
  field_simp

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
open MeasureTheory OMA.S_mo_332490
namespace OrderPolytope

lemma integer_volume_iff {m : ℕ} (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    integerVolume (polyInput m R) ↔ Even (extensions R) := by
  unfold integerVolume
  rw [input_volume]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    exact_mod_cast (show (extensions R:ℝ) = (n:ℝ)+n by linarith)
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [hn];push_cast;ring

/-- The reduction gives the complete inequality list, the vertex promise, the
volume, the parity test and a polynomial bound for the actual binary encoding. -/
theorem reduction (m : ℕ) (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    let P := polyInput m R
    let d := m+2
    let D := d+m
    let q := 2*D+d^2
    promised P ∧ P.dim=D ∧ P.rows.length=q ∧
    (∀ r ∈ P.rows, (∀ i, (r.1 i).natAbs ≤ 1) ∧ r.2.natAbs ≤ d) ∧
    (encode P).length ≤ (2*D+1)+(2*q+1)+q*(4*D+2*d+2) ∧
    volume.real (carrier P) = (extensions R:ℝ)/2 ∧
    (integerVolume P ↔ Even (extensions R)) :=
  ⟨input_promised,rfl,row_count m R,rows_small m R,code_length m R,input_volume m R,integer_volume_iff R⟩

/-- Any correct oracle on promised H-inputs thereby decides linear-extension parity. -/
theorem oracle_parity (oracle : HInput → Bool) (ho : ∀ P, promised P → (oracle P ↔ integerVolume P))
    {m : ℕ} (R : Fin (m+2)→Fin (m+2)→Prop) [DecidableRel R] :
    oracle (polyInput m R) ↔ Even (extensions R) :=
  (ho _ input_promised).trans (integer_volume_iff R)

end OrderPolytope
end

#print axioms OrderPolytope.reduction
#print axioms OrderPolytope.oracle_parity
