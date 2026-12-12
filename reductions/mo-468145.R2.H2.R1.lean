import OMAReductions.R_mo_468145_R2

/-!
# Two centralizers and a commutator intersection for the Manin count

Alexander Chervov asked the original counting question in MathOverflow 468145,
formalized by wtho704. This reduction refines the linear fibers of AndrewG179
and Kishan Bagaria in R1 and R2. The statements below apply in every characteristic.

At a fixed pair (A,B), put z = |Z(A,B)| and r = |[A,Z(B)] ∩ [Z(A),B]|.
There are exactly r z² completions. The baseline for r is 1 on commuting
pairs and q otherwise. Evaluation at each projective direction restricts
where the excess can occur.

One part of this excess has a closed formula. If B = aA + bI + uvᵀ with
v nonzero and u cyclic for A, or if A = bI + uvᵀ with u cyclic for B and
v nonzero, there are q^(n+1) completions and z = q. For n ≥ 3 the number
of these pairs is q(q+1) |GL_n(K)| q^n (1 + q + ⋯ + q^(n-1)).

A direct calculation for n = 2 recovers the formula recorded by wtho704,
q^7 (q^4 + 2 q^3 - q - 1). Three polynomiality questions remain for n ≥ 4,
one for the weighted baseline and two for the remaining commuting and
noncommuting corrections.
-/

namespace OMA.R_mo_468145_R2_H2_R1
open OMA.S_mo_468145 Classical Matrix

section Counting

/-- Translate each nonempty fiber to the kernel. -/
theorem count_by_translation {S T : Type} [Finite S] [Finite T]
    (f : S → T) (Z : Type) [Finite Z]
    (e : ∀ t : T, Nonempty ({s : S // f s = t} ≃ Z)) :
    Nat.card S = Nat.card T * Nat.card Z := by
  classical
  let := Fintype.ofFinite T
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [fun t => Nat.card_congr (Classical.choice (e t)), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {R : Type} [Ring R]

/-- The image of the cross commutator is exactly
[A,Z(B)] ∩ [Z(A),B]. Each value occurs with multiplicity |Z(A,B)|². -/
theorem fiber_card [Finite R] (A B : R) :
    Nat.card {p : R × R // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
      A*p.2-p.2*A=p.1*B-B*p.1} =
    Nat.card {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D : R, B*D=D*B ∧ A*D-D*A=E)} *
    Nat.card {T : R // A*T=T*A ∧ B*T=T*B} ^ 2 := by
  let S := {p : R × R // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧ A*p.2-p.2*A=p.1*B-B*p.1}
  let U := {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
    (∃ D : R, B*D=D*B ∧ A*D-D*A=E)}
  let Z := {T : R // A*T=T*A ∧ B*T=T*B}
  let f (p : S) : U := ⟨p.val.1 * B - B * p.val.1,
    ⟨p.val.1, p.property.1, rfl⟩, ⟨p.val.2, p.property.2⟩⟩
  rw [sq, ← Nat.card_prod]
  apply count_by_translation f
  rintro ⟨E,⟨C,hC,eC⟩,⟨D,hD,eD⟩⟩
  refine ⟨{
    toFun := fun p =>
      (⟨p.val.val.1-C, ?_⟩, ⟨p.val.val.2-D, ?_⟩)
    invFun := fun z => ⟨⟨(z.1.val+C, z.2.val+D), ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · obtain ⟨⟨⟨u,v⟩, hu,hv,h⟩, he⟩ := p
    change A*(u-C)=(u-C)*A ∧ B*(u-C)=(u-C)*B
    have he' : u*B-B*u=E := congrArg Subtype.val he
    refine ⟨by rw [mul_sub,sub_mul,hu,hC], ?_⟩
    symm
    apply sub_eq_zero.mp
    rw [mul_sub,sub_mul,sub_sub_sub_comm,he',eC,sub_self]
  · obtain ⟨⟨⟨u,v⟩, hu,hv,h⟩, he⟩ := p
    have he' : u*B-B*u=E := congrArg Subtype.val he
    have hv' : A*v-v*A=E := h.trans he'
    change A*(v-D)=(v-D)*A ∧ B*(v-D)=(v-D)*B
    refine ⟨?_, by rw [mul_sub,sub_mul,hv,hD]⟩
    apply sub_eq_zero.mp
    rw [mul_sub,sub_mul,sub_sub_sub_comm,hv',eD,sub_self]
  · obtain ⟨⟨u,hu,gu⟩, ⟨v,hv,gv⟩⟩ := z
    change A*(u+C)=(u+C)*A ∧ B*(v+D)=(v+D)*B ∧
      A*(v+D)-(v+D)*A=(u+C)*B-B*(u+C)
    exact ⟨by rw [mul_add,add_mul,hu,hC], by rw [mul_add,add_mul,gv,hD],
      by rw [mul_add,add_mul,add_mul,mul_add,gu,hv]; grind⟩
  · apply Subtype.ext
    change (z.1.val+C)*B-B*(z.1.val+C)=E
    rw [add_mul,mul_add,z.1.property.2,add_sub_add_left_eq_sub,eC]
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
  · intro z
    exact Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) (Subtype.ext (add_sub_cancel_right _ _))

end Counting

section Pencil

variable {K R : Type} [Field K] [Ring R] [Algebra K R]

/-- Evaluating the pencil at a projective direction. Each off-diagonal
commutator recovers the same value E up to a scalar. -/
theorem eval_pencil {A B C D E : R} (a : A*C=C*A) (b : B*D=D*B)
    (h : C*B-B*C=E) (g : A*D-D*A=E) (t s : K) :
    let P := t • A + s • B
    let Q := t • C + s • D
    P*Q=Q*P ∧ Q*B-B*Q=t • E ∧ A*Q-Q*A=s • E ∧
      P*D-D*P=t • E ∧ C*P-P*C=s • E := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have step : A*D + B*C = C*B + D*A := sub_eq_sub_iff_add_eq_add.mp (g.trans h.symm)
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,a,b,smul_add,smul_comm s t]
    have st := congrArg (fun X => t • s • X) step
    simp only [smul_add] at st
    grind only
  · simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,b]
    rw [add_sub_add_right_eq_sub, ← smul_sub, h]
  · simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,a]
    rw [add_sub_add_left_eq_sub, ← smul_sub, g]
  · simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,b]
    rw [add_sub_add_right_eq_sub, ← smul_sub, g]
  · simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,a]
    rw [add_sub_add_left_eq_sub, ← smul_sub, h]

/-- A commuting pair contributes a nonzero correction only if each direction
P admits a nonzero commutator inside its own centralizer which also equals [P,W].
In particular no such direction has commutative centralizer. -/
theorem exceptional_pencil {A B E : R} (hab : A*B=B*A)
    (h : (∃ C, A*C=C*A ∧ C*B-B*C=E) ∧ (∃ D, B*D=D*B ∧ A*D-D*A=E))
    (he : E ≠ 0) (t s : K) (hts : t ≠ 0 ∨ s ≠ 0) :
    let P := t • A + s • B
    ∃ U V W : R, P*U=U*P ∧ P*V=V*P ∧ U*V-V*U=P*W-W*P ∧ U*V ≠ V*U := by
  obtain ⟨⟨C,a,h⟩,⟨D,b,g⟩⟩ := h
  obtain ⟨com,e₁,e₂,e₃,e₄⟩ := eval_pencil a b h g t s
  let Q := t • C + s • D
  rcases hts with ht|hs
  · exact ⟨Q, B, D, com, by simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hab],
      e₁.trans e₃.symm, fun eq => smul_ne_zero ht he (e₁.symm.trans (sub_eq_zero.mpr eq))⟩
  · refine ⟨Q, A, C, com, by simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hab],
      ?_, fun eq => smul_ne_zero hs he (e₂.symm.trans (sub_eq_zero.mpr eq.symm))⟩
    simpa only [neg_sub] using congrArg Neg.neg (e₂.trans e₄.symm)

/-- Evaluation gives a universal upper bound on the completion count.
Equivalently, |Z(A,B)| times the commutator intersection size is bounded
by the centralizer size at every nonzero coefficient direction. -/
theorem direction_bound [Finite R] (A B : R) (t s : K) (hts : t ≠ 0 ∨ s ≠ 0) :
    Nat.card {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D : R, B*D=D*B ∧ A*D-D*A=E)} *
    Nat.card {T : R // A*T=T*A ∧ B*T=T*B} ≤
    Nat.card {Y : R // (t • A+s • B)*Y=Y*(t • A+s • B)} := by
  let U := {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
    (∃ D : R, B*D=D*B ∧ A*D-D*A=E)}
  let Z := {T : R // A*T=T*A ∧ B*T=T*B}
  let P := t • A + s • B
  have lift (e : U) : ∃ Q : R, P*Q=Q*P ∧ Q*B-B*Q=t • e.val ∧ A*Q-Q*A=s • e.val := by
    obtain ⟨⟨C,a,h⟩,⟨D,b,g⟩⟩ := e.property
    obtain ⟨com,e₁,e₂,_⟩ := eval_pencil a b h g t s
    exact ⟨_,com,e₁,e₂⟩
  choose Q com first second using lift
  let f (x : U × Z) : {Y : R // P*Y=Y*P} :=
    ⟨Q x.1+x.2.val, by
      rw [mul_add,add_mul _ _ P,com]
      simp only [P,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,x.2.property.1,x.2.property.2]⟩
  have tval (x : U × Z) : (f x).val*B-B*(f x).val=t • x.1.val := by
    dsimp [f]
    rw [add_mul,mul_add,x.2.property.2,add_sub_add_right_eq_sub,first]
  have sval (x : U × Z) : A*(f x).val-(f x).val*A=s • x.1.val := by
    dsimp [f]
    rw [add_mul,mul_add,x.2.property.1,add_sub_add_right_eq_sub,second]
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro x y h
  have eq : x.1 = y.1 := by
    apply Subtype.ext
    rcases hts with ht|hs
    · apply smul_right_injective R ht
      exact (tval x).symm.trans (by rw [h,tval])
    · apply smul_right_injective R hs
      exact (sval x).symm.trans (by rw [h,sval])
  have q : Q x.1 + x.2.val = Q y.1 + y.2.val := congrArg Subtype.val h
  rw [eq] at q
  exact Prod.ext eq (Subtype.ext (add_left_cancel q))

end Pencil

section Cyclic

variable {K : Type} [Field K] {n : ℕ}
variable {A : Matrix (Fin n) (Fin n) K} {u v : Fin n → K}

/-- Comparing a single nonzero column of a rank-one matrix. -/
theorem col_factor {w z : Fin n → K}
    (h : vecMulVec w v = vecMulVec u z) (hv : v ≠ 0) :
    ∃ c : K, w = c • u := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  refine ⟨z j / v j, ?_⟩
  funext i
  change w i = z j / v j * u i
  rw [div_mul_eq_mul_div, eq_div_iff hj, mul_comm (z j)]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h

/-- A commuting operator acts by a scalar on the image line. -/
theorem rank_one_scalar {D : Matrix (Fin n) (Fin n) K}
    (h : vecMulVec u v * D = D * vecMulVec u v) :
    ∃ c : K, D * vecMulVec u v = c • vecMulVec u v := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp⟩
  have g := h.symm
  rw [mul_vecMulVec, vecMulVec_mul] at g
  obtain ⟨c,hc⟩ := col_factor g hv
  exact ⟨c, by rw [mul_vecMulVec,hc,smul_vecMulVec]⟩

/-- In multiplying a lifting pencil by A+tB, first normalize its second
coefficient D so BD=DB=0. Then the quadratic term vanishes. -/
theorem power_lift (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (j : ℕ) :
    let B := vecMulVec u v
    ∃ D, B*D=D*B ∧ A*D-D*A=A^j*B-B*A^j := by
  let B := vecMulVec u v
  change ∃ D, B*D=D*B ∧ A*D-D*A=A^j*B-B*A^j
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨D,hD,g⟩ := ih
    obtain ⟨c,hc⟩ := rank_one_scalar hD
    let T := D - c • (1 : Matrix (Fin n) (Fin n) K)
    have tb : T * B = 0 := by
      change (D - c • 1) * B = 0
      rw [sub_mul,smul_mul_assoc,one_mul,hc,sub_self]
    have bt : B * T = 0 := by
      change B * (D - c • 1) = 0
      rw [mul_sub,mul_smul_comm,mul_one,hD,hc,sub_self]
    have st : A*T - T*A = A^j*B-B*A^j := by
      dsimp only [T]
      rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_sub_sub_cancel_right,g]
    have aj : A * A^j = A^j * A := (Commute.refl A).pow_right j
    refine ⟨A*T+B*A^j,?_,?_⟩
    · calc
        B * (A*T+B*A^j) = B * (T*A+A^j*B) := by
          congr 1
          simpa only [add_comm (T*A)] using sub_eq_sub_iff_add_eq_add.mp st
        _ = (A*T+B*A^j)*B := by
          rw [mul_add,← mul_assoc,bt,zero_mul,zero_add,add_mul,mul_assoc A T,tb,mul_zero,
            zero_add,mul_assoc B]
    · calc
        A*(A*T+B*A^j) - (A*T+B*A^j)*A =
            A*(A*T-T*A) + A*(B*A^j) - B*(A^j*A) := by noncomm_ring
        _ = _ := by rw [st,← aj,pow_succ']; noncomm_ring

/-- Evaluation on a cyclic vector distinguishes commuting operators. -/
theorem centralizer_ext
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u))
    {C D : Matrix (Fin n) (Fin n) K} (hC : A*C=C*A) (hD : A*D=D*A)
    (he : C *ᵥ u = D *ᵥ u) : C = D := by
  apply Matrix.toLin'.injective
  apply (basisOfPiSpaceOfLinearIndependent hu).ext
  intro i
  rw [coe_basisOfPiSpaceOfLinearIndependent, toLin'_apply, toLin'_apply]
  change C *ᵥ A^i.val *ᵥ u = D *ᵥ A^i.val *ᵥ u
  have a : Commute C A := hC.symm
  have b : Commute D A := hD.symm
  rw [mulVec_mulVec,mulVec_mulVec,(a.pow_right _).eq,(b.pow_right _).eq,
    ← mulVec_mulVec, ← mulVec_mulVec,he]

/-- All cyclic-vector values occur for the first block of a completion. -/
theorem cyclic_lift (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u))
    (v x : Fin n → K) :
    let B := vecMulVec u v
    ∃ C D, A*C=C*A ∧ B*D=D*B ∧ A*D-D*A=C*B-B*C ∧ C *ᵥ u=x := by
  let B := vecMulVec u v
  let b := basisOfPiSpaceOfLinearIndependent hu
  let f (i : Fin n) := b.repr x i
  have lifts (i : Fin n) : ∃ D, B*D=D*B ∧ A*D-D*A=A^i.val*B-B*A^i.val :=
    power_lift A u v i.val
  choose D comm eq using lifts
  refine ⟨∑ i, f i • A^i.val, ∑ i, f i • D i, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm,smul_mul_assoc,((Commute.refl A).pow_right _).eq]
  · rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,smul_mul_assoc,comm]
  · simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,
        ← smul_sub,eq]
  · have e := b.sum_repr x
    dsimp only [b] at e
    rw [coe_basisOfPiSpaceOfLinearIndependent] at e
    simpa only [sum_mulVec,smul_mulVec] using e

theorem cyclic_ne_zero (hn : 0 < n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) : u ≠ 0 := by
  simpa using hu.ne_zero ⟨0,hn⟩

theorem cyclic_noncomm (hn : 2 ≤ n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) (hv : v ≠ 0) :
    A * vecMulVec u v ≠ vecMulVec u v * A := by
  intro h
  rw [mul_vecMulVec,vecMulVec_mul] at h
  obtain ⟨c,hc⟩ := col_factor h hv
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨0, by omega⟩
  have e : (1:K) • (A^i.val *ᵥ u) = c • (A^j.val *ᵥ u) := by simpa [i,j] using hc
  have eq : i = j := hu.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero e
  exact (one_ne_zero : (1:ℕ) ≠ 0) (congrArg Fin.val eq)

/-- For a cyclic image vector the simultaneous centralizer is scalar. -/
theorem cyclic_common_card [Fintype K] (hn : 0 < n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) (hv : v ≠ 0) :
    let B := vecMulVec u v
    Nat.card {T : Matrix (Fin n) (Fin n) K // A*T=T*A ∧ B*T=T*B} = Fintype.card K := by
  let B := vecMulVec u v
  let Z := {T : Matrix (Fin n) (Fin n) K // A*T=T*A ∧ B*T=T*B}
  let f : K → Z := fun c => ⟨c • 1, by simp⟩
  have inj : Function.Injective f := by
    intro c d h
    apply smul_left_injective K (cyclic_ne_zero hn hu)
    have he : (c • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ u = (d • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ u :=
      congrArg (fun T : Z => T.val *ᵥ u) h
    simpa only [smul_mulVec,one_mulVec] using he
  have sur : Function.Surjective f := by
    rintro ⟨T,a,b⟩
    change vecMulVec u v * T = T * vecMulVec u v at b
    rw [mul_vecMulVec,vecMulVec_mul] at b
    obtain ⟨c,hc⟩ := col_factor b.symm hv
    refine ⟨c,Subtype.ext ?_⟩
    apply centralizer_ext hu (f c).property.1 a
    change (c • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ u = _
    rw [smul_mulVec,one_mulVec,hc]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm).trans Nat.card_eq_fintype_card

/-- With a rank-one B whose image generates a cyclic basis for A,
the completion count is exactly q^(n+1). -/
theorem cyclic_fiber_card [Fintype K] (hn : 0 < n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) (hv : v ≠ 0) :
    let B := vecMulVec u v
    let M := Matrix (Fin n) (Fin n) K
    Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
      A*p.2-p.2*A=p.1*B-B*p.1} = Fintype.card K ^ (n + 1) := by
  let B := vecMulVec u v
  let M := Matrix (Fin n) (Fin n) K
  let S := {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧ A*p.2-p.2*A=p.1*B-B*p.1}
  let Z := {T : M // A*T=T*A ∧ B*T=T*B}
  let f (p : S) := p.val.1 *ᵥ u
  have e (x : Fin n → K) : Nonempty ({s : S // f s = x} ≃ Z) := by
    obtain ⟨C,D,a,b,g,hx⟩ := cyclic_lift hu v x
    have fixed (y : {s : S // f s = x}) : y.val.val.1 = C :=
      centralizer_ext hu y.val.property.1 a (y.property.trans hx.symm)
    refine ⟨{
      toFun := fun y => ⟨y.val.val.2-D, ?_⟩
      invFun := fun z => ⟨⟨(C,z.val+D), ?_⟩,hx⟩
      left_inv := ?_
      right_inv := ?_ }⟩
    · have eq := y.val.property.2.2
      rw [fixed y] at eq
      exact ⟨by apply sub_eq_zero.mp; rw [mul_sub,sub_mul,sub_sub_sub_comm,eq,g,sub_self],
        by rw [mul_sub,sub_mul,y.val.property.2.1,b]⟩
    · exact ⟨a,by change B*(z.val+D)=(z.val+D)*B; rw [mul_add,add_mul,z.property.2,b],
        by change A*(z.val+D)-(z.val+D)*A=C*B-B*C
           rw [mul_add,add_mul,z.property.1,add_sub_add_left_eq_sub,g]⟩
    · intro y
      exact Subtype.ext (Subtype.ext (Prod.ext (fixed y).symm (sub_add_cancel _ _)))
    · intro z
      exact Subtype.ext (add_sub_cancel_right _ _)
  have eq := count_by_translation f Z e
  rw [cyclic_common_card hn hu hv,Nat.card_eq_fintype_card (α := Fin n → K),
    Fintype.card_fun,Fintype.card_fin,
    ← pow_succ] at eq
  exact eq

end Cyclic

section Frames

variable (n : ℕ) (K : Type) [Field K] [Fintype K]

/-- An ordered cyclic pair (A,u) is specified by an arbitrary basis
(u,Au,...,A^(n-1)u) and an arbitrary vector A^n u. -/
theorem cyclic_pair_count (hn : 0 < n) :
    Nat.card {p : Matrix (Fin n) (Fin n) K × (Fin n → K) //
      LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ p.2)} =
    (∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.val)) * Fintype.card K ^ n := by
  let M := Matrix (Fin n) (Fin n) K
  let V := Fin n → K
  let S := {p : M × V // LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ p.2)}
  let T := {b : Fin n → V // LinearIndependent K b}
  let f (p : S) : T × V :=
    (⟨fun i => p.val.1^i.val *ᵥ p.val.2, p.property⟩, p.val.1^n *ᵥ p.val.2)
  have inj : Function.Injective f := by
    rintro ⟨⟨A,u⟩,hu⟩ ⟨⟨B,v⟩,hv⟩ h
    have base : (fun i : Fin n => A^i.val *ᵥ u) = fun i : Fin n => B^i.val *ᵥ v :=
      congrArg (fun p : T × V => p.1.val) h
    have top : A^n *ᵥ u = B^n *ᵥ v := congrArg Prod.snd h
    have all (k : ℕ) (hk : k ≤ n) : A^k *ᵥ u = B^k *ᵥ v := by
      rcases hk.eq_or_lt with rfl|hlt
      · exact top
      · exact congrFun base ⟨k,hlt⟩
    have uv : u = v := by simpa using all 0 (Nat.zero_le n)
    apply Subtype.ext
    refine Prod.ext ?_ uv
    change A = B
    apply Matrix.toLin'.injective
    apply (basisOfPiSpaceOfLinearIndependent hu).ext
    intro i
    rw [coe_basisOfPiSpaceOfLinearIndependent, toLin'_apply, toLin'_apply]
    change A *ᵥ A^i.val *ᵥ u = B *ᵥ A^i.val *ᵥ u
    conv_rhs => rw [all i.val i.isLt.le]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_succ', ← pow_succ', all _ i.isLt]
  have sur : Function.Surjective f := by
    rintro ⟨⟨b,hb⟩,w⟩
    let e := basisOfPiSpaceOfLinearIndependent hb
    let seq (k : ℕ) : V := if h : k < n then b ⟨k,h⟩ else w
    let A : M := LinearMap.toMatrix' (e.constr K (fun i => seq (i.val+1)))
    let u := seq 0
    have gen (k : ℕ) (hk : k ≤ n) : A^k *ᵥ u = seq k := by
      induction k with
      | zero => simp [u]
      | succ k ih =>
        have next : k < n := hk
        have iden : seq k = e ⟨k,next⟩ := by
          simp only [seq,dif_pos next,e,coe_basisOfPiSpaceOfLinearIndependent]
        rw [pow_succ',← mulVec_mulVec,ih (by omega),iden]
        exact (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis K _ ⟨k,next⟩)
    have eq : (fun i : Fin n => A^i.val *ᵥ u) = b := by
      funext i
      rw [gen _ i.isLt.le]
      simp [seq]
    have cyclic : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u) := eq.symm ▸ hb
    refine ⟨⟨(A,u),cyclic⟩, Prod.ext (Subtype.ext eq) ?_⟩
    change A^n *ᵥ u = w
    rw [gen n le_rfl]
    simp [seq]
  have ct : Nat.card T = ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.val) :=
    (Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := K) n).symm).trans
      (Matrix.card_GL_field n)
  have cv : Nat.card V = Fintype.card K ^ n := by
    simp only [V,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans
    ((Nat.card_prod T V).trans (congrArg₂ (· * ·) ct cv))

end Frames

section Incidences

variable {n : ℕ} {K : Type} [Field K]

/-- Factorizations of the same nonzero outer product differ only by a unit. -/
theorem unique_factor {u v w z : Fin n → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hz : z ≠ 0) (h : vecMulVec w z = vecMulVec u v) :
    ∃ c : Kˣ, w = (c : K) • u ∧ z = (↑c⁻¹ : K) • v := by
  obtain ⟨a,ha⟩ := col_factor h hz
  have an : a ≠ 0 := fun ae => hw (by rw [ha,ae,zero_smul])
  let c := Units.mk0 a an
  refine ⟨c,ha,?_⟩
  rw [ha,smul_vecMulVec,← vecMulVec_smul] at h
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  have eq : (c : K) • z = v := by
    funext j
    apply mul_left_cancel₀ hi
    exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h
  rw [← eq,smul_smul,Units.inv_mul,one_smul]

/-- Count the initial pairs without marking a factorization of B.
There are q−1 factorizations for each pair. -/
theorem marked_pair_count (n : ℕ) (K : Type) [Field K] [Fintype K] (hn : 0 < n) :
    let M := Matrix (Fin n) (Fin n) K
    let q := Fintype.card K
    Nat.card {p : M × M // ∃ u v : Fin n → K, v ≠ 0 ∧ p.2 = vecMulVec u v ∧
      LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ u)} * (q-1) =
    (∏ i : Fin n, (q^n-q^i.val)) * q^n * (q^n-1) := by
  let M := Matrix (Fin n) (Fin n) K
  let V := Fin n → K
  let S := {p : M × V // LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ p.2)}
  let N := {v : V // v ≠ 0}
  let T := {p : M × M // ∃ u v : V, v ≠ 0 ∧ p.2 = vecMulVec u v ∧
    LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ u)}
  let f (x : S × N) : T :=
    ⟨(x.1.val.1, vecMulVec x.1.val.2 x.2.val), x.1.val.2,x.2.val,x.2.property,rfl,x.1.property⟩
  have e (p : T) : Nonempty ({x : S × N // f x = p} ≃ Kˣ) := by
    obtain ⟨⟨A,B⟩,u,v,hv,hB,hu⟩ := p
    change B=vecMulVec u v at hB
    subst B
    let p : T := ⟨(A,vecMulVec u v),u,v,hv,rfl,hu⟩
    have un : u ≠ 0 := cyclic_ne_zero hn hu
    have cyc (c : Kˣ) : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ ((c : K) • u)) := by
      rw [show (fun i : Fin n => A^i.val *ᵥ ((c : K) • u)) =
          (fun i : Fin n => (c : K) • (A^i.val *ᵥ u)) from
        funext fun i => Matrix.mulVec_smul (A^i.val) (c : K) u]
      exact hu.units_smul (fun _ => c)
    let g (c : Kˣ) : {x : S × N // f x = p} :=
      ⟨(⟨(A,(c : K) • u),cyc c⟩,⟨(↑c⁻¹ : K) • v,smul_ne_zero (Units.ne_zero _) hv⟩),
        Subtype.ext (Prod.ext rfl (by
          change vecMulVec ((c : K) • u) ((↑c⁻¹ : K) • v) = vecMulVec u v
          rw [smul_vecMulVec,vecMulVec_smul,smul_smul,Units.mul_inv,one_smul]))⟩
    have gi : Function.Injective g := by
      intro c d h
      apply Units.ext
      apply smul_left_injective K un
      exact congrArg (fun x : {x : S × N // f x = p} => x.val.1.val.2) h
    have gs : Function.Surjective g := by
      rintro ⟨⟨⟨⟨L,w⟩,hw⟩,⟨z,hz⟩⟩,he⟩
      have l : L=A := congrArg (fun x : T => x.val.1) he
      have outer : vecMulVec w z = vecMulVec u v := congrArg (fun x : T => x.val.2) he
      obtain ⟨c,hc,hz'⟩ := unique_factor un (cyclic_ne_zero hn hw) hz outer
      exact ⟨c,Subtype.ext (Prod.ext (Subtype.ext (Prod.ext l.symm hc.symm))
        (Subtype.ext hz'.symm))⟩
    exact ⟨(Equiv.ofBijective g ⟨gi,gs⟩).symm⟩
  have cn : Nat.card N = Fintype.card K ^ n - 1 := by
    change Nat.card {v : V // ¬ v = 0} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    simp only [V,Fintype.card_fun,Fintype.card_fin]
  have eq := count_by_translation f Kˣ e
  rw [Nat.card_prod,cyclic_pair_count n K hn,cn,Nat.card_units,
    Nat.card_eq_fintype_card (α := K)] at eq
  exact eq.symm

/-- The number of pairs with B of rank one and image cyclic for A is
|GL_n| q^n times the number of points of projective (n−1)-space. -/
theorem cyclic_stratum_count (n : ℕ) (K : Type) [Field K] [Fintype K] (hn : 0 < n) :
    let M := Matrix (Fin n) (Fin n) K
    let q : ℚ := Fintype.card K
    (Nat.card {p : M × M // ∃ u v : Fin n → K, v ≠ 0 ∧ p.2 = vecMulVec u v ∧
      LinearIndependent K (fun i : Fin n => p.1^i.val *ᵥ u)} : ℚ) =
    (∏ i : Fin n, (q^n-q^i.val)) * q^n * (∑ j ∈ Finset.range n, q^j) := by
  have eq := congrArg (fun m : ℕ => (m : ℚ)) (marked_pair_count n K hn)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hqn : 1 ≤ Fintype.card K ^ n := Nat.one_le_pow _ _ (by omega)
  have le (i : Fin n) : Fintype.card K^i.val ≤ Fintype.card K^n :=
    Nat.pow_le_pow_right (by omega) i.isLt.le
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_sub hq.le, Nat.cast_sub hqn,
    Nat.cast_sub (le _), Nat.cast_one, Nat.cast_pow] at eq
  have pos : 1 < (Fintype.card K : ℚ) := by exact_mod_cast hq
  apply mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt pos))
  rw [mul_assoc _ (∑ j ∈ Finset.range n, (Fintype.card K : ℚ)^j), geom_sum_mul]
  exact eq

end Incidences

section Projective

variable {K : Type} [Field K] {n : ℕ}
variable {A : Matrix (Fin n) (Fin n) K} {u v w y : Fin n → K}

theorem image_mem (u v w x : Fin n → K) :
    vecMulVec u v *ᵥ x ∈ Submodule.span K ({u,w} : Set (Fin n → K)) := by
  apply Submodule.mem_span_pair.mpr
  refine ⟨v ⬝ᵥ x,0,?_⟩
  rw [vecMulVec_mulVec,zero_smul,add_zero]
  funext i
  exact mul_comm _ _

/-- A plane containing a cyclic vector cannot be invariant in dimension ≥ 3. -/
theorem no_invariant_plane (hn : 3 ≤ n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) (w : Fin n → K) :
    let W := Submodule.span K ({u,w} : Set (Fin n → K))
    ¬ ∀ x ∈ W, A *ᵥ x ∈ W := by
  let W := Submodule.span K ({u,w} : Set (Fin n → K))
  dsimp only
  intro h
  have orbit (k : ℕ) : A^k *ᵥ u ∈ W := by
    induction k with
    | zero =>
      rw [pow_zero,one_mulVec]
      exact Submodule.subset_span (Set.mem_insert _ _)
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec]
      exact h _ ih
  have sub : Submodule.span K (Set.range (fun i : Fin n => A^i.val *ᵥ u)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact orbit i.val
  have low := Submodule.finrank_mono sub
  rw [finrank_span_eq_card hu,Fintype.card_fin] at low
  have upper := finrank_span_le_card (R := K) ({u,w} : Set (Fin n → K))
  rw [Set.toFinset_insert,Set.toFinset_singleton] at upper
  have hi := low.trans (upper.trans (Finset.card_insert_le u {w}))
  rw [Finset.card_singleton] at hi
  omega

/-- Two rank-one directions, even after allowing scalar shifts, would
produce an invariant plane containing the cyclic vector. -/
theorem unique_chart (hn : 3 ≤ n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) {a b c d : K}
    (he : a • A + vecMulVec u v + b • 1 = c • A + vecMulVec w y + d • 1) :
    a = c ∧ b = d := by
  let W := Submodule.span K ({u,w} : Set (Fin n → K))
  have relation (x : Fin n → K) : (a-c) • (A *ᵥ x) + (b-d) • x ∈ W := by
    have eq := congrArg (fun T : Matrix (Fin n) (Fin n) K => T *ᵥ x) he
    simp only [add_mulVec,smul_mulVec,one_mulVec] at eq
    have iden : (a-c) • (A *ᵥ x) + (b-d) • x = vecMulVec w y *ᵥ x - vecMulVec u v *ᵥ x := by
      simp only [sub_smul]
      exact sub_eq_zero.mp (by
        calc
          _ = (a • (A *ᵥ x) + vecMulVec u v *ᵥ x + b • x) -
              (c • (A *ᵥ x) + vecMulVec w y *ᵥ x + d • x) := by abel
          _ = 0 := sub_eq_zero.mpr eq)
    rw [iden]
    apply W.sub_mem _ (image_mem u v w x)
    rw [show W = Submodule.span K ({w,u} : Set (Fin n → K)) by rw [Set.pair_comm]]
    exact image_mem w y u x
  have ac : a=c := by
    by_contra h
    apply no_invariant_plane hn hu w
    intro x hx
    apply (W.smul_mem_iff (sub_ne_zero.mpr h)).mp
    exact (W.add_mem_iff_left (W.smul_mem (b-d) hx)).mp (relation x)
  refine ⟨ac, ?_⟩
  by_contra h
  apply no_invariant_plane hn hu w
  intro x _
  apply (W.smul_mem_iff (sub_ne_zero.mpr h)).mp
  simpa only [ac,sub_self,zero_smul,zero_add] using relation (A *ᵥ x)

/-- The chart at infinity is disjoint from every finite chart. -/
theorem not_scalar_rank_one (hn : 3 ≤ n)
    (hu : LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) (w y : Fin n → K) (s : K) :
    A ≠ vecMulVec w y + s • 1 := by
  intro h
  apply no_invariant_plane hn hu w
  intro x hx
  rw [h,add_mulVec,smul_mulVec,one_mulVec]
  apply Submodule.add_mem _ _ (Submodule.smul_mem _ s hx)
  rw [Set.pair_comm]
  exact image_mem w y u x

end Projective

section Changes

variable {K R : Type} [Field K] [Ring R] [Algebra K R]

theorem shear_mem (a b : K) {A B C D : R}
    (h : A*C=C*A ∧ B*D=D*B ∧ A*D-D*A=C*B-B*C) :
    let U := a • A + B + b • 1
    let V := a • C + D
    A*C=C*A ∧ U*V=V*U ∧ A*V-V*A=C*U-U*C := by
  obtain ⟨ac,bd,hd⟩ := h
  obtain ⟨eq,_,e,_,_⟩ := eval_pencil ac bd rfl hd a (1:K)
  simp only [one_smul] at eq e
  dsimp only
  refine ⟨ac, ?_, ?_⟩
  · rw [add_mul _ (b • (1:R)),mul_add _ _ (b • (1:R)),eq,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one]
  · rw [e,mul_add C _ (b • (1:R)),add_mul _ (b • (1:R)),smul_mul_assoc,
      mul_smul_comm,mul_one,one_mul,add_sub_add_right_eq_sub]
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,ac,add_sub_add_left_eq_sub]

theorem shear_card (A B : R) (a b : K) :
    let U := a • A + B + b • 1
    Nat.card {p : R × R // A*p.1=p.1*A ∧ U*p.2=p.2*U ∧
      A*p.2-p.2*A=p.1*U-U*p.1} =
    Nat.card {p : R × R // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
      A*p.2-p.2*A=p.1*B-B*p.1} := by
  let U := a • A + B + b • 1
  have undo : (-a) • A + U + (-b) • 1 = B := by
    dsimp only [U]
    rw [neg_smul,neg_smul]
    abel
  dsimp only
  symm
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨(p.val.1,a • p.val.1+p.val.2), shear_mem a b p.property⟩
    invFun := fun p => ⟨(p.val.1,(-a) • p.val.1+p.val.2), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := shear_mem (-a) (-b) (A := A) (B := U) p.property
    dsimp only at h
    rw [undo] at h
    exact h
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (by dsimp only; rw [neg_smul,neg_add_cancel_left])
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (by dsimp only; rw [neg_smul,add_neg_cancel_left])

theorem shear_test (A B T : R) (a b : K) (at' : A*T=T*A) :
    (a • A+B+b • 1)*T=T*(a • A+B+b • 1) ↔ B*T=T*B := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,at',mul_one,one_mul,
    add_left_inj,add_right_inj]

theorem shear_common (A B : R) (a b : K) :
    let U := a • A + B + b • 1
    Nat.card {T : R // A*T=T*A ∧ U*T=T*U} =
    Nat.card {T : R // A*T=T*A ∧ B*T=T*B} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro T
  exact and_congr_right fun h => shear_test A B T a b h

theorem swap_card (A B : R) :
    Nat.card {p : R × R // B*p.1=p.1*B ∧ A*p.2=p.2*A ∧
      B*p.2-p.2*B=p.1*A-A*p.1} =
    Nat.card {p : R × R // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
      A*p.2-p.2*A=p.1*B-B*p.1} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodComm _ _) ?_
  rintro ⟨C,D⟩
  constructor
  · rintro ⟨h,g,e⟩
    exact ⟨g,h,by simpa only [Equiv.prodComm_apply,Prod.swap,neg_sub] using congrArg Neg.neg e.symm⟩
  · rintro ⟨h,g,e⟩
    exact ⟨g,h,by simpa only [Equiv.prodComm_apply,Prod.swap,neg_sub] using congrArg Neg.neg e.symm⟩

end Changes

section Orbit

variable {K : Type} [Field K] [Fintype K] {n : ℕ}
variable {A B : Matrix (Fin n) (Fin n) K}

/-- The same completion count holds whenever a rank-one cyclic direction
appears after a scalar translation and a projective change of coefficients. -/
theorem chart_properties (hn : 2 ≤ n)
    (h : (∃ (a b : K) (u v : Fin n → K), v ≠ 0 ∧ B = a • A + vecMulVec u v + b • 1 ∧
      LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) ∨
      (∃ (b : K) (u v : Fin n → K), v ≠ 0 ∧ A = vecMulVec u v + b • 1 ∧
      LinearIndependent K (fun i : Fin n => B^i.val *ᵥ u))) :
    let M := Matrix (Fin n) (Fin n) K
    A*B ≠ B*A ∧ Nat.card {T : M // A*T=T*A ∧ B*T=T*B} = Fintype.card K ∧
      Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
        A*p.2-p.2*A=p.1*B-B*p.1} = Fintype.card K^(n+1) := by
  have pos : 0 < n := by omega
  rcases h with ⟨a,b,u,v,hv,rfl,hu⟩|⟨b,u,v,hv,rfl,hu⟩
  · refine ⟨?_,(shear_common _ _ a b).trans (cyclic_common_card pos hu hv),
      (shear_card _ _ a b).trans (cyclic_fiber_card pos hu hv)⟩
    intro he
    exact cyclic_noncomm hn hu hv ((shear_test A _ A a b rfl).mp he.symm).symm
  · have he := shear_test B (vecMulVec u v) B (0:K) b rfl
    have hz := (shear_common B (vecMulVec u v) (0:K) b).trans (cyclic_common_card pos hu hv)
    have hw := (shear_card B (vecMulVec u v) (0:K) b).trans (cyclic_fiber_card pos hu hv)
    simp only [zero_smul,zero_add] at he hz hw
    refine ⟨fun eq => cyclic_noncomm hn hu hv (he.mp eq).symm, ?_, (swap_card _ _).trans hw⟩
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)) hz
    intro x
    exact and_comm

set_option maxHeartbeats 1500000 in
/-- For n ≥ 3 the q+1 charts and the q scalar translates are disjoint.
The resulting count includes all projective directions over the base field. -/
theorem projective_count (n : ℕ) (K : Type) [Field K] [Fintype K] (hn : 3 ≤ n) :
    let M := Matrix (Fin n) (Fin n) K
    let q : ℚ := Fintype.card K
    let chart (A B : M) := (∃ (a b : K) (u v : Fin n → K), v ≠ 0 ∧
      B = a • A + vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) ∨
      (∃ (b : K) (u v : Fin n → K), v ≠ 0 ∧
      A = vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => B^i.val *ᵥ u))
    (Nat.card {p : M × M // chart p.1 p.2} : ℚ) =
      (q+1)*q*((∏ i : Fin n, (q^n-q^i.val)) * q^n * (∑ j ∈ Finset.range n, q^j)) := by
  let M := Matrix (Fin n) (Fin n) K
  let basic (A B : M) := ∃ u v : Fin n → K, v ≠ 0 ∧ B = vecMulVec u v ∧
    LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)
  let chart (A B : M) := (∃ (a b : K) (u v : Fin n → K), v ≠ 0 ∧
    B = a • A + vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) ∨
    (∃ (b : K) (u v : Fin n → K), v ≠ 0 ∧
    A = vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => B^i.val *ᵥ u))
  let S := {p : M × M // basic p.1 p.2}
  let T := {p : M × M // chart p.1 p.2}
  let g : (Option K × K) × S → M × M
    | ((none,b),p) => (p.val.2 + b • 1,p.val.1)
    | ((some a,b),p) => (p.val.1,a • p.val.1 + p.val.2 + b • 1)
  have hg (x : (Option K × K) × S) : chart (g x).1 (g x).2 := by
    rcases x with ⟨⟨_|a,b⟩,p⟩
    · obtain ⟨u,v,hv,e,hu⟩ := p.property
      exact Or.inr ⟨b,u,v,hv,congrArg (fun y => y+b • 1) e,hu⟩
    · obtain ⟨u,v,hv,e,hu⟩ := p.property
      exact Or.inl ⟨a,b,u,v,hv,congrArg (fun y => a • p.val.1 + y + b • 1) e,hu⟩
  let f (x : (Option K × K) × S) : T := ⟨g x,hg x⟩
  have gi : Function.Injective g := by
    rintro ⟨⟨o,b⟩,⟨⟨A,B⟩,u,v,hv,huv,hu⟩⟩ ⟨⟨p,d⟩,⟨⟨C,D⟩,w,y,hy,hwy,hw⟩⟩ h
    change B = vecMulVec u v at huv
    change D = vecMulVec w y at hwy
    subst B D
    cases o with
    | none =>
      cases p with
      | none =>
        change (vecMulVec u v+b • 1,A)=(vecMulVec w y+d • 1,C) at h
        obtain ⟨e,rfl⟩ := Prod.mk.inj h
        have bd := (unique_chart hn hu (a := 0) (c := 0) (b := b) (d := d)
          (w := w) (y := y) (v := v) (by simpa only [zero_smul,zero_add] using e)).2
        subst d
        exact Prod.ext rfl (Subtype.ext (Prod.ext rfl (add_right_cancel e)))
      | some c =>
        change (vecMulVec u v+b • 1,A)=(C,c • C+vecMulVec w y+d • 1) at h
        exact (not_scalar_rank_one hn hw u v b (congrArg Prod.fst h).symm).elim
    | some a =>
      cases p with
      | none =>
        change (A,a • A+vecMulVec u v+b • 1)=(vecMulVec w y+d • 1,C) at h
        exact (not_scalar_rank_one hn hu w y d (congrArg Prod.fst h)).elim
      | some c =>
        change (A,a • A+vecMulVec u v+b • 1)=(C,c • C+vecMulVec w y+d • 1) at h
        obtain ⟨rfl,e⟩ := Prod.mk.inj h
        obtain ⟨rfl,rfl⟩ := unique_chart hn hu e
        exact Prod.ext rfl (Subtype.ext (Prod.ext rfl (add_left_cancel (add_right_cancel e))))
  have fs : Function.Surjective f := by
    rintro ⟨⟨A,B⟩,h⟩
    change chart A B at h
    rcases h with ⟨a,b,u,v,hv,rfl,hu⟩|⟨b,u,v,hv,rfl,hu⟩
    · exact ⟨((some a,b),⟨(A,vecMulVec u v),u,v,hv,rfl,hu⟩),rfl⟩
    · exact ⟨((none,b),⟨(B,vecMulVec u v),u,v,hv,rfl,hu⟩),rfl⟩
  have fi : Function.Injective f := fun _ _ h => gi (congrArg Subtype.val h)
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩).symm
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := Option K),
    Fintype.card_option,Nat.card_eq_fintype_card (α := K)] at eq
  dsimp only
  rw [eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact congrArg (fun x : ℚ => ((Fintype.card K : ℚ)+1)*Fintype.card K*x)
    (cyclic_stratum_count n K (by omega))

end Orbit

section Split

theorem line_lower_bound {K R : Type} [Field K] [Fintype K] [Ring R]
    [Algebra K R] [Finite R] {A B : R} (h : A * B ≠ B * A) :
    Fintype.card K ≤ Nat.card {E : R //
      (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧ (∃ D : R, B*D=D*B ∧ A*D-D*A=E)} := by
  let U := {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
    (∃ D : R, B*D=D*B ∧ A*D-D*A=E)}
  let f (x : K) : U := ⟨x • (A*B-B*A),
    ⟨x • A, by rw [mul_smul_comm,smul_mul_assoc],
      by rw [mul_smul_comm,smul_mul_assoc,smul_sub]⟩,
    ⟨x • B, by rw [mul_smul_comm,smul_mul_assoc],
      by rw [mul_smul_comm,smul_mul_assoc,smul_sub]⟩⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f fun _ _ eq =>
    smul_left_injective K (sub_ne_zero.mpr h) (congrArg Subtype.val eq)

/-- The commuting correction vanishes when even one projective
direction fails the centralizer test. -/
theorem commuting_collapse {K R : Type} [Field K] [Ring R] [Algebra K R]
    {A B : R} (hab : A*B=B*A)
    (h : ¬ ∀ t s : K, t ≠ 0 ∨ s ≠ 0 →
      let P := t • A + s • B
      ∃ U V W : R, P*U=U*P ∧ P*V=V*P ∧ U*V-V*U=P*W-W*P ∧ U*V ≠ V*U) :
    Nat.card {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D : R, B*D=D*B ∧ A*D-D*A=E)} = 1 := by
  let U := {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
    (∃ D : R, B*D=D*B ∧ A*D-D*A=E)}
  have zero (e : U) : e.val = 0 := by
    by_contra ne
    exact h (exceptional_pencil hab e.property ne)
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext ((zero a).trans (zero b).symm)⟩,
    ⟨⟨0,⟨0,by simp⟩,⟨0,by simp⟩⟩⟩⟩

/-- A noncommuting pencil with more than the obvious line of
commutators forces a strict centralizer jump at every direction. -/
theorem noncommuting_jump {K R : Type} [Field K] [Fintype K] [Ring R] [Algebra K R]
    [Finite R] {A B : R} (hab : A*B ≠ B*A)
    (h : Nat.card {E : R // (∃ C : R, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D : R, B*D=D*B ∧ A*D-D*A=E)} ≠ Fintype.card K)
    (t s : K) (hts : t ≠ 0 ∨ s ≠ 0) :
    Fintype.card K * Nat.card {T : R // A*T=T*A ∧ B*T=T*B} <
      Nat.card {T : R // (t • A+s • B)*T=T*(t • A+s • B)} := by
  have pos : 0 < Nat.card {T : R // A*T=T*A ∧ B*T=T*B} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, by simp⟩⟩, inferInstance⟩
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (line_lower_bound (K := K) hab) (Ne.symm h)) pos)
    (direction_bound A B t s hts)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/mo-468145.R2.lean#L46-L87 (via LTS Wiki)
-- Use the same splitting into initial and final pairs, retaining the actual fibers.
theorem count_fibers (n : ℕ) (K : Type) [Field K] [Fintype K] :
    let M := Matrix (Fin n) (Fin n) K
    (Nat.card {L : Fin 4 → M // ManinRelations L} : ℚ) =
    ∑ X : M × M, (Nat.card {p : M × M // X.1*p.1=p.1*X.1 ∧ X.2*p.2=p.2*X.2 ∧
      X.1*p.2-p.2*X.1=p.1*X.2-X.2*p.1} : ℚ) := by
  let M := Matrix (Fin n) (Fin n) K
  let W (X : M × M) := {p : M × M // X.1*p.1=p.1*X.1 ∧ X.2*p.2=p.2*X.2 ∧
    X.1*p.2-p.2*X.1=p.1*X.2-X.2*p.1}
  let e : {L : Fin 4 → M // ManinRelations L} ≃ (Σ X : M × M, W X) := {
    toFun := fun L => ⟨(L.1 0,L.1 1),⟨(L.1 2,L.1 3),L.2⟩⟩
    invFun := fun p => ⟨![p.1.1,p.1.2,p.2.1.1,p.2.1.2],p.2.2⟩
    left_inv := by intro L; apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨A,B⟩,⟨⟨C,D⟩,h⟩⟩; rfl }
  dsimp only
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]

end Split

section Two
variable {K : Type} [Field K]

theorem scalar_two {A : Matrix (Fin 2) (Fin 2) K} (h : A 0 0 - A 1 1 = 0)
    (s : A 0 1 = 0) (t : A 1 0 = 0) : ∃ b : K, A = b • 1 := by
  refine ⟨A 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s,t,sub_eq_zero.mp h]

theorem proportion {r s t x y z : K} (h : ¬ (r=0 ∧ s=0 ∧ t=0))
    (u : r*y=s*x) (v : r*z=t*x) (w : s*z=t*y) :
    ∃ a : K, x = a*r ∧ y = a*s ∧ z = a*t := by
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · have ht : t ≠ 0 := fun ht => h ⟨hr,hs,ht⟩
      refine ⟨z/t,?_,?_,div_mul_cancel₀ z ht |>.symm⟩ <;> field_simp <;> grind
    · refine ⟨y/s,?_,(div_mul_cancel₀ y hs).symm,?_⟩ <;> field_simp <;> grind
  · refine ⟨x/r,(div_mul_cancel₀ x hr).symm,?_,?_⟩ <;> field_simp <;> grind

/-- A nonscalar two by two matrix has centralizer spanned by
the identity and the matrix itself. -/
theorem centralizer_two {A B : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ ∃ b : K, A = b • 1) (hab : A*B = B*A) :
    ∃ a b : K, B = a • A + b • 1 := by
  have h : ¬ (A 0 0 - A 1 1 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0) :=
    fun h => hA (scalar_two h.1 h.2.1 h.2.2)
  have e (i j : Fin 2) := congrArg (fun T : Matrix (Fin 2) (Fin 2) K => T i j) hab
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at e
  obtain ⟨a,p,r,s⟩ := proportion (x := B 0 0 - B 1 1) (y := B 0 1) (z := B 1 0)
    h (by linear_combination e 0 1) (by linear_combination -e 1 0) (by linear_combination e 0 0)
  refine ⟨a,B 1 1 - a * A 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [r,s]
  grind

variable [Fintype K]

theorem centralizer_size_two {A : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ ∃ b : K, A = b • 1) :
    Nat.card {B // A*B=B*A} = Fintype.card K ^ 2 := by
  let f : K × K → {B // A*B=B*A} := fun p =>
    ⟨p.1 • A+p.2 • 1,by simp [mul_add,add_mul]⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have he : a • A + b • 1 = c • A + d • 1 := congrArg Subtype.val eq
    have he' : (a-c) • A = (d-b) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (d • _)]
      exact he
    have ac : a = c := by
      by_contra ne
      apply hA
      refine ⟨(a-c)⁻¹ * (d-b), ?_⟩
      rw [← smul_smul,← he',inv_smul_smul₀ (sub_ne_zero.mpr ne)]
    subst c
    have bd := smul_left_injective K (one_ne_zero (α := Matrix (Fin 2) (Fin 2) K))
      (add_left_cancel he)
    exact Prod.ext rfl bd
  have sur : Function.Surjective f := by
    rintro ⟨B,hab⟩
    obtain ⟨a,b,rfl⟩ := centralizer_two hA hab
    exact ⟨(a,b),rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm,Nat.card_prod,Nat.card_eq_fintype_card,sq]

theorem scalar_count_two :
    Nat.card {A : Matrix (Fin 2) (Fin 2) K // ∃ b : K, A = b • 1} = Fintype.card K := by
  let f (b : K) : {A : Matrix (Fin 2) (Fin 2) K // ∃ b : K, A = b • 1} := ⟨b • 1,b,rfl⟩
  have fi : Function.Injective f := fun _ _ h =>
    smul_left_injective K (one_ne_zero (α := Matrix (Fin 2) (Fin 2) K)) (congrArg Subtype.val h)
  have fs : Function.Surjective f := by
    rintro ⟨A,b,rfl⟩
    exact ⟨b,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩).symm,Nat.card_eq_fintype_card]

omit [Fintype K] in
theorem commuting_two {A : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ ∃ b : K, A = b • 1) {B C} (hb : A*B=B*A) (hc : A*C=C*A) : B*C=C*B := by
  obtain ⟨a,b,rfl⟩ := centralizer_two hA hb
  simp [add_mul,mul_add,hc]

theorem nonscalar_weight_two {A : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ ∃ b : K, A = b • 1) (B : Matrix (Fin 2) (Fin 2) K) :
    let M := Matrix (Fin 2) (Fin 2) K
    Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧ A*p.2-p.2*A=p.1*B-B*p.1} =
      if A*B=B*A then Fintype.card K^4 else Fintype.card K^3 := by
  let M := Matrix (Fin 2) (Fin 2) K
  dsimp only
  rw [fiber_card]
  by_cases hab : A*B=B*A
  · have hz : Nat.card {T : M // A*T=T*A ∧ B*T=T*B} = Fintype.card K ^ 2 := by
      refine Eq.trans ?_ (centralizer_size_two hA)
      apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl M) ?_)
      intro T
      exact ⟨And.left, fun h => ⟨h, commuting_two hA hab h⟩⟩
    have res := commuting_collapse (K := K) hab (by
      intro h
      obtain ⟨U,V,W,hu,hv,_,ne⟩ := h 1 0 (.inl one_ne_zero)
      simp only [one_smul,zero_smul,add_zero] at hu hv
      exact ne (commuting_two hA hu hv))
    rw [if_pos hab,hz,res]
    ring
  · have hz : Nat.card {T : M // A*T=T*A ∧ B*T=T*B} = Fintype.card K := by
      refine Eq.trans ?_ (scalar_count_two (K := K))
      apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl M) ?_)
      intro T
      change (A*T=T*A ∧ B*T=T*B) ↔ ∃ b : K, T = b • 1
      constructor
      · rintro ⟨h,g⟩
        obtain ⟨a,b,rfl⟩ := centralizer_two hA h
        have hh : a • (B*A-A*B) = 0 := by
          rw [smul_sub,sub_eq_zero]
          simpa [add_mul,mul_add] using g
        have : a = 0 := (smul_eq_zero.mp hh).resolve_right
          (sub_ne_zero.mpr (Ne.symm hab))
        exact ⟨b,by rw [this,zero_smul,zero_add]⟩
      · rintro ⟨b,rfl⟩
        simp
    rw [if_neg hab,hz]
    have r : Nat.card {E : M // (∃ C, A*C=C*A ∧ C*B-B*C=E) ∧
        (∃ D, B*D=D*B ∧ A*D-D*A=E)} = Fintype.card K := by
      by_contra bad
      have jump := noncommuting_jump hab bad 1 0 (.inl one_ne_zero)
      rw [hz,one_smul,zero_smul,add_zero,centralizer_size_two hA,sq] at jump
      exact (lt_irrefl _ jump)
    rw [r]
    ring

omit [Field K] in
theorem matrix_card_two :
    Nat.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card K^4 := by
  change Nat.card (Fin 2 → Fin 2 → K) = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  ring

theorem weighted_sum {S : Type} [Fintype S] (p : S → Prop) [DecidablePred p] (x y : ℚ) :
    (∑ B : S, if p B then x else y) = (Nat.card {B // p B} : ℚ) * x +
      ((Nat.card S : ℚ) - Nat.card {B // p B}) * y := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h (B : S) : (if p B then x else y) = (if p B then x-y else 0) + y := by
    split <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
  ring

/-- The size-two formula reported in wtho704's notes on MO 468145.
The four cases come from the two scalar tests and the commutator. -/
theorem size_two :
    let q : ℚ := Fintype.card K
    let M := Matrix (Fin 2) (Fin 2) K
    (Nat.card {L : Fin 4 → M // ManinRelations L} : ℚ) =
      q^7*(q^4+2*q^3-q-1) := by
  let q : ℚ := Fintype.card K
  let M := Matrix (Fin 2) (Fin 2) K
  let sc (A : M) := ∃ b : K, A = b • 1
  let wt (A B : M) : ℚ :=
    Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧ A*p.2-p.2*A=p.1*B-B*p.1}
  have hz : (Nat.card {A : M // sc A} : ℚ) = q :=
    congrArg (Nat.cast : ℕ → ℚ) (scalar_count_two (K := K))
  have hm : (Nat.card M : ℚ) = q^4 := by
    rw [matrix_card_two,Nat.cast_pow]
  have scalar_w (A B : M) (ha : sc A) :
      wt A B = if sc B then q^8 else q^4 := by
    obtain ⟨a,rfl⟩ := ha
    by_cases hb : sc B
    · rw [if_pos hb]
      obtain ⟨b,rfl⟩ := hb
      have h (p : M × M) : (a • (1 : M))*p.1 = p.1*(a • 1) ∧
          (b • (1 : M))*p.2 = p.2*(b • 1) ∧
          (a • (1 : M))*p.2-p.2*(a • 1) = p.1*(b • 1)-(b • 1)*p.1 := by simp
      dsimp only [wt]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv h),Nat.card_prod,Nat.cast_mul,hm]
      ring
    · rw [if_neg hb]
      dsimp only [wt]
      rw [swap_card,nonscalar_weight_two hb,if_pos (by simp),Nat.cast_pow]
  have row (A : M) : (∑ B : M, wt A B) =
      if sc A then q*q^8+(q^4-q)*q^4 else q^2*q^4+(q^4-q^2)*q^3 := by
    by_cases ha : sc A
    · simp_rw [fun B => scalar_w A B ha]
      rw [if_pos ha,weighted_sum,hz,hm]
    · have term (B : M) : wt A B = if A*B=B*A then q^4 else q^3 := by
        dsimp only [wt]
        rw [nonscalar_weight_two ha]
        split <;> exact Nat.cast_pow _ _
      simp_rw [term]
      rw [if_neg ha,weighted_sum,centralizer_size_two ha,Nat.cast_pow,hm]
  change (Nat.card {L : Fin 4 → M // ManinRelations L} : ℚ) = q^7*(q^4+2*q^3-q-1)
  rw [count_fibers,Fintype.sum_prod_type]
  change (∑ A : M, ∑ B : M, wt A B) = _
  simp_rw [row]
  rw [weighted_sum,hz,hm]
  ring

end Two

/-- Ordinary common-centralizer moments, independent of Manin fibers.
The multiplicity is one for commuting pairs and q otherwise. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∃ P : Polynomial ℚ,
  ∀ (K : Type) [Field K] [Fintype K],
    let M := Matrix (Fin n) (Fin n) K
    let z (A B : M) := Nat.card {T : M // A*T=T*A ∧ B*T=T*B}
    (∑ X : M × M, (if X.1*X.2=X.2*X.1 then 1 else (Fintype.card K : ℚ)) *
      (z X.1 X.2 : ℚ)^2) = P.eval (Fintype.card K : ℚ)

/-- Excess on commuting pencils. Only pencils satisfying the
nonzero commutator test at every direction need to be considered. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∃ P : Polynomial ℚ,
  ∀ (K : Type) [Field K] [Fintype K],
    let M := Matrix (Fin n) (Fin n) K
    let z (A B : M) := Nat.card {T : M // A*T=T*A ∧ B*T=T*B}
    let r (A B : M) := Nat.card {E : M // (∃ C, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D, B*D=D*B ∧ A*D-D*A=E)}
    let defect (A B : M) := ∀ t s : K, t ≠ 0 ∨ s ≠ 0 →
      let L := t • A + s • B
      ∃ U V W : M, L*U=U*L ∧ L*V=V*L ∧ U*V-V*U=L*W-W*L ∧ U*V ≠ V*U
    (∑ X : M × M, if X.1*X.2=X.2*X.1 ∧ defect X.1 X.2 then
      ((r X.1 X.2 : ℚ)-1) * (z X.1 X.2 : ℚ)^2 else 0) = P.eval (Fintype.card K : ℚ)

/-- Excess beyond the commutator line on noncommuting pencils.
Every direction must exhibit a strict centralizer jump.
All scalar translates of every cyclic rank-one direction have been counted explicitly. -/
def H3 : Prop := ∀ n : ℕ, 4 ≤ n → ∃ P : Polynomial ℚ,
  ∀ (K : Type) [Field K] [Fintype K],
    let M := Matrix (Fin n) (Fin n) K
    let z (A B : M) := Nat.card {T : M // A*T=T*A ∧ B*T=T*B}
    let r (A B : M) := Nat.card {E : M // (∃ C, A*C=C*A ∧ C*B-B*C=E) ∧
      (∃ D, B*D=D*B ∧ A*D-D*A=E)}
    let jump (A B : M) := ∀ t s : K, t ≠ 0 ∨ s ≠ 0 →
      Fintype.card K * z A B < Nat.card {T : M // (t • A+s • B)*T=T*(t • A+s • B)}
    let cyc (A B : M) := (∃ (a b : K) (u v : Fin n → K), v ≠ 0 ∧
      B = a • A + vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) ∨
      (∃ (b : K) (u v : Fin n → K), v ≠ 0 ∧
      A = vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => B^i.val *ᵥ u))
    (∑ X : M × M, if X.1*X.2 ≠ X.2*X.1 ∧ jump X.1 X.2 ∧ ¬ cyc X.1 X.2 then
      ((r X.1 X.2 : ℚ)-Fintype.card K) * (z X.1 X.2 : ℚ)^2 else 0) =
    P.eval (Fintype.card K : ℚ)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_468145_R2.H2 := by
  intro first second third n hn h3
  let X := (Polynomial.X : Polynomial ℚ)
  by_cases two : n = 2
  · subst n
    refine ⟨X^7*(X^4+(1+1)*X^3-X-1), ?_⟩
    intro K _ _
    simpa [X,one_add_one_eq_two] using size_two (K := K)
  have four : 4 ≤ n := by omega
  obtain ⟨F, hF⟩ := first n four
  obtain ⟨G, hG⟩ := second n four
  obtain ⟨H, hH⟩ := third n four
  let extra := (X+1)*X*((∏ i : Fin n, (X^n-X^i.val)) * X^n *
    (∑ j ∈ Finset.range n, X^j)) * (X^(n+1)-X^3)
  refine ⟨F+G+H+extra, ?_⟩
  intro K _ _
  let M := Matrix (Fin n) (Fin n) K
  let q : ℚ := Fintype.card K
  let z (A B : M) := Nat.card {T : M // A*T=T*A ∧ B*T=T*B}
  let r (A B : M) := Nat.card {E : M // (∃ C, A*C=C*A ∧ C*B-B*C=E) ∧
    (∃ D, B*D=D*B ∧ A*D-D*A=E)}
  let defect (A B : M) := ∀ t s : K, t ≠ 0 ∨ s ≠ 0 →
    let L := t • A + s • B
    ∃ U V W : M, L*U=U*L ∧ L*V=V*L ∧ U*V-V*U=L*W-W*L ∧ U*V ≠ V*U
  let jump (A B : M) := ∀ t s : K, t ≠ 0 ∨ s ≠ 0 →
    Fintype.card K * z A B < Nat.card {T : M // (t • A+s • B)*T=T*(t • A+s • B)}
  let cyc (A B : M) := (∃ (a b : K) (u v : Fin n → K), v ≠ 0 ∧
    B = a • A + vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => A^i.val *ᵥ u)) ∨
    (∃ (b : K) (u v : Fin n → K), v ≠ 0 ∧
    A = vecMulVec u v + b • 1 ∧ LinearIndependent K (fun i : Fin n => B^i.val *ᵥ u))
  let f (A B : M) := (if A*B=B*A then 1 else q) * (z A B : ℚ)^2
  let g (A B : M) := if A*B=B*A ∧ defect A B then
    ((r A B : ℚ)-1) * (z A B : ℚ)^2 else 0
  let k (A B : M) := if A*B ≠ B*A ∧ jump A B ∧ ¬ cyc A B then
    ((r A B : ℚ)-q) * (z A B : ℚ)^2 else 0
  let l (A B : M) := if cyc A B then q^(n+1)-q^3 else 0
  have closed : (∑ p : M × M, l p.1 p.2) = extra.eval q := by
    have hc : (Nat.card {p : M × M // cyc p.1 p.2} : ℚ) =
        (q+1)*q*((∏ i : Fin n, (q^n-q^i.val)) * q^n * (∑ j ∈ Finset.range n, q^j)) :=
      projective_count n K (by omega)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
    dsimp only [l]
    rw [← Finset.sum_filter (s := Finset.univ) (fun p : M × M => cyc p.1 p.2)
      (fun _ => q^(n+1)-q^3),Finset.sum_const,nsmul_eq_mul,hc]
    simp only [extra, X,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_finsetSum, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_X]
  have piece (A B : M) :
      (Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
        A*p.2-p.2*A=p.1*B-B*p.1} : ℚ) = f A B + g A B + k A B + l A B := by
    by_cases cy : cyc A B
    · obtain ⟨ne,zs,cs⟩ := chart_properties (A := A) (B := B) hn cy
      change z A B = Fintype.card K at zs
      rw [cs,Nat.cast_pow]
      simp only [f,g,k,l,cy,ne,zs,if_true,if_false,false_and,not_true_eq_false,and_false,q]
      ring
    rw [fiber_card,Nat.cast_mul,Nat.cast_pow]
    change (r A B : ℚ) * (z A B : ℚ)^2 = _
    by_cases ab : A*B=B*A
    · by_cases bad : defect A B
      · simp only [f,g,k,l,ab,bad,cy,ne_eq,not_true_eq_false,if_true,if_false,
          true_and,false_and]
        ring
      · have rr : r A B = 1 := commuting_collapse ab bad
        simp [f,g,k,l,ab,bad,cy,rr]
    · by_cases large : jump A B
      · simp only [f,g,k,l,ab,large,cy,ne_eq,not_false_eq_true,if_true,if_false,
          true_and,false_and]
        ring
      · have rr : r A B = Fintype.card K := by
          by_contra neq
          exact large (noncommuting_jump ab neq)
        simp [f,g,k,l,ab,large,cy,rr,q]
  have hf : ∑ p : M × M, f p.1 p.2 = F.eval q := hF K
  have hg : ∑ p : M × M, g p.1 p.2 = G.eval q := hG K
  have hh : ∑ p : M × M, k p.1 p.2 = H.eval q := hH K
  rw [count_fibers,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,
    ← hf,← hg,← hh,← closed,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => piece p.1 p.2

end OMA.R_mo_468145_R2_H2_R1
