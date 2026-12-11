import OMAStatements.S_mo_447507
import Mathlib

-- Source: https://mathoverflow.net/questions/447507
-- Credit: @koganei, @Genbox

/-!
The affine count and all identities below use only Mathlib. The accompanying
note applies published estimates of Fouvry, Kowalski and Michel and of
Kowalski and Ricotta to these identities. Those analytic estimates are
external results and are not axioms of this proof.
-/

namespace BoxCount
open Finset
variable {G H K : Type*} [Fintype G] [Fintype H] [Fintype K]

/-- Direct image of finite complex weights. -/
noncomputable def push (φ : G → H) (f : G → ℂ) (y : H) : ℂ := by
  classical exact ∑ x, if φ x=y then f x else 0

lemma push_pair (φ : G → H) (f : G → ℂ) (v : H → ℂ) :
    ∑ y, push φ f y*v y = ∑ x, f x*v (φ x) := by
  classical
  unfold push
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma test_ext (f g : G → ℂ) (h : ∀ v : G → ℂ, ∑ x, f x*v x = ∑ x, g x*v x) : f=g := by
  classical
  funext x
  simpa [mul_ite] using h (fun y => if y=x then 1 else 0)

noncomputable def tensor (f : G → ℂ) (g : H → ℂ) (z : G × H) := f z.1*g z.2

lemma tensor_pair (f : G → ℂ) (g : H → ℂ) (v : G × H → ℂ) :
    ∑ z, tensor f g z *v z = ∑ x,∑ y, f x*g y*v (x,y) := by
  rw [Fintype.sum_prod_type];rfl

variable [CommGroup G] [CommGroup H]

noncomputable def conv (f g : G → ℂ) := push (fun z : G × G => z.1*z.2) (tensor f g)

lemma conv_pair (f g v : G → ℂ) :
    ∑ z, conv f g z *v z = ∑ x,∑ y, f x*g y*v (x*y) := by
  unfold conv
  rw [push_pair,tensor_pair]

lemma push_conv (φ : G →* H) (f g : G → ℂ) :
    push φ (conv f g) = conv (push φ f) (push φ g) := by
  apply test_ext
  intro v
  rw [push_pair,conv_pair,conv_pair]
  have h (x : H) : ∑ y, push φ f x*push φ g y*v (x*y) =
      push φ f x * ∑ y, g y*v (x*φ y) := by
    simp only [mul_assoc,←mul_sum]
    rw [push_pair]
  simp_rw [h]
  rw [push_pair]
  simp [mul_sum, mul_assoc]

lemma tensor_conv (f f' : G → ℂ) (g g' : H → ℂ) :
    conv (tensor f g) (tensor f' g') = tensor (conv f f') (conv g g') := by
  apply test_ext
  intro v
  rw [conv_pair,tensor_pair]
  simp only [Fintype.sum_prod_type,tensor,Prod.mk_mul_mk]
  have h (x : G) : ∑ y, conv f f' x*conv g g' y*v (x,y) =
      conv f f' x* ∑ a,∑ b, g a*g' b*v (x,a*b) := by
    simp only [mul_assoc,←mul_sum]
    rw [conv_pair]
    simp only [mul_sum,mul_assoc]
  simp_rw [h]
  rw [conv_pair]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

noncomputable def delta (x : G) : G → ℂ := by classical exact fun y => if y=x then 1 else 0

noncomputable def powers (w : G → ℂ) : ℕ → G → ℂ
  | 0 => delta 1
  | n+1 => conv (powers w n) w

lemma push_delta (φ : G →* H) : push φ (delta 1) = delta 1 := by
  classical
  apply test_ext
  intro v
  rw [push_pair]
  simp [delta,ite_mul]

lemma push_powers (φ : G →* H) (f : G → ℂ) (n : ℕ) :
    push φ (powers f n) = powers (push φ f) n := by
  induction n with
  | zero => exact push_delta φ
  | succ n ih => simp only [powers,push_conv,ih]

lemma tensor_powers (f : G → ℂ) (g : H → ℂ) (n : ℕ) :
    powers (tensor f g) n = tensor (powers f n) (powers g n) := by
  classical
  induction n with
  | zero =>
    funext z;rcases z with ⟨x,y⟩
    by_cases a : x=1 <;> by_cases b : y=1 <;> simp [powers,delta,tensor,Prod.ext_iff,a,b]
  | succ n ih => simp only [powers,ih,tensor_conv]

lemma tuple_pair (w : G → ℂ) (n : ℕ) (v : G → ℂ) :
    ∑ z, powers w n z*v z = ∑ x : Fin n → G, (∏ i, w (x i))*v (∏ i, x i) := by
  classical
  induction n generalizing v with
  | zero => simp [powers,delta,ite_mul]
  | succ n ih =>
    rw [powers,conv_pair]
    have pass (x : G) : ∑ y, powers w n x*w y*v (x*y)=powers w n x*(∑ y, w y*v (x*y)) := by
      simp [mul_sum,mul_assoc]
    simp_rw [pass]
    rw [ih,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G))]
    simp only [Fintype.sum_prod_type,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [mul_sum]
    apply sum_congr rfl
    intro y _
    simp [mul_comm,mul_assoc,mul_left_comm]

end BoxCount

namespace BoxCount
open Finset
variable {G : Type*} [CommGroup G] [Fintype G]

def ratios : ((G × G) × G) →* (G × G) where
  toFun z := (z.1.1/z.2,z.1.2/z.2)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

def withBase : ((G × G) × G) ≃ ((G × G) × G) where
  toFun z := ((z.1.1/z.2,z.1.2/z.2),z.2)
  invFun z := ((z.1.1*z.2,z.1.2*z.2),z.2)
  left_inv z := by simp
  right_inv z := by simp

noncomputable def corr (f g h : G → ℂ) (x : G × G) :=
  ∑ t, f (x.1*t)*g (x.2*t)*h t

lemma push_ratios (f g h : G → ℂ) : push ratios (tensor (tensor f g) h)=corr f g h := by
  classical
  funext x
  unfold push
  rw [←Equiv.sum_comp (withBase (G:=G)).symm,Fintype.sum_prod_type]
  simp only [withBase,Equiv.coe_fn_symm_mk,ratios,MonoidHom.coe_mk,OneHom.coe_mk,
    mul_div_cancel_right,tensor]
  simp [corr,sum_ite_irrel]

lemma correlation_powers (f g h : G → ℂ) (n : ℕ) :
    powers (corr f g h) n = corr (powers f n) (powers g n) (powers h n) := by
  rw [←push_ratios,←push_powers,tensor_powers,tensor_powers,push_ratios]

lemma conv_apply (f g : G → ℂ) (z : G) :
    conv f g z = ∑ x, f x*g (x⁻¹*z) := by
  classical
  unfold conv push tensor
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have h (y : G) : x*y=z ↔ y=x⁻¹*z := by
    constructor
    · intro e; rw [←e];simp
    · intro e; rw [e];simp
  simp [h]

lemma conv_const_left (g : G → ℂ) (z : G) (a : ℂ) :
    conv (fun _ => a) g z = a*∑ y,g y := by
  rw [conv_apply,←mul_sum]
  congr 1
  let e : G ≃ G := { toFun := fun x => x⁻¹*z, invFun := fun x => z*x⁻¹,
                      left_inv := by intro x;simp, right_inv := by intro x;simp }
  exact e.sum_comp g

lemma total_powers (f : G → ℂ) (n : ℕ) :
    ∑ z, powers f n z = (∑ z, f z)^n := by
  induction n with
  | zero => classical simp [powers,delta]
  | succ n ih =>
    have h := conv_pair (powers f n) f (fun _ => 1)
    simp only [mul_one,←mul_sum,←sum_mul,ih] at h
    simpa only [powers,pow_succ] using h

/-- Remove the constant coefficient from a finite convolution power. -/
theorem correct_mean (a e : G → ℂ) (q : ℂ) (h : ∀ x, e x=q*a x-1)
    (mass : ∑ x, e x = -1) (n : ℕ) (x : G) :
    (Fintype.card G : ℂ)*(powers e n x - q^n*powers a n x) =
      (-1)^n - (q*∑ z,a z)^n := by
  classical
  let V := (Fintype.card G:ℂ)
  have vn : V≠0 := by unfold V;exact_mod_cast (Fintype.card_ne_zero (α:=G))
  have size : q*(∑ z,a z)=V-1 := by
    simp only [h,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at mass
    dsimp [V];linear_combination mass
  have recurrence (n : ℕ) (x : G) :
      powers e (n+1) x - q^(n+1)*powers a (n+1) x =
      conv (fun y => powers e n y-q^n*powers a n y) e x - (q*∑ z,a z)^n := by
    simp only [powers,conv_apply,mul_pow]
    simp only [h,sub_mul,mul_sub,mul_one,sum_sub_distrib,←mul_sum,total_powers,pow_succ]
    ring_nf
    simp only [mul_assoc,mul_comm,mul_left_comm,mul_sum]
    ring
  induction n generalizing x with
  | zero => simp [powers]
  | succ n ih =>
    have eq : (fun y => powers e n y-q^n*powers a n y) =
        fun _ => ((-1)^n-(q*∑ z,a z)^n)/V := by
      funext y
      apply (eq_div_iff vn).mpr
      simpa [V,mul_comm] using ih y
    rw [recurrence,eq,conv_const_left,mass]
    change V * _ = _
    rw [pow_succ (-1:ℂ),pow_succ (q*∑ z,a z),size]
    field_simp
    ring

end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev U (p : ℕ) := (ZMod p)ˣ
abbrev Grid (p : ℕ) := U p × U p

lemma sum_field (f : ZMod p → ℂ) : ∑ t, f t = f 0+∑ t : U p, f t := by
  classical
  let e : Option (U p) ≃ ZMod p := WithZero.withZeroUnitsEquiv.toEquiv
  rw [←e.sum_comp f,Fintype.sum_option]
  rfl

lemma unit_card : (Fintype.card (U p) : ℂ) = (p:ℂ)-1 := by
  have h := Fintype.card_eq_card_units_add_one (ZMod p)
  rw [ZMod.card] at h
  have e : (p:ℂ)=(Fintype.card (U p):ℂ)+1 := by exact_mod_cast h
  linear_combination -e

noncomputable def line (z : Grid p) : ℂ := if (z.1:ZMod p)+(z.2:ZMod p)=1 then 1 else 0

lemma line_sum : ∑ z : Grid p, line z = (p:ℂ)-2 := by
  classical
  rw [Fintype.sum_prod_type]
  have col (a : U p) : ∑ b : U p, line (a,b) = if a=1 then 0 else 1 := by
    let f := fun b : ZMod p => if b=1-(a:ZMod p) then (1:ℂ) else 0
    have total : ∑ t, f t=1 := by simp [f]
    rw [sum_field] at total
    have e (b : U p) : line (a,b)=f b := by
      unfold line f
      simp only [add_comm (a:ZMod p),eq_sub_iff_add_eq]
    simp_rw [e]
    by_cases h : a=1
    · subst a;simp [f]
    · have ne : (a:ZMod p)≠1 := fun hc => h (Units.ext hc)
      have f0 : f 0=0 := if_neg (by intro c;apply ne;linear_combination c)
      rw [f0,zero_add] at total
      simpa only [if_neg h] using total
  simp_rw [col]
  have split (a : U p) : (if a=1 then (0:ℂ) else 1) = 1-(if a=1 then 1 else 0) := by
    split_ifs <;> norm_num
  simp only [split,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,ite_true]
  rw [unit_card]
  ring

noncomputable def plus (u : U p) : ℂ := ZMod.stdAddChar (u:ZMod p)
noncomputable def minus (u : U p) : ℂ := ZMod.stdAddChar (-(u:ZMod p))

lemma shifted_ortho (a : ZMod p) :
    (∑ t : U p, ZMod.stdAddChar (a*(t:ZMod p))) = (if a=0 then (p:ℂ) else 0)-1 := by
  have h : (∑ i : ZMod p, ZMod.stdAddChar (a*i))=if a=0 then (p:ℂ) else 0 := by
    split_ifs with eq
    · simp [eq,AddChar.map_zero_eq_one,ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p eq)
  rw [sum_field] at h
  simp only [mul_zero,AddChar.map_zero_eq_one] at h
  linear_combination h

lemma seed_corr (z : Grid p) : corr plus plus minus z = (p:ℂ)*line z-1 := by
  unfold corr
  have h (t : U p) :
      plus (z.1*t)*plus (z.2*t)*minus t = ZMod.stdAddChar (((z.1:ZMod p)+(z.2:ZMod p)-1)*(t:ZMod p)) := by
    simp only [plus,minus,Units.val_mul,←AddChar.map_add_eq_mul]
    congr 1;ring
  simp_rw [h]
  rw [shifted_ortho]
  unfold line
  by_cases e : (z.1:ZMod p)+(z.2:ZMod p)=1 <;> simp [e,sub_eq_zero]

lemma grid_card : (Fintype.card (Grid p):ℂ)=((p:ℂ)-1)^2 := by
  simp only [Grid,Fintype.card_prod,Nat.cast_mul,unit_card,pow_two]

theorem torus_identity (d : ℕ) (z : Grid p) :
    ((p:ℂ)-1)^2 * (corr (powers plus d) (powers plus d) (powers minus d) z -
      (p:ℂ)^d*powers line d z) = (-1)^d-((p:ℂ)*(p-2))^d := by
  have total : ∑ z : Grid p, corr plus plus minus z = -1 := by
    simp only [seed_corr,sum_sub_distrib,←mul_sum,line_sum,sum_const,card_univ,nsmul_eq_mul,
      mul_one,grid_card]
    ring
  have e := correct_mean (line (p:=p)) (corr plus plus minus) p seed_corr total d z
  simpa only [correlation_powers,grid_card,line_sum] using e
end BoxCount

namespace BoxCount
open Finset
variable {I G : Type*} [Fintype I] [Fintype G] [CommGroup G]

theorem draw_pair (w : I → ℂ) (φ : I → G) (n : ℕ) (v : G → ℂ) :
    ∑ z, powers (push φ w) n z*v z =
      ∑ x : Fin n → I, (∏ i, w (x i))*v (∏ i, φ (x i)) := by
  classical
  induction n generalizing v with
  | zero => simp [powers,delta,ite_mul]
  | succ n ih =>
    rw [powers,conv_pair]
    have pass (x : G) :
        ∑ y, powers (push φ w) n x *push φ w y*v (x*y) =
          powers (push φ w) n x*(∑ t, w t*v (x*φ t)) := by
      simp only [mul_assoc,←mul_sum]
      rw [push_pair]
    simp_rw [pass]
    rw [ih,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I))]
    simp only [Fintype.sum_prod_type,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [mul_sum]
    apply sum_congr rfl
    intro y _
    simp [mul_comm,mul_assoc,mul_left_comm]

end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]
noncomputable def ind (P : Prop) : ℂ := by classical exact if P then 1 else 0

lemma ind_and (P Q : Prop) : ind (P ∧ Q)=ind P*ind Q := by
  classical by_cases h : P <;> by_cases g : Q <;> simp [ind,h,g]

lemma ind_all {I : Type*} [Fintype I] (P : I → Prop) :
    (∏ i, ind (P i)) = ind (∀ i, P i) := by
  classical
  by_cases h : ∀ i,P i
  · simp [ind,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i) (by simp [ind,hi])]
    simp [ind,h]

def unitize (t : ZMod p) : U p := if h : t=0 then 1 else Units.mk0 t h
def point (t : ZMod p) : Grid p := (unitize t,unitize (1-t))
noncomputable def active (t : ZMod p) : ℂ := ind (t≠0 ∧ 1-t≠0)

lemma val_unitize {t : ZMod p} (h : t≠0) : ((unitize t : U p):ZMod p)=t := by simp [unitize,h]

lemma line_image : push (point (p:=p)) active = line := by
  classical
  apply test_ext
  intro v
  rw [push_pair,sum_field,Fintype.sum_prod_type]
  simp only [active,ind,ne_eq,not_true_eq_false,false_and,if_false,zero_mul,zero_add]
  apply sum_congr rfl
  intro a _
  by_cases h : (1:ZMod p)-a=0
  · have eq : (a:ZMod p)=1 := sub_eq_zero.mp h |>.symm
    simp [line,eq]
  · let b := unitize (1-(a:ZMod p))
    have e (y : U p) : (a:ZMod p)+(y:ZMod p)=1 ↔ y=b := by
      change (a:ZMod p)+(y:ZMod p)=1 ↔ y=unitize (1-(a:ZMod p))
      rw [←Units.val_inj,val_unitize h]
      constructor <;> intro v <;> linear_combination v
    have key : point (a:ZMod p)=(a,b) := by simp [point,unitize,a.ne_zero,b]
    simp [line,e,key,h,a.ne_zero,ite_mul]

def xp {s : ℕ} (x : Fin s → ZMod p) := ∏ i, x i
def yp {s : ℕ} (x : Fin s → ZMod p) := ∏ i, (1-x i)
def eqn {s : ℕ} (u : ZMod p) (x : Fin s → ZMod p) := yp x*(1-xp x)=u*xp x

lemma key_good {s : ℕ} (x : Fin s → ZMod p) (h : ∀ i, x i≠0 ∧ 1-x i≠0) :
    ((∏ i, point (x i)).1:ZMod p)=xp x ∧ ((∏ i, point (x i)).2:ZMod p)=yp x := by
  rw [Prod.fst_prod,Prod.snd_prod,Units.coe_prod,Units.coe_prod]
  exact ⟨prod_congr rfl (fun i _ => val_unitize (h i).1),
    prod_congr rfl (fun i _ => val_unitize (h i).2)⟩

noncomputable def key (u : U p) : Grid p := (1,-u)

lemma last_line {s : ℕ} (u : U p) (x : Fin s → ZMod p) :
    (∏ i, active (x i)) * line ((∏ i, point (x i))⁻¹*key u) =
      ind (xp x≠0 ∧ yp x≠0 ∧ eqn (u:ZMod p) x) := by
  classical
  have nx : xp x≠0 ↔ ∀ i, x i≠0 := by simp [xp,Finset.prod_ne_zero_iff]
  have ny : yp x≠0 ↔ ∀ i, 1-x i≠0 := by simp [yp,Finset.prod_ne_zero_iff]
  simp only [active,ind_all]
  by_cases good : ∀ i, x i≠0 ∧ 1-x i≠0
  · have ax := nx.mpr (fun i => (good i).1)
    have ay := ny.mpr (fun i => (good i).2)
    have ids := key_good x good
    simp only [ind,line,key,Prod.fst_mul,Prod.snd_mul,
      Prod.fst_inv,Prod.snd_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_neg,
      mul_one,ids.1,ids.2]
    have e : (xp x)⁻¹ + (yp x)⁻¹ * -(u:ZMod p)=1 ↔ eqn (u:ZMod p) x := by
      unfold eqn
      field_simp
      constructor <;> intro t <;> linear_combination t
    simp only [e]
    simp [good,ax,ay]
  · have bad : ¬(xp x≠0 ∧ yp x≠0 ∧ eqn (u:ZMod p) x) := by
      rintro ⟨a,b,_⟩
      exact good (fun i => ⟨nx.mp a i,ny.mp b i⟩)
    simp [ind,bad,good]

lemma inside (s : ℕ) (u : U p) :
    powers line (s+1) (key u) = ∑ x : Fin s → ZMod p, ind (xp x≠0 ∧ yp x≠0 ∧ eqn u x) := by
  rw [powers,conv_apply]
  conv_lhs => enter [2,z,1];rw [←line_image]
  rw [draw_pair]
  simp_rw [last_line]
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma sum_avoid (a : ZMod p) : (∑ t : ZMod p, ind (t≠a)) = (p:ℂ)-1 := by
  classical
  have h (t : ZMod p) : ind (t≠a)=1-(if t=a then 1 else 0) := by
    by_cases e : t=a <;> simp [ind,e]
  simp [h,sum_sub_distrib,ZMod.card]

lemma gap_ne (t : ZMod p) : 1-t≠0 ↔ t≠1 := by
  rw [sub_ne_zero]; exact ne_comm

lemma sum_active : ∑ t : ZMod p, active t = (p:ℂ)-2 := by
  classical
  have h (t : ZMod p) : active t = ind (t≠0)+ind (t≠1)-1 := by
    by_cases e : t=0 <;> by_cases k : t=1 <;> simp_all [active,ind,gap_ne]
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_avoid,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  ring

lemma all_count (s : ℕ) (P : ZMod p → Prop) :
    (∑ x : Fin s → ZMod p, ind (∀ i, P (x i))) = (∑ t,ind (P t))^s := by
  classical
  simpa only [ind_all] using (Fintype.sum_pow (fun z : ZMod p => ind (P z)) s).symm

noncomputable def count (s : ℕ) (u : ZMod p) : ℕ := by
  classical exact (univ.filter (fun x : Fin s → ZMod p => eqn u x)).card

noncomputable def boundary (p s : ℕ) : ℂ := (p:ℂ)^s-2*(p-1)^s+(p-2)^s

theorem count_inside (s : ℕ) (u : U p) :
    (count s (u:ZMod p):ℂ)=boundary p s + powers line (s+1) (key u) := by
  classical
  have xgood (x : Fin s → ZMod p) : xp x≠0 ↔ ∀ i, x i≠0 := by
    simp [xp,prod_ne_zero_iff]
  have ygood (x : Fin s → ZMod p) : yp x≠0 ↔ ∀ i, x i≠1 := by
    simp only [yp,prod_ne_zero_iff,mem_univ,true_implies,gap_ne]
  have both (x : Fin s → ZMod p) : xp x≠0 ∧ yp x≠0 ↔ ∀ i, x i≠0 ∧ 1-x i≠0 := by
    rw [xgood,ygood,forall_and]
    simp only [gap_ne]
  have dec (x : Fin s → ZMod p) : ind (eqn u x)=1-ind (xp x≠0)-ind (yp x≠0)+
      ind (xp x≠0 ∧ yp x≠0)+ind (xp x≠0 ∧ yp x≠0 ∧ eqn u x) := by
    by_cases a : xp x=0 <;> by_cases b : yp x=0 <;> by_cases c : eqn (u:ZMod p) x <;> simp_all [ind,eqn,u.ne_zero]
  rw [inside]
  change ((univ.filter (fun x : Fin s → ZMod p => eqn u x)).card:ℂ)=_
  rw [←sum_boole]
  change (∑ x : Fin s → ZMod p, ind (eqn u x))=_
  simp_rw [dec]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_pow]
  simp_rw [both,xgood,ygood]
  rw [all_count s (fun t : ZMod p => t≠0),all_count s (fun t : ZMod p => t≠1),
    all_count s (fun t : ZMod p => t≠0 ∧ 1-t≠0),sum_avoid,sum_avoid]
  change (p:ℂ)^s-(p-1)^s-(p-1)^s+(∑ t : ZMod p, active t)^s+_ = _
  rw [sum_active]
  unfold boundary
  ring

noncomputable def rawK (d : ℕ) (a : U p) : ℂ := by
  classical exact ∑ x : Fin d → U p, if ∏ i, x i=a then
    ZMod.stdAddChar (∑ i, ((x i):ZMod p)) else 0

lemma exp_sum {I : Type*} (S : Finset I) (f : I → ZMod p) :
    ZMod.stdAddChar (∑ i∈S, f i) = ∏ i∈S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => simp only [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

lemma k_plus (d : ℕ) (a : U p) : powers plus d a=rawK d a := by
  classical
  have h := tuple_pair (plus (p:=p)) d (fun t => if t=a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  simp only [rawK,plus,exp_sum] at h ⊢
  exact h

lemma k_minus (d : ℕ) (a : U p) : powers minus d a=star (rawK d a) := by
  classical
  have h := tuple_pair (minus (p:=p)) d (fun t => if t=a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  rw [h]
  simp only [rawK,minus,star_sum,exp_sum]
  apply sum_congr rfl
  intro x _
  split_ifs
  · change (∏ i, ZMod.stdAddChar (-((x i):ZMod p))) = (starRingEnd ℂ) (∏ i, ZMod.stdAddChar ((x i):ZMod p))
    rw [map_prod]
    exact prod_congr rfl (fun i _ => AddChar.map_neg_eq_conj _ _)
  · simp

noncomputable def traceSum (d : ℕ) (u : U p) :=
  ∑ t : U p, rawK d t * rawK d ((-u)*t) * star (rawK d t)

theorem affine_identity (s : ℕ) (u : U p) :
    ((p:ℂ)-1)^2 * (traceSum (s+1) u -
        (p:ℂ)^(s+1)*((count s (u:ZMod p):ℂ)-boundary p s)) =
      (-1)^(s+1)-((p:ℂ)*(p-2))^(s+1) := by
  have t := torus_identity (s+1) (key u)
  rw [count_inside]
  simpa only [corr,key,one_mul,k_plus,k_minus,traceSum,add_sub_cancel_left] using t
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ}
abbrev Dual (p : ℕ) := DirichletCharacter ℂ p × DirichletCharacter ℂ p

noncomputable def chi (c : Dual p) (x : Grid p) : ℂ := c.1 (x.1:ZMod p)*c.2 (x.2:ZMod p)

lemma chi_mul (c : Dual p) (x y : Grid p) : chi c (x*y)=chi c x*chi c y := by
  simp [chi,map_mul,mul_comm,mul_left_comm]

lemma chi_one (c : Dual p) : chi c 1=1 := by simp [chi]
lemma one_chi (z : Grid p) : chi 1 z=1 := by simp [chi,MulChar.one_apply z.1.isUnit,MulChar.one_apply z.2.isUnit]

lemma chi_norm (c : Dual p) (z : Grid p) : ‖chi c z‖=1 := by simp [chi]

variable [Fact p.Prime]

noncomputable def mellin (w : Grid p → ℂ) (c : Dual p) := ∑ x,w x*chi c x

lemma mellin_powers (w : Grid p → ℂ) (d : ℕ) (c : Dual p) :
    mellin (powers w d) c = (mellin w c)^d := by
  classical
  induction d with
  | zero => simp [mellin,powers,delta,ite_mul,chi_one]
  | succ n ih =>
    unfold mellin at *
    rw [powers,conv_pair,pow_succ,←ih,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [chi_mul];ring

lemma totient_cast : (p.totient:ℂ)=(p:ℂ)-1 := by
  rw [←ZMod.card_units_eq_totient]
  exact unit_card

lemma orthogrid (z x : Grid p) : ∑ c : Dual p, chi c z⁻¹ *chi c x =
    if x=z then ((p:ℂ)-1)^2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have term (a b : DirichletCharacter ℂ p) : chi (a,b) z⁻¹*chi (a,b) x =
      (a (z.1:ZMod p)⁻¹*a (x.1:ZMod p))*(b (z.2:ZMod p)⁻¹*b (x.2:ZMod p)) := by
    simp only [chi,Prod.fst_inv,Prod.snd_inv,Units.val_inv_eq_inv_val];ring
  simp only [term,←mul_sum,←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ z.1.isUnit,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ z.2.isUnit,totient_cast]
  simp only [Units.val_inj]
  by_cases a : z.1=x.1 <;> by_cases b : z.2=x.2
  · have same : x=z := (Prod.ext a b).symm
    simp [a,b,same,pow_two]
  · have ne : x≠z := fun h => b (congrArg Prod.snd h.symm)
    simp [b,ne]
  · have ne : x≠z := fun h => a (congrArg Prod.fst h.symm)
    simp [a,ne]
  · have ne : x≠z := fun h => a (congrArg Prod.fst h.symm)
    simp [a,ne]

theorem inversion (w : Grid p → ℂ) (z : Grid p) :
    ∑ c : Dual p, chi c z⁻¹*mellin w c = ((p:ℂ)-1)^2*w z := by
  classical
  simp only [mellin,mul_sum]
  rw [sum_comm]
  have f (x : Grid p) : ∑ c : Dual p, chi c z⁻¹*(w x*chi c x) =
      w x*∑ c : Dual p, chi c z⁻¹*chi c x := by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  simp_rw [f,orthogrid]
  simp [mul_ite,mul_comm]

lemma line_mellin (c : Dual p) : mellin line c=jacobiSum c.1 c.2 := by
  classical
  unfold mellin
  rw [←line_image,push_pair]
  unfold jacobiSum
  apply sum_congr rfl
  intro x _
  by_cases h : x=0
  · subst x;simp [active,ind,MulChar.map_zero]
  by_cases k : 1-x=0
  · simp [active,ind,k,MulChar.map_zero]
  · simp [active,ind,h,k,chi,point,val_unitize]

lemma jacobi_star (c : Dual p) : star (jacobiSum c.1 c.2)=jacobiSum c.1⁻¹ c.2⁻¹ := by
  simp only [jacobiSum,star_sum,star_mul',MulChar.star_apply']

lemma jacobi_norm (c : Dual p) (h : c≠1) : ‖jacobiSum c.1 c.2‖≤Real.sqrt p := by
  have sp : 1≤Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.Prime.one_le Fact.out))
  by_cases a : c.1=1
  · have b : c.2≠1 := fun b => h (Prod.ext a b)
    rw [a,jacobiSum_one_nontrivial b,norm_neg,norm_one];exact sp
  by_cases b : c.2=1
  · rw [b,jacobiSum_comm,jacobiSum_one_nontrivial a,norm_neg,norm_one];exact sp
  by_cases ab : c.1*c.2=1
  · have e : c.2=c.1⁻¹ := by rw [eq_comm];exact inv_eq_of_mul_eq_one_right ab
    rw [e,jacobiSum_nontrivial_inv a,norm_neg]
    exact (c.1.norm_le_one _).trans sp
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by simp [ZMod.ringChar_zmod_n,(NeZero.ne p).symm]
  have ident := jacobiSum_mul_jacobiSum_inv (F':=ℂ) hchar a b ab
  rw [←jacobi_star c,ZMod.card] at ident
  have hnorm := congrArg norm ident
  simp only [norm_mul,norm_star,Complex.norm_natCast] at hnorm
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤p by positivity),Real.sqrt_nonneg (p:ℝ)]

end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma dual_card : (Fintype.card (Dual p) : ℝ)=((p:ℝ)-1)^2 := by
  have e := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
  rw [Nat.card_eq_fintype_card] at e
  have t : (p.totient:ℝ)=(p:ℝ)-1 := by exact_mod_cast (totient_cast (p:=p))
  simp only [Dual,Fintype.card_prod,e,Nat.cast_mul,t,pow_two]

lemma nonprincipal_sum (d : ℕ) (z : Grid p) :
    ((p:ℂ)-1)^2*powers line d z-((p:ℂ)-2)^d =
      ∑ c∈univ.erase (1 : Dual p), chi c z⁻¹*(jacobiSum c.1 c.2)^d := by
  classical
  have h := inversion (powers line d) z
  simp_rw [mellin_powers,line_mellin] at h
  rw [←sum_erase_add _ _ (mem_univ (1: Dual p))] at h
  simp only [one_chi,one_mul,Prod.fst_one,Prod.snd_one,jacobiSum_one_one,ZMod.card] at h
  linear_combination -h

noncomputable def center (p s : ℕ) : ℝ :=
  (p:ℝ)^s-2*(p-1)^s+(p-2)^s+(p-2)^(s+1)/(p-1)^2

theorem direct_bound (s : ℕ) (u : U p) :
    |(count s (u:ZMod p):ℝ)-center p s|≤(Real.sqrt p)^(s+1) := by
  classical
  let z := key u
  let d := s+1
  have eq := nonprincipal_sum d z
  have bound : ‖((p:ℂ)-1)^2*powers line d z-((p:ℂ)-2)^d‖ ≤ ((p:ℝ)-1)^2*(Real.sqrt p)^d := by
    rw [eq]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _c∈univ.erase (1 : Dual p), (Real.sqrt p)^d := by
        apply sum_le_sum
        intro c hc
        rw [norm_mul,chi_norm,one_mul,norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (jacobi_norm c (ne_of_mem_erase hc)) _
      _ ≤ ∑ _c : Dual p, (Real.sqrt p)^d :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,dual_card]
  have count_eq := count_inside s u
  have p2 : (2:ℝ)≤p := by exact_mod_cast (Nat.Prime.two_le Fact.out : 2≤p)
  have px : (0:ℝ)<(p:ℝ)-1 := by linarith
  have m : ((p:ℂ)-1)^2*powers line d z - ((p:ℂ)-2)^d =
      (Complex.ofReal (((p:ℝ)-1)^2 * ((count s (u:ZMod p):ℝ)-center p s))) := by
    simp only [center,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,
      Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
    rw [count_eq]
    unfold boundary
    dsimp [d,z]
    have pn : (p:ℂ)-1≠0 := by exact_mod_cast (ne_of_gt px)
    field_simp;ring
  rw [m,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)] at bound
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos px)).mp bound

end BoxCount

namespace BoxCount

/-- First and second finite differences of the power function. -/
lemma finite_differences (x : ℝ) (hx : 2≤x) (n : ℕ) :
    x*((x-1)^n-(x-2)^n) ≤ (n:ℝ)*x^n ∧
    0≤ x^n-2*(x-1)^n+(x-2)^n ∧
    x^2*(x^n-2*(x-1)^n+(x-2)^n) ≤ (n:ℝ)^2*x^n ∧
    x*(x^n-(x-2)^n) ≤ (2*n:ℝ)*x^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have xp : 0≤x := by linarith
    have a : 0≤x-2 := by linarith
    have b : 0≤x-1 := by linarith
    have A := pow_le_pow_left₀ a (show x-2≤x-1 by linarith) n
    have B := pow_le_pow_left₀ b (show x-1≤x by linarith) n
    have r := ih.1
    have t := ih.2.2.1
    have v := ih.2.2.2
    simp only [pow_succ x,pow_succ (x-1),pow_succ (x-2),Nat.cast_add_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right r xp,mul_le_mul_of_nonneg_right A xp,
        mul_le_mul_of_nonneg_right B xp]
    refine ⟨?_,?_,?_⟩
    · nlinarith only [mul_nonneg xp ih.2.1,A]
    · nlinarith only [mul_le_mul_of_nonneg_right t xp,mul_le_mul_of_nonneg_right r xp,
        mul_nonneg (pow_nonneg xp n) xp]
    · nlinarith only [mul_le_mul_of_nonneg_right v xp,mul_le_mul_of_nonneg_right (A.trans B) xp]

lemma center_close (p s : ℕ) (p2 : 2≤p) (hs : 2≤ s) :
    |center p s-(p:ℝ)^(s-1)|≤((s:ℝ)^2+2*((s:ℝ)+1))*(p:ℝ)^(s-2) := by
  let x := (p:ℝ)
  have hx : 2≤x := by dsimp [x]; exact_mod_cast p2
  have xp : 0<x := by linarith
  have a : 0≤x-2 := by linarith
  have v : 0<x-1 := by linarith
  obtain ⟨_,b0,bb,_⟩ := finite_differences x hx s
  have eq : x^s=x^(s-2)*x^2 := by rw [←pow_add];congr 1;omega
  have bound : x^s-2*(x-1)^s+(x-2)^s ≤ (s:ℝ)^2*x^(s-2) := by
    rw [eq] at bb
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos xp)).mp
    nlinarith only [bb,eq]
  let L := (x-2)^(s+1)/(x-1)^2
  have high : L≤ x^(s-1) := by
    apply (div_le_iff₀ (sq_pos_of_pos v)).mpr
    rw [show s+1=(s-1)+2 by omega,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ a (by linarith) _) (pow_le_pow_left₀ a (by linarith) _)
      (pow_nonneg a _) (pow_nonneg xp.le _)
  have low : (x-2)^(s+1)/x^2≤L := by
    unfold L
    exact div_le_div_of_nonneg_left (pow_nonneg a _) (sq_pos_of_pos v)
      (pow_le_pow_left₀ v.le (by linarith) 2)
  have d := (finite_differences x hx (s+1)).2.2.2
  have w : x^s*x = x^(s+1) := (pow_succ x s).symm
  have M : x^(s-1)*x^3=x^(s+1)*x := by rw [←pow_add,←pow_succ];congr 1;omega
  have N : x^(s-2)*x^3=x^(s+1) := by rw [←pow_add];congr 1;omega
  have gap : x^(s-1)-L ≤ 2*((s:ℝ)+1)*x^(s-2) := by
    have h := (div_le_iff₀ (sq_pos_of_pos xp)).mp low
    apply (mul_le_mul_iff_left₀ (pow_pos xp 3)).mp
    simp only [Nat.cast_add_one] at d
    nlinarith only [d,mul_le_mul_of_nonneg_right h xp.le,M,N]
  change |(x^s-2*(x-1)^s+(x-2)^s+L)-x^(s-1)|≤_
  apply abs_le.mpr
  change -( ((s:ℝ)^2+2*((s:ℝ)+1))*x^(s-2))≤_ ∧ _≤((s:ℝ)^2+2*((s:ℝ)+1))*x^(s-2)
  constructor
  · nlinarith only [gap,b0,mul_nonneg (sq_nonneg (s:ℝ)) (pow_nonneg xp.le (s-2))]
  · nlinarith only [high,bound,mul_nonneg (show 0≤2*((s:ℝ)+1) by positivity) (pow_nonneg xp.le (s-2))]

variable {p : ℕ} [Fact p.Prime]
theorem large_dimension (s : ℕ) (hs : 5≤ s) (u : U p) :
    |(count s (u:ZMod p):ℝ)-(p:ℝ)^(s-1)| ≤ ((s:ℝ)^2+2*((s:ℝ)+1)+1)*(p:ℝ)^(s-2) := by
  have p2 : 2≤p := Nat.Prime.two_le Fact.out
  have h := direct_bound s u
  have c := center_close p s p2 (by omega)
  have R : (Real.sqrt p)^(s+1)≤(p:ℝ)^(s-2) := by
    have hp : 1≤Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.Prime.one_le Fact.out))
    have en : s+1≤2*(s-2) := by omega
    apply (pow_le_pow_right₀ hp en).trans_eq
    rw [pow_mul,Real.sq_sqrt (by positivity)]
  have H := abs_add_le ((count s (u:ZMod p):ℝ)-center p s) (center p s-(p:ℝ)^(s-1))
  rw [sub_add_sub_cancel] at H
  nlinarith only [H,h,c,R]
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def reference (p s : ℕ) : ℝ :=
  (p:ℝ)^s-2*(p-1)^s+(p-2)^s+
  ((p-2)^(s+1)-(-1)^(s+1)/p^(s+1))/(p-1)^2

noncomputable def normalized (d : ℕ) (t : U p) : ℂ :=
  rawK d t / (Real.sqrt p:ℂ)^(d-1)

noncomputable def correlation (d : ℕ) (u : U p) : ℂ :=
  ∑ t : U p, normalized d t * normalized d ((-u)*t) * star (normalized d t)

lemma rescale (s : ℕ) (u : U p) :
    traceSum (s+1) u=((Real.sqrt p:ℂ)^s)^3 * correlation (s+1) u := by
  have hP : (0:ℝ)<p := by exact_mod_cast (Nat.Prime.pos Fact.out : 0<p)
  have r0 : (Real.sqrt p:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hP).ne'
  unfold traceSum correlation
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [normalized,Nat.add_one_sub_one,star_div₀,star_pow,Complex.star_def,Complex.conj_ofReal]
  field_simp

theorem transfer (s : ℕ) (hs : 2≤ s) (u : U p) :
    (count s (u:ZMod p):ℂ)-(reference p s:ℂ) =
      (Real.sqrt p:ℂ)^(s-2) * correlation (s+1) u := by
  have hP : (0:ℝ)<p := by exact_mod_cast (Nat.Prime.pos Fact.out : 0<p)
  have hL : (1:ℝ)<p := by exact_mod_cast (Nat.Prime.one_lt Fact.out : 1<p)
  have p0 : (p:ℂ)≠0 := by exact_mod_cast hP.ne'
  have l0 : (p:ℂ)-1≠0 := by exact_mod_cast (sub_ne_zero.mpr hL.ne')
  have rr : (Real.sqrt p:ℂ)^2=(p:ℂ) := by exact_mod_cast Real.sq_sqrt hP.le
  have scale : ((Real.sqrt p:ℂ)^s)^3=(p:ℂ)^(s+1)*(Real.sqrt p:ℂ)^(s-2) := by
    rw [←rr,←pow_mul,←pow_mul,←pow_add]
    congr 1;omega
  have h := affine_identity s u
  rw [rescale,scale,mul_pow] at h
  simp only [boundary] at h
  simp only [reference,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Complex.ofReal_neg,Complex.ofReal_one]
  field_simp
  linear_combination -h

theorem transfer_bound (s : ℕ) (hs : 2≤ s) (u : U p) (C : ℝ)
    (h : ‖correlation (s+1) u‖≤C*Real.sqrt p) :
    |(count s (u:ZMod p):ℝ)-reference p s|≤ C*(Real.sqrt p)^(s-1) := by
  have e := congrArg norm (transfer s hs u)
  have cast_eq : (count s (u:ZMod p):ℂ)-(reference p s:ℂ) =
      Complex.ofReal ((count s (u:ZMod p):ℝ)-reference p s) := by simp
  rw [cast_eq,Complex.norm_real, Real.norm_eq_abs,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at e
  rw [e,show s-1=s-2+1 by omega,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg (Real.sqrt_nonneg (p:ℝ)) (s-2))]
end BoxCount

namespace BoxCount
open Finset
variable {G : Type*} [Fintype G] [CommGroup G]

lemma sum_dilate (f : G → ℂ) (a : G) : (∑ t,f (t*a))=∑ t,f t :=
  Equiv.sum_comp (Equiv.mulRight a) f

variable {p : ℕ} [Fact p.Prime]
lemma mass_K (d : ℕ) (a : U p) : ∑ t : U p,rawK d (t*a)=(-1)^d := by
  rw [sum_dilate]
  simp only [←k_plus,total_powers]
  congr 1
  simpa [plus] using shifted_ortho (p:=p) 1

lemma raw_next (d : ℕ) (t b : U p) :
    rawK (d+1) (b*t) = ∑ x : U p, rawK d (x*t)*plus (x⁻¹*b) := by
  rw [←k_plus,powers,conv_apply,←sum_dilate _ t]
  apply sum_congr rfl;intro x _
  rw [k_plus]
  congr 2
  rw [mul_inv_rev]
  calc
    t⁻¹*x⁻¹*(b*t) = (t⁻¹*t)*(x⁻¹*b) := by ac_rfl
    _ = _ := by simp

lemma gram_seed (x y : U p) :
    ∑ b : U p, plus (x⁻¹*b)*star (plus (y⁻¹*b)) =
      (if x=y then (p:ℂ) else 0)-1 := by
  have e (b : U p) : plus (x⁻¹*b)*star (plus (y⁻¹*b)) =
      ZMod.stdAddChar ((((x:ZMod p)⁻¹-(y:ZMod p)⁻¹))*(b:ZMod p)) := by
    simp only [plus,Units.val_mul,Units.val_inv_eq_inv_val,Complex.star_def,
      ←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
    congr 1;ring
  simp only [e,shifted_ortho,sub_eq_zero,inv_inj,Units.val_inj]

noncomputable def gram (d : ℕ) (t v : U p) :=
  ∑ b : U p, rawK d (b*t) * star (rawK d (b*v))

lemma gram_step (d : ℕ) (t v : U p) :
    gram (d+1) t v = (p:ℂ)*gram d t v-1 := by
  classical
  let f := fun x : U p => rawK d (x*t)
  let g := fun x : U p => star (rawK d (x*v))
  have e (x y b : U p) :
      (f x*plus (x⁻¹*b)) * star (rawK d (y*v)*plus (y⁻¹*b)) =
        (f x*g y)*(plus (x⁻¹*b)*star (plus (y⁻¹*b))) := by rw [star_mul'];unfold g;ring
  have h (b : U p) : rawK (d+1) (b*t)*star (rawK (d+1) (b*v)) =
      ∑ x : U p, ∑ y : U p, (f x*g y)*(plus (x⁻¹*b)*star (plus (y⁻¹*b))) := by
    simp only [raw_next,star_sum,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => e x y b))
  have flip (x : U p) :
      (∑ b : U p,∑ y : U p,(f x*g y)*(plus (x⁻¹*b)*star (plus (y⁻¹*b)))) =
      ∑ y : U p,(f x*g y)*((if x=y then (p:ℂ) else 0)-1) := by
    rw [sum_comm];simp only [←mul_sum,gram_seed]
  have both : (∑ x,f x)*(∑ y,g y)=1 := by
    simp only [f,g,←star_sum,mass_K,star_pow,star_neg,star_one,←mul_pow,neg_mul_neg,one_mul,one_pow]
  unfold gram
  simp only [h]
  rw [sum_comm]
  simp only [flip,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    ←sum_mul,←mul_sum,both]
  simp [f,g,mul_comm]

theorem gram_closed (d : ℕ) (t v : U p) :
    ((p:ℂ)-1)*gram d t v =
      ((p:ℂ)-1)*p^d*(if t=v then 1 else 0)-(p^d-1) := by
  classical
  induction d with
  | zero =>
    simp only [gram,←k_plus,powers,delta,pow_zero,sub_self,sub_zero,mul_one]
    have h (b a : U p) : b*a=1 ↔ b=a⁻¹ := by
      constructor
      · intro he;simpa [mul_assoc] using congrArg (fun q => q*a⁻¹) he
      · intro he;simp [he]
    simp only [h,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,inv_inj]
    split_ifs <;> simp
  | succ d ih =>
    rw [gram_step,pow_succ]
    linear_combination (p:ℂ)*ih
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]
noncomputable def applyK (d : ℕ) (f : U p → ℂ) (b : U p) := ∑ t,f t*rawK d (b*t)

theorem square_transform (d : ℕ) (f : U p → ℂ) :
    ((p:ℂ)-1)*∑ b : U p,applyK d f b*star (applyK d f b) =
    ((p:ℂ)-1)*p^d*(∑ t,f t*star (f t))-(p^d-1)*(∑ t,f t)*star (∑ t,f t) := by
  classical
  let F := fun t v => f t*star (f v)
  have e (b : U p) : applyK d f b*star (applyK d f b) =
      ∑ t : U p, ∑ v : U p, F t v*(rawK d (b*t)*star (rawK d (b*v))) := by
    simp only [applyK,star_sum,star_mul',sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro y _
    unfold F;ring
  have collect (t : U p) : (∑ b, ∑ v, F t v*(rawK d (b*t)*star (rawK d (b*v)))) =
      ∑ v, F t v*gram d t v := by
    rw [sum_comm];simp only [gram,mul_sum]
  simp only [e]
  rw [sum_comm]
  simp only [collect,mul_sum]
  have step (t v : U p) : ((p:ℂ)-1)*(F t v*gram d t v)=
      (if t=v then ((p:ℂ)-1)*p^d*F t v else 0) - (p^d-1)*F t v := by
    have h := gram_closed d t v
    split_ifs at h ⊢ <;> linear_combination F t v*h
  simp only [step,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,F,←mul_sum,←sum_mul,←star_sum]
  ring

theorem raw_error (s : ℕ) (u : U p) :
    (p:ℂ)^(s+1)*((count s (u:ZMod p):ℂ)-(reference p s:ℂ))=traceSum (s+1) u := by
  have hP : (0:ℝ)<p := by exact_mod_cast (Nat.Prime.pos Fact.out : 0<p)
  have hL : (1:ℝ)<p := by exact_mod_cast (Nat.Prime.one_lt Fact.out : 1<p)
  have p0 : (p:ℂ)≠0 := by exact_mod_cast hP.ne'
  have l0 : (p:ℂ)-1≠0 := by exact_mod_cast (sub_ne_zero.mpr hL.ne')
  have h := affine_identity s u
  simp only [boundary,mul_pow] at h
  simp only [reference,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Complex.ofReal_neg,Complex.ofReal_one]
  field_simp
  linear_combination -h

lemma weighted (d : ℕ) (u : U p) :
    applyK d (fun t : U p => (‖rawK d t‖^2:ℝ)) (-u)=traceSum d u := by
  unfold applyK traceSum
  apply sum_congr rfl;intro t _
  change ((‖rawK d t‖^2:ℝ):ℂ)*_=_
  rw [Complex.ofReal_pow,←Complex.mul_conj']
  change _ = _ * _ * (starRingEnd ℂ) _
  ring

theorem variance_count (s : ℕ) :
    ((p:ℝ)-1)*((p:ℝ)^(s+1))^2 *
         (∑ u : U p, ((count s (u:ZMod p):ℝ)-reference p s)^2) =
      ((p:ℝ)-1)*p^(s+1)*(∑ t : U p, ‖rawK (s+1) t‖^4) -
        (p^(s+1)-1)*(∑ t : U p, ‖rawK (s+1) t‖^2)^2 := by
  classical
  let f := fun t : U p => ((‖rawK (s+1) t‖^2:ℝ):ℂ)
  have h := square_transform (s+1) f
  have arg (u : U p) : u*(-1)= -u := by simp
  rw [←sum_dilate _ (-1 : U p)] at h
  simp only [arg,f,weighted,←raw_error,Complex.star_def,map_mul,map_pow,Complex.conj_natCast,
    map_sub,Complex.conj_ofReal] at h
  have term (u : U p) : (p:ℂ)^(s+1)*((count s (u:ZMod p):ℂ)-(reference p s:ℂ))*
      ((p:ℂ)^(s+1)*((count s (u:ZMod p):ℂ)-(reference p s:ℂ))) =
      ((p:ℂ)^(s+1))^2 * ((count s (u:ZMod p):ℂ)-(reference p s:ℂ))^2 := by ring
  simp only [term,←mul_sum,map_sum,Complex.conj_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.ofReal_pow] at h
  have q (t : U p) : (‖rawK (s+1) t‖:ℂ)^2*(‖rawK (s+1) t‖:ℂ)^2=(‖rawK (s+1) t‖:ℂ)^4 := by ring
  simp only [q] at h
  linear_combination h
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]
lemma total_trace (d : ℕ) : ∑ u : U p,traceSum d u = (-1)^d*gram d (1:U p) 1 := by
  classical
  unfold traceSum gram
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro t _
  have f (u : U p) : rawK d t*rawK d ((-u)*t)*star (rawK d t) =
      rawK d (u*(-t))*(rawK d t*star (rawK d t)) := by rw [neg_mul,mul_neg];ring
  simp only [f,←sum_mul,mass_K,mul_one]

theorem mean_count (s : ℕ) :
    ((p:ℂ)-1)*(∑ u : U p,(count s (u:ZMod p):ℂ)) =
    ((p:ℂ)-1)^2*boundary p s+((p:ℂ)-2)^(s+1)+((p:ℂ)-2)*(-1)^(s+1) := by
  classical
  let d := s+1
  have p0 : (p:ℂ)≠0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out : p≠0)
  have L0 : (p:ℂ)-1≠0 := by
    have hl : (1:ℝ)<p := by exact_mod_cast (Nat.Prime.one_lt Fact.out : 1<p)
    exact_mod_cast (sub_ne_zero.mpr hl.ne')
  have h := congrArg (fun f : U p → ℂ => ∑ u,f u)
    (funext (fun u : U p => raw_error s u))
  change (∑ u : U p,(p:ℂ)^d*((count s (u:ZMod p):ℂ)-(reference p s:ℂ)))=∑ u : U p,traceSum d u at h
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,unit_card,total_trace] at h
  have g := gram_closed d (1:U p) 1
  simp only [ite_true,mul_one] at g
  have m : ((p:ℂ)-1)*(reference p s:ℂ) =
      ((p:ℂ)-1)*boundary p s+(((p:ℂ)-2)^d-(-1)^d/(p:ℂ)^d)/((p:ℂ)-1) := by
    simp only [reference,boundary,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
      Complex.ofReal_neg,Complex.ofReal_one,d]
    field_simp
  rw [m] at h
  field_simp at h
  apply (mul_left_cancel₀ (pow_ne_zero d p0))
  change (p:ℂ)^d*(_ * _ ) = (p:ℂ)^d*(_+((p:ℂ)-2)*(-1)^d)
  linear_combination h + (-1:ℂ)^d*g
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev k (p : ℕ) := ZMod p

lemma count_univ (s : ℕ) (u : k p) :
    (count s u:ℂ) = ∑ x : Fin s → k p,ind (eqn u x) := by
  classical exact (sum_boole _ _).symm

lemma one_var (u : k p) : (count 1 u:ℂ)=∑ x : k p,ind ((1-x)*(1-x)=u*x) := by
  rw [count_univ,←Equiv.sum_comp (Equiv.funUnique (Fin 1) (k p)).symm]
  simp [eqn,xp,yp]

lemma two_var (u : k p) : (count 2 u:ℂ)=∑ x : k p,∑ y : k p,ind ((1-x)*(1-y)*(1-x*y)=u*x*y) := by
  rw [count_univ,←Equiv.sum_comp (finTwoArrowEquiv (k p)).symm,Fintype.sum_prod_type]
  simp [eqn,xp,yp,Fin.prod_univ_two,mul_assoc]

lemma sum_affine (a b : k p) (ha : a≠0) (f : k p → ℂ) :
    ∑ x : k p, f (a*x+b) = ∑ x : k p,f x := by
  let e : k p ≃ k p :=
    {toFun := fun x => a*x+b,invFun := fun y => (y-b)/a,
     left_inv := by intro x;field_simp;ring,
     right_inv := by intro x;field_simp;ring}
  exact Equiv.sum_comp e f

lemma two_nz (hp : p≠2) : (2:k p)≠0 := by
  have hc : ringChar (ZMod p)≠2 := by simpa [ZMod.ringChar_zmod_n] using hp
  intro h
  apply Ring.neg_one_ne_one_of_char_ne_two hc
  linear_combination -h

lemma sum_ind {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    ∑ x : X,ind (P x) = ((univ.filter P).card:ℂ) := by
  calc
    _ = ∑ x : X, if P x then (1:ℂ) else 0 := by
      apply sum_congr rfl;intro x _;by_cases hx : P x <;> simp [ind,hx]
    _ = _ := sum_boole _ _

lemma roots (hp : p≠2) (b : k p) :
    ∑ x : k p,ind (x^2=b) = (quadraticChar (k p) b:ℂ)+1 := by
  classical
  have hc : ringChar (ZMod p)≠2 := by simpa [ZMod.ringChar_zmod_n] using hp
  have h := quadraticChar_card_sqrts hc b
  have e : (univ.filter (fun x : k p => x^2=b))=({x : k p | x^2=b} : Set (k p)).toFinset := by ext;simp
  rw [←e] at h
  calc
    _ = ((univ.filter (fun x : k p => x^2=b)).card:ℂ) := sum_ind _
    _ = _ := by exact_mod_cast h

lemma quadratic_fiber (hp : p≠2) (a b c : k p) (ha : a≠0) :
    ∑ y : k p,ind (a*y^2+b*y+c=0) = (quadraticChar (k p) (b^2-4*a*c):ℂ)+1 := by
  have hn := mul_ne_zero (two_nz hp) ha
  have h (y : k p) : a*y^2+b*y+c=0 ↔ (2*a*y+b)^2=b^2-4*a*c := by
    constructor
    · intro e;linear_combination 4*a*e
    · intro e
      have q : (2:k p)*(2*a)*(a*y^2+b*y+c)=0 := by linear_combination e
      exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (two_nz hp) hn)
  simp only [h]
  exact (sum_affine (2*a) b hn (fun x => ind (x^2=b^2-4*a*c))).trans (roots hp _)

theorem one_answer (hp : p≠2) (u : k p) :
    (count 1 u:ℤ)=quadraticChar (k p) (u*(u+4))+1 := by
  have h (x : k p) : (1-x)*(1-x)=u*x ↔ 1*x^2+(-(u+2))*x+1=0 := by
    constructor <;> intro e <;> linear_combination e
  have q := one_var u
  simp only [h,quadratic_fiber hp 1 (-(u+2)) 1 one_ne_zero] at q
  rw [show (-(u+2))^2-4*1*1=u*(u+4) by ring] at q
  exact_mod_cast q

def quartic (u x : k p) := (x^2-u*x-1)^2-4*(x*(1-x))*(1-x)

theorem two_answer (hp : p≠2) (u : U p) :
    (count 2 (u:k p):ℤ)=(p:ℤ)-2+∑ x : k p,quadraticChar (k p) (quartic (u:k p) x) := by
  classical
  have h (x : k p) :
      (∑ y : k p,ind ((1-x)*(1-y)*(1-x*y)=(u:k p)*x*y)) =
      (quadraticChar (k p) (quartic (u:k p) x):ℂ)+1-ind (x=0)-ind (x=1) := by
    by_cases s0 : x=0
    · subst x
      simp [quartic,ind,sub_eq_zero]
    by_cases s1 : x=1
    · subst x
      simp [quartic,ind,u.ne_zero,quadraticChar_sq_one' u.ne_zero]
    have e (y : k p) : (1-x)*(1-y)*(1-x*y)=(u:k p)*x*y ↔
        (x*(1-x))*y^2+(x^2-(u:k p)*x-1)*y+(1-x)=0 := by
      constructor <;> intro v <;> linear_combination v
    simp_rw [e]
    rw [quadratic_fiber hp _ _ _ (mul_ne_zero s0 (sub_ne_zero.mpr (Ne.symm s1)))]
    simp [quartic,ind,s0,s1]
  have q := two_var (u:k p)
  simp_rw [h] at q
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one] at q
  have unit (a : k p) : (∑ x : k p,ind (x=a))=1 := by
    rw [sum_ind]
    have eq : univ.filter (fun x : k p => x=a)=({a} : Finset (k p)) := by ext z;simp
    rw [eq];simp
  simp only [unit] at q
  have c : (count 2 (u:k p):ℂ)=(p:ℂ)-2+∑ x : k p,(quadraticChar (k p) (quartic (u:k p) x):ℂ) := by
    linear_combination q
  exact_mod_cast c
end BoxCount

namespace BoxCount
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma quadratic_sum (hp : p≠2) (A B : k p) (hn : A^2-4*B≠0) :
    (∑ x : k p, quadraticChar (k p) (x^2+A*x+B)) = -1 := by
  classical
  have h2 := two_nz hp
  let v := A/2
  have hcol (z : k p) : (∑ x : k p,ind ((2*z-A)*x=B-z^2))=1-ind (z=v) := by
    by_cases hv : z=v
    · subst z
      have eq : 2*v-A=0 := by dsimp [v];field_simp;ring
      have ne : B-v^2≠0 := by
        intro H;apply hn
        dsimp [v] at H
        field_simp at H
        linear_combination -H
      simp [eq,ind,Ne.symm ne]
    · have g : 2*z-A≠0 := by
        intro e;apply hv;apply (eq_div_iff h2).mpr;linear_combination e
      have e (x : k p) : (2*z-A)*x=B-z^2 ↔ x=(B-z^2)/(2*z-A) := by
        rw [eq_div_iff g,mul_comm x]
      simp [e,ind,hv]
  have row (x : k p) : (∑ z : k p, ind ((2*z-A)*x=B-z^2)) =
      (quadraticChar (k p) (x^2+A*x+B):ℂ)+1 := by
    have e (z : k p) : (2*z-A)*x=B-z^2 ↔ (1*z+x)^2=x^2+A*x+B := by
      constructor <;> intro h <;> linear_combination h
    simp_rw [e]
    exact (sum_affine 1 x one_ne_zero _).trans (roots hp _)
  have E := sum_comm (f:=fun (x z : k p) => ind ((2*z-A)*x=B-z^2))
    (s:=univ) (t:=univ)
  simp_rw [row,hcol] at E
  have unit : (∑ z : k p, ind (z=v))=1 := by
    rw [sum_ind]
    have eq : univ.filter (fun x : k p => x=v)=({v} : Finset (k p)) := by ext z;simp
    rw [eq];simp
  simp only [sum_add_distrib,sum_sub_distrib,unit] at E
  have C : (∑ x : k p,(quadraticChar (k p) (x^2+A*x+B):ℂ)) = -1 := by linear_combination E
  exact_mod_cast C

lemma node (hp : p≠2) (u : U p) (hu : (u:k p)^2+27=0) :
    ∃ r : k p, r^2+r+1=0 ∧ (u:k p)=6*r+3 ∧ (3:k p)≠0 := by
  have h3 : (3:k p)≠0 := by
    intro eq
    have H : (u:k p)^2=0 := by linear_combination hu-9*eq
    exact u.ne_zero (sq_eq_zero_iff.mp H)
  have h6 : (6:k p)≠0 := by rw [show (6:k p)=2*3 by norm_num];exact mul_ne_zero (two_nz hp) h3
  refine ⟨((u:k p)-3)/6,?_,?_,h3⟩
  · field_simp;linear_combination hu
  · field_simp;ring

theorem singular_count (hp : p≠2) (u : U p) (hu : (u:k p)^2+27=0) :
    (count 2 (u:k p):ℤ)=(p:ℤ)-4 := by
  classical
  obtain ⟨r,hr,ur,h3⟩ := node hp u hu
  let A := -10*(r+1)
  have r0 : r≠0 := by intro e;simp [e] at hr
  have ne : A^2-4*r≠0 := by
    have eq : A^2-4*r=2^5*3*r := by unfold A;linear_combination 100*hr
    rw [eq];exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (two_nz hp)) h3) r0
  let H := fun x => x^2+A*x+r
  have fac (x : k p) : quartic (u:k p) x=(x-r)^2*H x := by
    rw [ur]
    unfold quartic H A
    linear_combination (10*r*x-r+15*x^2+2*x+1)*hr
  have atR : H r = 3^2 := by unfold H A;linear_combination -9*hr
  have char (x : k p) : quadraticChar (k p) (quartic (u:k p) x) =
      quadraticChar (k p) (H x) - (if x=r then 1 else 0) := by
    rw [fac,map_mul]
    by_cases e : x=r
    · subst x;simp [atR,quadraticChar_sq_one' h3]
    · simp [e,quadraticChar_sq_one' (sub_ne_zero.mpr e)]
  rw [two_answer hp]
  simp only [char,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  dsimp only [H]
  rw [quadratic_sum hp A r ne]
  ring
end BoxCount

namespace BoxCount
open Finset
lemma match_N {p : ℕ} [Fact p.Prime] (s : ℕ) (u : ZMod p) : OMA.S_mo_447507.N p s u=count s u := by
  classical
  unfold OMA.S_mo_447507.N count
  apply congrArg Finset.card
  ext x
  constructor <;> intro h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
lemma match_K {p : ℕ} [Fact p.Prime] (d : ℕ) (a : U p) : OMA.S_mo_447507.K d a=rawK d a := rfl
end BoxCount

theorem OMA.solution : type_of% @OMA.S_mo_447507.main := by
  intro p hp s u
  simp only [BoxCount.match_N,BoxCount.match_K]
  change _ = BoxCount.traceSum (s+1) u ∧ _
  exact ⟨BoxCount.raw_error s u,BoxCount.direct_bound s u,fun h => BoxCount.large_dimension s h u,
    BoxCount.variance_count s,fun h => BoxCount.one_answer h _,fun h => BoxCount.two_answer h u,
    (fun h => BoxCount.singular_count h u),BoxCount.mean_count s⟩
