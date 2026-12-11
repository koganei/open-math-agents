import OMAReductions.R_mo_224253_R1
import Mathlib

-- Source: https://mathoverflow.net/questions/224253
-- Credit: @koganei, @balacccpbule-ux, @tewald2024, @gabrielmontufar

/-!
# Logarithmic growth for partitions into positive odd vectors

The proof establishes the first estimate in Binzhou Xia's question as formalized
by the project. It also discharges H1 of the saddle-point reduction in PR 180486.
Bounded geometric multiplicities give a finite partition function for arbitrary
positive coordinate prices. Its limiting logarithm controls the mass of nearby
coordinate totals. Within each fiber at those totals, one or two odd parts
complete the partition to the exact diagonal.
-/

namespace OddDiagonal
open Finset
abbrev Vec (r : ℕ) := Fin r → ℕ
abbrev V (r n : ℕ) := Fin r → Fin n
abbrev Cfg (r n : ℕ) := V r n → Fin (n+1)

def val {r n : ℕ} (v : V r n) : Vec r := fun i => 2*(v i).val+1
def total {r n : ℕ} (w : Cfg r n) (i : Fin r) := ∑ v,(w v).val*val v i
def numParts {r n : ℕ} (w : Cfg r n) := ∑ v,(w v).val
def emit {r n : ℕ} (w : Cfg r n) : Multiset (Vec r) :=
  ∑ v,Multiset.replicate (w v).val (val v)
def actual {r : ℕ} (m : Multiset (Vec r)) (i : Fin r) := (m.map (fun v => v i)).sum
def isOdd {r : ℕ} (m : Multiset (Vec r)) := ∀ v∈m,∀ i,Odd (v i)
abbrev Dia (r n : ℕ) := {m : Multiset (Vec r) // isOdd m ∧ ∀ i,actual m i=n}

lemma val_inj {r n : ℕ} : Function.Injective (val (r:=r) (n:=n)) := by
  intro v w h;funext i;apply Fin.ext;have h' := congrFun h i;unfold val at h';omega

def countHom {α : Type*} [DecidableEq α] (a : α) : Multiset α →+ ℕ := {toFun:=Multiset.count a,map_zero':=by simp,map_add':=by intros;simp}
def coordHom {r : ℕ} (i : Fin r) : Multiset (Vec r) →+ ℕ where
  toFun m := actual m i
  map_zero' := by simp [actual]
  map_add' m n := by simp [actual]

lemma actual_emit {r n : ℕ} (w : Cfg r n) (i : Fin r) : actual (emit w) i=total w i := by
  change coordHom i (∑ v,_) = _
  rw [map_sum]
  simp [coordHom,actual,total]

lemma emit_count {r n : ℕ} (w : Cfg r n) (v : V r n) :
    (emit w).count (val v)=(w v).val := by
  classical
  change countHom (val v) (∑ q : V r n,Multiset.replicate (w q).val (val q)) = _
  rw [map_sum]
  simp [countHom,Multiset.count_replicate,val_inj.eq_iff]

lemma emit_inj {r n : ℕ} : Function.Injective (emit (r:=r) (n:=n)) := by
  intro u v e;funext a;apply Fin.ext
  rw [←emit_count u a,e,emit_count]

lemma emit_odd {r n : ℕ} (w : Cfg r n) : isOdd (emit w) := by
  intro v hv i
  unfold emit at hv
  have f (S : Finset (V r n)) :
      ∀ b∈ ∑ a∈S,Multiset.replicate (w a).val (val a), ∃ a : V r n, b=val a := by
    classical induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      intro b hb
      rw [sum_insert ha,Multiset.mem_add] at hb
      rcases hb with h|h
      · exact ⟨a,(Multiset.eq_of_mem_replicate h)⟩
      · exact ih b h
  obtain ⟨a,ha⟩ := f univ v hv
  exact ⟨(a i).val,by rw [ha];rfl⟩

lemma parity {r n : ℕ} (w : Cfg r n) (i : Fin r) : total w i%2=numParts w%2 := by
  have e : total w i=2*(∑ v,(w v).val*(v i).val)+numParts w := by
    simp only [total,numParts,val,mul_add,mul_one,sum_add_distrib,mul_sum,mul_assoc,mul_comm]
  omega

lemma member_size {r : ℕ} {m : Multiset (Vec r)} {v : Vec r} (h : v∈m) (i : Fin r) : v i ≤ actual m i := by
  obtain ⟨b,e⟩ := Multiset.exists_cons_of_mem h
  rw [e];simp [actual]

lemma parts_le {r : ℕ} (m : Multiset (Vec r)) (h : isOdd m) (i : Fin r) : m.card≤actual m i := by
  induction m using Multiset.induction_on with
  | empty => simp [actual]
  | cons a m ih =>
    have ax := h a (by simp) i
    have tail := ih (fun b hb => h b (by simp [hb]))
    simp only [actual,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at *
    obtain ⟨z,hz⟩ := ax;omega

lemma exists_val {r n : ℕ} (m : Dia r n) {x : Vec r} (hx : x∈m.val) :
    ∃ v : V r n, val v=x := by
  choose z hz using m.property.1 x hx
  have bound (i : Fin r) : z i<n := by
    have e := member_size hx i;rw [m.property.2] at e
    have := hz i;omega
  exact ⟨fun i => ⟨z i,bound i⟩,funext (fun i => (hz i).symm)⟩

noncomputable def record {r n : ℕ} (hr : 0<r) (m : Dia r n) : Cfg r n := by
  classical exact fun v => ⟨m.val.count (val v),by
    have h := parts_le m.val m.property.1 (⟨0,hr⟩ : Fin r)
    rw [m.property.2] at h
    exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans h)⟩

lemma record_inj {r n : ℕ} (hr : 0<r) : Function.Injective (record (n:=n) hr) := by
  classical
  intro a b h;apply Subtype.ext;apply Multiset.ext.mpr
  intro x
  by_cases hx : ∃ v : V r n,val v=x
  · obtain ⟨v,rfl⟩ := hx;exact congrArg Fin.val (congrFun h v)
  · have na : x∉a.val := fun h => hx (exists_val a h)
    have nb : x∉b.val := fun h => hx (exists_val b h)
    simp [Multiset.count_eq_zero.mpr na,Multiset.count_eq_zero.mpr nb]

lemma restored {r n : ℕ} (hr : 0<r) (m : Dia r n) : emit (record hr m)=m.val := by
  classical
  apply Multiset.ext.mpr;intro x
  by_cases h : ∃ v : V r n,val v=x
  · obtain ⟨v,rfl⟩ := h;rw [emit_count];rfl
  · have f : countHom x (emit (record hr m))=0 := by
      unfold emit;rw [map_sum]
      apply sum_eq_zero;intro a _;simp [countHom,Multiset.count_replicate,show val a≠x from fun H => h ⟨a,H⟩]
    exact f.trans (Multiset.count_eq_zero.mpr (fun h' => h (exists_val m h'))).symm

lemma total_record {r n : ℕ} (hr : 0<r) (m : Dia r n) (i : Fin r) : total (record hr m) i=n := by
  rw [←actual_emit,restored,m.property.2]

lemma diagonal_equiv {r n : ℕ} (hr : 0<r) :
    Nonempty (Dia r n ≃ {w : Cfg r n // ∀ i,total w i=n}) := by
  exact ⟨{ toFun:=fun m => ⟨record hr m,total_record hr m⟩,
           invFun:=fun w => ⟨emit w.val,emit_odd w.val,fun i => (actual_emit w.val i).trans (w.property i)⟩,
           left_inv:=fun m => Subtype.ext (restored hr m),
           right_inv:=fun w => Subtype.ext (emit_inj (restored hr _)) }⟩
end OddDiagonal

namespace OddDiagonal
open Finset OMA.S_mo_224253
noncomputable def pad {r : ℕ} (j : Fin r) (n : ℕ) (a : Vec r) : Multiset (Vec r) :=
  if (n-a j)%2=1 then {fun i => n-a i} else
    ((fun _ => 1) ::ₘ {fun i => n-a i-1})

lemma pad_ok {r n : ℕ} (j : Fin r) (a : Vec r)
    (small : ∀ i,a i+2≤n) (same : ∀ i,a i%2=a j%2) :
    isOdd (pad j n a) ∧ ∀ i,actual (pad j n a) i=n-a i := by
  have equal (i : Fin r) : (n-a i)%2=(n-a j)%2 := by
    have := small i;have := small j;have := same i;omega
  by_cases h : (n-a j)%2=1
  · rw [pad,if_pos h];constructor
    · intro v hv i
      simpa only [Multiset.mem_singleton.mp hv,Nat.odd_iff] using (equal i).trans h
    · intro i;simp [actual]
  · rw [pad,if_neg h];constructor
    · intro v hv i
      rcases Multiset.mem_cons.mp hv with e|e
      · subst v;exact odd_one
      · rw [Multiset.mem_singleton.mp e,Nat.odd_iff];change (n-a i-1)%2=1;have := equal i;have := small i;omega
    · intro i;simp only [actual,Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton]
      have := small i;omega

/-- Each fixed vector of nearby coordinate totals injects into the exact
diagonal by the same addition of one or two odd parts. -/
theorem near_bound {r n : ℕ} (hr : 0<r) (S : Finset (Cfg r n))
    (small : ∀ w∈S,∀ i,total w i+2≤n) :
    S.card ≤ (n+1)^r *diagonalCount r n := by
  classical
  let j : Fin r := ⟨0,hr⟩
  let a : S → Fin r → Fin (n+1) := fun w i => ⟨total w.val i,by have := small w.val w.property i;omega⟩
  have p (w : S) := pad_ok j (total w.val) (small w.val w.property)
    (fun i => (parity w.val i).trans (parity w.val j).symm)
  let b : S → Dia r n := fun w => ⟨emit w.val+pad j n (total w.val),by
    constructor
    · intro x h;rcases Multiset.mem_add.mp h with h|h
      · exact emit_odd w.val x h
      · exact (p w).1 x h
    · intro i
      change coordHom i (_+_)=n
      rw [map_add]
      change actual (emit w.val) i+actual (pad j n (total w.val)) i=n
      rw [actual_emit,(p w).2 i]
      have := small w.val w.property i;omega⟩
  have inject : Function.Injective (fun w : S => (a w,b w)) := by
    intro x y h
    have R : total x.val=total y.val := by
      funext i;exact congrArg Fin.val (congrFun (congrArg Prod.fst h) i)
    have e := congrArg Subtype.val (congrArg Prod.snd h)
    change emit x.val+pad j n (total x.val)=emit y.val+pad j n (total y.val) at e
    rw [R] at e;exact Subtype.ext (emit_inj (add_right_cancel e))
  let : Finite (Dia r n) := Finite.of_injective _ (record_inj hr)
  have H := Nat.card_le_card_of_injective (fun w : S => (a w,b w)) inject
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe,
      Nat.card_eq_fintype_card (α:=Fin r → Fin (n+1)),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at H
  exact H

theorem diag_card {r n : ℕ} (hr : 0<r) :
    (univ.filter (fun w : Cfg r n => ∀ i,total w i=n)).card=diagonalCount r n := by
  classical
  have eq := Nat.card_congr (diagonal_equiv (n:=n) hr).some
  have tf : Nat.card {w : Cfg r n // ∀ i,total w i=n} =
      (univ.filter (fun w : Cfg r n => ∀ i,total w i=n)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  exact (eq.trans tf).symm
end OddDiagonal

namespace OddDiagonal
open Real Finset
variable {r n : ℕ}

def price (a : Fin r → ℝ) (v : V r n) := ∑ i,a i*(val v i:ℝ)
def energy (a : Fin r → ℝ) (w : Cfg r n) := ∑ i,a i*(total w i:ℝ)
noncomputable def weight (t : ℝ) (a : Fin r → ℝ) (w : Cfg r n) := exp (-t*energy a w)
noncomputable def Z (n : ℕ) (t : ℝ) (a : Fin r → ℝ) := ∑ w : Cfg r n,weight t a w
noncomputable def geom (N : ℕ) (x : ℝ) := ∑ j : Fin N,exp (-(j:ℝ)*x)
noncomputable def odds (N : ℕ) (x : ℝ) := ∑ j : Fin N,exp (-((2*(j:ℝ)+1)*x))
noncomputable def box (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :=
  ∏ i,odds n (((k:ℝ)+1)*t*a i)

lemma energy_sum (a : Fin r → ℝ) (w : Cfg r n) :
    energy a w=∑ v : V r n,(w v:ℝ)*price a v := by
  unfold energy price total
  push_cast
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro v _;apply sum_congr rfl;intro i _;ring

lemma prod_Z (t : ℝ) (a : Fin r → ℝ) :
    Z n t a=∏ v : V r n, geom (n+1) (t*price a v) := by
  unfold Z geom
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro w _
  simp only [weight,energy_sum,mul_sum,Real.exp_sum]
  apply prod_congr rfl;intro v _;congr 1;ring

lemma price_pos (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (v : V r n) : 0<price a v := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (ha i) (by dsimp [val];positivity)) univ_nonempty

lemma geom_pos (N : ℕ) (h : 0<N) (x : ℝ) : 0<geom N x := by
  let : Nonempty (Fin N) := ⟨⟨0,h⟩⟩
  exact Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma geom_closed (N : ℕ) {x : ℝ} (hx : 0<x) :
    geom N x=(1-exp (-(N:ℝ)*x))/(1-exp (-x)) := by
  have h : exp (-x)≠1 := ne_of_lt (by rw [←exp_zero];apply exp_lt_exp.mpr;linarith)
  have e (j : ℕ) : exp (-(j:ℝ)*x)=exp (-x)^j := by rw [←exp_nat_mul];congr 1;ring
  unfold geom
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq h,←e]
  rw [←neg_div_neg_eq];simp only [neg_sub]

lemma odds_closed (N : ℕ) {x : ℝ} (hx : 0<x) :
    odds N x=(1-exp (-(2*(N:ℝ)*x)))/(2*sinh x) := by
  have h2 : 1-exp (-(2*x))≠0 := ne_of_gt (sub_pos.mpr (by rw [←exp_zero];apply exp_lt_exp.mpr;linarith))
  have hx' : exp x≠0 := (exp_pos _).ne'
  have hs : sinh x≠0 := (sinh_pos_iff.mpr hx).ne'
  have split (j : Fin N) : exp (-((2*(j:ℝ)+1)*x))=exp (-x)*exp (-(j:ℝ)*(2*x)) := by
    rw [←exp_add];congr 1;ring
  simp only [odds,split,←mul_sum]
  change exp (-x)*geom N (2*x)=_
  rw [geom_closed N (by positivity),show -(N:ℝ)*(2*x)=-(2*N*x) by ring]
  have E : exp (-x)*(2*sinh x) = 1-exp (-(2*x)) := by
    rw [sinh_eq];have m := exp_add (-x) (-x)
    rw [show -x+-x=-(2*x) by ring] at m
    rw [m,exp_neg];field_simp
  rw [←E]
  have ne : exp (-x)≠0 := (exp_pos _).ne'
  field_simp

lemma box_sum (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :
    (∑ v : V r n,exp (-(((k:ℝ)+1)*t*price a v)))=box n t a k := by
  unfold box odds;rw [Fintype.prod_sum]
  apply sum_congr rfl;intro v _
  rw [←Real.exp_sum];congr 1
  simp only [price,val,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl;intro i _;ring
end OddDiagonal

namespace OddDiagonal
open Real Filter OMA.S_mo_224253
open scoped Topology
noncomputable def tau (r n : ℕ) := (n:ℝ)^(-(1/((r:ℝ)+1)))
noncomputable def speed (r n : ℕ) := (n:ℝ)^((r:ℝ)/((r:ℝ)+1))
noncomputable def ampl (r : ℕ) := coefficient r^(1/((r:ℝ)+1))

lemma tau_pos (r : ℕ) {n : ℕ} (hn : 0<n) : 0<tau r n := rpow_pos_of_pos (by exact_mod_cast hn) _
lemma speed_pos (r : ℕ) {n : ℕ} (hn : 0<n) : 0<speed r n := rpow_pos_of_pos (by exact_mod_cast hn) _
lemma ns_tau (r : ℕ) {n : ℕ} (hn : 0<n) : (n:ℝ)*tau r n=speed r n := by
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  unfold tau speed
  conv_lhs => lhs;rw [←Real.rpow_one (n:ℝ)]
  rw [←Real.rpow_add nn];congr 1;field_simp;ring

lemma scale_inv (r : ℕ) {n : ℕ} (hn : 0<n) : (tau r n)^r=(speed r n)⁻¹ := by
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  unfold tau speed
  rw [←Real.rpow_mul_natCast nn.le,←Real.rpow_neg nn.le];congr 1;ring

lemma tau_lim (r : ℕ) : Tendsto (tau r) atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (show 0<1/((r:ℝ)+1) by positivity)).comp tendsto_natCast_atTop_atTop
lemma speed_lim {r : ℕ} (hr : 0<r) : Tendsto (speed r) atTop atTop := by
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  exact (tendsto_rpow_atTop (show 0<(r:ℝ)/((r:ℝ)+1) by positivity)).comp tendsto_natCast_atTop_atTop
lemma prod_tau_lim {r : ℕ} (hr : 0<r) : Tendsto (fun n : ℕ => n*tau r n) atTop atTop :=
  (speed_lim hr).congr' (by filter_upwards [eventually_ge_atTop 1] with n hn;exact (ns_tau r hn).symm)

lemma coeff_pos {r : ℕ} (hr : 0<r) : 0<coefficient r := by
  have w : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^(r+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1<r+1))
  have h := w.le_tsum 0 (fun i _ => by positivity)
  simp only [Nat.cast_zero,zero_add,one_pow,div_one] at h
  exact div_pos (by linarith only [h]) (by positivity)
lemma ampl_pos {r : ℕ} (hr : 0<r) : 0<ampl r := rpow_pos_of_pos (coeff_pos hr) _
lemma ampl_pow {r : ℕ} (hr : 0<r) : (ampl r)^(r+1)=coefficient r := by
  unfold ampl;rw [←Real.rpow_mul_natCast (coeff_pos hr).le,Nat.cast_add_one]
  rw [div_mul_cancel₀ _ (by positivity),Real.rpow_one]
end OddDiagonal

namespace OddDiagonal
open Real Finset
variable {r n : ℕ}

lemma log_series {x : ℝ} (hx : 0<x) :
    HasSum (fun k : ℕ => exp (-(((k:ℝ)+1)*x))/((k:ℝ)+1)) (-log (1-exp (-x))) := by
  have q : |exp (-x)|<1 := by rw [abs_of_pos (exp_pos _),←exp_zero,exp_lt_exp];linarith
  apply (Real.hasSum_pow_div_log_of_abs_lt_one q).congr_fun
  intro k;rw [←exp_nat_mul,Nat.cast_add_one,mul_neg]

lemma log_geom {N : ℕ} (hN : 0<N) {x : ℝ} (hx : 0<x) :
    HasSum (fun k : ℕ => (exp (-(((k:ℝ)+1)*x))-exp (-(((k:ℝ)+1)*(N*x))))/((k:ℝ)+1))
      (log (geom N x)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have lx (y : ℝ) (hy : 0<y) : 0<1-exp (-y) := by rw [sub_pos,←exp_zero,exp_lt_exp];linarith
  have h := (log_series hx).sub (log_series (mul_pos hn hx))
  rw [geom_closed N hx,Real.log_div (by rw [neg_mul];exact (lx _ (mul_pos hn hx)).ne') (lx _ hx).ne']
  rw [neg_mul,show log (1-exp (-(↑N*x)))-log (1-exp (-x)) = -log (1-exp (-x)) - -log (1-exp (-(↑N*x))) by ring]
  apply h.congr_fun
  intro k;ring

noncomputable def summand (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) :=
  (box n t a k - box n (((n:ℝ)+1)*t) a k)/((k:ℝ)+1)

theorem pressure_series (hr : 0<r) {t : ℝ} (ht : 0<t) {a : Fin r → ℝ} (ha : ∀ i,0<a i) :
    HasSum (summand n t a) (log (Z n t a)) := by
  classical
  have v (u : V r n) := log_geom (Nat.succ_pos n) (mul_pos ht (price_pos hr ha u))
  have h := hasSum_sum (s:=univ) (fun u _ => v u)
  rw [prod_Z,Real.log_prod (fun u _ => (geom_pos _ (by omega) _).ne')]
  apply h.congr_fun
  intro k
  unfold summand
  rw [←box_sum,←box_sum]
  simp only [←Finset.sum_div,←Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl;intro u _
  simp only [Nat.cast_add_one]
  congr 3 <;> ring

lemma odds_nonneg (N : ℕ) (x : ℝ) : 0≤odds N x := sum_nonneg (fun _ _ => (exp_pos _).le)
lemma odds_anti (N : ℕ) {x y : ℝ} (h : x≤y) : odds N y≤odds N x := by
  apply sum_le_sum;intro j _;apply exp_le_exp.mpr;nlinarith [mul_nonneg (show (0:ℝ)≤2*(j:ℝ)+1 by positivity) (sub_nonneg.mpr h)]

lemma box_nonneg (n : ℕ) (t : ℝ) (a : Fin r → ℝ) (k : ℕ) : 0≤box n t a k :=
  prod_nonneg (fun _ _ => odds_nonneg _ _)
lemma box_anti {x y : ℝ} (h : x≤y) (ha : ∀ i,0≤a i) (k : ℕ) : box n y a k≤box n x a k := by
  apply prod_le_prod (fun _ _ => odds_nonneg _ _)
  intro i _;apply odds_anti
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (ha i)

lemma summand_nonneg {a : Fin r → ℝ} (ha : ∀ i,0≤a i) {t : ℝ} (ht : 0≤t) (k : ℕ) :
    0 ≤ summand n t a k := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (box_anti (by nlinarith [(mul_nonneg (Nat.cast_nonneg n) ht)]) ha k)
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter
open scoped Topology
variable {r : ℕ}

lemma scaled_odds_eq (n : ℕ) {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    t*odds n (t*x)=(1-exp (-(2*(n:ℝ)*(t*x))))*((t*x)/sinh (t*x))/(2*x) := by
  rw [odds_closed n (mul_pos ht hx)]
  have hs := (sinh_pos_iff.mpr (mul_pos ht hx)).ne'
  field_simp

lemma scaled_odds_le (n : ℕ) {t x : ℝ} (ht : 0<t) (hx : 0<x) :
    t*odds n (t*x)≤1/(2*x) := by
  rw [scaled_odds_eq n ht hx]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := mul_pos ht hx
  have hs := sinh_pos_iff.mpr h
  have h1 : 1-exp (-(2*(n:ℝ)*(t*x)))≤1 := by linarith only [exp_pos (-(2*(n:ℝ)*(t*x)))]
  grw [h1,one_mul]
  exact (div_le_one hs).mpr (self_le_sinh_iff.mpr h.le)

lemma damping_lim : Tendsto (fun x : ℝ => x/sinh x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sinh x/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using h.inv₀ (by norm_num)

lemma scaled_odds_lim (hr : 0<r) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => tau r n*odds n (tau r n*x)) atTop (𝓝 (1/(2*x))) := by
  have tx : Tendsto (fun n : ℕ => tau r n*x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tau_lim r).mul_const x,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (tau_pos _ hn) hx
  have nx := (prod_tau_lim hr).atTop_mul_const (show 0<2*x by positivity)
  have ex := Real.tendsto_exp_neg_atTop_nhds_zero.comp nx
  have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub ex).mul (damping_lim.comp tx)
  have H' := H.div_const (2*x)
  simp only [sub_zero,one_mul] at H'
  apply H'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scaled_odds_eq n (tau_pos r hn) hx]
  dsimp
  congr 4; ring

lemma scaled_odds_tail (r : ℕ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => tau r n*odds n (tau r n*((n+1)*x))) atTop (𝓝 0) := by
  have top := ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).atTop_mul_const (show 0<2*x by positivity)
  have h := top.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (tau_pos r hn).le (odds_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply (scaled_odds_le n (tau_pos _ hn) (show 0<((n:ℝ)+1)*x by positivity)).trans_eq
    simp only [one_div];congr 1;ring

lemma prod_scaled_odds (r n : ℕ) (t : ℝ) (x : Fin r → ℝ) :
    (∏ i,t*odds n (x i))=t^r*∏ i,odds n (x i) := by
  simp [prod_mul_distrib]

lemma box_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    Tendsto (fun n : ℕ => (tau r n)^r*box n (tau r n) a k) atTop
      (𝓝 (∏ i,1/(2*(((k:ℝ)+1)*a i)))) := by
  have h := tendsto_finsetProd univ (fun i _ => scaled_odds_lim hr (mul_pos (show 0<(k:ℝ)+1 by positivity) (ha i)))
  apply h.congr'
  filter_upwards with n
  rw [prod_scaled_odds]
  simp only [box,mul_left_comm,mul_comm]

lemma box_tail_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    Tendsto (fun n : ℕ => (tau r n)^r*box n (((n:ℝ)+1)*tau r n) a k) atTop (𝓝 0) := by
  have h := tendsto_finsetProd univ (fun i _ => scaled_odds_tail r (mul_pos (show 0<(k:ℝ)+1 by positivity) (ha i)))
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  simp only [prod_const,card_univ,Fintype.card_fin,zero_pow hr.ne'] at h
  apply h.congr'
  filter_upwards with n
  rw [prod_scaled_odds]
  simp only [box,mul_left_comm,mul_comm]
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

noncomputable def P (a : Fin r → ℝ) := coefficient r/(∏ i,a i)
noncomputable def major (a : Fin r → ℝ) (k : ℕ) := (1/((k:ℝ)+1)^(r+1)) / (2^r*(∏ i,a i))

lemma major_eq (a : Fin r → ℝ) (k : ℕ) :
    (∏ i,1/(2*(((k:ℝ)+1)*a i)))/((k:ℝ)+1)=major a k := by
  simp only [one_div,Finset.prod_inv_distrib,←mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,major,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow];ring

lemma major_sum (hr : 0<r) (a : Fin r → ℝ) : HasSum (major a) (P a) := by
  have hw : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^(r+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by omega : 1<r+1))
  change HasSum (fun k : ℕ => ((1:ℝ)/((k:ℝ)+1)^(r+1))/(2^r*∏ i,a i)) _
  simpa [P,coefficient,div_div] using hw.hasSum.div_const (2^r*(∏ i,a i))

lemma scaled_summand_le {n : ℕ} (hn : 0<n) {a : Fin r → ℝ} (ha : ∀ i,0<a i) (k : ℕ) :
    (tau r n)^r*summand n (tau r n) a k ≤ major a k := by
  rw [←major_eq,summand,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := tau_pos r hn
  have b := box_nonneg n (((n:ℝ)+1)*tau r n) a k
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ b) (pow_nonneg ht.le r)).trans
  unfold box
  rw [←prod_scaled_odds]
  apply prod_le_prod (fun i _ => mul_nonneg ht.le (odds_nonneg _ _))
  intro i _
  rw [show ((k:ℝ)+1)*tau r n*a i=tau r n*(((k:ℝ)+1)*a i) by ring]
  exact scaled_odds_le n ht (mul_pos (by positivity) (ha i))

theorem pressure_lim (hr : 0<r) {a : Fin r → ℝ} (ha : ∀ i,0<a i) :
    Tendsto (fun n : ℕ => log (Z n (tau r n) a)/speed r n) atTop (𝓝 (P a)) := by
  let f (n k : ℕ) := (tau r n)^r*summand n (tau r n) a k
  have term (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (major a k)) := by
    have h := ((box_lim hr ha k).sub (box_tail_lim hr ha k)).div_const ((k:ℝ)+1)
    simp only [sub_zero,major_eq] at h
    apply h.congr'
    filter_upwards with n
    dsimp [f,summand];ring
  have bound : ∀ᶠ n in atTop,∀ k,‖f n k‖ ≤ major a k := by
    filter_upwards [eventually_ge_atTop 1] with n hn k
    have nn := mul_nonneg (pow_nonneg (tau_pos r hn).le r) (summand_nonneg (n:=n) (fun i => (ha i).le) (tau_pos r hn).le k)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f n k from nn)]
    exact scaled_summand_le hn ha k
  have h := tendsto_tsum_of_dominated_convergence (major_sum hr a).summable term bound
  rw [(major_sum hr a).tsum_eq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [f,tsum_mul_left,(pressure_series hr (tau_pos r hn) ha).tsum_eq,scale_inv r hn,div_eq_mul_inv,mul_comm]
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r n : ℕ}

def uniform (r : ℕ) (a : ℝ) : Fin r → ℝ := fun _ => a
def shift (a d : ℝ) (i : Fin r) : Fin r → ℝ := fun j => a+if i=j then d else 0
lemma energy_shift (a d : ℝ) (i : Fin r) (w : Cfg r n) :
    energy (shift a d i) w=energy (uniform r a) w+d*(total w i:ℝ) := by
  classical
  simp [energy,shift,uniform,add_mul,sum_add_distrib,ite_mul]
lemma weight_pos (t : ℝ) (a : Fin r → ℝ) (w : Cfg r n) : 0<weight t a w := exp_pos _
lemma Z_pos (n : ℕ) (t : ℝ) (a : Fin r → ℝ) : 0<Z n t a := by
  classical
  let : Nonempty (Cfg r n) := ⟨fun _ => 0⟩
  exact sum_pos (fun w _ => weight_pos t a w) univ_nonempty

noncomputable def window (r n : ℕ) (α β : ℝ) : Finset (Cfg r n) := by
  classical exact univ.filter (fun w => ∀ i,α*n≤total w i ∧ (total w i:ℝ)≤β*n)

noncomputable def penalty (n : ℕ) (a d c : ℝ) (i : Fin r) (w : Cfg r n) :=
  exp (d*c*((n:ℝ)*tau r n))*weight (tau r n) (shift a d i) w

lemma penalty_nonneg (a d c : ℝ) (i : Fin r) (w : Cfg r n) : 0≤penalty n a d c i w :=
  mul_nonneg (exp_pos _).le (weight_pos _ _ _).le

lemma penalty_ge {a d c : ℝ} (hn : 0<n) (i : Fin r) (w : Cfg r n)
    (h : 0≤d*(c*n-(total w i:ℝ))) :
    weight (tau r n) (uniform r a) w≤penalty n a d c i w := by
  unfold penalty weight
  rw [←exp_add,energy_shift]
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg (tau_pos r hn).le h]

lemma mass_cover (hn : 0<n) {h : ℝ} (hh : 0<h) (a α β : ℝ) :
    Z n (tau r n) (uniform r a) ≤
    (∑ w∈window r n α β,weight (tau r n) (uniform r a) w) +
      ∑ i : Fin r, (exp (h*α*speed r n)*Z n (tau r n) (shift a h i) +
        exp ((-h)*β*speed r n)*Z n (tau r n) (shift a (-h) i)) := by
  classical
  let W : Cfg r n → ℝ := weight (tau r n) (uniform r a)
  let S := window r n α β
  let U (w : Cfg r n) (i : Fin r) := penalty n a h α i w + penalty n a (-h) β i w
  have UP (w : Cfg r n) (j : Fin r) : 0≤U w j := add_nonneg (penalty_nonneg ..) (penalty_nonneg ..)
  have cp (w : Cfg r n) : W w ≤ (if w∈S then W w else 0)+(∑ i,U w i) := by
    by_cases hw : w∈S
    · rw [if_pos hw];exact le_add_of_nonneg_right (sum_nonneg (fun i _ => UP w i))
    · rw [if_neg hw,zero_add]
      simp only [S,window,mem_filter,mem_univ,true_and,not_forall] at hw
      obtain ⟨i,hi⟩ := hw
      apply le_trans _ (single_le_sum (f:=U w) (fun j _ => UP w j) (mem_univ i))
      rcases lt_or_ge (total w i:ℝ) (α*n) with hl|hl
      · apply le_add_of_le_of_nonneg _ (penalty_nonneg ..)
        exact penalty_ge hn i w (mul_nonneg hh.le (sub_nonneg.mpr hl.le))
      · have hu : β*n<total w i := lt_of_not_ge (fun h' => hi ⟨hl,h'⟩)
        apply le_add_of_nonneg_of_le (penalty_nonneg ..)
        exact penalty_ge hn i w (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.le) (sub_nonpos.mpr hu.le))
  apply (sum_le_sum (fun w _ => cp w)).trans_eq
  rw [sum_add_distrib,sum_comm (f:=fun w i => U w i)]
  simp only [←sum_filter,filter_univ_mem] 
  congr 1
  apply sum_congr rfl;intro i _
  simp only [U,penalty,sum_add_distrib,←mul_sum,Z,ns_tau r hn]
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r n : ℕ}

lemma diag_pos (hr : 0<r) (n : ℕ) : 0<diagonalCount r n := by
  classical
  let : Finite (Dia r n) := Finite.of_injective _ (record_inj hr)
  let : Nonempty (Dia r n) := ⟨⟨Multiset.replicate n (fun _ => 1),by
    constructor
    · intro v hv i
      have eq := (Multiset.mem_replicate.mp hv).2
      rw [eq];exact odd_one
    · intro i;simp [actual]⟩⟩
  change 0<Nat.card (Dia r n)
  exact Nat.card_pos

noncomputable def rate (r n : ℕ) := log (diagonalCount r n:ℝ)/speed r n

lemma upper_bound (hr : 0<r) (hn : 0<n) (a : ℝ) :
    rate r n ≤ log (Z n (tau r n) (uniform r a))/speed r n+(r:ℝ)*a := by
  classical
  let D := univ.filter (fun w : Cfg r n => ∀ i,total w i=n)
  let W := weight (n:=n) (tau r n) (uniform r a)
  have eq (w : Cfg r n) (hw : w∈D) : W w=exp (-((r:ℝ)*a*speed r n)) := by
    have g := (mem_filter.mp hw).2
    simp only [W,weight,energy,uniform,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←ns_tau r hn];congr 1;ring
  have H : (diagonalCount r n:ℝ)*exp (-((r:ℝ)*a*speed r n))≤Z n (tau r n) (uniform r a) := calc
    _ = ∑ w∈D,W w := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul];congr 1;exact_mod_cast (diag_card hr).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => (weight_pos _ _ w).le)
  have dpos : 0<(diagonalCount r n:ℝ) := by exact_mod_cast diag_pos hr n
  have h := log_le_log (mul_pos dpos (exp_pos _)) H
  rw [Real.log_mul dpos.ne' (exp_pos _).ne',log_exp] at h
  apply (div_le_iff₀ (speed_pos r hn)).mpr
  rw [add_mul,div_mul_cancel₀ _ (speed_pos r hn).ne'];linarith

lemma window_bound (hr : 0<r) (hn : 0<n) {a α β : ℝ} (ha : 0<a)
    (hb : β*(n:ℝ)+2≤n) :
    (∑ w∈window r n α β,weight (tau r n) (uniform r a) w) ≤
      (((n:ℝ)+1)^r*(diagonalCount r n:ℝ))*exp (-a*(r:ℝ)*α*speed r n) := by
  classical
  let S := window r n α β
  have good (w : Cfg r n) (hw : w∈S) := (mem_filter.mp hw).2
  have B := near_bound hr S (fun w hw i => by
    have t := (good w hw i).2
    exact_mod_cast (show (total w i:ℝ)+2≤n by linarith))
  have B' : (S.card:ℝ)≤((n:ℝ)+1)^r*(diagonalCount r n:ℝ) := by exact_mod_cast B
  apply le_trans _ (mul_le_mul_of_nonneg_right B' (exp_pos _).le)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum;intro w hw
  apply exp_le_exp.mpr
  have E : ∑ i : Fin r, a*(α*n)≤energy (uniform r a) w := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (good w hw i).1 ha.le)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  have g := mul_le_mul_of_nonpos_left E (neg_nonpos.mpr (tau_pos r hn).le)
  rw [←ns_tau r hn];nlinarith only [g]

lemma window_eventually {β : ℝ} (hβ : β<1) : ∀ᶠ n : ℕ in atTop,β*n+2≤n := by
  have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr hβ)
  filter_upwards [g.eventually_ge_atTop 2] with n hn
  change 2≤(1-β)*(n:ℝ) at hn;linarith
end OddDiagonal

namespace OddDiagonal
open Real Finset Filter OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

lemma P_uniform (r : ℕ) (a : ℝ) : P (uniform r a)=coefficient r/a^r := by simp [P,uniform]

lemma P_shift (i : Fin r) {a d : ℝ} (ha : 0<a) (hd : 0<a+d) :
    P (shift a d i)=P (uniform r a)*a/(a+d) := by
  classical
  have H (j : Fin r) : shift a d i j=a*(if i=j then (a+d)/a else 1) := by
    by_cases e : i=j <;> simp [shift,e]; field_simp
  simp only [P,H,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_ite_eq,mem_univ,if_true,uniform]
  field_simp

noncomputable def ratio (n : ℕ) (a d c : ℝ) (i : Fin r) :=
  exp (d*c*speed r n)*Z n (tau r n) (shift a d i)/Z n (tau r n) (uniform r a)

lemma ratio_lim (hr : 0<r) {a d c : ℝ} (ha : 0<a) (hd : 0<a+d) (i : Fin r)
    (strict : d*c + P (shift a d i)-P (uniform r a)<0) :
    Tendsto (fun n => ratio n a d c i) atTop (𝓝 0) := by
  have hp (j : Fin r) : 0<shift a d i j := by by_cases e:i=j <;> simp [shift,e,ha,hd]
  let G (n : ℕ) := d*c+log (Z n (tau r n) (shift a d i))/speed r n-
                          log (Z n (tau r n) (uniform r a))/speed r n
  let L := d*c+P (shift a d i)-P (uniform r a)
  have hg : Tendsto G atTop (𝓝 L) :=
    ((tendsto_const_nhds (x:=d*c)).add (pressure_lim hr hp)).sub (pressure_lim hr (fun _ => ha))
  have half : L<L/2 := by dsimp [L];linarith
  have halfneg : L/2<0 := by dsimp [L];linarith
  have go : Tendsto (fun n => G n*speed r n) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hg.eventually_lt_const half,((speed_lim hr).const_mul_atTop_of_neg halfneg).eventually (eventually_le_atBot b),
       eventually_ge_atTop 1] with n h1 h2 hn
    exact (mul_le_mul_of_nonneg_right h1.le (speed_pos r hn).le).trans h2
  apply (tendsto_exp_atBot.comp go).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change exp (G n*speed r n)=_
  have H : G n*speed r n=d*c*speed r n+log (Z n (tau r n) (shift a d i))-
       log (Z n (tau r n) (uniform r a)) := by dsimp [G];field_simp [(speed_pos r hn).ne']
  rw [H,exp_sub,exp_add,exp_log (Z_pos ..),exp_log (Z_pos ..)];rfl

lemma window_half (hr : 0<r) {a h α β : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h)) :
    ∀ᶠ n in atTop,Z n (tau r n) (uniform r a)/2 ≤ ∑ w∈window r n α β,weight (tau r n) (uniform r a) w := by
  classical
  have up (i : Fin r) := ratio_lim hr (d:=h) (c:=α) ha (by positivity) i (by
    rw [P_shift i ha (by positivity)]
    have E : h*α + P (uniform r a)*a/(a+h)-P (uniform r a)=h*(α*(a+h)-P (uniform r a))/(a+h) := by field_simp;ring
    rw [E];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (sub_neg.mpr lo)) (by positivity))
  have dn (i : Fin r) := ratio_lim hr (d:=-h) (c:=β) ha (by linarith) i (by
    rw [P_shift i ha (by linarith)]
    have E : -h*β + P (uniform r a)*a/(a+-h)-P (uniform r a)=h*(P (uniform r a)-β*(a-h))/(a+-h) := by field_simp [show a+-h≠0 by linarith];ring
    rw [E];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (sub_neg.mpr hi)) (by linarith))
  have H := tendsto_finsetSum univ (fun i _ => (up i).add (dn i))
  simp only [add_zero,sum_const_zero] at H
  filter_upwards [H.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),eventually_ge_atTop 1] with n hn hn'
  have m := mass_cover (r:=r) hn' hh a α β
  let z := Z n (tau r n) (uniform r a)
  have zp : 0<z := Z_pos ..
  have E : (∑ i : Fin r, (ratio n a h α i + ratio n a (-h) β i))*z =
       ∑ i : Fin r, (exp (h*α*speed r n)*Z n (tau r n) (shift a h i) +
         exp ((-h)*β*speed r n)*Z n (tau r n) (shift a (-h) i)) := by
    rw [sum_mul];apply sum_congr rfl;intro i _;dsimp only [ratio,z];field_simp [(Z_pos n (tau r n) (uniform r a)).ne']
  rw [←E] at m
  change z≤_ at m
  have g := mul_lt_mul_of_pos_right hn zp
  change z/2≤_;linarith
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

noncomputable def cost (r n : ℕ) := (log 2+(r:ℝ)*log ((n:ℝ)+1))/speed r n

lemma lower_bound (hr : 0<r) {a h α β : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (hb : β<1) (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h)) :
    ∀ᶠ n in atTop, log (Z n (tau r n) (uniform r a))/speed r n + a*(r:ℝ)*α-cost r n ≤ rate r n := by
  filter_upwards [window_half hr ha hh hh' lo hi,window_eventually hb,eventually_ge_atTop 1] with n mass small hn
  have B := mass.trans (window_bound hr hn ha small)
  have d : 0<(diagonalCount r n:ℝ) := by exact_mod_cast diag_pos hr n
  have v : 0<(n:ℝ)+1 := by positivity
  have H := log_le_log (div_pos (Z_pos ..) (by norm_num)) B
  rw [log_div (Z_pos ..).ne' (by norm_num),log_mul (mul_pos (pow_pos v r) d).ne' (exp_pos _).ne',
      log_exp,log_mul (pow_pos v r).ne' d.ne',log_pow] at H
  unfold rate cost
  apply (le_div_iff₀ (speed_pos r hn)).mpr
  rw [sub_mul,add_mul,div_mul_cancel₀ _ (speed_pos r hn).ne',div_mul_cancel₀ _ (speed_pos r hn).ne']
  linarith

lemma cost_lim (hr : 0<r) : Tendsto (cost r) atTop (𝓝 0) := by
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have g := (isLittleO_log_rpow_atTop (show 0<(r:ℝ)/((r:ℝ)+1) by positivity)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have iv := (speed_lim hr).inv_tendsto_atTop
  have ub := ((tendsto_const_nhds (x:=log 2)).mul iv).add (((tendsto_const_nhds (x:=log 2)).mul iv).add g |>.const_mul (r:ℝ))
  simp only [mul_zero,add_zero] at ub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_nonneg _ (speed_pos r hn).le
    exact add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (Nat.cast_nonneg r) (log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nn : (1:ℝ)≤n := by exact_mod_cast hn
    have h := log_le_log (show 0<(n:ℝ)+1 by positivity) (show (n:ℝ)+1≤2*n by linarith)
    rw [log_mul (by norm_num) (by linarith)] at h
    change cost r n ≤ log 2*(speed r n)⁻¹ + (r:ℝ)*(log 2*(speed r n)⁻¹+log (n:ℝ)/speed r n)
    calc cost r n ≤ (log 2+(r:ℝ)*(log 2+log n))/speed r n :=
           div_le_div_of_nonneg_right (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r))) (speed_pos r hn).le
         _ = _ := by ring

theorem lower_eventual (hr : 0<r) {a h α β l : ℝ} (ha : 0<a) (hh : 0<h) (hh' : h<a)
    (hb : β<1) (lo : α*(a+h)<P (uniform r a)) (hi : P (uniform r a)<β*(a-h))
    (hl : l<P (uniform r a)+a*(r:ℝ)*α) : ∀ᶠ n in atTop,l<rate r n := by
  have H := ((pressure_lim hr (a:=uniform r a) (fun _ => ha)).add_const (a*(r:ℝ)*α)).sub (cost_lim hr)
  rw [sub_zero] at H
  filter_upwards [H.eventually_const_lt hl,lower_bound hr ha hh hh' hb lo hi] with n hn bn
  exact hn.trans_le bn
end OddDiagonal

namespace OddDiagonal
open Filter Real Finset OMA.S_mo_224253
open scoped Topology
variable {r : ℕ}

lemma P_scaled (hr : 0<r) {q : ℝ} (hq : 0<q) :
    P (uniform r (ampl r/q))=ampl r*q^r := by
  rw [P_uniform,←ampl_pow hr,pow_succ,div_pow]
  field_simp [(ampl_pos hr).ne']

lemma tilt_parameters (hr : 0<r) {q : ℝ} (hq : 0<q) (hq' : q<1) {l : ℝ}
    (hl : l<ampl r*q^r + ampl r*(r:ℝ)*q^(r+1)) :
    ∀ᶠ n in atTop,l<rate r n := by
  let a := ampl r/q
  let h := a*(1-q)
  let α := q^(r+2)
  let β := (1+q^r)/2
  have ha : 0<a := div_pos (ampl_pos hr) hq
  have hh : 0<h := mul_pos ha (sub_pos.mpr hq')
  have hh' : h<a := by dsimp [h];nlinarith only [mul_pos ha hq]
  have qr := pow_lt_one₀ hq.le hq' hr.ne'
  have qp := pow_pos hq r
  have A : a*q=ampl r := div_mul_cancel₀ _ hq.ne'
  have P0 : P (uniform r a)=a*q*q^r := by rw [A];exact P_scaled hr hq
  apply lower_eventual hr (a:=a) (h:=h) (α:=α) (β:=β) ha hh hh' (by dsimp [β];linarith)
  · rw [P0]
    dsimp only [α,h]
    have G : q*(2-q)<1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hq')]
    have T := mul_lt_mul_of_pos_left G (mul_pos (mul_pos ha hq) qp)
    rw [show r+2=r+1+1 by omega,pow_succ,pow_succ];nlinarith only [T]
  · rw [P0];dsimp only [β,h]
    nlinarith only [mul_pos (mul_pos ha hq) (sub_pos.mpr qr)]
  · rw [P0,A];dsimp only [α]
    have E : a*(r:ℝ)*q^(r+2)=ampl r*r*q^(r+1) := by
      rw [show r+2=r+1+1 by omega,pow_succ,←A];ring
    rwa [E]

theorem growth (hr : 0<r) : Tendsto (rate r) atTop (𝓝 (((r:ℝ)+1)*ampl r)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let f (q : ℝ) := ampl r*q^r+ampl r*(r:ℝ)*q^(r+1)
    have C : Continuous f := by dsimp [f];fun_prop
    have f1 : f 1=((r:ℝ)+1)*ampl r := by dsimp [f];simp;ring
    have H : ∀ᶠ q in 𝓝[<] (1:ℝ),l<f q :=
      ((C.continuousAt : ContinuousAt f 1).tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (f1 ▸ hl)
    have hp : ∀ᶠ q in 𝓝[<] (1:ℝ),0<q := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
    have hu : ∀ᶠ q in 𝓝[<] (1:ℝ),q<1 := self_mem_nhdsWithin
    obtain ⟨q,hq,hq',hf⟩ := (hp.and (hu.and H)).exists
    exact tilt_parameters hr hq hq' hf
  · intro l hl
    have P1 : P (uniform r (ampl r))=ampl r := by simpa using P_scaled hr (q:=1) zero_lt_one
    have up := (pressure_lim hr (a:=uniform r (ampl r)) (fun _ => ampl_pos hr)).add_const ((r:ℝ)*ampl r)
    rw [P1,show ampl r+(r:ℝ)*ampl r=((r:ℝ)+1)*ampl r by ring] at up
    filter_upwards [up.eventually_lt_const hl,eventually_ge_atTop 1] with n hn pos
    exact (upper_bound hr pos (ampl r)).trans_lt hn
end OddDiagonal

theorem OMA.solution : OMA.R_mo_224253_R1.H1 := by
  dsimp only [OMA.R_mo_224253_R1.H1]
  intro r hr
  have H := ((OddDiagonal.growth hr).sub_const ((r:ℝ)*OddDiagonal.ampl r)).sub
    (OMA.R_mo_224253_R1.saddle_leading hr)
  rw [show ((r:ℝ)+1)*OddDiagonal.ampl r - (r:ℝ)*OddDiagonal.ampl r -
      (OMA.S_mo_224253.coefficient r)^(1/((r:ℝ)+1))=0 by change _-OddDiagonal.ampl r=0;ring] at H
  apply H.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hs : (n:ℝ)^((r:ℝ)/((r:ℝ)+1))≠0 := (OddDiagonal.speed_pos r hn).ne'
  simp only [OddDiagonal.rate,OddDiagonal.speed,OddDiagonal.ampl,sub_div,mul_div_cancel_right₀ _ hs]
