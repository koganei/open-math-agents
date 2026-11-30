import OMAStatements.S_mo_463479
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Directed adjacencies preserved by a uniform permutation of a rectangle

An event maps one specified directed horizontal or vertical edge to a
specified edge of the same kind. Condition on an event by exchanging
two images successively. This gives an exact coupling between the original
and conditional uniform permutations. An event on disjoint source and
target vertices survives the exchanges whenever it held originally. The
remaining events are bounded by counting edges incident with marked cells.

For a board of m cells with m ≥ 6, the probability that every edge is
broken differs from exp(−λ) by at most 832/m, where λ is the mean number
of preserved adjacencies. For an N × N square, λ = 2(N−1)/(N+1).

Source: https://mathoverflow.net/questions/463479
Credit: @koganei
-/

namespace OMA.P_mo_463479
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]

noncomputable def avg (f : Ω → ℝ) : ℝ := (∑ ω, f ω)/(Fintype.card Ω : ℝ)

lemma avg_const [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω => a) = a := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

lemma avg_add (f g : Ω → ℝ) : avg (fun w => f w+g w) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib,add_div]

lemma avg_sub (f g : Ω → ℝ) : avg (fun w => f w-g w) = avg f - avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

lemma avg_smul (c : ℝ) (f : Ω → ℝ) : avg (fun w => c*f w) = c*avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_sum {I : Type*} (s : Finset I) (f : I → Ω → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]; rw [Finset.sum_comm,Finset.sum_div]

lemma avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma abs_avg_le (f : Ω → ℝ) : |avg f| ≤ avg (fun w => |f w|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card Ω) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma gap_pow {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m n : ℕ) :
    |s^m-s^n| ≤ |(m:ℝ)-n| := by
  rcases lt_trichotomy m n with h|h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le) : (m:ℝ)-n ≤ 0)]
    have hnat : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    have hm := pow_le_one₀ hs.1 hs.2 (n := m)
    have hn := pow_le_one₀ hs.1 hs.2 (n := n)
    have hm0 := pow_nonneg hs.1 m
    have hn0 := pow_nonneg hs.1 n
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le) : 0 ≤ (m:ℝ)-n)]
    have hnat : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    have hm := pow_le_one₀ hs.1 hs.2 (n := m)
    have hn := pow_le_one₀ hs.1 hs.2 (n := n)
    have hm0 := pow_nonneg hs.1 m
    have hn0 := pow_nonneg hs.1 n
    exact abs_le.mpr ⟨by linarith,by linarith⟩

noncomputable def pgf (W : Ω → ℕ) (s : ℝ) := avg (fun w => s^(W w))

noncomputable def pgfSlope (W : Ω → ℕ) (s : ℝ) := avg (fun w => (W w:ℝ) * s^(W w-1))

lemma pgf_hasDerivAt (W : Ω → ℕ) (s : ℝ) : HasDerivAt (pgf W) (pgfSlope W s) s := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hasDerivAt_pow (W w) s)).div_const _

/-- The zero probability follows by differentiating the probability generating
function times the integrating factor, with an explicit finite error. -/
lemma zero_estimate [Nonempty Ω] (W : Ω → ℕ) {lam ε : ℝ} (hlam : 0 ≤ lam)
    (hε : ∀ s ∈ Set.Icc (0:ℝ) 1, |pgfSlope W s - lam*pgf W s| ≤ ε) :
    |pgf W 0 - Real.exp (-lam)| ≤ ε := by
  let F := fun s : ℝ => Real.exp (-lam*s) * pgf W s
  let D := fun s : ℝ => Real.exp (-lam*s) * (pgfSlope W s-lam*pgf W s)
  have hd s : HasDerivAt F (D s) s := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-lam*t)) (Real.exp (-lam*s)*(-lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-lam)).exp
    have hp := he.fun_mul (pgf_hasDerivAt W s)
    convert hp using 1
    all_goals first | rfl | ring
  have hx := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hd s).hasDerivWithinAt)
    (C := ε) (fun s hs => by
      change |Real.exp (-lam*s) * (pgfSlope W s-lam*pgf W s)| ≤ ε
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans
        (hε s ⟨hs.1,hs.2.le⟩))
  have h1 : pgf W 1 = 1 := by simp only [pgf,one_pow]; exact avg_const 1
  simpa only [F,mul_one,mul_zero,Real.exp_zero,one_mul,h1,Real.norm_eq_abs,abs_sub_comm] using hx

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open Equiv
variable {V : Type*} [DecidableEq V]

/-- Exchange two images so that the chosen source gets the prescribed value. -/
def forceOne (π : Equiv.Perm V) (a b : V) : Equiv.Perm V :=
  π.trans (Equiv.swap (π a) b)

@[simp] lemma force_at (π : Equiv.Perm V) (a b : V) : forceOne π a b a = b := by
  simp [forceOne]

lemma force_away (π : Equiv.Perm V) {a b j : V} (hja : j ≠ a) (hjb : π j ≠ b) :
    forceOne π a b j = π j := Equiv.swap_apply_of_ne_of_ne (π.injective.ne hja) hjb

lemma force_back (π : Equiv.Perm V) (a b : V) : forceOne (forceOne π a b) a (π a) = π := by
  ext j
  change Equiv.swap (forceOne π a b a) (π a) (Equiv.swap (π a) b (π j)) = π j
  rw [force_at,Equiv.swap_comm b (π a),Equiv.swap_apply_self]

lemma force_current (π : Equiv.Perm V) (a : V) : forceOne π a (π a) = π := by
  simp [forceOne]

structure Pins (V : Type*) where
  dom : Finset V
  rep : Equiv.Perm V

def Pins.Fiber (p : Pins V) := {π : Equiv.Perm V // ∀ i ∈ p.dom, π i = p.rep i}

instance (p : Pins V) : Nonempty p.Fiber := ⟨⟨p.rep,by simp⟩⟩
noncomputable instance [Fintype V] (p : Pins V) : Fintype p.Fiber := by
  classical
  unfold Pins.Fiber
  infer_instance

def Pins.Used (p : Pins V) := p.dom.map p.rep.toEmbedding

def Pins.Free (p : Pins V) := {x : V // x ∉ p.Used}
instance [Fintype V] (p : Pins V) : Fintype p.Free := by unfold Pins.Free; infer_instance

omit [DecidableEq V] in
lemma Pins.free_image (p : Pins V) (π : p.Fiber) {a : V} (ha : a ∉ p.dom) : π.val a ∉ p.Used := by
  intro h
  obtain ⟨i,hi,hval⟩ := Finset.mem_map.1 h
  change p.rep i = π.val a at hval
  have heq := π.val.injective ((π.property i hi).trans hval)
  exact ha (heq ▸ hi)

omit [DecidableEq V] in
lemma Pins.used_mem (p : Pins V) {i : V} (hi : i ∈ p.dom) : p.rep i ∈ p.Used :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

def Pins.add (p : Pins V) (a b : V) : Pins V := ⟨insert a p.dom, forceOne p.rep a b⟩

lemma Pins.add_old (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    {i : V} (hi : i ∈ p.dom) : (p.add a b).rep i = p.rep i :=
  force_away _ (ne_of_mem_of_not_mem hi ha) (ne_of_mem_of_not_mem (p.used_mem hi) hb)

lemma Pins.add_hit (p : Pins V) (a b : V) (π : (p.add a b).Fiber) : π.val a = b :=
  (π.property a (Finset.mem_insert_self a _)).trans (force_at _ _ _)

lemma Pins.add_agree (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    (π : (p.add a b).Fiber) {i : V} (hi : i ∈ p.dom) : π.val i = p.rep i :=
  (π.property i (Finset.mem_insert_of_mem hi)).trans (p.add_old ha hb hi)

def Pins.pin (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    (π : p.Fiber) : (p.add a b).Fiber := by
  refine ⟨forceOne π.val a b,?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact (force_at _ _ _).trans (force_at _ _ _).symm
  · have hneq := ne_of_mem_of_not_mem (p.used_mem hi) hb
    rw [p.add_old ha hb hi,force_away _ (ne_of_mem_of_not_mem hi ha) (by rwa [π.property i hi])]
    exact π.property i hi

def Pins.unpin (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    (x : p.Free) (π : (p.add a b).Fiber) : p.Fiber := by
  refine ⟨forceOne π.val a x.val,?_⟩
  intro i hi
  have hπ := p.add_agree ha hb π hi
  rw [force_away _ (ne_of_mem_of_not_mem hi ha) (hπ ▸ ne_of_mem_of_not_mem (p.used_mem hi) x.property)]
  exact hπ

/-- A uniform permutation extending the pins splits into the former image
of a new source and an independent uniform permutation with its image fixed. -/
def Pins.split (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used) :
    p.Fiber ≃ p.Free × (p.add a b).Fiber where
  toFun π := (⟨π.val a,p.free_image π ha⟩,p.pin ha hb π)
  invFun q := p.unpin ha hb q.1 q.2
  left_inv π := Subtype.ext (force_back π.val a b)
  right_inv := by
    rintro ⟨x,π⟩
    apply Prod.ext
    · exact Subtype.ext (force_at π.val a x.val)
    · apply Subtype.ext
      change forceOne (forceOne π.val a x.val) a b = π.val
      exact (congrArg (fun z => forceOne (forceOne π.val a x.val) a z) (p.add_hit a b π).symm).trans
        (force_back π.val a x.val)

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp f,Fintype.card_congr e]

lemma avg_prod_snd [Nonempty X] (f : Y → ℝ) : avg (fun z : X × Y => f z.2) = avg f := by
  have hX : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  exact mul_div_mul_left _ _ hX

lemma avg_prod_slice [DecidableEq X] (b : X) (f : Y → ℝ) :
    avg (fun z : X × Y => if z.1 = b then f z.2 else 0) = (1/(Fintype.card X:ℝ))*avg f := by
  unfold avg
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Fintype.card_prod,Nat.cast_mul]
  ring

variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def Pins.mean (p : Pins V) (f : Equiv.Perm V → ℝ) := avg (fun π : p.Fiber => f π.val)

lemma Pins.card_free (p : Pins V) : Fintype.card p.Free = Fintype.card V - p.dom.card := by
  change Fintype.card {v : V // ¬ v ∈ p.Used} = _
  rw [Fintype.card_subtype_compl,Fintype.card_coe,Pins.Used,Finset.card_map]

lemma Pins.mean_force (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    (f : Equiv.Perm V → ℝ) :
    p.mean (fun π => f (forceOne π a b)) = (p.add a b).mean f := by
  have : Nonempty p.Free := ⟨⟨b,hb⟩⟩
  exact (avg_equiv (p.split ha hb) (fun q => f q.2.val)).trans
    (avg_prod_snd (X := p.Free) (fun π : (p.add a b).Fiber => f π.val))

lemma Pins.mean_hit (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used)
    (f : Equiv.Perm V → ℝ) :
    p.mean (fun π => if π a = b then f π else 0) =
    (1/((Fintype.card V - p.dom.card : ℕ):ℝ))*(p.add a b).mean f := by
  classical
  let y : p.Free := ⟨b,hb⟩
  let G : p.Free × (p.add a b).Fiber → ℝ := fun q => if q.1 = y then f q.2.val else 0
  have hFun (π : p.Fiber) :
      (if π.val a = b then f π.val else 0) = G (p.split ha hb π) := by
    have hfst : ((p.split ha hb π).1).val = π.val a := rfl
    have hsnd : ((p.split ha hb π).2).val = forceOne π.val a b := rfl
    have hiff : (p.split ha hb π).1 = y ↔ π.val a = b := Subtype.ext_iff
    unfold G
    rw [hiff]
    by_cases hx : π.val a = b
    · simp only [hx,if_true,hsnd]
      exact congrArg f ((congrArg (fun v => forceOne π.val a v) hx.symm).trans (force_current π.val a)).symm
    · simp [hx]
  calc
    _ = avg (fun π : p.Fiber => G (p.split ha hb π)) := congrArg avg (funext hFun)
    _ = avg G := avg_equiv _ _
    _ = (1/(Fintype.card p.Free:ℝ))*(p.add a b).mean f := avg_prod_slice y (fun π : (p.add a b).Fiber => f π.val)
    _ = _ := by rw [p.card_free]

lemma Pins.mean_const (p : Pins V) (c : ℝ) : p.mean (fun _ => c) = c := avg_const c

omit [Fintype V] in
lemma Pins.add_used (p : Pins V) {a b : V} (ha : a ∉ p.dom) (hb : b ∉ p.Used) :
    (p.add a b).Used = insert b p.Used := by
  ext j
  simp only [Pins.Used,Finset.mem_map,Finset.mem_insert,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inl (force_at _ _ _)
    · exact Or.inr ⟨i,hi,(p.add_old ha hb hi).symm⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨a,Finset.mem_insert_self _ _,force_at _ _ _⟩
    · exact ⟨i,Finset.mem_insert_of_mem hi,p.add_old ha hb hi⟩

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

structure Arc (V : Type*) where
  tail : V
  head : V
  ne : tail ≠ head
deriving DecidableEq

omit [DecidableEq V] in
lemma Arc.ext {a b : Arc V} (ht : a.tail = b.tail) (hh : a.head = b.head) : a = b := by
  cases a
  cases b
  congr

abbrev Request (V : Type*) := Arc V × Arc V

def Request.hit (e : Request V) (π : Equiv.Perm V) : Prop :=
  π e.1.tail = e.2.tail ∧ π e.1.head = e.2.head

instance (e : Request V) (π : Equiv.Perm V) : Decidable (e.hit π) := by
  unfold Request.hit; infer_instance

def Request.force (e : Request V) (π : Equiv.Perm V) :=
  forceOne (forceOne π e.1.tail e.2.tail) e.1.head e.2.head

lemma Request.hit_force (e : Request V) (π : Equiv.Perm V) : e.hit (e.force π) := by
  refine ⟨?_,force_at _ _ _⟩
  exact (force_away _ e.1.ne (by rw [force_at]; exact e.2.ne)).trans (force_at _ _ _)

def Arc.touches (x y : Arc V) : Prop :=
  x.tail = y.tail ∨ x.tail = y.head ∨ x.head = y.tail ∨ x.head = y.head

instance (x y : Arc V) : Decidable (x.touches y) := by unfold Arc.touches; infer_instance

lemma Request.preserve {e f : Request V} {π : Equiv.Perm V}
    (hs : ¬f.1.touches e.1) (ht : ¬f.2.touches e.2) (h : f.hit π) : f.hit (e.force π) := by
  have h0 (a b : V) (hab : π a = b)
      (hs₁ : a ≠ e.1.tail) (hs₂ : a ≠ e.1.head) (ht₁ : b ≠ e.2.tail) (ht₂ : b ≠ e.2.head) :
      e.force π a = b := by
    have hf : forceOne π e.1.tail e.2.tail a = b :=
      (force_away _ hs₁ (hab ▸ ht₁)).trans hab
    exact (force_away _ hs₂ (hf ▸ ht₂)).trans hf
  unfold Arc.touches at hs ht
  push Not at hs ht
  exact ⟨h0 _ _ h.1 hs.1 hs.2.1 ht.1 ht.2.1,h0 _ _ h.2 hs.2.2.1 hs.2.2.2 ht.2.2.1 ht.2.2.2⟩

def emptyPins (V : Type*) : Pins V := ⟨∅,Equiv.refl _⟩

def Pins.place (p : Pins V) (e : Request V) : Pins V :=
  (p.add e.1.tail e.2.tail).add e.1.head e.2.head

def Pins.fresh (p : Pins V) (e : Request V) : Prop :=
  e.1.tail ∉ p.dom ∧ e.1.head ∉ p.dom ∧ e.2.tail ∉ p.Used ∧ e.2.head ∉ p.Used

omit [DecidableEq V] in
lemma empty_fresh (e : Request V) : (emptyPins V).fresh e := by simp [Pins.fresh,emptyPins,Pins.Used]

lemma Pins.fresh_head {p : Pins V} {e : Request V} (h : p.fresh e) :
    e.1.head ∉ (p.add e.1.tail e.2.tail).dom ∧ e.2.head ∉ (p.add e.1.tail e.2.tail).Used := by
  rw [p.add_used h.1 h.2.2.1]
  exact ⟨by simpa [Pins.add,e.1.ne.symm] using h.2.1, by simpa [e.2.ne.symm] using h.2.2.2⟩

noncomputable def pairProb (m : ℕ) : ℝ := 1/(m:ℝ) * (1/((m-1:ℕ):ℝ))

variable [Fintype V]

lemma Pins.mean_force_two (p : Pins V) (e : Request V) (h : p.fresh e) (g : Equiv.Perm V → ℝ) :
    p.mean (fun π => g (e.force π)) = (p.place e).mean g :=
  (p.mean_force h.1 h.2.2.1 (fun π => g (forceOne π e.1.head e.2.head))).trans
    ((p.add _ _).mean_force (Pins.fresh_head h).1 (Pins.fresh_head h).2 g)

lemma Pins.mean_hit_two (p : Pins V) (e : Request V) (h : p.fresh e) (g : Equiv.Perm V → ℝ) :
    p.mean (fun π => if e.hit π then g π else 0) = pairProb (Fintype.card V-p.dom.card)*(p.place e).mean g := by
  have heq (π : Equiv.Perm V) : (if e.hit π then g π else 0) =
      (if π e.1.tail = e.2.tail then (if π e.1.head = e.2.head then g π else 0) else 0) := by
    by_cases h0 : π e.1.tail = e.2.tail <;> simp [Request.hit,h0]
  simp_rw [heq]
  rw [p.mean_hit h.1 h.2.2.1,(p.add _ _).mean_hit (Pins.fresh_head h).1 (Pins.fresh_head h).2]
  have hcard : (p.add e.1.tail e.2.tail).dom.card = p.dom.card+1 := Finset.card_insert_of_notMem h.1
  rw [hcard,show Fintype.card V - (p.dom.card+1) = Fintype.card V-p.dom.card-1 by omega]
  exact (mul_assoc _ _ _).symm

lemma Pins.prob_hit (p : Pins V) (e : Request V) (h : p.fresh e) :
    p.mean (fun π => if e.hit π then 1 else 0) = pairProb (Fintype.card V-p.dom.card) := by
  rw [p.mean_hit_two e h (fun _ => 1),Pins.mean_const,mul_one]

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {Ω I : Type*} [Fintype Ω]
variable (S : Finset I) (H : I → Ω → Prop) [∀ i w, Decidable (H i w)]

def hitCount (w : Ω) : ℕ := (S.filter (fun i => H i w)).card

omit [Fintype Ω] in
lemma hitCount_weight (w : Ω) (v : ℝ) :
    (hitCount S H w:ℝ)*v = ∑ i ∈ S, if H i w then v else 0 := by
  rw [← Finset.sum_filter]; simp [hitCount,nsmul_eq_mul]

/-- A size-bias estimate derived from forcing each one of the events.
The coupling error is the mean change in the count after removing the
single forced event. -/
lemma forced_zero_bound [Nonempty Ω] (force : I → Ω → Ω) {p err : ℝ} (hp : 0 ≤ p)
    (hcond : ∀ i ∈ S, ∀ g : Ω → ℝ,
      avg (fun w => if H i w then g w else 0) = p*avg (fun w => g (force i w)))
    (hcost : ∀ i ∈ S, avg (fun w => |((hitCount S H (force i w)-1 : ℕ):ℝ) - hitCount S H w|) ≤ err) :
    |pgf (hitCount S H) 0 - Real.exp (-(S.card:ℝ)*p)| ≤ (S.card:ℝ)*p*err := by
  let W := hitCount S H
  have hpos : (0:ℝ) ≤ (S.card:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  rw [neg_mul]
  apply zero_estimate W hpos
  intro s hs
  have hder : pgfSlope W s = ∑ i ∈ S, p*avg (fun w => s^(W (force i w)-1)) := calc
    _ = avg (fun w => ∑ i ∈ S, if H i w then s^(W w-1) else 0) :=
      congrArg avg (funext fun w => hitCount_weight S H w _)
    _ = _ := (avg_sum S _).trans (Finset.sum_congr rfl (fun i hi => hcond i hi _))
  have hone (i : I) (hi : i ∈ S) :
      |avg (fun w => s^(W (force i w)-1)) - pgf W s| ≤ err := by
    rw [pgf,← avg_sub]
    exact (abs_avg_le _).trans ((avg_mono (fun w => gap_pow hs _ _)).trans (hcost i hi))
  calc
    _ = |∑ i ∈ S, p*(avg (fun w => s^(W (force i w)-1)) - pgf W s)| := by
      rw [hder]; congr 1
      simp [mul_sub,Finset.sum_sub_distrib,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ i ∈ S, |p*(avg (fun w => s^(W (force i w)-1)) - pgf W s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, p*err := by
      apply Finset.sum_le_sum
      intro i hi; rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hone i hi) hp
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

abbrev fixed (e : Request V) := (emptyPins V).place e

lemma fixed_dom (e : Request V) : (fixed e).dom = {e.1.head,e.1.tail} := by
  simp [fixed,emptyPins,Pins.place,Pins.add]

lemma fixed_used (e : Request V) : (fixed e).Used = {e.2.head,e.2.tail} := by
  have h := empty_fresh e
  rw [fixed,Pins.place,Pins.add_used _ (Pins.fresh_head h).1 (Pins.fresh_head h).2,
    Pins.add_used _ h.1 h.2.2.1]
  simp [emptyPins,Pins.Used]

lemma fixed_card (e : Request V) : (fixed e).dom.card = 2 := by
  simp [fixed_dom,e.1.ne.symm]

lemma fixed_hit (e : Request V) (π : (fixed e).Fiber) : e.hit π.val := by
  have h := empty_fresh e
  have hh := Pins.fresh_head h
  refine ⟨?_,Pins.add_hit _ _ _ π⟩
  exact (Pins.add_agree _ hh.1 hh.2 π (i := e.1.tail) (Finset.mem_insert_self _ _)).trans
    (force_at _ _ _)

lemma fixed_fresh {e f : Request V} (hs : ¬ f.1.touches e.1) (ht : ¬ f.2.touches e.2) :
    (fixed e).fresh f := by
  unfold Arc.touches at hs ht
  simp only [Pins.fresh,fixed_dom,fixed_used,Finset.mem_insert,Finset.mem_singleton]
  tauto

omit [DecidableEq V] in
lemma touches_iff {e f : Request V} {π : Equiv.Perm V} (he : e.hit π) (hf : f.hit π) :
    f.1.touches e.1 ↔ f.2.touches e.2 := by
  simp only [Arc.touches,← he.1,← he.2,← hf.1,← hf.2,π.injective.eq_iff]

lemma Arc.eq_of_ends {a b : Arc V} (g : V → ℕ) (ha : g a.tail < g a.head) (hb : g b.tail < g b.head)
    (ht : a.tail = b.head ∨ a.tail = b.tail) (hh : a.head = b.head ∨ a.head = b.tail) : a = b := by
  rcases ht with ht|ht <;> rcases hh with hh|hh
  · rw [ht,hh] at ha; omega
  · rw [ht,hh] at ha; omega
  · exact Arc.ext ht hh
  · rw [ht,hh] at ha; omega

lemma other_free {e f : Request V} (g : V → ℕ) (he : g e.1.tail < g e.1.head)
    (hf : g f.1.tail < g f.1.head) (hne : f ≠ e) (π : (fixed e).Fiber) (hh : f.hit π.val) :
    (f.1.tail ∉ (fixed e).dom ∧ f.2.tail ∉ (fixed e).Used) ∨
    (f.1.head ∉ (fixed e).dom ∧ f.2.head ∉ (fixed e).Used) := by
  by_cases h₁ : f.1.tail ∈ (fixed e).dom
  · right
    have h₂ : f.1.head ∉ (fixed e).dom := by
      intro h₂
      simp only [fixed_dom,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
      have hd := Arc.eq_of_ends g hf he h₁ h₂
      have h := fixed_hit e π
      exact hne (Prod.ext hd (Arc.ext
        (hh.1.symm.trans ((congrArg (fun a : Arc V => π.val a.tail) hd).trans h.1))
        (hh.2.symm.trans ((congrArg (fun a : Arc V => π.val a.head) hd).trans h.2))))
    exact ⟨h₂,hh.2 ▸ (fixed e).free_image π h₂⟩
  · exact Or.inl ⟨h₁,hh.1 ▸ (fixed e).free_image π h₁⟩

noncomputable def indicator (f : Request V) (π : Equiv.Perm V) : ℝ := if f.hit π then 1 else 0

variable [Fintype V]

lemma Pins.mean_mono (p : Pins V) {a b : Equiv.Perm V → ℝ}
    (hab : ∀ π : p.Fiber, a π.val ≤ b π.val) : p.mean a ≤ p.mean b := avg_mono hab

lemma Pins.mean_congr (p : Pins V) {a b : Equiv.Perm V → ℝ}
    (hab : ∀ π : p.Fiber, a π.val = b π.val) : p.mean a = p.mean b := congrArg avg (funext hab)

lemma conditional_zero {e f : Request V} (h : ¬∃ π : (fixed e).Fiber, f.hit π.val) :
    (fixed e).mean (indicator f) = 0 := by
  rw [← (fixed e).mean_const 0]
  apply Pins.mean_congr
  intro π; exact if_neg (fun hh => h ⟨π,hh⟩)

lemma conditional_single {e f : Request V} (g : V → ℕ) (he : g e.1.tail < g e.1.head)
    (hf : g f.1.tail < g f.1.head) (hne : f ≠ e) :
    (fixed e).mean (indicator f) ≤ 1/((Fintype.card V - 2 : ℕ):ℝ) := by
  by_cases h : ∃ π : (fixed e).Fiber, f.hit π.val
  · obtain ⟨π,hπ⟩ := h
    have hbound {u v : V} (hu : u ∉ (fixed e).dom) (hv : v ∉ (fixed e).Used)
        (him : ∀ σ, f.hit σ → σ u = v) : (fixed e).mean (indicator f) ≤ _ := calc
      _ ≤ (fixed e).mean (fun σ => if σ u = v then 1 else 0) := by
        apply Pins.mean_mono; intro σ
        by_cases hh : f.hit σ.val
        · simp [indicator,hh,him _ hh]
        · simp [indicator,hh]; split <;> norm_num
      _ = 1/((Fintype.card V-2 : ℕ):ℝ) := by rw [Pins.mean_hit _ hu hv (fun _ => 1),Pins.mean_const,fixed_card,mul_one]
    rcases other_free g he hf hne π hπ with h|h
    · exact hbound h.1 h.2 (fun _ hh => hh.1)
    · exact hbound h.1 h.2 (fun _ hh => hh.2)
  · rw [conditional_zero h]; positivity

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

lemma empty_mean (g : Equiv.Perm V → ℝ) : (emptyPins V).mean g = avg g := by
  let equiv : (emptyPins V).Fiber ≃ Equiv.Perm V :=
    { toFun := Subtype.val
      invFun := fun π => ⟨π,by simp [emptyPins]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact avg_equiv equiv g

lemma uncond_prob (e : Request V) : avg (indicator e) = pairProb (Fintype.card V) := by
  rw [← empty_mean]
  unfold indicator
  simpa [emptyPins] using Pins.prob_hit (emptyPins V) e (empty_fresh e)

lemma forced_mean (e : Request V) (g : Equiv.Perm V → ℝ) :
    avg (fun π => g (e.force π)) = (fixed e).mean g := by
  rw [← empty_mean]
  exact Pins.mean_force_two _ _ (empty_fresh e) _

lemma force_law (e : Request V) (g : Equiv.Perm V → ℝ) :
    avg (fun π => if e.hit π then g π else 0) =
      pairProb (Fintype.card V)*avg (fun π => g (e.force π)) := by
  rw [forced_mean,← empty_mean]
  simpa [fixed,emptyPins] using Pins.mean_hit_two (emptyPins V) e (empty_fresh e) g

def Request.near (f e : Request V) : Prop := f.1.touches e.1 ∨ f.2.touches e.2
def Request.both (f e : Request V) : Prop := f.1.touches e.1 ∧ f.2.touches e.2
instance (f e : Request V) : Decidable (f.near e) := by unfold Request.near; infer_instance
instance (f e : Request V) : Decidable (f.both e) := by unfold Request.both; infer_instance

noncomputable def loss (e f : Request V) (π : Equiv.Perm V) : ℝ :=
  |indicator f (e.force π) - (if f=e then 1 else 0) - indicator f π|

omit [Fintype V] in
lemma indicator_nonneg (f : Request V) (π : Equiv.Perm V) : 0 ≤ indicator f π := by
  unfold indicator; split <;> norm_num

lemma discard_count (S : Finset (Request V)) (e : Request V) (he : e ∈ S) (π : Equiv.Perm V) :
    |((hitCount S Request.hit (e.force π)-1 : ℕ):ℝ) - hitCount S Request.hit π| ≤
      ∑ f ∈ S, loss e f π := by
  have hpos : 1 ≤ hitCount S Request.hit (e.force π) :=
    Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,e.hit_force π⟩⟩
  have hsum (σ : Equiv.Perm V) : (hitCount S Request.hit σ:ℝ) = ∑ f ∈ S, indicator f σ := by
    simpa [indicator] using hitCount_weight S Request.hit σ 1
  rw [Nat.cast_sub hpos,Nat.cast_one,hsum,hsum]
  have hdiff : (∑ f ∈ S, indicator f (e.force π)) - 1 - (∑ f ∈ S, indicator f π) =
      ∑ f ∈ S, (indicator f (e.force π) - (if f=e then 1 else 0) - indicator f π) := by
    simp [Finset.sum_sub_distrib,he]
  rw [hdiff]
  exact Finset.abs_sum_le_sum_abs _ _

lemma far_loss {e f : Request V} (hn : ¬f.near e) :
    avg (loss e f) = pairProb (Fintype.card V-2) - pairProb (Fintype.card V) := by
  have hs : ¬f.1.touches e.1 := fun h => hn (Or.inl h)
  have ht : ¬f.2.touches e.2 := fun h => hn (Or.inr h)
  have hne : f ≠ e := by rintro rfl; exact hs (Or.inl rfl)
  have hw (π : Equiv.Perm V) : loss e f π = indicator f (e.force π) - indicator f π := by
    rw [loss,if_neg hne,sub_zero,abs_of_nonneg]
    apply sub_nonneg.mpr
    by_cases h : f.hit π
    · simp [indicator,h,Request.preserve hs ht h]
    · simp [indicator,h]; split <;> norm_num
  rw [show loss e f = _ from funext hw,avg_sub,forced_mean,uncond_prob]
  congr 1
  unfold indicator
  simpa only [fixed_card] using Pins.prob_hit (fixed e) f (fixed_fresh hs ht)

lemma near_loss {e f : Request V} (grade : V → ℕ) (he : grade e.1.tail < grade e.1.head)
    (hf : grade f.1.tail < grade f.1.head) (hn : f.near e) :
    avg (loss e f) ≤ pairProb (Fintype.card V) + (if f.both e then 1/((Fintype.card V-2:ℕ):ℝ) else 0) := by
  by_cases hsame : f=e
  · subst f
    have hsame (π : Equiv.Perm V) : loss e e π = indicator e π := by
      simp [loss,indicator,e.hit_force π]; split <;> norm_num
    rw [show loss e e = _ from funext hsame,uncond_prob]
    apply le_add_of_nonneg_right
    split <;> positivity
  have htriangle (π : Equiv.Perm V) : loss e f π ≤ indicator f π + indicator f (e.force π) := by
    rw [loss,if_neg hsame,sub_zero]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (indicator_nonneg _ _),abs_of_nonneg (indicator_nonneg _ _),add_comm])
  refine (avg_mono htriangle).trans ?_
  rw [avg_add,uncond_prob,forced_mean]
  apply add_le_add_right
  split
  · exact conditional_single grade he hf hsame
  · rename_i hnot
    apply le_of_eq; apply conditional_zero
    rintro ⟨π,hπ⟩
    have hiff := touches_iff (fixed_hit e π) hπ
    exact hnot (hn.elim (fun h => ⟨h,hiff.mp h⟩) (fun h => ⟨hiff.mpr h,h⟩))

end OMA.P_mo_463479

namespace OMA.P_mo_463479

/-- Bounds for the pair probabilities before and after fixing two images. -/
lemma pair_bounds (m : ℕ) (hm : 6 ≤ m) :
    0 ≤ pairProb m ∧ 0 ≤ pairProb (m-2) - pairProb m ∧
    pairProb (m-2) - pairProb m ≤ 24/(m:ℝ)^3 ∧
    (16*(m:ℝ))*pairProb m ≤ 32/(m:ℝ) ∧
    64 * (1/((m-2:ℕ):ℝ)) ≤ 128/(m:ℝ) ∧
    (2*(m:ℝ)^2)*pairProb m ≤ 4 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  rw [show 6+k-2 = k+4 by omega]
  simp only [pairProb,show 6+k-1=k+5 by omega,show k+4-1=k+3 by omega,Nat.cast_add,Nat.cast_ofNat]
  have h₁ : (0:ℝ) < 6+(k:ℝ) := by positivity
  have h₂ : (0:ℝ) < (k:ℝ)+5 := by positivity
  have h₃ : (0:ℝ) < (k:ℝ)+4 := by positivity
  have h₄ : (0:ℝ) < (k:ℝ)+3 := by positivity
  have hp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hp2 : 0 ≤ (k:ℝ)^2 := sq_nonneg _
  have hp3 : 0 ≤ (k:ℝ)^3 := pow_nonneg hp _
  refine ⟨by positivity,?_,?_,?_,?_,?_⟩ <;>
    field_simp <;> nlinarith only [hp,hp2,hp3]

lemma error_budget (m N u v : ℕ) (hm : 6 ≤ m) (hN : N ≤ 2*m^2) (hu : u ≤ 16*m) (hv : v ≤ 64) :
    (N:ℝ)*(pairProb (m-2)-pairProb m) + (u:ℝ)*pairProb m + (v:ℝ)*(1/((m-2:ℕ):ℝ)) ≤ 208/(m:ℝ) := by
  obtain ⟨hp,hd,hd',hu',hv',_⟩ := pair_bounds m hm
  have hmNat : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hmNat
  have hdx : (N:ℝ)*(pairProb (m-2)-pairProb m) ≤ 48/(m:ℝ) := calc
    _ ≤ (2*(m:ℝ)^2)*(24/(m:ℝ)^3) :=
      mul_le_mul (by exact_mod_cast hN) hd' hd (by positivity)
    _ = _ := by field_simp; ring
  have hux := (mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ 16*(m:ℝ) by exact_mod_cast hu) hp).trans hu'
  have hvx := (mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ 64 by exact_mod_cast hv)
    (show 0 ≤ 1/((m-2:ℕ):ℝ) by positivity)).trans hv'
  exact ((add_le_add (add_le_add hdx hux) hvx)).trans_eq (by ring)

end OMA.P_mo_463479

namespace OMA.P_mo_463479
variable {V : Type*} [DecidableEq V]

/-- One direction of grid edges. Each cell starts and ends at most one edge
in this direction. -/
structure Lines (V : Type*) where
  arcs : Finset (Arc V)
  tail_inj : Set.InjOn (@Arc.tail V) (arcs : Set (Arc V))
  head_inj : Set.InjOn (@Arc.head V) (arcs : Set (Arc V))

def Lines.touching (d : Lines V) (a : Arc V) := d.arcs.filter (fun u => u.touches a)

lemma Lines.card_touching (d : Lines V) (a : Arc V) : (d.touching a).card ≤ 4 := by
  let ends : Finset V := {a.tail,a.head}
  have hends : ends.card = 2 := by simp [ends,a.ne]
  let A := d.arcs.filter (fun f => f.tail ∈ ends)
  let B := d.arcs.filter (fun f => f.head ∈ ends)
  have hcard (k : Arc V → V) (hk : Set.InjOn k d.arcs) :
      (d.arcs.filter fun f => k f ∈ ends).card ≤ 2 := by
    rw [← hends]
    exact Finset.card_le_card_of_injOn k (fun _ h => (Finset.mem_filter.mp h).2)
      (hk.mono (by exact Finset.filter_subset _ _))
  have hsub : d.touching a ⊆ A ∪ B := by
    intro f hf
    obtain ⟨hfd,ht⟩ := Finset.mem_filter.1 hf
    simp only [A,B,ends,Finset.mem_union,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    unfold Arc.touches at ht
    tauto
  have hA := hcard Arc.tail d.tail_inj
  have hB := hcard Arc.head d.head_inj
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))

def Lines.pairs (d : Lines V) : Finset (Request V) := d.arcs ×ˢ d.arcs

def requests (d t : Lines V) := d.pairs ∪ t.pairs

omit [DecidableEq V] in
lemma Lines.card_le_cells [Fintype V] (d : Lines V) : d.arcs.card ≤ Fintype.card V := by
  exact Finset.card_le_card_of_injOn (t := Finset.univ) Arc.tail
    (fun _ _ => Finset.mem_univ _) d.tail_inj |>.trans_eq Finset.card_univ

lemma Lines.near_count (d : Lines V) (e : Request V) :
    (d.pairs.filter (fun f => f.1.touches e.1 ∨ f.2.touches e.2)).card ≤ 8*d.arcs.card := by
  let A := d.touching e.1 ×ˢ d.arcs
  let B := d.arcs ×ˢ d.touching e.2
  have hsub : d.pairs.filter (fun f => f.1.touches e.1 ∨ f.2.touches e.2) ⊆ A ∪ B := by
    intro f hf
    simp only [Lines.pairs,Finset.mem_filter,Finset.mem_product] at hf
    simp only [A,B,Finset.mem_union,Finset.mem_product,Lines.touching,Finset.mem_filter]
    tauto
  calc
    _ ≤ A.card+B.card := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    _ = (d.touching e.1).card*d.arcs.card + d.arcs.card*(d.touching e.2).card := by simp [A,B]
    _ ≤ 4*d.arcs.card + d.arcs.card*4 := Nat.add_le_add (Nat.mul_le_mul_right _ (d.card_touching _))
      (Nat.mul_le_mul_left _ (d.card_touching _))
    _ = _ := by omega

lemma Lines.both_count (d : Lines V) (e : Request V) :
    (d.pairs.filter (fun f => f.1.touches e.1 ∧ f.2.touches e.2)).card ≤ 16 := by
  have hsub : d.pairs.filter (fun f => f.1.touches e.1 ∧ f.2.touches e.2) ⊆
      d.touching e.1 ×ˢ d.touching e.2 := by
    intro f hf
    simp only [Lines.pairs,Finset.mem_filter,Finset.mem_product] at hf
    simp only [Finset.mem_product,Lines.touching,Finset.mem_filter]
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (d.card_touching _) (d.card_touching _)

lemma requests_bounds [Fintype V] (d t : Lines V) (e : Request V) :
    (requests d t).card ≤ 2*(Fintype.card V)^2 ∧
    ((requests d t).filter (fun f => f.1.touches e.1 ∨ f.2.touches e.2)).card ≤ 16*Fintype.card V ∧
    ((requests d t).filter (fun f => f.1.touches e.1 ∧ f.2.touches e.2)).card ≤ 64 := by
  have hD := d.card_le_cells
  have hT := t.card_le_cells
  refine ⟨?_,?_,?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    simp only [Lines.pairs,Finset.card_product,pow_two,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hD hD) (Nat.mul_le_mul hT hT)
  · rw [requests,Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := d.near_count e
    have h₂ := t.near_count e
    omega
  · rw [requests,Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := d.both_count e
    have h₂ := t.both_count e
    omega

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mean_cost (d t : Lines V) (grade : V → ℕ) (hm : 6 ≤ Fintype.card V)
    (hg : ∀ f ∈ requests d t, grade f.1.tail < grade f.1.head)
    {e : Request V} (he : e ∈ requests d t) :
    avg (fun π => |((hitCount (requests d t) Request.hit (e.force π)-1:ℕ):ℝ)
      - hitCount (requests d t) Request.hit π|) ≤ 208/(Fintype.card V:ℝ) := by
  let S := requests d t
  let m := Fintype.card V
  let diff := pairProb (m-2) - pairProb m
  let p := pairProb m
  let q : ℝ := 1 / ((m-2:ℕ):ℝ)
  have hnon : 0 ≤ diff := (pair_bounds m hm).2.1
  have hterm (f : Request V) (hf : f ∈ S) :
      avg (loss e f) ≤ diff + (if f.near e then p else 0) + (if f.both e then q else 0) := by
    by_cases h : f.near e
    · rw [if_pos h]
      exact (near_loss grade (hg e he) (hg f hf) h).trans (by dsimp [p,q]; linarith)
    · have hnb : ¬ f.both e := fun hh => h (Or.inl hh.1)
      rw [far_loss h,if_neg h,if_neg hnb,add_zero,add_zero]
  have hcount (P : Request V → Prop) [DecidablePred P] (a : ℝ) :
      (∑ f ∈ S, if P f then a else 0) = ((S.filter P).card:ℝ)*a := by
    rw [← Finset.sum_filter]; simp [nsmul_eq_mul]
  obtain ⟨hN,hnear,hboth⟩ := requests_bounds d t e
  calc
    _ ≤ avg (fun π => ∑ f ∈ S, loss e f π) := avg_mono (discard_count S e he)
    _ = ∑ f ∈ S, avg (loss e f) := avg_sum _ _
    _ ≤ ∑ f ∈ S, (diff + (if f.near e then p else 0) + (if f.both e then q else 0)) :=
      Finset.sum_le_sum hterm
    _ = (S.card:ℝ)*diff + ((S.filter (fun f => f.near e)).card:ℝ)*p +
      ((S.filter (fun f => f.both e)).card:ℝ)*q := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcount]
    _ ≤ _ := error_budget m S.card _ _ hm hN hnear hboth

/-- Finite size estimate for a board with two directed edge sets. -/
lemma board_bound (d t : Lines V) (grade : V → ℕ) (hm : 6 ≤ Fintype.card V)
    (hg : ∀ f ∈ requests d t, grade f.1.tail < grade f.1.head) :
    |pgf (hitCount (requests d t) Request.hit) 0 -
      Real.exp (-((requests d t).card:ℝ)*pairProb (Fintype.card V))| ≤ 832/(Fintype.card V:ℝ) := by
  let S := requests d t
  let m := Fintype.card V
  have hp := (pair_bounds m hm).1
  have hN : S.card ≤ 2*m^2 := calc
    _ ≤ d.pairs.card+t.pairs.card := Finset.card_union_le _ _
    _ ≤ _ := by
      simp only [Lines.pairs,Finset.card_product,pow_two,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul d.card_le_cells d.card_le_cells) (Nat.mul_le_mul t.card_le_cells t.card_le_cells)
  have hbound := forced_zero_bound S Request.hit Request.force hp (fun e _ => force_law e)
    (fun e he => mean_cost d t grade hm hg he)
  refine hbound.trans ?_
  have hfour : (S.card:ℝ)*pairProb m ≤ 4 :=
    (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 2*(m:ℝ)^2 by exact_mod_cast hN) hp).trans
      (pair_bounds m hm).2.2.2.2.2
  exact (mul_le_mul_of_nonneg_right hfour (show (0:ℝ) ≤ 208/(m:ℝ) by positivity)).trans_eq (by ring)

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open OMA.S_mo_463479
abbrev Cell (n m : ℕ) := Fin n × Fin m

def horizontalArc {n m : ℕ} (i : Fin n × Fin (m-1)) : Arc (Cell n m) where
  tail := (i.1,⟨i.2.val,by have h := i.2.isLt; omega⟩)
  head := (i.1,⟨i.2.val+1,by have h := i.2.isLt; omega⟩)
  ne := by intro h; have := congrArg (fun x : Cell n m => x.2.val) h; dsimp at this; omega

def verticalArc {n m : ℕ} (i : Fin (n-1) × Fin m) : Arc (Cell n m) where
  tail := (⟨i.1.val,by have h := i.1.isLt; omega⟩,i.2)
  head := (⟨i.1.val+1,by have h := i.1.isLt; omega⟩,i.2)
  ne := by intro h; have := congrArg (fun x : Cell n m => x.1.val) h; dsimp at this; omega

def Lines.fromFamily {V I : Type*} [DecidableEq V] [Fintype I] (E : I → Arc V)
    (ht : Function.Injective (fun i => (E i).tail)) (hh : Function.Injective (fun i => (E i).head)) :
    Lines V where
  arcs := Finset.univ.image E
  tail_inj := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg E (ht h)
  head_inj := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg E (hh h)

def horizontal (n m : ℕ) : Lines (Cell n m) := by
  apply Lines.fromFamily (@horizontalArc n m)
  · intro i j hij
    exact Prod.ext (congrArg (fun c : Cell n m => c.1) hij) (Fin.ext (congrArg (fun c : Cell n m => c.2.val) hij))
  · intro i j hij
    exact Prod.ext (congrArg (fun c : Cell n m => c.1) hij) (Fin.ext (Nat.succ.inj (congrArg (fun c : Cell n m => c.2.val) hij)))

def vertical (n m : ℕ) : Lines (Cell n m) := by
  apply Lines.fromFamily (@verticalArc n m)
  · intro i j hij
    exact Prod.ext (Fin.ext (congrArg (fun c : Cell n m => c.1.val) hij)) (congrArg (fun c : Cell n m => c.2) hij)
  · intro i j hij
    exact Prod.ext (Fin.ext (Nat.succ.inj (congrArg (fun c : Cell n m => c.1.val) hij))) (congrArg (fun c : Cell n m => c.2) hij)

lemma horizontal_mem {n m : ℕ} (f : Arc (Cell n m)) :
    f ∈ (horizontal n m).arcs ↔ HAdj f.tail f.head := by
  change f ∈ Finset.univ.image (@horizontalArc n m) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨hr,hc⟩
    let z : Fin n × Fin (m-1) := (f.tail.1,⟨f.tail.2.val,by have := f.head.2.isLt; omega⟩)
    exact ⟨z,Finset.mem_univ _,Arc.ext (Prod.ext rfl (Fin.ext rfl)) (Prod.ext hr.symm (Fin.ext hc.symm))⟩

lemma vertical_mem {n m : ℕ} (f : Arc (Cell n m)) :
    f ∈ (vertical n m).arcs ↔ VAdj f.tail f.head := by
  change f ∈ Finset.univ.image (@verticalArc n m) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨hr,hc⟩
    let z : Fin (n-1) × Fin m := (⟨f.tail.1.val,by have := f.head.1.isLt; omega⟩,f.tail.2)
    exact ⟨z,Finset.mem_univ _,Arc.ext (Prod.ext (Fin.ext rfl) rfl) (Prod.ext (Fin.ext hr.symm) hc.symm)⟩

lemma card_fromFamily {V I : Type*} [DecidableEq V] [Fintype I] (E : I → Arc V) (ht hh) :
    (Lines.fromFamily E ht hh).arcs.card = Fintype.card I := by
  change (Finset.univ.image E).card = _
  rw [Finset.card_image_of_injective _ (fun i j h => ht (congrArg Arc.tail h)),Finset.card_univ]

lemma mem_grid_requests {n m : ℕ} (e : Request (Cell n m)) :
    e ∈ requests (horizontal n m) (vertical n m) ↔
      (HAdj e.1.tail e.1.head ∧ HAdj e.2.tail e.2.head) ∨ (VAdj e.1.tail e.1.head ∧ VAdj e.2.tail e.2.head) := by
  simp only [requests,Lines.pairs,Finset.mem_union,Finset.mem_product,horizontal_mem,vertical_mem]

lemma grid_card (n m : ℕ) :
    (requests (horizontal n m) (vertical n m)).card = (n*(m-1))^2 + ((n-1)*m)^2 := by
  have hdis : Disjoint (horizontal n m).pairs (vertical n m).pairs := by
    apply Finset.disjoint_left.mpr
    intro e hh hv
    have h₁ := (horizontal_mem e.1).1 (Finset.mem_product.1 hh).1
    have h₂ := (vertical_mem e.1).1 (Finset.mem_product.1 hv).1
    have h₃ := congrArg Fin.val h₁.1
    have h₄ := h₂.1
    omega
  rw [requests,Finset.card_union_of_disjoint hdis]
  have hh : (horizontal n m).arcs.card = n*(m-1) := calc
    _ = Fintype.card (Fin n × Fin (m-1)) := by unfold horizontal; apply card_fromFamily
    _ = _ := by simp
  have hv : (vertical n m).arcs.card = (n-1)*m := calc
    _ = Fintype.card (Fin (n-1) × Fin m) := by unfold vertical; apply card_fromFamily
    _ = _ := by simp
  simp only [Lines.pairs,Finset.card_product,hh,hv,pow_two]

lemma grid_rising {n m : ℕ} (f : Request (Cell n m)) (h : f ∈ requests (horizontal n m) (vertical n m)) :
    f.1.tail.1.val + f.1.tail.2.val < f.1.head.1.val + f.1.head.2.val := by
  rcases (mem_grid_requests _).1 h with ⟨⟨h₁,h₂⟩,_⟩|⟨⟨h₁,h₂⟩,_⟩
  · rw [h₁,h₂]; omega
  · rw [h₁,h₂]; omega

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open OMA.S_mo_463479
open scoped BigOperators

lemma nonadj_iff {n m : ℕ} (π : Equiv.Perm (Cell n m)) :
    NonAdj π ↔ ∀ e ∈ requests (horizontal n m) (vertical n m), ¬e.hit π := by
  constructor
  · intro h e he hhit
    apply h; refine ⟨e.1.tail,e.1.head,?_⟩
    rw [hhit.1,hhit.2]
    exact (mem_grid_requests e).1 he
  · intro h hbad
    obtain ⟨x,y,hbad⟩ := hbad
    have hne : x ≠ y := by
      rintro rfl
      rcases hbad with ⟨⟨_,hh⟩,_⟩|⟨⟨hh,_⟩,_⟩ <;> omega
    let e : Request (Cell n m) := (⟨x,y,hne⟩,⟨π x,π y,π.injective.ne hne⟩)
    exact h e ((mem_grid_requests e).2 hbad) ⟨rfl,rfl⟩

lemma zero_prob (n m : ℕ) : pgf (hitCount (requests (horizontal n m) (vertical n m)) Request.hit) 0 = f n m := by
  classical
  let S := requests (horizontal n m) (vertical n m)
  have hz (π : Equiv.Perm (Cell n m)) : hitCount S Request.hit π = 0 ↔ NonAdj π := by
    rw [hitCount,Finset.card_eq_zero,Finset.filter_eq_empty_iff,nonadj_iff]
  have hp (π : Equiv.Perm (Cell n m)) :
      (0:ℝ)^(hitCount S Request.hit π) = if NonAdj π then 1 else 0 := by
    by_cases hx : NonAdj π
    · rw [(hz π).2 hx,if_pos hx,pow_zero]
    · rw [if_neg hx,zero_pow (mt (hz π).1 hx)]
  change avg (fun π => (0:ℝ)^(hitCount S Request.hit π)) = _
  rw [show (fun π => (0:ℝ)^(hitCount S Request.hit π)) = _ from funext hp,avg,← Finset.sum_filter]
  simp [f,Fintype.card_perm,Fintype.card_prod,Cell]

lemma rectangle_estimate (n m : ℕ) (hm : 6 ≤ n*m) :
    |f n m - Real.exp (-(((n*(m-1))^2+((n-1)*m)^2:ℕ):ℝ)*pairProb (n*m))| ≤ 832/((n*m:ℕ):ℝ) := by
  let v := fun x : Cell n m => x.1.val+x.2.val
  have ha : Fintype.card (Cell n m) = n*m := by simp [Cell]
  have h := board_bound (horizontal n m) (vertical n m) v (ha ▸ hm) (fun f hf => grid_rising f hf)
  rwa [zero_prob,grid_card,ha] at h

end OMA.P_mo_463479

namespace OMA.P_mo_463479
open Filter Topology OMA.S_mo_463479

lemma square_estimate (n : ℕ) (hn : 3 ≤ n) :
    |f n n - Real.exp (-2 + 4/((n:ℝ)+1))| ≤ 832/(n:ℝ) := by
  have hsq : 6 ≤ n*n := by nlinarith
  have h := rectangle_estimate n n hsq
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hnum : -(((n*(n-1))^2+((n-1)*n)^2:ℕ):ℝ)*pairProb (n*n) =
      -2+4/((n:ℝ)+1) := by
    unfold pairProb
    push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 1 ≤ n*n by omega)]
    have hnn : (n:ℝ)*(n:ℝ)-1 ≠ 0 := by nlinarith
    have hn0 : (n:ℝ) ≠ 0 := by linarith
    have hn1 : (n:ℝ)+1 ≠ 0 := by linarith
    rw [show (n:ℝ)*(n:ℝ)-1 = ((n:ℝ)-1)*((n:ℝ)+1) by ring]
    field_simp [hn0,hn1,show (n:ℝ)-1 ≠ 0 by linarith]; ring
  rw [hnum] at h
  refine h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  exact_mod_cast (show n ≤ n*n by nlinarith)

end OMA.P_mo_463479

open OMA.P_mo_463479 Filter Topology OMA.S_mo_463479

theorem OMA.solution : type_of% @OMA.S_mo_463479.main := by
  let g := fun n : ℕ => Real.exp (-2+4/((n:ℝ)+1))
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hplus : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hcast
  have hdiv := hplus.const_div_atTop (4:ℝ)
  have hg : Tendsto g atTop (𝓝 (Real.exp (-2))) := by
    simpa [g,Function.comp_def] using (Real.continuous_exp.tendsto (-2+0)).comp
      (tendsto_const_nhds.add hdiv : Tendsto (fun n : ℕ => -2+4/((n:ℝ)+1)) atTop (𝓝 (-2+0)))
  have hdiff : Tendsto (fun n : ℕ => f n n-g n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (.of_forall fun n => abs_nonneg _)
      ((eventually_ge_atTop 3).mono fun n hn => square_estimate n hn) (hcast.const_div_atTop 832)
  simpa using hdiff.add hg
