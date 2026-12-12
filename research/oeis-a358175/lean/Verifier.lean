import Masks
namespace ExactWalk
open Nat ArithmeticFunction AliquotWalk OMA.S_oeis_a358175

def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::t => p^e * value t

def divisorSum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::t => ((p^(e+1)-1)/(p-1)) * divisorSum t

def factorsOK : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::t => primeCheck p && (p.gcd (value t) == 1) && factorsOK t

theorem factored {t : List (ℕ × ℕ)} (h : factorsOK t) :
    divisorSum t = sigma 1 (value t) := by
  induction t with
  | nil => simp [divisorSum,value]
  | cons w t ih =>
    rcases w with ⟨p,e⟩
    simp only [factorsOK,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨pr,hc⟩,g⟩ := h
    have pp := prime_sound pr
    have cop : p.Coprime (value t) := hc
    rw [divisorSum,value,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
      sigma_one_apply_prime_pow pp,ih g,geometric _ _ pp.one_lt]

theorem parts {t : List (ℕ × ℕ)} (h : factorsOK t) :
    divisorSum t - value t = aliquot (value t) := by
  rw [factored h,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.add_sub_cancel]
  rfl

theorem prime_factor {r : ℕ} (pr : Nat.Prime r) (qs : List ℕ) (h : r ∣ qs.prod) :
    ∃ q ∈ qs, r ∣ q := by
  induction qs with
  | nil => exact (pr.ne_one (Nat.dvd_one.mp h)).elim
  | cons q t ih =>
    rw [List.prod_cons,pr.dvd_mul] at h
    rcases h with h|h
    · exact ⟨q,List.mem_cons_self,h⟩
    obtain ⟨m,mh,e⟩ := ih h
    exact ⟨m,List.mem_cons_of_mem _ mh,e⟩

theorem minimum {u x s m : ℕ} {ps : List ℕ} (h : ps.all fun p => primeCheck p && prior u x p)
    (hs : ps.prod = s) (pos : 0 < m) (lt : m < x) (d : 1 < m.gcd s) :
    m ≤ 20000 ∧ u.testBit m = true := by
  obtain ⟨r,pr,rd⟩ := Nat.exists_prime_and_dvd d.ne'
  have a := rd.trans (Nat.gcd_dvd_left m s)
  have b := rd.trans (Nat.gcd_dvd_right m s)
  rw [← hs] at b
  obtain ⟨q,mq,dq⟩ := prime_factor pr ps b
  have c := List.all_eq_true.mp h q mq
  rw [Bool.and_eq_true] at c
  have e := (Nat.dvd_prime (prime_sound c.1)).mp dq |>.resolve_left pr.ne_one
  exact prior_sound c.2 (prime_sound c.1).pos (e ▸ a) lt pos

def State (i s u : ℕ) : Prop :=
  S i = s ∧ (∀ y, 0 < y → y ≤ 20000 → (u.testBit y = true ↔ y ∈ terms i)) ∧
  ∀ y ∈ terms i, y ≤ 20000 ∨ y < s

theorem start : State 0 2 15 := by
  refine ⟨initial_sum,?_,?_⟩
  · intro y pos _
    by_cases h : y ≤ 3
    · interval_cases y <;> decide
    · have h' : 15 < 2^y := Nat.lt_of_lt_of_le (show 15 < 2^4 by decide)
        (Nat.pow_le_pow_right (by decide) (show 4 ≤ y by omega))
      simp [Nat.testBit_lt_two_pow h',terms]
      omega
  · intro y h
    simp [terms] at h
    omega

def put (u x : ℕ) : ℕ := if x ≤ 20000 then u ||| (1 <<< x) else u
def fresh (s u x : ℕ) : Bool := if x ≤ 20000 then !(u.testBit x) else decide (s ≤ x)

theorem put_spec {i s u x : ℕ} (h : State i s u) (a : X i = x)
    (b : x ≤ 20000 ∨ x < s + aliquot x) :
    State (i+1) (s + aliquot x) (put u x) := by
  refine ⟨by rw [advance,a,h.1],?_,?_⟩
  · intro y pos hy
    have big := h.2.1 y pos hy
    have mem : y ∈ terms (i+1) ↔ y = x ∨ y ∈ terms i := by
      change y ∈ (X i :: terms i) ↔ _
      rw [a,List.mem_cons]
    rw [mem,put]
    split
    · rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq,big,or_comm,eq_comm]
    · rw [big]
      have : y ≠ x := by omega
      simp [this]
  · intro y hy
    change y ∈ (X i :: terms i) at hy
    rw [a,List.mem_cons] at hy
    rcases hy with rfl|old
    · exact b
    have := h.2.2 y old
    omega

abbrev Row := List ℕ × List (ℕ × ℕ)

def allowed (s u x d : ℕ) (ps : List ℕ) : Bool :=
  decide (0 < x) && fresh s u x && decide (1 < x.gcd s) &&
  decide (x ≤ 20000 ∨ x < s + d) && (ps.prod == s) &&
  (ps.all fun p => primeCheck p && prior u x p)

theorem sound {i s u : ℕ} {ps : List ℕ} {t : List (ℕ × ℕ)}
    (h : State i s u) (ht : factorsOK t)
    (hok : allowed s u (value t) (divisorSum t - value t) ps) :
    a (i+4) = value t ∧ State (i+1) (s + (divisorSum t - value t)) (put u (value t)) := by
  rw [parts ht] at hok ⊢
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨pos,new⟩,ok⟩,limit⟩,prod⟩,psok⟩ := hok
  have unused : value t ∉ terms i := by
    intro old
    rw [fresh] at new
    split at new
    · rename_i small
      rw [(h.2.1 _ pos small).mpr old] at new
      contradiction
    · have := (h.2.2 _ old)
      rw [decide_eq_true_eq] at new
      omega
  have e : X i = value t := by
    apply Nat.le_antisymm (greedy pos unused (h.1.symm ▸ ok))
    by_contra! l
    obtain ⟨px,out,dx⟩ := valid i
    rw [h.1] at dx
    have cert := minimum psok prod px l dx
    exact out ((h.2.1 _ px cert.1).mp cert.2)
  exact ⟨(next_index i).trans e,put_spec h e limit⟩

end ExactWalk
