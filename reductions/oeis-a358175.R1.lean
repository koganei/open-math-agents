import OMAStatements.S_oeis_a358175

/-!
# A358175 via even entries and two order questions

[Scott R. Shannon's question](https://oeis.org/A358175), formalized by
Sudharsan Rajendiran. On the project desk, @perturbedmuffin (#442691)
explained the reduction to divisibility of cumulative sums. @csjune
(#1741444) gave the qualitative parity argument. Here we make that
argument quantitative. Starting with sum B, there is an even sum
within 2(B+1)²+1 updates. This proves every positive even value occurs.

The remaining tests only concern the order of values that we now know
occur, and their immediate successors. For 3, the step 4·3^j and a
successor prime or 2 mod 12 each add 1 mod 3, forcing a multiple of
3 among three successive sums. For larger primes p, a value 2^u p^v
appearing before some smaller even number forces all its smaller
positive p-multiples to have already occurred. No hypotheses on the
frequency of specific running sums are needed. The two order
conditions still need proof.

A separate kernel certificate at
https://github.com/koganei/open-math-agents/tree/5f0468454edeb37bb8623021e0be9eb01b14ee1c/research/oeis-a358175
shows that the next fixed point after 2051 is 13427. This settles
the separate suggestion about fixed points in the OEIS entry.
-/

namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset

theorem initial_sum : ((terms 0).map aliquot).sum = 2 := by
  simp [terms,aliquot,Nat.prime_three.properDivisors,Nat.prime_two.properDivisors]

theorem advance (i : ℕ) : ((terms (i+1)).map aliquot).sum = ((terms i).map aliquot).sum + aliquot («next» (terms i)) := by
  simp only [terms,List.map_cons,List.sum_cons,add_comm]

theorem increasing : Monotone (fun t : ℕ => ((terms t).map aliquot).sum) := monotone_nat_of_le_succ (fun i => by rw [advance];omega)
theorem base (i : ℕ) : 2 ≤ ((terms i).map aliquot).sum := initial_sum ▸ increasing (Nat.zero_le i)

theorem shared {r m t : ℕ} (hr : 1 < r) (hm : r ∣ m) (ht : r ∣ t) (pos : 0 < t) :
    1 < Nat.gcd m t :=
  hr.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m pos) (Nat.dvd_gcd hm ht))

theorem valid (i : ℕ) : 0 < («next» (terms i)) ∧ («next» (terms i)) ∉ terms i ∧ 1 < Nat.gcd («next» (terms i)) (((terms i).map aliquot).sum) := by
  let d := (terms i).sum+1
  let m := d * ((terms i).map aliquot).sum
  have ss := base i
  have hm : (terms i).sum < m :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right d (by omega))
  have pos : 0 < m := by omega
  have out : m ∉ terms i := fun h => hm.not_ge (List.le_sum_of_mem h)
  have ok := shared (show 1 < ((terms i).map aliquot).sum by omega) (dvd_mul_left (((terms i).map aliquot).sum) d) (dvd_refl _) (by omega)
  exact Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ terms i ∧ 1 < Nat.gcd m (((terms i).map aliquot).sum)})
    ⟨m,pos,out,ok⟩

theorem greedy {i m : ℕ} (pos : 0 < m) (fresh : m ∉ terms i)
    (ok : 1 < Nat.gcd m (((terms i).map aliquot).sum)) : («next» (terms i)) ≤ m :=
  Nat.sInf_le (s := {k | 0 < k ∧ k ∉ terms i ∧ 1 < Nat.gcd k (((terms i).map aliquot).sum)}) ⟨pos,fresh,ok⟩

theorem length_prefix (i : ℕ) : (terms i).length = i+3 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms,ih]

theorem nested {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ hx => List.mem_cons_of_mem _ (ih hx)

theorem mem_succ (i : ℕ) : («next» (terms i)) ∈ terms (i+1) := List.mem_cons_self
theorem inj : Function.Injective (fun t : ℕ => «next» (terms t)) := by
  intro i j eq
  change («next» (terms i)) = («next» (terms j)) at eq
  rcases lt_trichotomy i j with lt|mid|gt
  · exact ((valid j).2.1 (eq ▸ nested lt (mem_succ i))).elim
  · exact mid
  · exact ((valid i).2.1 (eq.symm ▸ nested gt (mem_succ j))).elim

theorem interval {m i j : ℕ} (small : m ∉ terms i) (big : m ∈ terms j) :
    ∃ t, i ≤ t ∧ t < j ∧ («next» (terms t)) = m := by
  induction j with
  | zero => exact (small (nested (Nat.zero_le i) big)).elim
  | succ j ih =>
    have h : i ≤ j := le_of_not_gt (fun lt => small (nested lt big))
    rw [terms,List.mem_cons] at big
    rcases big with e|in0
    · exact ⟨j,h,Nat.lt_succ_self _,e.symm⟩
    obtain ⟨t,l,r,z⟩ := ih in0
    exact ⟨t,l,by omega,z⟩

theorem stable (i j n : ℕ) (l : i ≤ j) (b : n < i+3) :
    (terms j).reverse.getD n 0 = (terms i).reverse.getD n 0 := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by
      rw [List.length_reverse,length_prefix];omega)]
    exact ih

theorem first_three : a 1=1 ∧ a 2=2 ∧ a 3=3 := by
  refine ⟨rfl,?_,?_⟩
  · exact stable 0 1 1 (by decide) (by decide)
  · exact stable 0 2 2 (by decide) (by decide)

theorem next_index (i : ℕ) : a (i+4) = («next» (terms i)) := by
  unfold a
  rw [show i+4-1=i+3 by omega,stable (i+1) (i+3) _ (by omega) (by omega)]
  rw [terms,List.reverse_cons,List.getD_append_right _ _ _ _ (by
    rw [List.length_reverse,length_prefix])]
  rw [List.length_reverse,length_prefix,Nat.sub_self]
  rfl

theorem appears {m i : ℕ} (h : m ∈ terms i) :
    ∃ n, 1 ≤ n ∧ n ≤ i+3 ∧ a n = m := by
  by_cases small : m ∈ terms 0
  · simp [terms] at small
    rcases small with rfl|rfl|rfl
    · exact ⟨3,by decide,by omega,first_three.2.2⟩
    · exact ⟨2,by decide,by omega,first_three.2.1⟩
    · exact ⟨1,by decide,by omega,first_three.1⟩
  obtain ⟨t,_,lt,e⟩ := interval small h
  exact ⟨t+4,by omega,by omega,(next_index t).trans e⟩

theorem index_cases {i : ℕ} (hi : 1 ≤ i) :
    (i ≤ 3 ∧ a i = i) ∨ ∃ t, i=t+4 ∧ a i = («next» (terms t)) := by
  by_cases h : i ≤ 3
  · left
    exact ⟨h,by interval_cases i <;> first | exact first_three.1 | exact first_three.2.1 | exact first_three.2.2⟩
  · have e : i=i-4+4 := by omega
    exact .inr ⟨i-4,e,congrArg a e |>.trans (next_index _)⟩

theorem positive {i : ℕ} (h : 1 ≤ i) : 1 ≤ a i := by
  rcases index_cases h with ⟨_,e⟩|⟨t,_,e⟩
  · exact e.symm ▸ h
  · exact e.symm ▸ (valid t).1

theorem distinct : Set.InjOn a (Set.Ici 1) := by
  have early {i : ℕ} (hi : 1 ≤ i) (il : i ≤ 3) (t : ℕ) : («next» (terms t)) ≠ i := by
    intro eq
    have h : i ∈ terms 0 := by simp [terms];omega
    exact (valid t).2.1 (eq.symm ▸ nested (Nat.zero_le t) h)
  intro i hi j hj eq
  rcases index_cases hi with ⟨l,e⟩|⟨s,rfl,e⟩ <;>
    rcases index_cases hj with ⟨u,f⟩|⟨t,rfl,f⟩ <;> rw [e,f] at eq
  · exact eq
  · exact (early hi l t eq.symm).elim
  · exact (early hj u s eq).elim
  · exact congrArg (fun n => n+4) (inj eq)

end AliquotWalk

namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset ArithmeticFunction

theorem aliquot_prime {q : ℕ} (pq : q.Prime) : aliquot q = 1 := by
  simp [aliquot,pq.properDivisors]

theorem odd_sigma (e : ℕ) : sigma 1 (2^e) % 2 = 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem odd_flip {r : ℕ} (hr : ¬2 ∣ r) (pr : r.Prime) (e : ℕ) :
    aliquot (2^(e+1)*r^2) % 2 = 1 := by
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr hr).pow_left (e+1) |>.pow_right 2
  have eq : sigma 1 (2^(e+1)*r^2) =
      aliquot (2^(e+1)*r^2) + 2^(e+1)*r^2 := by
    rw [sigma_one_apply,sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have d : 2 ∣ 2^(e+1)*r^2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have l : sigma 1 (r^2) % 2 = 1 := by
    rw [sigma_one_apply_prime_pow pr]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,pow_two]
    have m : r%2=1 := by omega
    rw [Nat.add_mod,Nat.add_mod 1 r,Nat.mul_mod,m]
  have z := congrArg (fun x => x%2) eq
  change (sigma 1 (2^(e+1))*sigma 1 (r^2)) % 2 = _ at z
  rw [Nat.mul_mod,odd_sigma,l] at z
  omega

/-- A frozen odd run must keep using primes that occurred in the initial segment. -/
theorem prime_already {i r : ℕ} (hr : r.Prime) (d : r ∣ ((terms i).map aliquot).sum)
    (odd : ¬2 ∣ ((terms i).map aliquot).sum) (odd' : ¬2 ∣ ((terms (i+1)).map aliquot).sum) (mn : r = (((terms i).map aliquot).sum).minFac) :
    r ∈ terms i := by
  by_contra fresh
  have low := base i
  have up := greedy hr.pos fresh (shared hr.one_lt (dvd_refl _) d (by omega))
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (show Nat.gcd («next» (terms i)) (((terms i).map aliquot).sum) ≠ 1 from (valid i).2.2.ne')
  have a := Nat.le_of_dvd (valid i).1 (dq.trans (Nat.gcd_dvd_left _ _))
  have b := Nat.minFac_le_of_dvd pq.two_le (dq.trans (Nat.gcd_dvd_right _ _))
  have e : («next» (terms i)) = r := by omega
  rw [advance,e,aliquot_prime hr] at odd'
  omega

theorem prime_size {i r : ℕ} (hr : r.Prime) (mem : r ∈ terms i) : r ≤ ((terms i).map aliquot).sum+1 := by
  by_cases b : r ∈ terms 0
  · simp [terms] at b
    have := base i
    omega
  obtain ⟨j,_,l,e⟩ := interval b mem
  have ok := (valid j).2.2
  rw [e] at ok
  have d : Nat.gcd r (((terms j).map aliquot).sum) = r :=
    (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left _ _) |>.resolve_left ok.ne'
  have v : r ∣ ((terms j).map aliquot).sum := d ▸ Nat.gcd_dvd_right r (((terms j).map aliquot).sum)
  exact (Nat.le_of_dvd (show 0 < ((terms j).map aliquot).sum by have := base j;omega) v).trans
    ((increasing l.le).trans (Nat.le_succ _))

theorem has_large_flipper {B r : ℕ} (pr : r.Prime) (rle : r ≤ B+1)
    (odd : ¬2 ∣ r) :
    ∃ v : ℕ, 0 < v ∧ r ∣ v ∧ v ≤ 2*(B+1)^2 ∧ B < aliquot v ∧ aliquot v % 2 = 1 := by
  have pos := pr.pos
  have ex : ∃ e : ℕ, B < 2^e*r^2 :=
    ⟨B,Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by positivity))⟩
  let k := Nat.find ex
  have large : B < 2^k*r^2 := Nat.find_spec ex
  have small : 2^k*r^2 ≤ (B+1)^2 := by
    by_cases z : k=0
    · rw [z,pow_zero,one_mul]
      exact Nat.pow_le_pow_left rle _
    have w := Nat.find_min ex (show k-1 < k by omega)
    change ¬ B < 2^(k-1)*r^2 at w
    have step : 2^k*r^2 = 2*(2^(k-1)*r^2) := by
      rw [← mul_assoc,← _root_.pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [step]
    nlinarith
  have eq : 2^(k+1)*r^2 = 2*(2^k*r^2) := by rw [_root_.pow_succ',mul_assoc]
  refine ⟨2^(k+1)*r^2,by positivity,dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _,
    by omega,?_,odd_flip odd pr k⟩
  have mem : 2^k*r^2 ∈ (2^(k+1)*r^2).properDivisors := mem_properDivisors.mpr
    ⟨by rw [eq];exact dvd_mul_left _ _,by omega⟩
  exact large.trans_le (Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) mem)
end AliquotWalk

namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset

theorem no_odd_increment {N i m : ℕ} (_l : N ≤ i)
    (run : ∀ t, N ≤ t → t ≤ i → ¬2 ∣ ((terms t).map aliquot).sum)
    (odd : aliquot m % 2 = 1) (mem : m ∈ terms i) : m ∈ terms N := by
  by_contra old
  obtain ⟨t,a,b,e⟩ := interval old mem
  have u := run t a b.le
  have v := run (t+1) (by omega) b
  rw [advance,e] at v
  omega

theorem odd_run_bound {N i : ℕ} (l : N ≤ i)
    (run : ∀ t, N ≤ t → t ≤ i+1 → ¬2 ∣ ((terms t).map aliquot).sum) :
    («next» (terms i)) ≤ 2*(((terms N).map aliquot).sum + 1)^2 := by
  have b := base i
  let r := (((terms i).map aliquot).sum).minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ ((terms i).map aliquot).sum := Nat.minFac_dvd _
  have odd := run i l (Nat.le_succ _)
  have old := prime_already pr d odd (run (i+1) (by omega) le_rfl) rfl
  have h := fun t (a : N ≤ t) (b : t ≤ i) => run t a (by omega)
  have mem := no_odd_increment l h (by rw [aliquot_prime pr] : aliquot r % 2 = 1) old
  obtain ⟨v,vp,vr,vu,vl,vo⟩ :=
    has_large_flipper pr (prime_size pr mem) (fun z => odd (z.trans d))
  have fresh : v ∉ terms i := by
    intro z
    exact vl.not_ge (List.le_sum_of_mem (List.mem_map_of_mem (f:=aliquot) (no_odd_increment l h vo z)))
  exact (greedy vp fresh (shared pr.one_lt vr d (by omega))).trans vu

/-- Deadline from the running sum at the start of the interval. -/
theorem even_by (N : ℕ) : ∃ i, N ≤ i ∧ i ≤ N + 2*(((terms N).map aliquot).sum + 1)^2 + 1 ∧ 2 ∣ ((terms i).map aliquot).sum := by
  let B := 2*(((terms N).map aliquot).sum + 1)^2
  by_contra! h
  have maps : Set.MapsTo (fun t : ℕ => «next» (terms t)) (↑(Icc N (N+B)) : Set ℕ) (↑(Icc 1 B) : Set ℕ) := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨(valid i).1,odd_run_bound l (fun t a b => h t a (by unfold B at u;omega))⟩
  have z := card_le_card_of_injOn (fun t : ℕ => «next» (terms t)) maps inj.injOn
  rw [Nat.card_Icc,Nat.card_Icc] at z
  omega

theorem large_values (m : ℕ) : ∃ N, ∀ i, N ≤ i → m < («next» (terms i)) := by
  obtain ⟨n,hn⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
  refine ⟨n+1,fun i hi => lt_of_not_ge (fun z => ?_)⟩
  have b : i ≤ n := hn (show i ∈ (fun t : ℕ => «next» (terms t)) ⁻¹' (Set.Iic m) from z)
  omega

theorem covers {m : ℕ} (pos : 0 < m)
    (h : ∀ N, ∃ i, N ≤ i ∧ 1 < Nat.gcd m (((terms i).map aliquot).sum)) : ∃ t, m ∈ terms t := by
  obtain ⟨N,l⟩ := large_values m
  obtain ⟨i,u,v⟩ := h N
  exact ⟨i,Classical.byContradiction fun e => (l i u).not_ge (greedy pos e v)⟩

theorem covers_even {m : ℕ} (pos : 0 < m) (d : 2 ∣ m) : ∃ t, m ∈ terms t := by
  apply covers pos
  intro N
  obtain ⟨i,u,_,v⟩ := even_by N
  have := base i
  exact ⟨i,u,shared (by decide : 1 < 2) d v (by omega)⟩

theorem all_even {m : ℕ} (pos : 0 < m) (d : 2 ∣ m) : ∃ t, 1 ≤ t ∧ a t = m := by
  obtain ⟨i,w⟩ := covers_even pos d
  obtain ⟨t,l,_,e⟩ := appears w
  exact ⟨t,l,e⟩
end AliquotWalk

namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset ArithmeticFunction

theorem multiple_prefix {i r : ℕ} (hr : 1 < r) (d : r ∣ ((terms i).map aliquot).sum)
    {y : ℕ} (p : 0 < y) (dy : r ∣ y) (l : y < («next» (terms i))) : y ∈ terms i := by
  by_contra h
  have b := base i
  exact l.not_ge (greedy p h (shared hr dy d (by omega)))

/-- If a smaller even value is still waiting when 2^u p^v is picked,
all smaller positive multiples of p have already been picked. -/
theorem jump {i p y u v : ℕ} (hp : p.Prime) (e : («next» (terms i)) = 2^u*p^v)
    (pos : 0 < y) (ev : 2 ∣ y) (lt : y < («next» (terms i))) (out : y ∉ terms i) :
    p ∣ ((terms i).map aliquot).sum ∧ ∀ m, 0 < m → p ∣ m → m < («next» (terms i)) → m ∈ terms i := by
  have odd : ¬ 2 ∣ ((terms i).map aliquot).sum := fun t => out (multiple_prefix (by decide : 1 < 2) t pos ev lt)
  obtain ⟨q,pq,hq⟩ := Nat.exists_prime_and_dvd (valid i).2.2.ne'
  have a := hq.trans (Nat.gcd_dvd_left _ _)
  have b := hq.trans (Nat.gcd_dvd_right _ _)
  rw [e,pq.dvd_mul] at a
  have d : p ∣ ((terms i).map aliquot).sum := by
    rcases a with f|f
    · have h := (Nat.dvd_prime Nat.prime_two).mp (pq.dvd_of_dvd_pow f) |>.resolve_left pq.ne_one
      exact (odd (h ▸ b)).elim
    · have h := (Nat.dvd_prime hp).mp (pq.dvd_of_dvd_pow f) |>.resolve_left pq.ne_one
      exact h ▸ b
  exact ⟨d,fun _ => fun h k w => multiple_prefix hp.one_lt d h k w⟩

/-- A global order comparison suffices, since every even value actually occurs. -/
theorem jump_detect {N p y u v : ℕ} (hp : p.Prime) (hu : 0 < u)
    (large : (terms N).sum < 2^u*p^v) (pos : 0 < y) (ev : 2 ∣ y) (lt : y < 2^u*p^v)
    (order : ∀ t, y ∈ terms t → 2^u*p^v ∈ terms t) :
    ∃ i, N ≤ i ∧ p ∣ ((terms i).map aliquot).sum := by
  have d : 2 ∣ 2^u*p^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  obtain ⟨j,hj⟩ := covers_even (by omega) d
  have new : 2^u*p^v ∉ terms N := fun a => large.not_ge (List.le_sum_of_mem a)
  obtain ⟨i,l,_,e⟩ := interval new hj
  have out : y ∉ terms i := fun m => (valid i).2.1 (e.symm ▸ order i m)
  exact ⟨i,l,(jump hp e pos ev (e.symm ▸ lt) out).1⟩

theorem four_three (j : ℕ) (p : 0 < j) : aliquot (4*3^j) % 3 = 1 := by
  have a : sigma 1 (4*3^j) = aliquot (4*3^j) + 4*3^j := by
    rw [sigma_one_apply,sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  have c : Nat.Coprime 4 3 := by decide
  have f : sigma 1 4 = 7 := by
    rw [show 4 = 2^2 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.pow_right _), f,
    sigma_one_apply_prime_pow Nat.prime_three,geom_sum_succ] at a
  have d : 3 ∣ 3^j := dvd_pow_self _ p.ne'
  omega

theorem twelve_two (m : ℕ) (e : m % 12 = 2) : aliquot m % 3 = 1 := by
  have a : sigma 1 m = aliquot m + m := by
    rw [sigma_one_apply,sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  have c := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ m/2 by omega)
  have f : sigma 1 2 = 3 := by
    rw [show 2 = 2^1 by decide,sigma_one_apply_prime_pow Nat.prime_two]
    decide
  have w : sigma 1 m = 3 * sigma 1 (m/2) := by
    calc
      sigma 1 m = sigma 1 (2 * (m/2)) := congrArg _ (by omega)
      _ = 3 * sigma 1 (m/2) := by rw [isMultiplicative_sigma.map_mul_of_coprime c,f]
  omega

/-- Two successive increments of 1 modulo 3 force a multiple of 3
among the three surrounding sums. -/
theorem adjacent {i j : ℕ} (pos : 0 < j) (e : («next» (terms i)) = 4*3^j)
    (successor : ((«next» (terms (i+1)))).Prime ∨ («next» (terms (i+1)))%12=2) :
    3 ∣ ((terms i).map aliquot).sum ∨ 3 ∣ ((terms (i+1)).map aliquot).sum ∨ 3 ∣ ((terms (i+2)).map aliquot).sum := by
  have a : aliquot («next» (terms i)) % 3 = 1 := e.symm ▸ four_three j pos
  have b : aliquot ((«next» (terms (i+1)))) % 3 = 1 := by
    rcases successor with q|q
    · rw [aliquot_prime q]
    exact twelve_two _ q
  have c := advance i
  have d : ((terms (i+2)).map aliquot).sum = ((terms (i+1)).map aliquot).sum + aliquot ((«next» (terms (i+1)))) := advance (i+1)
  omega

theorem three_detect {N j : ℕ} (pos : 0 < j) (large : (terms N).sum < 4*3^j)
    (h : ∀ i, («next» (terms i)) = 4*3^j → ((«next» (terms (i+1)))).Prime ∨ («next» (terms (i+1)))%12=2) :
    ∃ i, N ≤ i ∧ 3 ∣ ((terms i).map aliquot).sum := by
  have d : 2 ∣ 4*3^j := dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _
  obtain ⟨t,w⟩ := covers_even (by omega) d
  have new : 4*3^j ∉ terms N := fun a => large.not_ge (List.le_sum_of_mem a)
  obtain ⟨i,l,_,e⟩ := interval new w
  rcases adjacent pos e (h i e) with a|a|a
  · exact ⟨i,l,a⟩
  · exact ⟨i+1,by omega,a⟩
  · exact ⟨i+2,by omega,a⟩

end AliquotWalk

namespace OMA.R_oeis_a358175_R1
open OMA.S_oeis_a358175 AliquotWalk Nat

/-- For unbounded powers of three times four, the successor is either
prime or congruent to two modulo twelve. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ j : ℕ, 0 < j ∧ B < 4*3^j ∧
    ∀ i, («next» (terms i)) = 4*3^j → ((«next» (terms (i+1)))).Prime ∨ («next» (terms (i+1)))%12 = 2

/-- For every prime p ≥ 5, arbitrarily large numbers 2^u p^v
precede a smaller positive even number in the even subsequence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ B : ℕ, ∃ u v y : ℕ, 0 < u ∧ 0 < v ∧
    B < 2^u*p^v ∧ 0 < y ∧ 2 ∣ y ∧ y < 2^u*p^v ∧
    ∀ t, y ∈ terms t → 2^u*p^v ∈ terms t

theorem recurring (a1 : H1) (a2 : H2) {p : ℕ} (pr : p.Prime) (N : ℕ) :
    ∃ i, N ≤ i ∧ p ∣ ((terms i).map aliquot).sum := by
  by_cases t : p=2
  · obtain ⟨i,l,_,d⟩ := even_by N
    exact ⟨i,l,t.symm ▸ d⟩
  by_cases w : p=3
  · subst p
    obtain ⟨j,pos,large,h⟩ := a1 (terms N).sum
    exact three_detect pos large h
  have l : 5 ≤ p := by
    have := pr.two_le
    have neq : p ≠ 4 := by intro h; subst p; exact (by decide : ¬Nat.Prime 4) pr
    omega
  obtain ⟨u,v,y,pu,_,large,pos,ev,lt,order⟩ := a2 p pr l (terms N).sum
  exact jump_detect pr pu large pos ev lt order

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358175.main := by
  intro h g
  refine ⟨fun _ hi => positive hi,distinct,?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases u : m=1
  · exact ⟨1,(show 1 ≤ (1:ℕ) from le_rfl),first_three.1.trans u.symm⟩
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd u
  obtain ⟨t,ht⟩ := covers (m:=m) hm (fun N => by
    obtain ⟨i,l,k⟩ := recurring h g pr N
    have b := base i
    exact ⟨i,l,shared pr.one_lt d k (by omega)⟩)
  obtain ⟨n,hn,_,e⟩ := appears ht
  exact ⟨n,hn,e⟩

end OMA.R_oeis_a358175_R1
