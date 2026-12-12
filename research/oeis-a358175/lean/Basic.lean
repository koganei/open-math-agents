import OMAStatements.S_oeis_a358175

namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset
noncomputable abbrev S (i : ℕ) := ((terms i).map aliquot).sum
noncomputable abbrev X (i : ℕ) := OMA.S_oeis_a358175.next (terms i)

theorem initial_sum : S 0 = 2 := by
  simp [S,terms,aliquot,Nat.prime_three.properDivisors,Nat.prime_two.properDivisors]

theorem advance (i : ℕ) : S (i+1) = S i + aliquot (X i) := by
  simp only [S,terms,X,List.map_cons,List.sum_cons,add_comm]

theorem increasing : Monotone S := monotone_nat_of_le_succ (fun i => by rw [advance];omega)
theorem base (i : ℕ) : 2 ≤ S i := initial_sum ▸ increasing (Nat.zero_le i)

theorem shared {r m t : ℕ} (hr : 1 < r) (hm : r ∣ m) (ht : r ∣ t) (pos : 0 < t) :
    1 < Nat.gcd m t :=
  hr.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m pos) (Nat.dvd_gcd hm ht))

theorem valid (i : ℕ) : 0 < X i ∧ X i ∉ terms i ∧ 1 < Nat.gcd (X i) (S i) := by
  let d := (terms i).sum+1
  let m := d * S i
  have ss := base i
  have hm : (terms i).sum < m :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right d (by omega))
  have pos : 0 < m := by omega
  have out : m ∉ terms i := fun h => hm.not_ge (List.le_sum_of_mem h)
  have ok := shared (show 1 < S i by omega) (dvd_mul_left (S i) d) (dvd_refl _) (by omega)
  exact Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ terms i ∧ 1 < Nat.gcd m (S i)})
    ⟨m,pos,out,ok⟩

theorem greedy {i m : ℕ} (pos : 0 < m) (fresh : m ∉ terms i)
    (ok : 1 < Nat.gcd m (S i)) : X i ≤ m :=
  Nat.sInf_le (s := {k | 0 < k ∧ k ∉ terms i ∧ 1 < Nat.gcd k (S i)}) ⟨pos,fresh,ok⟩

theorem length_prefix (i : ℕ) : (terms i).length = i+3 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms,ih]

theorem nested {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ hx => List.mem_cons_of_mem _ (ih hx)

theorem mem_succ (i : ℕ) : X i ∈ terms (i+1) := List.mem_cons_self
theorem inj : Function.Injective X := by
  intro i j eq
  rcases lt_trichotomy i j with lt|mid|gt
  · exact ((valid j).2.1 (eq ▸ nested lt (mem_succ i))).elim
  · exact mid
  · exact ((valid i).2.1 (eq.symm ▸ nested gt (mem_succ j))).elim

theorem interval {m i j : ℕ} (small : m ∉ terms i) (big : m ∈ terms j) :
    ∃ t, i ≤ t ∧ t < j ∧ X t = m := by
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

theorem next_index (i : ℕ) : a (i+4) = X i := by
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
    (i ≤ 3 ∧ a i = i) ∨ ∃ t, i=t+4 ∧ a i = X t := by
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
  have early {i : ℕ} (hi : 1 ≤ i) (il : i ≤ 3) (t : ℕ) : X t ≠ i := by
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
