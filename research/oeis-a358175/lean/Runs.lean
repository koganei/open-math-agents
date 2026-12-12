import Parity
namespace AliquotWalk
open OMA.S_oeis_a358175 Nat Finset

theorem no_odd_increment {N i m : ℕ} (_l : N ≤ i)
    (run : ∀ t, N ≤ t → t ≤ i → ¬2 ∣ S t)
    (odd : aliquot m % 2 = 1) (mem : m ∈ terms i) : m ∈ terms N := by
  by_contra old
  obtain ⟨t,a,b,e⟩ := interval old mem
  have u := run t a b.le
  have v := run (t+1) (by omega) b
  rw [advance,e] at v
  omega

theorem odd_run_bound {N i : ℕ} (l : N ≤ i)
    (run : ∀ t, N ≤ t → t ≤ i+1 → ¬2 ∣ S t) :
    X i ≤ 2*(S N + 1)^2 := by
  have b := base i
  let r := (S i).minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ S i := Nat.minFac_dvd _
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
theorem even_by (N : ℕ) : ∃ i, N ≤ i ∧ i ≤ N + 2*(S N + 1)^2 + 1 ∧ 2 ∣ S i := by
  let B := 2*(S N + 1)^2
  by_contra! h
  have maps : Set.MapsTo X (↑(Icc N (N+B)) : Set ℕ) (↑(Icc 1 B) : Set ℕ) := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨(valid i).1,odd_run_bound l (fun t a b => h t a (by unfold B at u;omega))⟩
  have z := card_le_card_of_injOn X maps inj.injOn
  rw [Nat.card_Icc,Nat.card_Icc] at z
  omega

theorem large_values (m : ℕ) : ∃ N, ∀ i, N ≤ i → m < X i := by
  obtain ⟨n,hn⟩ := ((Set.finite_Iic m).preimage inj.injOn).bddAbove
  refine ⟨n+1,fun i hi => lt_of_not_ge (fun z => ?_)⟩
  have b : i ≤ n := hn (show i ∈ X ⁻¹' (Set.Iic m) from z)
  omega

theorem covers {m : ℕ} (pos : 0 < m)
    (h : ∀ N, ∃ i, N ≤ i ∧ 1 < Nat.gcd m (S i)) : ∃ t, m ∈ terms t := by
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
