import SwapData
namespace OrderedSwaps.Verify
open OMA.S_mo_464686
abbrev Pair := ℕ × ℕ
def cross (p : Pair) (i : ℕ) := if i=p.1 then p.2 else if i=p.2 then p.1 else i
def allowed (n : ℕ) (p : Pair) := p.1<n ∧ p.2<n

@[simp] theorem step_len (s : List ℕ) (p : Pair) : (applySwap s p).length=s.length := by simp [applySwap]

theorem cross_lt (n : ℕ) (p : Pair) (hp : allowed n p) (i : ℕ) (hi : i<n) : cross p i<n := by
  unfold cross
  split
  · exact hp.2
  split
  · exact hp.1
  · exact hi

theorem get_step (s : List ℕ) (p : Pair) (hp : allowed s.length p) (i : ℕ) (hi : i<s.length) :
    (applySwap s p)[i]?.getD 0 = s[cross p i]?.getD 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := hp
  change a<s.length at ha
  change b<s.length at hb
  by_cases ia:i=a <;> by_cases ib:i=b
  all_goals simp_all [applySwap,cross,eq_comm]

theorem step_perm (s : List ℕ) (p : Pair) (hp : allowed s.length p) : (applySwap s p).Perm s := by
  simpa [applySwap,hp.1,hp.2] using (List.set_set_perm (as:=s) hp.1 hp.2)

def trace (ps : List Pair) (i : ℕ) := ps.foldl (fun j p => cross p j) i
theorem trace_lt (ps : List Pair) (n i : ℕ) (legal : ∀ p∈ps,allowed n p) (hi : i<n) : trace ps i<n := by
  induction ps generalizing i with
  | nil => exact hi
  | cons p ps ih =>
    exact ih (cross p i) (fun q h => legal q (List.mem_cons_of_mem _ h)) (cross_lt _ _ (legal p (by simp)) i hi)

theorem execution (s : List ℕ) (ps : List Pair) (legal : ∀ p∈ps,allowed s.length p) :
    (ps.foldl applySwap s).Perm s ∧ ∀ i<s.length,(ps.foldl applySwap s)[i]?.getD 0=
      s[trace ps.reverse i]?.getD 0 := by
  induction ps generalizing s with
  | nil => exact ⟨List.Perm.refl _,fun _ _ => rfl⟩
  | cons p ps ih =>
    have hp := legal p (by simp)
    have later : ∀ q∈ps,allowed s.length q := fun q h => legal q (List.mem_cons_of_mem _ h)
    have tailRun := ih (applySwap s p) (fun q h => by simpa only [step_len] using later q h)
    refine ⟨tailRun.1.trans (step_perm s p hp),?_⟩
    intro i hi
    have v := trace_lt ps.reverse s.length i (fun q h => later q (by simpa using h)) hi
    rw [List.foldl_cons,tailRun.2 i (by simpa using hi),get_step s p hp _ v]
    simp [trace,List.foldl_append]

def iterate (ps : ℕ → Pair) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => cross (ps k) (iterate ps i k)
theorem iterate_eq (ps : ℕ → Pair) (i k : ℕ) : iterate ps i k=trace ((List.range k).map ps) i := by
  induction k with
  | zero => rfl
  | succ k h => simp [iterate,h,trace,List.range_succ,List.foldl_append]

end OrderedSwaps.Verify

