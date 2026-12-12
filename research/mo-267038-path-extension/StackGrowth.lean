import RecordPoly
namespace PathExtension.StackGrowth
open Turing TM2 StateTransition

/-- The longest chain of pushes executed by one instruction tree. -/
def pushes {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => pushes q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ | .halt => 0

theorem bounded_update {K : Type} [DecidableEq K] {Γ : K → Type} {n : ℕ}
    {s : ∀ k,List (Γ k)} (hs : ∀ k,(s k).length≤n) (j : K) (w : List (Γ j))
    (hw : w.length≤n) (k : K) : ((Function.update s j w) k).length≤n := by
  by_cases h : k=j
  · subst k; simpa using hw
  · simpa [Function.update_of_ne h] using hs k

theorem aux_bound {K L S : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k,List (Γ k)) (n : ℕ)
    (hs : ∀ k,(s k).length≤n) (j : K) : ((TM2.stepAux q v s).stk j).length≤n+pushes q := by
  induction q generalizing v s n with
  | push k f q ih =>
    have h := ih v (Function.update s k (f v::s k)) (n+1)
      (bounded_update (fun i => (hs i).trans (Nat.le_succ _)) k _ (by simpa using hs k))
    simpa [pushes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  | pop k f q ih =>
    exact ih _ _ n (bounded_update hs k _ (by have hk := hs k; simp [List.length_tail]; omega))
  | peek k f q ih => exact ih _ _ _ hs
  | load f q ih => exact ih _ _ _ hs
  | branch f p q ip iq =>
    cases h : f v with
    | true => simpa [TM2.stepAux,h,pushes] using (ip v s n hs).trans (Nat.add_le_add_left (Nat.le_max_left _ (pushes q)) n)
    | false => simpa [TM2.stepAux,h,pushes] using (iq v s n hs).trans (Nat.add_le_add_left (Nat.le_max_right (pushes p) _) n)
  | halt | goto => simpa [TM2.stepAux,pushes] using hs j

noncomputable def rate (m : FinTM2) : ℕ :=
  letI := m.ΛFin
  Finset.univ.sup (fun l => pushes (m.m l))

theorem step_bound (m : FinTM2) {a b : m.Cfg} (h : m.step a=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m := by
  obtain ⟨l,v,s⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some b at h
    cases h
    let := m.ΛFin
    exact (aux_bound _ _ _ _ hs k).trans (Nat.add_le_add_left (Finset.le_sup (f:=fun i => pushes (m.m i)) (Finset.mem_univ l)) n)

theorem run_bound (m : FinTM2) (steps : ℕ) {a b : m.Cfg}
    (h : (flip Option.bind m.step)^[steps] (some a)=some b) (n : ℕ)
    (hs : ∀ k,(a.stk k).length≤n) (k : m.K) : (b.stk k).length≤n+rate m*steps := by
  induction steps generalizing b k with
  | zero => cases h; simpa using hs k
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (flip Option.bind m.step)^[s] (some a) with
    | none => rw [he] at h; cases h
    | some c =>
      rw [he] at h
      have grow := step_bound m (a:=c) (b:=b) h _ (fun j => ih he j) k
      simpa [Nat.mul_succ,Nat.add_assoc] using grow

/-- For every run of a given machine the output grows by at most its push rate per transition. -/
theorem output_bound (m : FinTM2) (x : List (Records.A m)) (y : List (Records.B m)) (t : ℕ)
    (h : TM2OutputsInTime m x (some y) t) : y.length≤x.length+rate m*t := by
  have initial (i : m.K) : ((initList m x).stk i).length≤x.length := by
    by_cases eq : i=m.k₀
    · subst i; simp [initList]
    · simp [initList,eq]
  have bound := run_bound m h.steps (a:=initList m x) (b:=haltList m y) h.evals_in_steps x.length initial m.k₁
  simpa [haltList] using bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (rate m) h.steps_le_m) _)

noncomputable def sizePolynomial {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ := Polynomial.X + Polynomial.C (rate M.tm)*M.time

theorem size_bound {D E X Y : Type} {ea : D → List X} {eb : E → List Y} {f : D → E}
    (M : TM2ComputableInPolyTime ea eb f) (d : D) : (eb (f d)).length≤(sizePolynomial M).eval (ea d).length := by
  simpa [sizePolynomial] using output_bound M.tm _ _ _ (M.outputsFun d)

end PathExtension.StackGrowth

