import Network
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

def cleanup : Slot m n → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
def bridgeCap : Moves m n u → ℤ
  | .inr (.inr (.inl _)) => 1
  | _ => 0

theorem cleanup_diff (B : Board m n u) (i : Moves m n u) :
    B.regionDiff cleanup i = bridgeCap i := by
  rcases i with ⟨i,j⟩|i|⟨i,s⟩|x <;> rfl

theorem bridge_sum : (∑ e : Moves m n u, bridgeCap e) = 2*(m:ℤ) := by
  rw [moveSum]
  simp [link,turn,bridge,aux,bridgeCap]
  ring

theorem pointwise {I : Type} [Fintype I] (f g : I → ℤ) (h : ∀ i, f i ≤ g i)
    (sum : ∑ i, f i = ∑ i, g i) : ∀ i, f i=g i := by
  have z : ∑ i, (g i-f i) = 0 := by rw [Finset.sum_sub_distrib,sum,sub_self]
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (h j))).mp z i (Finset.mem_univ _)
  omega

def binary {V : Type} (q : V → ℤ) := ∀ v, q v=0 ∨ q v=1

theorem bridge_marked (R : Routing B start finish) (M : Slot m n → ℤ) (hm : binary M)
    (filled : stock cleanup M finish - stock cleanup M start = 2*(m:ℤ)) :
    ∀ i s, M (R.left (bridge i s))=1 ∧ M (R.right (bridge i s))=0 := by
  have bal := R.balance cleanup M
  simp_rw [cleanup_diff] at bal
  rw [filled,←bridge_sum (n:=n) (u:=u)] at bal
  have atMost (e : Moves m n u) : bridgeCap e * (M (R.left e)-M (R.right e)) ≤ bridgeCap e := by
    rcases e with ⟨i,j⟩|i|⟨i,s⟩|x <;> simp only [bridgeCap,zero_mul,le_refl,one_mul]
    change M (R.left (bridge i s))-M (R.right (bridge i s)) ≤ 1
    have h := hm (R.left (bridge i s))
    have g := hm (R.right (bridge i s))
    omega
  intro i s
  have e := pointwise _ _ atMost bal (bridge i s)
  simp only [bridge,bridgeCap,one_mul] at e
  have l := hm (R.left (bridge i s))
  have r := hm (R.right (bridge i s))
  change M (R.left (bridge i s))-M (R.right (bridge i s))=1 at e
  omega

theorem bridges_free (R : Routing B start finish) (D M : Slot m n → ℤ)
    (hd : binary D) (hm : binary M) (disjoint : ∀ v, M v=1 → D v=0)
    (filled : stock cleanup M finish - stock cleanup M start = 2*(m:ℤ))
    (noData : stock cleanup D finish = stock cleanup D start) :
    ∀ i s, D (R.left (bridge i s))=0 ∧ D (R.right (bridge i s))=0 := by
  have marking := bridge_marked R M hm filled
  have l i s := disjoint _ (marking i s).1
  have bal := R.balance cleanup D
  simp_rw [cleanup_diff] at bal
  rw [noData,sub_self] at bal
  have atMost (e : Moves m n u) : bridgeCap e * (D (R.left e)-D (R.right e)) ≤ 0 := by
    rcases e with ⟨i,j⟩|i|⟨i,s⟩|x <;> simp only [bridgeCap,zero_mul,le_refl,one_mul]
    change D (R.left (bridge i s)) - D (R.right (bridge i s)) ≤ 0
    rw [l]
    have h := hd (R.right (bridge i s))
    omega
  have z : (∑ _ : Moves m n u, (0:ℤ)) = 0 := by simp
  intro i s
  have e := pointwise _ (fun _ => 0) atMost (bal.trans z.symm) (bridge i s)
  change 1 * (D (R.left (bridge i s))-D (R.right (bridge i s)))=0 at e
  rw [l,one_mul] at e
  exact ⟨l i s,by omega⟩

end OrderedSwaps.Network
