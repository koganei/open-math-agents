import Verifier
namespace ExactWalk
open OMA.S_oeis_a358175

def flag (n x : ℕ) : Bool := decide (2051 ≤ n → (x = n ↔ n = 2051 ∨ n = 13427))

/-- Checked interval of choices. State i precedes entry i+4. -/
def Jump (i s u j v w : ℕ) : Prop :=
  State i s u → State j v w ∧ ∀ k, i ≤ k → k < j → flag (k+4) (a (k+4))

theorem Jump.trans {i s u j v w r d c : ℕ} (h : Jump i s u j v w) (g : Jump j v w r d c) :
    Jump i s u r d c := by
  intro state
  obtain ⟨t,f⟩ := h state
  obtain ⟨z,l⟩ := g t
  refine ⟨z,fun k a b => ?_⟩
  rcases lt_or_ge k j with lt|ge
  · exact f k a lt
  · exact l k ge b

def verify (j v w : ℕ) : List Row → ℕ → ℕ → ℕ → Bool
  | [],i,s,u => (i == j) && (s == v) && (u == w)
  | (ps,t)::rows,i,s,u =>
    let x := value t
    let d := divisorSum t - x
    factorsOK t && allowed s u x d ps && flag (i+4) x &&
      verify j v w rows (i+1) (s+d) (put u x)

theorem verify_sound (rows : List Row) {i s u j v w : ℕ}
    (h : verify j v w rows i s u) : Jump i s u j v w := by
  induction rows generalizing i s u with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact fun st => ⟨st,fun k a b => by omega⟩
  | cons r rows ih =>
    rcases r with ⟨ps,t⟩
    rw [verify] at h
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ht,hps⟩,hf⟩,next⟩ := h
    intro st
    obtain ⟨a0,st0⟩ := sound st ht hps
    obtain ⟨z,f⟩ := ih next st0
    refine ⟨z,fun k h₁ h₂ => ?_⟩
    rcases h₁.eq_or_lt with rfl|l
    · rwa [a0]
    · exact f k l h₂

theorem result {v w : ℕ} (h : Jump 0 2 15 13424 v w) :
    a 2051 = 2051 ∧ a 13427 = 13427 ∧ ∀ n, 2051 < n → n < 13427 → a n ≠ n := by
  have f (n : ℕ) (l : 2051 ≤ n) (r : n ≤ 13427) : a n = n ↔ n = 2051 ∨ n = 13427 := by
    have z := (h start).2 (n-4) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 4 ≤ n),flag,decide_eq_true_eq] at z
    exact z l
  exact ⟨(f _ le_rfl (by decide)).mpr (.inl rfl),(f _ (by decide) le_rfl).mpr (.inr rfl),
    fun n l r e => by have := (f n l.le r.le).mp e;omega⟩
end ExactWalk
