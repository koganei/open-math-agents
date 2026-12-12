import Slice
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

def Routing.before (R : Routing B start finish) : Fin (m+1) → Fin n → Slot m n :=
  Fin.cases (fun j => start (reg 0 j)) (fun i j => R.left (link i j))
def Routing.after (R : Routing B start finish) : Fin (m+1) → Fin n → Slot m n :=
  Fin.lastCases (fun j => finish (reg (Fin.last m) j)) (fun i j => R.left (link i j))

@[simp] theorem before_zero (R : Routing B start finish) :
    R.before 0 = fun j => start (reg 0 j) := rfl
@[simp] theorem before_succ (R : Routing B start finish) (i : Fin m) :
    R.before i.succ = fun j => R.left (link i j) := by simp [Routing.before]
@[simp] theorem after_last (R : Routing B start finish) :
    R.after (Fin.last m) = fun j => finish (reg (Fin.last m) j) := by simp [Routing.after]
@[simp] theorem after_cast (R : Routing B start finish) (i : Fin m) :
    R.after i.castSucc = fun j => R.left (link i j) := by simp [Routing.after]

theorem local_balance (R : Routing B start finish) (k : Fin (m+1)) (w : Fin n → ℤ)
    (q : Slot m n → ℤ)
    (zeroBridge : ∀ i s, q (R.left (bridge i s))=0 ∧ q (R.right (bridge i s))=0)
    (zeroReturn : ∀ i j, q (R.right (link i j))=0)
    (source : ∀ l j, l≠0 → q (start (reg l j))=0)
    (target : ∀ l j, l≠Fin.last m → q (finish (reg l j))=0)
    (closed : ∀ i : Fin m, i.castSucc=k → w (B.a i)=w (B.b i)) :
    rowWeight w q (R.before k) = rowWeight w q (R.after k) := by
  have b := sliced R k w q zeroBridge zeroReturn closed
  have first : rowWeight w q (fun j => start (reg k j)) =
      if (0 : Fin (m+1))=k then rowWeight w q (fun j => start (reg 0 j)) else 0 := by
    by_cases h:k=0
    · subst k; simp
    simp [rowWeight,Ne.symm h,fun j => source k j h]
  have last : rowWeight w q (fun j => finish (reg k j)) =
      if Fin.last m=k then rowWeight w q (fun j => finish (reg (Fin.last m) j)) else 0 := by
    by_cases h:k=Fin.last m
    · subst k; simp
    simp [rowWeight,Ne.symm h,fun j => target k j h]
  rw [first,last] at b
  have p := singleLayer k (fun l => rowWeight w q (R.before l))
  have s := singleLayerLast k (fun l => rowWeight w q (R.after l))
  simp only [before_zero,before_succ] at p
  simp only [after_last,after_cast] at s
  omega

/-- Every boundary token is data. This lets singleton token tests distinguish
the full labels in the two rows even when the moves were globally interleaved. -/
theorem row_data (R : Routing B start finish) (D : Slot m n → ℤ)
    (initial : ∀ j, D (start (reg 0 j)) = 1)
    (final : ∀ j, D (finish (reg (Fin.last m) j)) = 1)
    (forward : ∀ i j, D (R.left (link i j)) = 1) :
    (∀ k j, D (R.before k j)=1) ∧ (∀ k j, D (R.after k j)=1) := by
  constructor
  · intro k; induction k using Fin.cases with
    | zero => simpa using initial
    | succ i => simpa using forward i
  · intro k; induction k using Fin.lastCases with
    | last => simpa using final
    | cast i => simpa using forward i

end OrderedSwaps.Network
