import Rows
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

structure DataRoute (R : Routing B start finish) (D : Slot m n → ℤ) : Prop where
  bridges : ∀ i s, D (R.left (bridge i s))=0 ∧ D (R.right (bridge i s))=0
  links : ∀ i j, D (R.left (link i j))=1 ∧ D (R.right (link i j))=0
  start_data : ∀ j, D (start (reg 0 j))=1
  finish_data : ∀ j, D (finish (reg (Fin.last m) j))=1
  start_empty : ∀ k j, k≠0 → D (start (reg k j))=0
  finish_empty : ∀ k j, k≠Fin.last m → D (finish (reg k j))=0

theorem test_rows {R : Routing B start finish} {D : Slot m n → ℤ} (d : DataRoute R D)
    (k : Fin (m+1)) (w : Fin n → ℤ) (q : Slot m n → ℤ)
    (closed : ∀ i : Fin m, i.castSucc=k → w (B.a i)=w (B.b i)) :
    rowWeight w q (R.before k) = rowWeight w q (R.after k) := by
  let test (v : Slot m n) : ℤ := if D v=1 then q v else 0
  have free i s : test (R.left (bridge i s))=0 ∧ test (R.right (bridge i s))=0 := by
    simp [test,(d.bridges i s).1,(d.bridges i s).2]
  have returns i j : test (R.right (link i j))=0 := by simp [test,(d.links i j).2]
  have src l j (h : l≠0) : test (start (reg l j))=0 := by simp [test,d.start_empty _ _ h]
  have dst l j (h : l≠Fin.last m) : test (finish (reg l j))=0 := by simp [test,d.finish_empty _ _ h]
  have h := local_balance R k w test free returns src dst closed
  have rows := row_data R D d.start_data d.finish_data (fun i j => (d.links i j).1)
  simpa [rowWeight,test,rows.1,rows.2] using h

def oneAt {W : Type} [DecidableEq W] (j i : W) : ℤ := ind (i=j)

theorem one_row (j : Fin n) (q : Slot m n → ℤ) (A : Fin n → Slot m n) :
    rowWeight (oneAt j) q A = q (A j) := by classical simp [rowWeight,oneAt,ind,ite_mul]

theorem pair_row (a b : Fin n) (q : Slot m n → ℤ) (A : Fin n → Slot m n) :
    rowWeight (fun j => oneAt a j + oneAt b j) q A = q (A a) + q (A b) := by
  unfold rowWeight
  simp only [add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (one_row a q A) (one_row b q A)

theorem pair_identified {V : Type} [DecidableEq V] (a b c d : V)
    (h : ∀ q : V → ℤ, q a+q b=q c+q d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases ac : a=c
  · subst c
    left
    refine ⟨rfl,?_⟩
    have hb := h (oneAt b)
    by_contra bd
    simp [oneAt,ind,Ne.symm bd] at hb
  right
  have ad : a=d := by
    by_contra ad
    have ha := h (oneAt a)
    simp [oneAt,ind,Ne.symm ac,Ne.symm ad] at ha
    split_ifs at ha <;> omega
  subst d
  refine ⟨rfl,?_⟩
  have hb := h (oneAt b)
  by_contra bc
  simp [oneAt,ind,Ne.symm bc] at hb

theorem switch_or_skip {R : Routing B start finish} {D : Slot m n → ℤ} (d : DataRoute R D)
    (i : Fin m) : R.after i.castSucc = R.before i.castSucc ∨
      R.after i.castSucc = R.before i.castSucc ∘ Equiv.swap (B.a i) (B.b i) := by
  let a := B.a i
  let b := B.b i
  have ne : a≠b := B.distinct i
  let P := R.before i.castSucc
  let Q := R.after i.castSucc
  have outside (j : Fin n) (ja : j≠a) (jb : j≠b) : P j=Q j := by
    have closed (t : Fin m) (e : t.castSucc=i.castSucc) : oneAt j (B.a t)=oneAt j (B.b t) := by
      have ti := Fin.castSucc_injective _ e
      subst t
      change oneAt j a=oneAt j b
      simp [oneAt,ind,Ne.symm ja,Ne.symm jb]
    have h := test_rows d _ (oneAt j) (oneAt (P j)) closed
    simp only [one_row] at h
    change oneAt (P j) (P j)=oneAt (P j) (Q j) at h
    by_contra bad
    simp [oneAt,ind,Ne.symm bad] at h
  have counts (q : Slot m n → ℤ) : q (P a)+q (P b)=q (Q a)+q (Q b) := by
    let w := fun j => oneAt a j + oneAt b j
    have closed (t : Fin m) (e : t.castSucc=i.castSucc) : w (B.a t)=w (B.b t) := by
      have ti := Fin.castSucc_injective _ e
      subst t
      change w a=w b
      simp [w,oneAt,ind,ne,Ne.symm ne]
    exact (pair_row a b q P).symm.trans ((test_rows d _ w q closed).trans (pair_row a b q Q))
  rcases pair_identified _ _ _ _ counts with ⟨ha,hb⟩|⟨ha,hb⟩
  · left
    change Q=P
    funext j
    by_cases ja:j=a
    · simpa [ja] using ha.symm
    by_cases jb:j=b
    · simpa [jb] using hb.symm
    exact (outside j ja jb).symm
  right
  change Q=P ∘ Equiv.swap a b
  funext j
  by_cases ja:j=a
  · simpa [ja] using hb.symm
  by_cases jb:j=b
  · simpa [jb] using ha.symm
  simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using (outside j ja jb).symm

end OrderedSwaps.Network
