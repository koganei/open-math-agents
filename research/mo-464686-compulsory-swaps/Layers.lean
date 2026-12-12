import Saturation
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

def upper (cut : Fin m) : Slot m n → ℤ :=
  Sum.elim (fun p => ind (cut.val < p.1.val)) (fun _ => 0)
def linkCap (cut : Fin m) : Moves m n u → ℤ
  | .inl (i,_) => ind (cut=i)
  | _ => 0

theorem upper_link (B : Board m n u) (c i : Fin m) (j : Fin n) :
    B.regionDiff (upper c) (link i j) = ind (c=i) := by
  simp only [Board.regionDiff,upper,link,Board.edge,reg,Sum.elim_inl,Fin.val_succ,Fin.val_castSucc]
  simp only [ind,Fin.ext_iff]
  split_ifs <;> omega

theorem link_sum (c : Fin m) : (∑ e : Moves m n u, linkCap c e) = (n:ℤ) := by
  rw [moveSum]
  simp [link,turn,bridge,aux,linkCap,ind,Finset.sum_ite_irrel]

theorem forwards (R : Routing B start finish) (D : Slot m n → ℤ)
    (hd : binary D) (free : ∀ i s, D (R.left (bridge i s))=0 ∧ D (R.right (bridge i s))=0)
    (delivered : ∀ i : Fin m, stock (upper i) D finish - stock (upper i) D start = (n:ℤ)) :
    ∀ i j, D (R.left (link i j))=1 ∧ D (R.right (link i j))=0 := by
  intro c j
  let f (e : Moves m n u) := B.regionDiff (upper c) e * (D (R.left e)-D (R.right e))
  have bal : (∑ e, f e) = ∑ e : Moves m n u, linkCap c e :=
    (R.balance _ _).trans ((delivered c).trans (link_sum c).symm)
  have le (e : Moves m n u) : f e ≤ linkCap c e := by
    rcases e with ⟨i,k⟩|i|⟨i,s⟩|x
    · change B.regionDiff (upper c) (link i k) * _ ≤ ind (c=i)
      rw [upper_link]
      by_cases h:c=i
      · change ind (c=i) * (D (R.left (link i k))-D (R.right (link i k))) ≤ ind (c=i)
        simp only [ind,h,if_true,one_mul]
        have l := hd (R.left (link i k))
        have r := hd (R.right (link i k))
        omega
      simp [ind,h]
    · simp [f,Board.regionDiff,Board.edge,upper,reg,linkCap]
    · change _ * (D (R.left (bridge i s))-D (R.right (bridge i s))) ≤ 0
      simp [(free i s).1,(free i s).2]
    · simp [f,Board.regionDiff,Board.edge,upper,linkCap]
  have eq := pointwise f (linkCap c) le bal (link c j)
  change B.regionDiff (upper c) (link c j) * (D (R.left (link c j))-D (R.right (link c j))) = ind (c=c) at eq
  rw [upper_link] at eq
  simp only [ind,if_true,one_mul] at eq
  have l := hd (R.left (link c j))
  have r := hd (R.right (link c j))
  omega

end OrderedSwaps.Network
