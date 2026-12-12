import Target
namespace OrderedSwaps.Network
variable {m n u : ℕ}

theorem data_binary : binary (@data m n) := by
  rintro (⟨k,j⟩|⟨i,s⟩)
  · by_cases h:k=0 <;> simp [data,ind,h]
  simp [data]

theorem marked_binary (B : Board m n u) : binary B.marked := by
  rintro (⟨k,j⟩|⟨i,s⟩)
  · induction k using Fin.cases with
    | zero => simp [Board.marked]
    | succ i => by_cases h : j=B.a i ∨ j=B.b i <;> simp [Board.marked,ind,h]
  simp [Board.marked]

theorem disjoint_marks (B : Board m n u) (v : Slot m n) (h : B.marked v=1) : data v=0 := by
  rcases v with ⟨k,j⟩|⟨i,s⟩
  · induction k using Fin.cases with
    | zero => simp [Board.marked] at h
    | succ i => simp [data,ind]
  simp [data]

theorem goal_data (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (k : Fin (m+1)) (j : Fin n) : data (B.goal π flip (reg k j)) = ind (k=Fin.last m) := by
  induction k using Fin.lastCases with
  | last => simp [ind]
  | cast i =>
    rw [goal_early]
    split_ifs <;> simp [ind]

theorem cleanup_stock (q : Slot m n → ℤ) (s : Slot m n → Slot m n) :
    stock cleanup q s = ∑ i : Fin m, (q (s (clean i false))+q (s (clean i true))) := by
  simp only [stock,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,cleanup,
    Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul,Finset.sum_const_zero,zero_add,clean]
  simp only [add_comm (q (s (Sum.inr (_,true))))]

theorem threshold_stock (cut : Fin m) (l : Fin (m+1)) (s : Slot m n → Slot m n)
    (h : ∀ k j, data (s (reg k j))=ind (k=l)) :
    stock (upper cut) data s = (if cut.val < l.val then (n:ℤ) else 0) := by
  simp only [stock,Fintype.sum_sum_type,Fintype.sum_prod_type,upper,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,add_zero]
  change (∑ k, ∑ j, ind (cut.val < k.val) * data (s (reg k j))) = _
  simp_rw [h]
  calc
    _ = ∑ k : Fin (m+1), if k=l then (if cut.val < l.val then (n:ℤ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases e:k=l
      · subst k
        by_cases lt:cut.val < l.val <;> simp [ind,lt]
      simp [ind,e]
    _ = _ := by simp

theorem target_route (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (R : Routing B id (B.goal π flip)) : DataRoute R data := by
  have filled : stock cleanup B.marked (B.goal π flip) - stock cleanup B.marked id = 2*(m:ℤ) := by
    simp [cleanup_stock]; ring
  have noData : stock cleanup data (B.goal π flip) = stock cleanup (@data m n) id := by simp [cleanup_stock]
  have free := bridges_free R data B.marked data_binary (marked_binary B) (disjoint_marks B) filled noData
  have delivered (c : Fin m) : stock (upper c) data (B.goal π flip) - stock (upper c) (@data m n) id = (n:ℤ) := by
    rw [threshold_stock c _ _ (goal_data B π flip),threshold_stock c 0 id (fun k j => data_reg k j)]
    simp [c.isLt]
  refine ⟨free,forwards R data data_binary free delivered,fun j => data_initial j,?_,?_,?_⟩
  · intro j; simp
  · intro k j h; simp [ind,h]
  · intro k j h; simp [goal_data,ind,h]

end OrderedSwaps.Network
