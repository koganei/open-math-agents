import BoardIndex
namespace PathExtension.BoardAccess

/-- The local left-to-right adjacency bit, written on natural-number coordinates. -/
def oriented (d : Data) (u v : ℕ) : Bool :=
  if u<d.n then
    if v<d.n then present d (v+d.n*u) && !marked d (v+d.n*u)
    else decide (u=endpoint d v/d.n ∧ port d v=0)
  else if v<d.n then decide (v=endpoint d u%d.n ∧ port d u=0)
    else decide (position d u=position d v ∧ ¬(port d u=0 ∧ port d v=0))

def rawAdj (d : Data) (u v : ℕ) : Bool :=
  if u<side d then
    if v<side d then false else oriented d u (v-side d)
  else if v<side d then oriented d v (u-side d) else false

theorem free_cell (d : Data) (i j : Fin d.n) :
    (present d (j.val+d.n*i.val) && !marked d (j.val+d.n*i.val))=true ↔
      (i,j)∈sourceBoard d.table ∧ (i,j)∉(pins d).toFinset := by
  have h := facts d (finProdFinEquiv (i,j))
  simp only [edgeAt,Equiv.symm_apply_apply] at h
  have pres : present d (j.val+d.n*i.val)=(d.table (i,j)).isSome := h.1
  have mark : marked d (j.val+d.n*i.val)=(d.table (i,j)).join.isSome := h.2.1
  rw [pres,mark]
  rw [pins,is_mark]
  simp [sourceBoard]

theorem oriented_correct (d : Data) (u v : Node (pins d).toFinset) :
    oriented d (number d u).val (number d v).val=true ↔ connected (sourceBoard d.table) (pins d).toFinset u v := by
  have outside (s : ↥(pins d).toFinset) (k : Fin 3) : ¬ (number d (.inr (s,k))).val<d.n := by rw [pin_number]; omega
  cases u with
  | inl i => cases v with
    | inl j =>
      rw [oriented,core_number,core_number,if_pos i.isLt,if_pos j.isLt]
      exact free_cell d i j
    | inr p =>
      obtain ⟨s,k⟩ := p
      rw [oriented,core_number,if_pos i.isLt,if_neg (outside _ _),(pin_endpoints d s k).1,pin_port,decide_eq_true_eq]
      change (i.val=s.val.1.val ∧ k.val=0) ↔ i=s.val.1 ∧ k=0
      simp only [Fin.ext_iff]
      rfl
  | inr p =>
    obtain ⟨s,k⟩ := p
    cases v with
    | inl j =>
      rw [oriented,core_number,if_neg (outside _ _),if_pos j.isLt,(pin_endpoints d s k).2,pin_port,decide_eq_true_eq]
      change (j.val=s.val.2.val ∧ k.val=0) ↔ j=s.val.2 ∧ k=0
      simp only [Fin.ext_iff]
      rfl
    | inr q =>
      obtain ⟨t,l⟩ := q
      rw [oriented,if_neg (outside _ _),if_neg (outside _ _),pin_position,pin_position,pin_port,pin_port,decide_eq_true_eq]
      change ((ord d s).val=(ord d t).val ∧ ¬(k.val=0 ∧ l.val=0)) ↔ s=t ∧ ¬(k=0 ∧ l=0)
      have st : (ord d s).val=(ord d t).val ↔ s=t := Fin.ext_iff.symm.trans (ord d).apply_eq_iff_eq
      rw [st]
      simp only [Fin.ext_iff]
      rfl

def indexedEdge (d : Data) (i j : Fin (side d)) :=
  decide (connected (sourceBoard d.table) (pins d).toFinset ((number d).symm i) ((number d).symm j))

theorem local_bit (d : Data) (a b : Fin (side d)) : oriented d a.val b.val=indexedEdge d a b := by
  obtain ⟨u,rfl⟩ := (number d).surjective a
  obtain ⟨v,rfl⟩ := (number d).surjective b
  apply Bool.eq_iff_iff.mpr
  simp only [indexedEdge,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact oriented_correct _ _ _

theorem raw_bit (d : Data) (u v : Fin (total d)) :
    rawAdj d u.val v.val=crossBit (indexedEdge d) u v := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective v
  unfold crossBit
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases a with
  | inl i => cases b with
    | inl j =>
      change rawAdj d i.val j.val=_
      simp [rawAdj,i.isLt,j.isLt]
    | inr j =>
      change rawAdj d i.val (side d+j.val)=_
      simp [rawAdj,i.isLt,local_bit]
  | inr i => cases b with
    | inl j =>
      change rawAdj d (side d+i.val) j.val=_
      simp [rawAdj,j.isLt,local_bit]
    | inr j =>
      change rawAdj d (side d+i.val) (side d+j.val)=_
      simp [rawAdj]

end PathExtension.BoardAccess

