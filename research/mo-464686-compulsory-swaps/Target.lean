import Switch
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def data : Slot m n → ℤ
  | .inl (k,_) => ind (k=0)
  | .inr _ => 0

def Board.marked (B : Board m n u) : Slot m n → ℤ
  | .inl (k,j) => Fin.cases 0 (fun i => ind (j=B.a i ∨ j=B.b i)) k
  | .inr _ => 0

def Board.goal (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool) :
    Slot m n → Slot m n
  | .inl (k,j) => Fin.lastCases (reg 0 (π j)) (fun i =>
      if j=B.a i then clean i false else if j=B.b i then clean i true else reg i.succ j) k
  | .inr (i,s) => reg i.succ (B.wire i (s ^^ flip i))

def Board.destination (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool) :
    Slot m n → Slot m n
  | .inl (k,j) => Fin.cases (reg (Fin.last m) (π.symm j)) (fun i =>
      if j=B.a i then clean i (flip i) else if j=B.b i then clean i (!(flip i)) else reg i.castSucc j) k
  | .inr (i,s) => reg i.castSucc (B.wire i s)

@[simp] theorem data_reg (k : Fin (m+1)) (j : Fin n) :
    data (reg k j) = ind (k=0) := rfl
@[simp] theorem data_clean (i : Fin m) (s : Bool) : data (clean i s : Slot m n)=0 := rfl
@[simp] theorem marked_reg (B : Board m n u) (i : Fin m) (s : Bool) :
    B.marked (reg i.succ (B.wire i s))=1 := by
  cases s <;> simp [Board.marked,reg,Board.wire,ind]
@[simp] theorem marked_clean (B : Board m n u) (i : Fin m) (s : Bool) : B.marked (clean i s)=0 := rfl
@[simp] theorem data_initial (j : Fin n) : data (reg (0 : Fin (m+1)) j)=1 := by simp [ind]
@[simp] theorem data_later (i : Fin m) (j : Fin n) : data (reg i.succ j)=0 := by simp [ind]
@[simp] theorem goal_last (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool) (j : Fin n) :
    B.goal π flip (reg (Fin.last m) j) = reg 0 (π j) := by simp [Board.goal,reg]
@[simp] theorem goal_early (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (i : Fin m) (j : Fin n) :
    B.goal π flip (reg i.castSucc j) =
        if j=B.a i then clean i false else if j=B.b i then clean i true else reg i.succ j := by
  simp [Board.goal,reg]
@[simp] theorem goal_clean (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (i : Fin m) (s : Bool) : B.goal π flip (clean i s) = reg i.succ (B.wire i (s ^^ flip i)) := rfl

theorem goal_perm (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool) :
    Function.LeftInverse (B.destination π flip) (B.goal π flip) ∧
      Function.RightInverse (B.destination π flip) (B.goal π flip) := by
  have ne := B.distinct
  constructor
  · rintro (⟨k,j⟩|⟨i,s⟩)
    · induction k using Fin.lastCases with
      | last => simp [Board.goal,Board.destination,reg]
      | cast i =>
        by_cases a : j=B.a i <;> by_cases b : j=B.b i <;>
          simp_all [Board.goal,Board.destination,reg,clean,Board.wire]
    · cases s <;> cases h:flip i <;> simp [Board.goal,Board.destination,reg,clean,Board.wire,h,Ne.symm (ne i)]
  · rintro (⟨k,j⟩|⟨i,s⟩)
    · induction k using Fin.cases with
      | zero => simp [Board.goal,Board.destination,reg]
      | succ i =>
        by_cases a : j=B.a i <;> by_cases b : j=B.b i <;> cases h:flip i <;>
          simp_all [Board.goal,Board.destination,reg,clean,Board.wire]
    · cases s <;> simp [Board.goal,Board.destination,reg,clean,Board.wire,Ne.symm (ne i)]

end OrderedSwaps.Network
