import Inventory
namespace OrderedSwaps.Network

abbrev Clean (m : ℕ) := Fin m × Bool
abbrev Slot (m n : ℕ) := (Fin (m+1) × Fin n) ⊕ Clean m
abbrev Moves (m n u : ℕ) := (Fin m × Fin n) ⊕ (Fin m ⊕ (Clean m ⊕ Fin u))

def reg {m n : ℕ} (i : Fin (m+1)) (j : Fin n) : Slot m n := Sum.inl (i,j)
def clean {m n : ℕ} (i : Fin m) (s : Bool) : Slot m n := Sum.inr (i,s)
def link {m n u : ℕ} (i : Fin m) (j : Fin n) : Moves m n u := Sum.inl (i,j)
def turn {m n u : ℕ} (i : Fin m) : Moves m n u := Sum.inr (Sum.inl i)
def bridge {m n u : ℕ} (i : Fin m) (b : Bool) : Moves m n u := Sum.inr (Sum.inr (Sum.inl (i,b)))
def aux {m n u : ℕ} (i : Fin u) : Moves m n u := Sum.inr (Sum.inr (Sum.inr i))

structure Board (m n u : ℕ) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  distinct : ∀ i, a i ≠ b i
  correction : Fin u → Clean m × Clean m

variable {m n u : ℕ}
def Board.wire (B : Board m n u) (i : Fin m) (s : Bool) := if s then B.b i else B.a i

def Board.edge (B : Board m n u) : Moves m n u → Slot m n × Slot m n
  | .inl (i,j) => (reg i.castSucc j,reg i.succ j)
  | .inr (.inl i) => (reg i.castSucc (B.a i),reg i.castSucc (B.b i))
  | .inr (.inr (.inl (i,s))) => (reg i.castSucc (B.wire i s),clean i s)
  | .inr (.inr (.inr r)) => (Sum.inr (B.correction r).1,Sum.inr (B.correction r).2)

def Board.regionDiff (B : Board m n u) (r : Slot m n → ℤ) (i : Moves m n u) :=
  r (B.edge i).2 - r (B.edge i).1

structure Routing (B : Board m n u) (start finish : Slot m n → Slot m n) where
  left : Moves m n u → Slot m n
  right : Moves m n u → Slot m n
  balance : ∀ region mark : Slot m n → ℤ,
    (∑ i, B.regionDiff region i * (mark (left i) - mark (right i))) =
    stock region mark finish - stock region mark start

theorem routed_board (B : Board m n u) (xs : List (Slot m n × Slot m n))
    (p : xs.Perm (inventory B.edge)) (start : Slot m n → Slot m n) :
    Nonempty (Routing B start (run start xs)) := by
  obtain ⟨obs,edges,balance⟩ := routed B.edge xs p start
  refine ⟨⟨fun i => (obs i).initialLeft, fun i => (obs i).initialRight,?_⟩⟩
  intro region mark
  rw [←balance]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Board.regionDiff,←edges i,Event.edge,Event.flux]

theorem moveSum (f : Moves m n u → ℤ) :
    (∑ i, f i) = (∑ i, ∑ j, f (link i j)) + (∑ i, f (turn i)) +
      (∑ i, (f (bridge i false) + f (bridge i true))) + (∑ i, f (aux i)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,link,turn,bridge,aux]
  simp only [add_comm (f (Sum.inr (Sum.inr (Sum.inl (_, true)))))]
  abel

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
theorem ind_range (p : Prop) [Decidable p] : 0 ≤ ind p ∧ ind p ≤ 1 := by
  unfold ind; split <;> omega
@[simp] theorem ind_eq_one (p : Prop) [Decidable p] : ind p=1 ↔ p := by
  by_cases h:p <;> simp [ind,h]
@[simp] theorem ind_eq_zero (p : Prop) [Decidable p] : ind p=0 ↔ ¬p := by
  by_cases h:p <;> simp [ind,h]

end OrderedSwaps.Network
