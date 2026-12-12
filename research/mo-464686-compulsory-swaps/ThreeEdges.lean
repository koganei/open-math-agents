import ThreeRun
namespace OrderedSwaps.Network
variable {m n u : ℕ}

abbrev Index3 (m n u : ℕ) := (Fin m × Fin n) ⊕ Moves m n u

def Board.edge3 (B : Board m n u) : Index3 m n u → Cell m n × Cell m n
  | .inl (i,j) => (top i j,mid i j)
  | .inr (.inl (i,j)) => (mid i j,bot i j)
  | .inr (.inr (.inl i)) => B.bar i
  | .inr (.inr (.inr (.inl (i,s)))) => (top i (B.wire i s),port3 i s)
  | .inr (.inr (.inr (.inr j))) =>
    (Sum.inl (Sum.inr (B.correction j).1), Sum.inl (Sum.inr (B.correction j).2))

def loc3 : Cell m n → Slot m n
  | .inl v => v
  | .inr (i,j) => up i j
def token3 : Cell m n → Slot m n
  | .inl v => v
  | .inr (i,j) => down i j

theorem token_load (x : Slot m n) : token3 (load3 x) = x := by
  rcases x with ⟨k,j⟩|⟨i,b⟩
  · induction k using Fin.cases with
    | zero => simp [load3,token3,reg]
    | succ i => simp [load3,token3,reg,down]
  · rfl

theorem compressed_edges (B : Board m n u) (i : Moves m n u) :
    loc3 (B.edge3 (.inr i)).1=(B.edge i).1 ∧ loc3 (B.edge3 (.inr i)).2=(B.edge i).2 := by
  rcases i with ⟨i,j⟩|i|⟨i,b⟩|i <;> exact ⟨rfl,rfl⟩

theorem compressed_stock (finish : Slot m n → Slot m n) (r q : Slot m n → ℤ) :
    stock (r ∘ loc3) (q ∘ token3) (expand3 finish) -
    stock (r ∘ loc3) (q ∘ token3) id = stock r q finish - stock r q id := by
  simp only [stock,Fintype.sum_sum_type,Function.comp_apply,expand3,loc3,id_eq,token_load]
  simp only [Fintype.sum_prod_type,token3]
  abel

/-- Compress the two halves of every sender at the level of all conservation
identities. This is valid even for an adversarially interleaved schedule. -/
theorem compress (B : Board m n u) (finish : Slot m n → Slot m n)
    (xs : List (Cell m n × Cell m n)) (p : xs.Perm (inventory B.edge3))
    (ok : run id xs = expand3 finish) : Nonempty (Routing B id finish) := by
  obtain ⟨obs,edges,balance⟩ := routed B.edge3 xs p id
  refine ⟨⟨fun i => token3 (obs (.inr i)).initialLeft,
    fun i => token3 (obs (.inr i)).initialRight,?_⟩⟩
  intro r q
  have h := balance (r ∘ loc3) (q ∘ token3)
  rw [ok,compressed_stock,Fintype.sum_sum_type] at h
  have internal (x : Fin m × Fin n) : (obs (.inl x)).flux (r ∘ loc3) (q ∘ token3)=0 := by
    obtain ⟨i,j⟩ := x
    have e := edges (.inl (i,j))
    simp only [Event.edge,Board.edge3,Prod.mk.injEq] at e
    simp [Event.flux,e.1,e.2,loc3,top,mid]
  simp_rw [internal,Finset.sum_const_zero,zero_add] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨l,r'⟩ := compressed_edges B i
  rw [←edges] at l r'
  simp only [Event.edge] at l r'
  simp only [Event.flux,Function.comp_apply,l,r',Board.regionDiff]

def Board.extras3 (B : Board m n u) := List.ofFn (fun i : Fin u => B.edge3 (.inr (aux i)))
def Board.raw3 (B : Board m n u) := B.stages3 (fun _ => false) ++ B.extras3

theorem inventory3 (B : Board m n u) (use : Fin m → Bool) :
    (B.stages3 use ++ B.extras3).Perm (inventory B.edge3) := by
  classical
  apply equal_inventory
  intro f
  have stage (i : Fin m) : weigh f (B.stage3 i (use i)) =
      (∑ j, f (B.edge3 (.inl (i,j)))) + (∑ j, f (B.edge3 (.inr (link i j)))) +
       f (B.edge3 (.inr (turn i))) +
       (f (B.edge3 (.inr (bridge i false))) + f (B.edge3 (.inr (bridge i true)))) := by
    cases h:use i <;> simp [Board.stage3,Board.pick,Board.bar,Board.spurs,firstLinks,lastLinks,
      matched,Board.edge3,link,turn,bridge,weigh_map,weigh_finRange,Function.comp_def] <;> abel
  rw [weigh_append,Board.stages3,weigh_flat,weigh_finRange,Board.extras3,weigh_ofFn]
  simp_rw [stage]
  have h : weigh f (inventory B.edge3)=∑ e, f (B.edge3 e) := by
    rw [inventory,weigh_ofFn]
    exact Equiv.sum_comp (Fintype.equivFin _).symm (fun i => f (B.edge3 i))
  rw [h,Fintype.sum_sum_type,Fintype.sum_prod_type,moveSum]
  simp only [Finset.sum_add_distrib]
  abel

end OrderedSwaps.Network
