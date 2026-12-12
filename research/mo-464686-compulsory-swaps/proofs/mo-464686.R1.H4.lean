import OMAReductions.R_mo_464686_R1
import Mathlib

/-! From optional in-order switches to compulsory swaps in an arbitrary order.
The two saturation cuts and the layer conservation identity apply to every
interleaved ordering. Two copies of the source suffice for all local corrections,
including zero stages. The final theorem concerns the literal binary language.
Credit: @flash631 for the layered switch and cleanup construction and its
saturation argument. @koganei formalized both directions and introduced the
paired cleanup blocks, the total raw compiler and the arithmetic serializer.
-/
section
/-! Conservation of labeled tokens in a trace of compulsory swaps.
The layer construction and saturation argument are due to @flash631. -/
namespace OrderedSwaps
variable {V : Type} [DecidableEq V]

structure Event (V : Type) where
  left : V
  right : V
  initialLeft : V
  initialRight : V
  deriving DecidableEq

def step (s : V → V) (e : V × V) : V → V := s ∘ Equiv.swap e.1 e.2

def trace (s : V → V) : List (V × V) → List (Event V)
  | [] => []
  | (a,b)::xs => ⟨a,b,s a,s b⟩ :: trace (step s (a,b)) xs

def run (s : V → V) (xs : List (V × V)) := xs.foldl step s

def Event.edge (e : Event V) : V × V := (e.left,e.right)

theorem trace_edges (s : V → V) (xs : List (V × V)) :
    (trace s xs).map Event.edge = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => cases e; simp [trace,Event.edge,ih]

def Event.flux (region mark : V → ℤ) (e : Event V) : ℤ :=
  (region e.right - region e.left) * (mark e.initialLeft - mark e.initialRight)

def stock [Fintype V] (region mark : V → ℤ) (s : V → V) : ℤ :=
  ∑ v, region v * mark (s v)

theorem stock_step [Fintype V] (region mark : V → ℤ) (s : V → V) (a b : V) :
    stock region mark (step s (a,b)) - stock region mark s =
      Event.flux region mark ⟨a,b,s a,s b⟩ := by
  classical
  by_cases hab : a=b
  · subst b; simp [stock,step,Event.flux]
  rw [stock,stock,← Finset.sum_sub_distrib]
  have point (v : V) :
      region v * mark (step s (a,b) v) - region v * mark (s v) =
      (if v=a then region a * (mark (s b)-mark (s a)) else 0) +
      (if v=b then region b * (mark (s a)-mark (s b)) else 0) := by
    by_cases ha : v=a
    · subst v; simp [step,hab]; ring
    by_cases hb : v=b
    · subst v; simp [step,Ne.symm hab]; ring
    simp [step,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  simp [Event.flux]
  ring

theorem flux_sum [Fintype V] (region mark : V → ℤ) (s : V → V) (xs : List (V × V)) :
    ((trace s xs).map (Event.flux region mark)).sum =
      stock region mark (run s xs) - stock region mark s := by
  induction xs generalizing s with
  | nil => simp [trace,run]
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    simp only [trace,List.map_cons,List.sum_cons,run,List.foldl_cons]
    rw [ih,←stock_step]
    simp only [run]
    omega

theorem pointwise_of_sum_eq {E : Type} (xs : List E) (f g : E → ℤ)
    (le : ∀ e ∈ xs, f e ≤ g e) (eq : (xs.map f).sum = (xs.map g).sum) :
    ∀ e ∈ xs, f e = g e := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have rest : ∀ e ∈ xs, f e ≤ g e := fun _ h => le _ (List.mem_cons_of_mem _ h)
    have ha := le a List.mem_cons_self
    have hsum : (xs.map f).sum ≤ (xs.map g).sum := by
      clear eq ih ha le
      induction xs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (rest b List.mem_cons_self) (ih (fun _ h => rest _ (List.mem_cons_of_mem _ h)))
    simp only [List.map_cons,List.sum_cons] at eq
    have he : f a=g a := by omega
    intro e h
    rcases List.mem_cons.mp h with rfl|hm
    · exact he
    exact ih rest (by omega) _ hm

end OrderedSwaps
end

section
namespace OrderedSwaps

theorem arrange {A B : Type} (g : A → B) (xs : List A) {n : ℕ} (f : Fin n → B)
    (h : (List.ofFn f).Perm (xs.map g)) :
    ∃ obs : Fin n → A, (List.ofFn obs).Perm xs ∧ ∀ i, g (obs i) = f i := by
  have rel := congrFun (congrFun (List.eq_map_comp_perm g) (List.ofFn f)) xs
  obtain ⟨ys,eq,perm⟩ := rel.symm ▸ h
  have len : ys.length=n := by simpa using (congrArg List.length eq).symm
  subst n
  let obs : Fin ys.length → A := fun i => ys[i]
  have yo : List.ofFn obs = ys := List.ofFn_getElem
  refine ⟨obs,by rwa [yo],?_⟩
  have ef : List.ofFn f = List.ofFn (g ∘ obs) := by rw [←List.map_ofFn,yo,eq]
  intro i
  exact congrFun (List.ofFn_injective ef).symm i

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
noncomputable def inventory (edge : I → V × V) : List (V × V) :=
  List.ofFn (edge ∘ (Fintype.equivFin I).symm)

theorem sum_inventory {I : Type} [Fintype I] (f : I → ℤ) :
    (List.ofFn (f ∘ (Fintype.equivFin I).symm)).sum = ∑ i, f i := by
  rw [List.sum_ofFn]
  exact Equiv.sum_comp _ _

/-- Every occurrence, even of repeated swaps, gets its own pre-swap token labels.
The flux identity then holds for all spatial cuts and all ways of marking tokens. -/
theorem routed (edge : I → V × V) (xs : List (V × V)) (p : xs.Perm (inventory edge))
    (start : V → V) :
    ∃ obs : I → Event V, (∀ i, (obs i).edge = edge i) ∧
      ∀ region mark : V → ℤ, (∑ i, (obs i).flux region mark) =
        stock region mark (run start xs) - stock region mark start := by
  let idx := Fintype.equivFin I
  have h : (List.ofFn (edge ∘ idx.symm)).Perm ((trace start xs).map Event.edge) := by
    rw [trace_edges]
    exact p.symm
  obtain ⟨obs,perm,ev⟩ := arrange Event.edge (trace start xs) _ h
  refine ⟨obs ∘ idx,?_,?_⟩
  · intro i
    simpa [Function.comp_def] using ev (idx i)
  intro region mark
  rw [←flux_sum]
  have sum := (perm.map (Event.flux region mark)).sum_eq
  rw [List.map_ofFn,List.sum_ofFn] at sum
  rw [←sum]
  exact Equiv.sum_comp idx (fun i => (obs i).flux region mark)

end OrderedSwaps
end

section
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
end

section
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
end

section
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
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ} {B : Board m n u} {start finish : Slot m n → Slot m n}

def slice (layer : Fin (m+1)) (weights : Fin n → ℤ) : Slot m n → ℤ :=
  Sum.elim (fun p => if p.1=layer then weights p.2 else 0) (fun _ => 0)

theorem slice_stock (layer : Fin (m+1)) (weights : Fin n → ℤ)
    (q : Slot m n → ℤ) (s : Slot m n → Slot m n) :
    stock (slice layer weights) q s = ∑ j, weights j * q (s (reg layer j)) := by
  simp only [stock,Fintype.sum_sum_type,Fintype.sum_prod_type,slice,Sum.elim_inl,
    Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,reg]
  calc
    _ = ∑ i : Fin (m+1), if i=layer then ∑ j, weights j * q (s (Sum.inl (i,j))) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h:i=layer <;> simp [h]
    _ = _ := by simp

def rowWeight (weights : Fin n → ℤ) (q : Slot m n → ℤ) (row : Fin n → Slot m n) :=
  ∑ j, weights j * q (row j)

theorem sliced (R : Routing B start finish) (k : Fin (m+1)) (w : Fin n → ℤ)
    (q : Slot m n → ℤ)
    (zeroBridge : ∀ i s, q (R.left (bridge i s))=0 ∧ q (R.right (bridge i s))=0)
    (zeroReturn : ∀ i j, q (R.right (link i j))=0)
    (closed : ∀ i : Fin m, i.castSucc=k → w (B.a i)=w (B.b i)) :
    (∑ i : Fin m, if i.succ=k then rowWeight w q (fun j => R.left (link i j)) else 0) -
      (∑ i : Fin m, if i.castSucc=k then rowWeight w q (fun j => R.left (link i j)) else 0) =
      rowWeight w q (fun j => finish (reg k j)) - rowWeight w q (fun j => start (reg k j)) := by
  let f (e : Moves m n u) := B.regionDiff (slice k w) e * (q (R.left e)-q (R.right e))
  have linkEq (i : Fin m) : (∑ j, f (link i j)) =
      (if i.succ=k then rowWeight w q (fun j => R.left (link i j)) else 0) -
      (if i.castSucc=k then rowWeight w q (fun j => R.left (link i j)) else 0) := by
    have zr (j : Fin n) : q (R.right (Sum.inl (i,j)))=0 := zeroReturn i j
    simp only [f,Board.regionDiff,zr,sub_zero,Board.edge,link,slice,reg,Sum.elim_inl,rowWeight]
    by_cases h:i.succ=k <;> by_cases g:i.castSucc=k <;> simp [h,g]
  have turnEq (i : Fin m) : f (turn i)=0 := by
    by_cases h:i.castSucc=k
    · simp [f,turn,Board.regionDiff,Board.edge,slice,reg,h,closed i h]
    simp [f,turn,Board.regionDiff,Board.edge,slice,reg,h]
  have bridgeEq (i : Fin m) (b : Bool) : f (bridge i b)=0 := by
    simp [f,(zeroBridge i b).1,(zeroBridge i b).2]
  have auxEq (i : Fin u) : f (aux i)=0 := by simp [f,aux,Board.regionDiff,Board.edge,slice]
  have bal := R.balance (slice k w) q
  change (∑ e, f e) = _ at bal
  simpa only [moveSum f,linkEq,turnEq,bridgeEq,auxEq,zero_add,Finset.sum_const_zero,add_zero,
    Finset.sum_sub_distrib,slice_stock,rowWeight] using bal

theorem singleLayer (l : Fin (m+1)) (A : Fin (m+1) → ℤ) :
    (if (0 : Fin (m+1))=l then A 0 else 0) +
      (∑ i : Fin m, if i.succ=l then A i.succ else 0) = A l := by
  rw [←Fin.sum_univ_succ (fun i => if i=l then A i else 0)]
  simp

theorem singleLayerLast (l : Fin (m+1)) (A : Fin (m+1) → ℤ) :
    (∑ i : Fin m, if i.castSucc=l then A i.castSucc else 0) +
      (if Fin.last m=l then A (Fin.last m) else 0) = A l := by
  rw [←Fin.sum_univ_castSucc (fun i => if i=l then A i else 0)]
  simp

end OrderedSwaps.Network
end

section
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
end

section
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
end

section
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
end

section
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
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.choose {W : Type} (B : Board m n u) (use : Fin m → Bool) (row : Fin n → W) (i : Fin m) :=
  if use i then row ∘ Equiv.swap (B.a i) (B.b i) else row

def Board.optional (B : Board m n u) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ use : Fin m → Bool, (List.finRange m).foldl (B.choose use) id = (π : Fin n → Fin n)

theorem fold_steps {A : Type} {l : ℕ} (row : Fin (l+1) → A) (f : A → Fin l → A)
    (step : ∀ i, row i.succ = f (row i.castSucc) i) :
    (List.finRange l).foldl f (row 0) = row (Fin.last l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map]
    have first := step 0
    change row (0 : Fin (l+1)).succ = f (row 0) 0 at first
    rw [←first]
    exact ih (fun i => row i.succ) (fun a i => f a i.succ) (fun i => step i.succ)

theorem map_schedule {W T : Type} (B : Board m n u) (use : Fin m → Bool)
    (h : W → T) (row : Fin n → W) (xs : List (Fin m)) :
    xs.foldl (B.choose use) (h ∘ row) = h ∘ xs.foldl (B.choose use) row := by
  induction xs generalizing row with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons]
    have one : B.choose use (h ∘ row) i = h ∘ B.choose use row i := by
      cases e:use i <;> simp [Board.choose,e,Function.comp_assoc]
    rw [one,ih]

theorem final_wires {B : Board m n u} {start finish : Slot m n → Slot m n}
    {R : Routing B start finish} {D : Slot m n → ℤ} (d : DataRoute R D) :
    R.before (Fin.last m) = R.after (Fin.last m) := by
  funext j
  let p := R.before (Fin.last m) j
  have closed (i : Fin m) (h : i.castSucc=Fin.last m) : oneAt j (B.a i)=oneAt j (B.b i) :=
    (Fin.castSucc_ne_last i h).elim
  have eq := test_rows d (Fin.last m) (oneAt j) (oneAt p) closed
  simp only [one_row] at eq
  change oneAt p p = oneAt p (R.after (Fin.last m) j) at eq
  have pp : oneAt p p=1 := by simp [oneAt,ind]
  rw [pp] at eq
  exact ((ind_eq_one _).mp eq.symm).symm

/-- Any successful ordering of the raw compulsory edge list yields an optional
subsequence of the source switches in their fixed order. Corrections may be
arbitrary swaps internal to cleanup, repeated or interleaved with all layers. -/
theorem extract_optional (B : Board m n u) (π : Equiv.Perm (Fin n)) (flip : Fin m → Bool)
    (xs : List (Slot m n × Slot m n)) (p : xs.Perm (inventory B.edge))
    (finish : run id xs = B.goal π flip) : B.optional π := by
  classical
  obtain ⟨R⟩ := routed_board B xs p id
  rw [finish] at R
  have d := target_route B π flip R
  let use (i : Fin m) := decide (R.after i.castSucc ≠ R.before i.castSucc)
  have one (i : Fin m) : R.before i.succ = B.choose use (R.before i.castSucc) i := by
    have boundary : R.before i.succ=R.after i.castSucc := by simp
    rw [boundary]
    by_cases skip : R.after i.castSucc=R.before i.castSucc
    · have no : use i=false := decide_eq_false (not_ne_iff.mpr skip)
      simpa only [Board.choose,no,Bool.false_eq_true,if_false] using skip
    have yes : use i=true := decide_eq_true skip
    simpa only [Board.choose,yes,if_true] using (switch_or_skip d i).resolve_left skip
  have walk := fold_steps R.before (B.choose use) one
  rw [final_wires d,before_zero,after_last] at walk
  change (List.finRange m).foldl (B.choose use) (reg 0 ∘ id) = _ at walk
  rw [map_schedule] at walk
  refine ⟨use,?_⟩
  funext j
  have e := congrFun walk j
  change reg 0 (List.foldl (B.choose use) id (List.finRange m) j) = B.goal π flip (reg (Fin.last m) j) at e
  rw [goal_last] at e
  simpa [reg] using e

end OrderedSwaps.Network
end

section
namespace OrderedSwaps
variable {V : Type} [DecidableEq V]
@[simp] theorem run_nil (s : V → V) : run s [] = s := rfl
@[simp] theorem run_cons (s : V → V) (e : V × V) (xs : List (V × V)) :
    run s (e::xs) = run (step s e) xs := rfl
theorem run_append (s : V → V) (xs ys : List (V × V)) :
    run s (xs++ys) = run (run s xs) ys := List.foldl_append
@[simp] theorem step_left (s : V → V) (a b : V) : step s (a,b) a = s b := by simp [step]
@[simp] theorem step_right (s : V → V) (a b : V) : step s (a,b) b = s a := by simp [step]
theorem step_fixed (s : V → V) {a b v : V} (ha : v≠a) (hb : v≠b) : step s (a,b) v = s v := by
  simp [step,Equiv.swap_apply_of_ne_of_ne ha hb]
theorem run_fixed (s : V → V) (xs : List (V × V)) (v : V)
    (all : ∀ p ∈ xs, v≠p.1 ∧ v≠p.2) : run s xs v=s v := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    rw [run_cons,ih _ (fun p h => all _ (List.mem_cons_of_mem _ h))]
    exact step_fixed _ (all _ List.mem_cons_self).1 (all _ List.mem_cons_self).2

variable {I : Type}
def matched (a b : I → V) (js : List I) := js.map (fun j => (a j,b j))

theorem matched_left (s : V → V) {a b : I → V} (ha : Function.Injective a)
    (hb : Function.Injective b) (dis : ∀ i j, a i≠b j) (js : List I) (unique : js.Nodup)
    (j : I) (mem : j∈js) : run s (matched a b js) (a j) = s (b j) := by
  obtain ⟨ps,qs,eq⟩ := List.append_of_mem mem
  subst js
  have pr := (List.nodup_append.mp unique)
  have pj : j∉ps := fun hj => pr.2.2 _ hj _ List.mem_cons_self rfl
  have qj : j∉qs := (List.nodup_cons.mp pr.2.1).1
  simp only [matched,List.map_append,List.map_cons,run_append,run_cons]
  rw [run_fixed _ _ _ (by
    intro p h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨fun e => qj ((ha e).symm ▸ hi),dis j i⟩)]
  rw [step_left]
  apply run_fixed
  intro p h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨Ne.symm (dis i j),fun e => pj ((hb e).symm ▸ hi)⟩

theorem matched_symm (s : V → V) (a b : I → V) (js : List I) :
    run s (matched a b js) = run s (matched b a js) := by
  induction js generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [matched,List.map_cons,run_cons]
    change run (step s (a i,b i)) (matched a b is) = run (step s (b i,a i)) (matched b a is)
    rw [ih]
    simp [step,Equiv.swap_comm (a i) (b i)]

theorem matched_right (s : V → V) {a b : I → V} (ha : Function.Injective a)
    (hb : Function.Injective b) (dis : ∀ i j, a i≠b j) (js : List I) (unique : js.Nodup)
    (j : I) (mem : j∈js) : run s (matched a b js) (b j) = s (a j) := by
  rw [matched_symm]
  exact matched_left s hb ha (fun i k => Ne.symm (dis k i)) js unique j mem

end OrderedSwaps
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

abbrev up (i : Fin m) (j : Fin n) : Slot m n := reg i.castSucc j
abbrev down (i : Fin m) (j : Fin n) : Slot m n := reg i.succ j
@[simp] theorem reg_eq (i k : Fin (m+1)) (j s : Fin n) : reg i j = reg k s ↔ i=k ∧ j=s := by simp [reg]
@[simp] theorem clean_eq (i k : Fin m) (s t : Bool) : (clean i s : Slot m n)=clean k t ↔ i=k ∧ s=t := by simp [clean]
@[simp] theorem reg_ne_clean (i : Fin (m+1)) (j : Fin n) (k : Fin m) (s : Bool) :
    reg i j ≠ clean k s := by simp [reg,clean]
@[simp] theorem clean_ne_reg (i : Fin (m+1)) (j : Fin n) (k : Fin m) (s : Bool) :
    clean k s ≠ reg i j := Ne.symm (reg_ne_clean i j k s)
@[simp] theorem up_ne_down (i : Fin m) (j k : Fin n) : up i j ≠ down i k := by
  simp [up,down,Fin.ext_iff]
@[simp] theorem down_ne_up (i : Fin m) (j k : Fin n) : down i k ≠ up i j := Ne.symm (up_ne_down i j k)

def linksOf (i : Fin m) : List (Slot m n × Slot m n) := matched (up i) (down i) (List.finRange n)
theorem links_up (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    run s (linksOf i) (up i j)=s (down i j) := by
  apply matched_left (a:=up i) (b:=down i)
  · intro x y e; simpa [up] using e
  · intro x y e; simpa [down] using e
  · exact up_ne_down i
  · exact List.nodup_finRange _
  exact List.mem_finRange _
theorem links_down (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    run s (linksOf i) (down i j)=s (up i j) := by
  apply matched_right (a:=up i) (b:=down i)
  · intro x y e; simpa [up] using e
  · intro x y e; simpa [down] using e
  · exact up_ne_down i
  · exact List.nodup_finRange _
  exact List.mem_finRange _
theorem links_fixed (s : Slot m n → Slot m n) (i : Fin m) (v : Slot m n)
    (outside : ∀ j, v≠up i j ∧ v≠down i j) : run s (linksOf i) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact outside j

def Board.switchEdge (B : Board m n u) (i : Fin m) : Slot m n × Slot m n := (up i (B.a i),up i (B.b i))
def Board.bridgeEdges (B : Board m n u) (i : Fin m) : List (Slot m n × Slot m n) :=
  matched (fun t => up i (B.wire i t)) (clean i) [false,true]

theorem wire_inj (B : Board m n u) (i : Fin m) : Function.Injective (B.wire i) := by
  intro b c
  cases b <;> cases c <;> simp [Board.wire,B.distinct i,Ne.symm (B.distinct i)]
theorem bridges_up (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (t : Bool) :
    run s (B.bridgeEdges i) (up i (B.wire i t)) = s (clean i t) := by
  apply matched_left (a:=fun b => up i (B.wire i b)) (b:=clean i)
  · intro x y e
    exact wire_inj B i (by simpa [up] using e)
  · intro x y e; simpa using e
  · intro x y; exact reg_ne_clean i.castSucc (B.wire i x) i y 
  · decide
  cases t <;> simp
theorem bridges_clean (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (t : Bool) :
    run s (B.bridgeEdges i) (clean i t) = s (up i (B.wire i t)) := by
  apply matched_right (a:=fun b => up i (B.wire i b)) (b:=clean i)
  · intro x y e
    exact wire_inj B i (by simpa [up] using e)
  · intro x y e; simpa using e
  · intro x y; exact reg_ne_clean i.castSucc (B.wire i x) i y
  · decide
  cases t <;> simp
theorem bridges_fixed (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (v : Slot m n)
    (outside : ∀ b, v≠up i (B.wire i b) ∧ v≠clean i b) : run s (B.bridgeEdges i) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact outside j

theorem switch_up (B : Board m n u) (s : Slot m n → Slot m n) (i : Fin m) (j : Fin n) :
    step s (B.switchEdge i) (up i j)=s (up i (Equiv.swap (B.a i) (B.b i) j)) := by
  by_cases ha : j=B.a i
  · subst j; simp [Board.switchEdge]
  by_cases hb : j=B.b i
  · subst j; simp [Board.switchEdge]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact step_fixed _ (by simpa [up] using ha) (by simpa [up] using hb)

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.wireMap (B : Board m n u) (i : Fin m) (take : Bool) (j : Fin n) :=
  if take then Equiv.swap (B.a i) (B.b i) j else j

def Board.trunk (B : Board m n u) (i : Fin m) (take : Bool) :=
  if take then B.switchEdge i :: linksOf i else linksOf i ++ [B.switchEdge i]
def Board.stage (B : Board m n u) (i : Fin m) (take : Bool) :=
  B.trunk i take ++ B.bridgeEdges i

theorem trunk_up (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.trunk i take) (up i j)=s (down i (B.wireMap i (!take) j)) := by
  cases take
  · simp only [Board.trunk,Bool.false_eq_true,if_false,run_append,run_cons,run_nil,Bool.not_false,Board.wireMap,if_true]
    rw [switch_up,links_up]
  · simp only [Board.trunk,if_true,run_cons,Bool.not_true,Board.wireMap,Bool.false_eq_true,if_false]
    rw [links_up]
    exact step_fixed _ (down_ne_up i _ _) (down_ne_up i _ _)

theorem trunk_down (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.trunk i take) (down i j)=s (up i (B.wireMap i take j)) := by
  cases take
  · simp only [Board.trunk,Bool.false_eq_true,if_false,run_append,run_cons,run_nil,Board.wireMap]
    rw [show step (run s (linksOf i)) (B.switchEdge i) (down i j)=run s (linksOf i) (down i j) from
      step_fixed _ (down_ne_up i _ _) (down_ne_up i _ _),links_down]
  · simp only [Board.trunk,if_true,run_cons,Board.wireMap]
    rw [links_down,switch_up]

theorem trunk_fixed (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (v : Slot m n)
    (out : ∀ j, v≠up i j ∧ v≠down i j) : run s (B.trunk i take) v=s v := by
  have fix (z : Slot m n → Slot m n) : step z (B.switchEdge i) v=z v :=
    step_fixed _ (out _).1 (out _).1
  cases take <;> simp [Board.trunk,run_append,fix,links_fixed _ _ _ out]

theorem stage_up_pin (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (b : Bool) :
    run s (B.stage i take) (up i (B.wire i b)) = s (clean i b) := by
  rw [Board.stage,run_append,bridges_up,trunk_fixed]
  intro j
  exact ⟨clean_ne_reg _ _ _ _,clean_ne_reg _ _ _ _⟩

theorem stage_up_free (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n)
    (ha : j≠B.a i) (hb : j≠B.b i) : run s (B.stage i take) (up i j)=s (down i j) := by
  rw [Board.stage,run_append,bridges_fixed,trunk_up]
  · cases take <;> simp [Board.wireMap,Equiv.swap_apply_of_ne_of_ne ha hb]
  intro b
  cases b <;> simp [Board.wire,up,ha,hb]

theorem stage_down (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (j : Fin n) :
    run s (B.stage i take) (down i j)=s (up i (B.wireMap i take j)) := by
  rw [Board.stage,run_append,bridges_fixed,trunk_down]
  intro b
  exact ⟨down_ne_up i _ _,reg_ne_clean _ _ _ _⟩

theorem stage_clean (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (b : Bool) :
    run s (B.stage i take) (clean i b)=s (down i (B.wire i (b ^^ !take))) := by
  rw [Board.stage,run_append,bridges_clean,trunk_up]
  cases b <;> cases take <;> simp [Board.wireMap,Board.wire]

theorem stage_fixed (B : Board m n u) (i : Fin m) (take : Bool) (s : Slot m n → Slot m n) (v : Slot m n)
    (W : ∀ j, v≠up i j ∧ v≠down i j) (C : ∀ b, v≠clean i b) : run s (B.stage i take) v=s v := by
  rw [Board.stage,run_append,bridges_fixed,trunk_fixed _ _ _ _ _ W]
  exact fun b => ⟨(W _).1,C b⟩

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.rows (B : Board m n u) (use : Fin m → Bool) : Fin (m+1) → Fin n → Fin n :=
  Fin.induction id (fun i old => B.choose use old i)

@[simp] theorem rows_zero (B : Board m n u) (use : Fin m → Bool) :
    B.rows use 0=id := rfl
theorem rows_succ (B : Board m n u) (use : Fin m → Bool) (i : Fin m) (j : Fin n) :
    B.rows use i.succ j = B.rows use i.castSucc (B.wireMap i (use i) j) := by
  cases h:use i <;> simp [Board.rows,Board.choose,Board.wireMap,h]

def Board.stageState (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (k : Fin (m+1)) : Slot m n → Slot m n
  | .inl (l,j) => if l.val < k.val then B.goal π (fun i => !(use i)) (reg l j)
      else if l=k then reg 0 (B.rows use k j) else reg l j
  | .inr (i,s) => if i.val < k.val then B.goal π (fun i => !(use i)) (clean i s) else clean i s

theorem prefix_zero (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool) :
    B.stageState π use 0=id := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,s⟩
  · by_cases h:k=0 <;> simp [Board.stageState,h,reg]
  simp [Board.stageState,clean]

theorem prefix_last (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reaches : B.rows use (Fin.last m) = (π : Fin n → Fin n)) :
    B.stageState π use (Fin.last m) = B.goal π (fun i => !(use i)) := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,s⟩
  · by_cases h:k=Fin.last m
    · subst k; change B.stageState π use (Fin.last m) (reg (Fin.last m) j)=B.goal π _ (reg (Fin.last m) j)
      rw [goal_last]
      simp [Board.stageState,reg,reaches]
    have lt : k.val < (Fin.last m).val := by have := k.isLt; simp [Fin.ext_iff] at h ⊢; omega
    simp only [Board.stageState,lt,if_true,reg]
  simp [Board.stageState,clean,i.isLt]

variable (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
theorem prefix_up (i : Fin m) (j : Fin n) :
    B.stageState π use i.castSucc (up i j) = reg 0 (B.rows use i.castSucc j) := by
  simp [Board.stageState,up,reg]
theorem prefix_down (i : Fin m) (j : Fin n) :
    B.stageState π use i.castSucc (down i j) = down i j := by
  simp [Board.stageState,down,reg,Fin.ext_iff]
theorem prefix_fresh (i : Fin m) (s : Bool) :
    B.stageState π use i.castSucc (clean i s) = clean i s := by simp [Board.stageState,clean]
theorem prefix_up_done (i : Fin m) (j : Fin n) :
    B.stageState π use i.succ (up i j)=
      if j=B.a i then clean i false else if j=B.b i then clean i true else down i j := by
  change (if i.castSucc.val < i.succ.val then B.goal π (fun i => !(use i)) (reg i.castSucc j)
    else if i.castSucc=i.succ then _ else _) = _
  simp
theorem prefix_down_done (i : Fin m) (j : Fin n) :
    B.stageState π use i.succ (down i j) = reg 0 (B.rows use i.succ j) := by simp [Board.stageState,down,reg]
theorem prefix_clean_done (i : Fin m) (b : Bool) :
    B.stageState π use i.succ (clean i b) = down i (B.wire i (b ^^ !(use i))) := by
  change (if i.val < i.succ.val then B.goal π (fun i => !(use i)) (clean i b) else _) = _
  simp

theorem prefix_stage (i : Fin m) :
    run (B.stageState π use i.castSucc) (B.stage i (use i)) = B.stageState π use i.succ := by
  funext v
  rcases v with ⟨k,j⟩|⟨k,b⟩
  · by_cases h:k=i.castSucc
    · subst k
      change run _ _ (up i j)=B.stageState π use i.succ (up i j)
      rw [prefix_up_done]
      by_cases ha:j=B.a i
      · subst j
        rw [show B.a i=B.wire i false from rfl,stage_up_pin,prefix_fresh]
        simp [Board.wire]
      by_cases hb:j=B.b i
      · subst j
        rw [show B.b i=B.wire i true from rfl,stage_up_pin,prefix_fresh]
        simp [Board.wire,ha]
      rw [stage_up_free _ _ _ _ _ ha hb,prefix_down]
      simp [ha,hb]
    by_cases g:k=i.succ
    · subst k
      change run _ _ (down i j)=B.stageState π use i.succ (down i j)
      rw [stage_down,prefix_up,prefix_down_done,rows_succ]
    have W (z : Fin n) : reg k j ≠ up i z ∧ reg k j ≠ down i z := by simp [up,down,h,g]
    change run _ _ (reg k j)=_
    rw [stage_fixed _ _ _ _ _ W (fun _ => reg_ne_clean _ _ _ _)]
    have hv : k.val≠i.val := by simpa [Fin.ext_iff] using h
    simp [Board.stageState,reg,h,g,show k.val ≤ i.val ↔ k.val < i.val by omega]
  · by_cases h:k=i
    · subst k
      change run _ _ (clean i b)=B.stageState π use i.succ (clean i b)
      rw [stage_clean,prefix_down,prefix_clean_done]
    change run _ _ (clean k b)=_
    rw [stage_fixed _ _ _ _ _ (fun _ => ⟨clean_ne_reg _ _ _ _,clean_ne_reg _ _ _ _⟩)
      (fun _ => by simp [h])]
    simp [Board.stageState,clean,show k ≤ i ↔ k < i from ⟨fun hi => lt_of_le_of_ne hi h,le_of_lt⟩]

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def Board.stages (B : Board m n u) (use : Fin m → Bool) :=
  (List.finRange m).flatMap (fun i => B.stage i (use i))
def Board.extras (B : Board m n u) := List.ofFn (fun i : Fin u => B.edge (aux i))
def Board.raw (B : Board m n u) := B.stages (fun _ => false) ++ B.extras

theorem flat_run {V I : Type} [DecidableEq V] (s : V → V) (xs : List I) (f : I → List (V × V)) :
    run s (xs.flatMap f) = xs.foldl (fun state i => run state (f i)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [run_append,ih]

theorem run_stages (B : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reaches : (List.finRange m).foldl (B.choose use) id = (π : Fin n → Fin n)) :
    run id (B.stages use) = B.goal π (fun i => !(use i)) := by
  have rs (i : Fin m) : B.rows use i.succ = B.choose use (B.rows use i.castSucc) i := by
    funext j
    rw [rows_succ]
    cases h:use i <;> simp [Board.choose,Board.wireMap,h]
  have last : B.rows use (Fin.last m) = (π : Fin n → Fin n) :=
    (fold_steps (B.rows use) (B.choose use) rs).symm.trans reaches
  have stages := fold_steps (B.stageState π use) (fun s i => run s (B.stage i (use i)))
    (fun i => (prefix_stage B π use i).symm)
  simpa only [Board.stages,flat_run,prefix_zero,prefix_last _ _ _ last] using stages

def weigh {A : Type} (f : A → ℤ) (xs : List A) := (xs.map f).sum
@[simp] theorem weigh_append {A : Type} (f : A → ℤ) (xs ys : List A) :
    weigh f (xs++ys) = weigh f xs + weigh f ys := by simp [weigh]
@[simp] theorem weigh_cons {A : Type} (f : A → ℤ) (a : A) (xs : List A) :
    weigh f (a::xs) = f a + weigh f xs := rfl
@[simp] theorem weigh_nil {A : Type} (f : A → ℤ) : weigh f [] = 0 := rfl
theorem weigh_map {A C : Type} (f : A → ℤ) (g : C → A) (xs : List C) :
    weigh f (xs.map g) = weigh (f ∘ g) xs := by simp [weigh]
theorem weigh_ofFn {A : Type} {n : ℕ} (f : A → ℤ) (g : Fin n → A) :
    weigh f (List.ofFn g) = ∑ i, f (g i) := by simp [weigh,List.map_ofFn,List.sum_ofFn]
theorem weigh_flat {A C : Type} (f : A → ℤ) (g : C → List A) (xs : List C) :
    weigh f (xs.flatMap g) = weigh (fun c => weigh f (g c)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]
theorem weigh_finRange {n : ℕ} (f : Fin n → ℤ) : weigh f (List.finRange n)=∑ i, f i := by
  simp [weigh,←List.ofFn_eq_map,List.sum_ofFn]
theorem weight_count {A : Type} [DecidableEq A] (a : A) (xs : List A) :
    weigh (oneAt a) xs=(xs.count a : ℤ) := by
  induction xs with
  | nil => simp
  | cons b xs ih => by_cases h:b=a <;> simp [oneAt,ind,h,ih,add_comm]
theorem equal_inventory {A : Type} [DecidableEq A] {xs ys : List A}
    (h : ∀ f : A → ℤ, weigh f xs=weigh f ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  have eq := h (oneAt a)
  rw [weight_count,weight_count] at eq
  exact_mod_cast eq

theorem weigh_stage (B : Board m n u) (i : Fin m) (take : Bool) (f : Slot m n × Slot m n → ℤ) :
    weigh f (B.stage i take) = (∑ j, f (B.edge (link i j))) + f (B.edge (turn i)) +
      (f (B.edge (bridge i false)) + f (B.edge (bridge i true))) := by
  cases take <;> simp [Board.stage,Board.trunk,Board.switchEdge,Board.bridgeEdges,
    linksOf,matched,Board.edge,link,bridge,turn,weigh_map,weigh_finRange,Function.comp_def,up,down] <;> abel

theorem stage_inventory (B : Board m n u) (use : Fin m → Bool) :
    (B.stages use ++ B.extras).Perm (inventory B.edge) := by
  apply equal_inventory
  intro f
  rw [weigh_append,Board.stages,weigh_flat,weigh_finRange,Board.extras,weigh_ofFn]
  simp_rw [weigh_stage]
  have h : weigh f (inventory B.edge) = ∑ e, f (B.edge e) := by
    rw [inventory,weigh_ofFn]
    exact Equiv.sum_comp (Fintype.equivFin _).symm (fun i => f (B.edge i))
  rw [h,moveSum,Finset.sum_add_distrib,Finset.sum_add_distrib]

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network

abbrev Quad := Bool × Bool
def correctionEdges (take : Bool) : List (Quad × Quad) :=
  let a : Quad := (false,false)
  let b : Quad := (false,true)
  let c : Quad := (true,false)
  let d : Quad := (true,true)
  let e := (a,c)
  let f := (a,b)
  let g := (a,d)
  if take then [e,f,g,e,f,g] else [e,e,f,f,g,g]

theorem correction_perm (take : Bool) : (correctionEdges take).Perm (correctionEdges false) := by
  cases take <;> decide

theorem correction_action (take : Bool) (v : Quad) :
    run id (correctionEdges take) v = (v.1,v.2 ^^ take) := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> cases take <;> decide

variable {V W : Type} [DecidableEq V] [DecidableEq W]
def mapEdge (e : V ↪ W) (p : V × V) : W × W := (e p.1,e p.2)

theorem embed_swap (e : V ↪ W) (a b v : V) : Equiv.swap (e a) (e b) (e v) = e (Equiv.swap a b v) := by
  by_cases ha:v=a
  · subst v; simp
  by_cases hb:v=b
  · subst v; simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (e.injective h)) (fun h => hb (e.injective h)),
    Equiv.swap_apply_of_ne_of_ne ha hb]

theorem run_comp (s t : V → V) (xs : List (V × V)) : run (s ∘ t) xs = s ∘ run t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (step t a)

theorem run_embed (e : V ↪ W) (s : W → W) (xs : List (V × V)) (v : V) :
    run s (xs.map (mapEdge e)) (e v) = s (e (run id xs v)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,run_cons,ih,mapEdge,step,Function.comp_apply,embed_swap,Function.id_comp]
    have h := run_comp (Equiv.swap a b : V → V) id xs
    simpa only [Function.comp_id,Function.comp_apply] using
      congrArg (fun h : V → V => s (e (h v))) h.symm

omit [DecidableEq V] in
theorem run_outside (e : V ↪ W) (s : W → W) (xs : List (V × V)) (v : W)
    (out : ∀ i, v≠e i) : run s (xs.map (mapEdge e)) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨out p.1,out p.2⟩

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def sumSide (k : ℕ) : Bool × Fin k ≃ Fin k ⊕ Fin k where
  toFun p := if p.1 then Sum.inr p.2 else Sum.inl p.2
  invFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro (i|i) <;> rfl
def half (k : ℕ) : Bool × Fin k ≃ Fin (k+k) := (sumSide k).trans finSumFinEquiv

def copy (s : Bool) (i : Fin n) := half n (s,i)
@[simp] theorem copy_false (i : Fin n) : copy false i=Fin.castAdd n i := rfl
@[simp] theorem copy_true (i : Fin n) : copy true i=Fin.natAdd n i := rfl
@[simp] theorem copy_eq (s t : Bool) (i j : Fin n) : copy s i=copy t j ↔ s=t ∧ i=j := by
  change half _ (s,i)=half _ (t,j) ↔ _
  simp

def samePermutation (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+n)) :=
  (half n).symm.trans ((Equiv.prodCongr (Equiv.refl Bool) π).trans (half n))
theorem samePermutation_copy (π : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    samePermutation π (copy s i)=copy s (π i) := by simp [samePermutation,copy]
def pairedWire (a : Fin m → Fin n) (i : Fin (m+m)) : Fin (n+n) :=
  let p := (half m).symm i
  copy p.1 (a p.2)
theorem pairedWire_copy (a : Fin m → Fin n) (s : Bool) (i : Fin m) :
    pairedWire a (copy s i)=copy s (a i) := by simp [pairedWire,copy]
def pairClean (i : Fin m) (q : Quad) : Clean (m+m) := (copy q.1 i,q.2)
def pairSlot (n : ℕ) (i : Fin m) : Quad ↪ Slot (m+m) n where
  toFun q := Sum.inr (pairClean i q)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [pairClean,copy_eq] using h

def corrSix (j : Fin 6) : Quad × Quad := (correctionEdges false)[j.val]'(by decide +revert)
theorem corrSix_list : List.ofFn corrSix=correctionEdges false := by decide
def corrPair (v : Fin (m*6)) : Clean (m+m) × Clean (m+m) :=
  let p := finProdFinEquiv.symm v
  let e := corrSix p.2
  (pairClean p.1 e.1,pairClean p.1 e.2)

def Board.doubled (G : Board m n u) : Board (m+m) (n+n) (m*6) where
  a := pairedWire G.a
  b := pairedWire G.b
  distinct := by
    intro i h
    obtain ⟨⟨s,j⟩,rfl⟩ := (half m).surjective i
    change pairedWire G.a (copy s j)=pairedWire G.b (copy s j) at h
    rw [pairedWire_copy,pairedWire_copy,copy_eq] at h
    exact G.distinct j h.2
  correction := corrPair

def dupUse (use : Fin m → Bool) (i : Fin (m+m)) := use ((half m).symm i).2
theorem dupUse_copy (use : Fin m → Bool) (s : Bool) (i : Fin m) : dupUse use (copy s i)=use i := by
  simp [dupUse,copy]

theorem same_half (s : Bool) (a b j : Fin n) :
    Equiv.swap (copy s a) (copy s b) (copy s j) = copy s (Equiv.swap a b j) := by
  let emb : Fin n ↪ Fin (n+n) := ⟨copy s,fun _ _ h => (copy_eq _ _ _ _).mp h |>.2⟩
  exact embed_swap emb a b j

theorem other_half {s t : Bool} (ne : s≠t) (a b j : Fin n) :
    Equiv.swap (copy s a) (copy s b) (copy t j)=copy t j := by
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => ne ((copy_eq _ _ _ _).mp h).1.symm) (fun h => ne ((copy_eq _ _ _ _).mp h).1.symm)

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ} {W : Type}

theorem halves (k : ℕ) : List.finRange (k+k) =
    (List.finRange k).map (copy false) ++ (List.finRange k).map (copy true) := by
  calc
    _ = List.ofFn (id : Fin (k+k) → _) := by simp [List.ofFn_eq_map]
    _ = _ := by rw [List.ofFn_add]; simp only [List.ofFn_eq_map,id_eq]; rfl

theorem choose_same (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    (s : Bool) (i : Fin m) :
    G.doubled.choose use r (copy s i) ∘ copy s = G.choose (use ∘ copy s) (r ∘ copy s) i := by
  funext j
  change (if use (copy s i) then r ∘ Equiv.swap (pairedWire G.a (copy s i)) (pairedWire G.b (copy s i)) else r) (copy s j) = _
  rw [pairedWire_copy,pairedWire_copy]
  cases h:use (copy s i) <;> simp only [h,Board.choose,Function.comp_apply,Bool.false_eq_true,if_false,if_true,same_half]

theorem choose_other (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    {s t : Bool} (ne : s≠t) (i : Fin m) :
    G.doubled.choose use r (copy s i) ∘ copy t = r ∘ copy t := by
  funext j
  change (if use (copy s i) then r ∘ Equiv.swap (pairedWire G.a (copy s i)) (pairedWire G.b (copy s i)) else r) (copy t j) = _
  rw [pairedWire_copy,pairedWire_copy]
  cases use (copy s i) <;> simp only [Bool.false_eq_true,if_true,if_false,Function.comp_apply,other_half ne]

theorem block_same (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    (s : Bool) (xs : List (Fin m)) :
    ((xs.map (copy s)).foldl (G.doubled.choose use) r) ∘ copy s =
      xs.foldl (G.choose (use ∘ copy s)) (r ∘ copy s) := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.foldl_cons,ih,choose_same]

theorem block_other (G : Board m n u) (use : Fin (m+m) → Bool) (r : Fin (n+n) → W)
    {s t : Bool} (ne : s≠t) (xs : List (Fin m)) :
    ((xs.map (copy s)).foldl (G.doubled.choose use) r) ∘ copy t = r ∘ copy t := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.foldl_cons,ih,choose_other G use _ ne]

theorem block_action (G : Board m n u) (use : Fin (m+m) → Bool) (s : Bool) :
    (List.foldl (G.doubled.choose use) id (List.finRange (m+m))) ∘ copy s =
    copy s ∘ (List.foldl (G.choose (use ∘ copy s)) id (List.finRange m)) := by
  rw [halves,List.foldl_append]
  cases s
  · rw [block_other _ _ _ (by decide : true ≠ false),block_same]
    exact map_schedule G _ (copy false) id _
  · rw [block_same,block_other _ _ _ (by decide : false ≠ true)]
    exact map_schedule G _ (copy true) id _

theorem duplicates_reach (G : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool)
    (reach : (List.finRange m).foldl (G.choose use) id = (π : Fin n → Fin n)) :
    (List.finRange (m+m)).foldl (G.doubled.choose (dupUse use)) id = (samePermutation π : _ → _) := by
  funext j
  obtain ⟨⟨s,j⟩,rfl⟩ := (half n).surjective j
  change (List.finRange (m+m)).foldl (G.doubled.choose (dupUse use)) id (copy s j) = samePermutation π (copy s j)
  rw [samePermutation_copy]
  have h := congrFun (block_action G (dupUse use) s) j
  have ueq : dupUse use ∘ copy s = use := funext (dupUse_copy use s)
  rw [ueq,reach] at h
  exact h

theorem duplicates_reflect (G : Board m n u) (π : Equiv.Perm (Fin n))
    (h : G.doubled.optional (samePermutation π)) : G.optional π := by
  obtain ⟨use,e⟩ := h
  refine ⟨use ∘ copy false,?_⟩
  funext j
  have b := congrFun (block_action G use false) j
  rw [e] at b
  change samePermutation π (copy false j) = copy false (_) at b
  rw [samePermutation_copy] at b
  exact ((copy_eq _ _ _ _).mp b).2.symm

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Network
variable {m n u : ℕ}

def corrections (n : ℕ) (use : Fin m → Bool) (xs : List (Fin m)) :=
  xs.flatMap (fun i => (correctionEdges (!(use i))).map (mapEdge (pairSlot n i)))

theorem slot_group_inj {i j : Fin m} {p q : Quad} (h : pairSlot n i p=pairSlot n j q) : i=j := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change (Sum.inr (pairClean i (a,b)) : Slot _ n)=Sum.inr (pairClean j (c,d)) at h
  exact (copy_eq _ _ _ _ |>.mp (congrArg Prod.fst (Sum.inr.inj h))).2

theorem groups_fixed (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (xs : List (Fin m))
    (v : Slot (m+m) n) (outside : ∀ i ∈ xs, ∀ z, v≠pairSlot n i z) :
    run s (corrections n use xs) v=s v := by
  apply run_fixed
  intro p h
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨outside _ hi _,outside _ hi _⟩

theorem grouped_action (s : Slot (m+m) n → Slot (m+m) n) (use : Fin m → Bool) (i : Fin m) (q : Quad) :
    run s (corrections n use (List.finRange m)) (pairSlot n i q) =
      s (pairSlot n i (q.1,q.2 ^^ !(use i))) := by
  obtain ⟨ps,qs,eq⟩ := List.append_of_mem (List.mem_finRange i)
  have unique := List.nodup_finRange m
  rw [eq] at unique
  have pr := List.nodup_append.mp unique
  have pi : i∉ps := fun h => pr.2.2 _ h _ List.mem_cons_self rfl
  have qi : i∉qs := (List.nodup_cons.mp pr.2.1).1
  have fixed (xs : List (Fin m)) (h : i∉xs) (z : Quad) (state : Slot (m+m) n → Slot (m+m) n) :
      run state (corrections n use xs) (pairSlot n i z) = state (pairSlot n i z) :=
    groups_fixed _ _ _ _ fun j hj t e => h (slot_group_inj e ▸ hj)
  rw [eq]
  change run s ((ps++i::qs).flatMap _) _ = _
  rw [List.flatMap_append,List.flatMap_cons,run_append,run_append]
  change run _ (corrections n use qs) (pairSlot n i q)=_
  rw [fixed _ qi,run_embed,correction_action]
  exact fixed _ pi _ _

theorem corrections_legal (G : Board m n u) (use : Fin m → Bool) :
    (corrections (n+n) use (List.finRange m)).Perm G.doubled.extras := by
  apply equal_inventory
  intro f
  rw [corrections,weigh_flat,weigh_finRange,Board.extras,weigh_ofFn]
  have per (i : Fin m) : weigh f ((correctionEdges (!(use i))).map (mapEdge (pairSlot (n+n) i))) =
      ∑ j : Fin 6, f (mapEdge (pairSlot (n+n) i) (corrSix j)) := by
    rw [weigh_map]
    have e := ((correction_perm (!(use i))).map (f ∘ mapEdge (pairSlot (n+n) i))).sum_eq
    change weigh _ _ = weigh _ _ at e
    rw [e,←corrSix_list,weigh_ofFn]
    rfl
  simp_rw [per]
  let F (p : Fin m × Fin 6) := f (mapEdge (pairSlot (n+n) p.1) (corrSix p.2))
  change (∑ i, ∑ j, F (i,j)) = ∑ r : Fin (m*6), F (finProdFinEquiv.symm r)
  rw [←Fintype.sum_prod_type]
  exact (Equiv.sum_comp finProdFinEquiv.symm F).symm

theorem corrected (G : Board m n u) (π : Equiv.Perm (Fin n)) (use : Fin m → Bool) :
    run (G.doubled.goal (samePermutation π) (fun i => !(dupUse use i)))
      (corrections (n+n) use (List.finRange m)) = G.doubled.goal (samePermutation π) (fun _ => false) := by
  funext v
  rcases v with ⟨k,j⟩|⟨i,b⟩
  · rw [groups_fixed _ _ _ _ (fun _ _ _ => Sum.inl_ne_inr)]
    induction k using Fin.lastCases with
    | last => change G.doubled.goal _ _ (reg (Fin.last _) j)=G.doubled.goal _ _ (reg (Fin.last _) j); simp
    | cast k => change G.doubled.goal _ _ (reg k.castSucc j)=G.doubled.goal _ _ (reg k.castSucc j); simp
  obtain ⟨⟨t,i⟩,rfl⟩ := (half m).surjective i
  change run _ _ (pairSlot (n+n) i (t,b)) = G.doubled.goal _ _ (clean (copy t i) b)
  rw [grouped_action]
  change G.doubled.goal _ _ (clean (copy t i) (b ^^ !(use i))) = _
  simp only [goal_clean,dupUse_copy,Bool.xor_false,Bool.xor_assoc,Bool.xor_self]

/-- Doubling the optional source gives an unconditional exact reduction. Each
stage only needs a local correction on its two copies, with six compulsory swaps.
The target cleanup labels are fixed independently of a source witness. -/
theorem typed_reduction (G : Board m n u) (π : Equiv.Perm (Fin n)) :
    G.optional π ↔ ∃ xs, xs.Perm G.doubled.raw ∧
      run id xs = G.doubled.goal (samePermutation π) (fun _ => false) := by
  constructor
  · rintro ⟨use,reach⟩
    let active := G.doubled.stages (dupUse use)
    let cleanupWord := corrections (n+n) use (List.finRange m)
    refine ⟨active++cleanupWord,?_,?_⟩
    · exact ((List.Perm.refl active).append (corrections_legal G use)).trans
        ((stage_inventory G.doubled (dupUse use)).trans (stage_inventory G.doubled (fun _ => false)).symm)
    rw [run_append]
    change run (run id (G.doubled.stages (dupUse use))) _ = _
    rw [run_stages _ _ _ (duplicates_reach G π use reach)]
    exact corrected G π use
  · rintro ⟨xs,perm,fin⟩
    exact duplicates_reflect G π (extract_optional _ _ _ _ (perm.trans (stage_inventory _ _)) fin)

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Words
open OMA.S_mo_464686

def split : Word → Option (Word × Word)
  | false::xs => some ([],xs)
  | true::b::xs => (split xs).map (fun p => (b::p.1,p.2))
  | _ => none

theorem split_delimited (w rest : Word) : split (delimit w++rest)=some (w,rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change (split (delimit bs++rest)).map _ = _
    rw [ih]; rfl

def chunks (back : Word) : Word → Option (List Word)
  | [] => if back=[] then some [] else none
  | false::xs => (chunks [] xs).map (back.reverse::·)
  | true::b::xs => chunks (b::back) xs
  | [true] => none

theorem chunks_delimited (back w rest : Word) : chunks back (delimit w++rest) =
    (chunks [] rest).map ((back.reverse++w)::·) := by
  induction w generalizing back with
  | nil => simp [delimit,chunks]
  | cons b bs ih =>
    change chunks (b::back) (delimit bs++rest)=_
    rw [ih]
    simp [List.append_assoc]

def readIndices (w : Word) : Option (List ℕ) := (chunks [] w).map (List.map Computability.decodeNat)

theorem chunks_indices (ns : List ℕ) : chunks [] (ns.flatMap encodeIndex) =
    some (ns.map Computability.encodeNat) := by
  induction ns with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,encodeIndex,chunks_delimited,List.reverse_nil,List.nil_append,ih]
    rfl

theorem read_indices (ns : List ℕ) : readIndices (ns.flatMap encodeIndex) = some ns := by
  simp [readIndices,chunks_indices,List.map_map,Function.comp_def]

def pairs : List ℕ → Option (List (ℕ × ℕ))
  | [] => some []
  | a::b::xs => (pairs xs).map ((a,b)::·)
  | [_] => none

def ends (p : ℕ × ℕ) := [p.1,p.2]
theorem pairs_ends (ps : List (ℕ × ℕ)) : pairs (ps.flatMap ends)=some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; simp [ends,pairs,ih]

theorem pair_encoding (ps : List (ℕ × ℕ)) :
    ps.flatMap (fun s => encodeIndex s.1 ++ encodeIndex s.2) = (ps.flatMap ends).flatMap encodeIndex := by
  simp [List.flatMap_assoc,ends]

def read (w : Word) : Option (List ℕ × List (ℕ × ℕ)) := do
  let fields ← split w
  let target ← readIndices fields.1
  let xs ← readIndices fields.2
  let ps ← pairs xs
  return (target,ps)

theorem read_encode (t : List ℕ) (ps : List (ℕ × ℕ)) : read (encodeInstance t ps)=some (t,ps) := by
  simp [read,encodeInstance,encodeWords,split_delimited,pair_encoding,read_indices,pairs_ends]

theorem language_encode (t : List ℕ) (ps : List (ℕ × ℕ)) :
    swapLanguage (encodeInstance t ps) ↔ WellFormed t ps ∧ Reachable t ps := by
  constructor
  · rintro ⟨t',ps',eq,hw,hr⟩
    have h := congrArg read eq
    simp only [read_encode,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hw,hr⟩
  · exact fun h => ⟨t,ps,rfl,h⟩

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OMA.S_mo_464686
variable {V : Type} {N : ℕ}

def table (e : V ≃ Fin N) (s : V → V) := List.ofFn fun i => (e (s (e.symm i))).val
def pairCode (e : V ≃ Fin N) (p : V × V) : ℕ × ℕ := ((e p.1).val,(e p.2).val)

@[simp] theorem table_length (e : V ≃ Fin N) (s : V → V) : (table e s).length=N := by simp [table]
theorem table_inj (e : V ≃ Fin N) : Function.Injective (table e) := by
  intro s t h
  have eq := List.ofFn_injective h
  funext v
  have atv := congrFun eq (e v)
  apply e.injective
  apply Fin.ext
  simpa using atv
theorem table_id (e : V ≃ Fin N) : table e id=List.range N := by
  apply List.ext_getElem
  · simp
  intro k h g
  simp [table]
theorem table_at (e : V ≃ Fin N) (s : V → V) (v : V) :
    (table e s)[(e v).val]? = some (e (s v)).val := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp [table]

variable [DecidableEq V]
theorem table_step (e : V ≃ Fin N) (s : V → V) (a b : V) :
    applySwap (table e s) (pairCode e (a,b))=table e (step s (a,b)) := by
  simp only [applySwap,pairCode,table_at,Option.getD_some]
  apply List.ext_getElem
  · simp
  intro k h g
  have hk : k<N := by simpa using g
  let v := e.symm ⟨k,hk⟩
  have ev : (e v).val=k := by simp [v]
  have read (s : V → V) (h' : k<(table e s).length) : (table e s)[k] = (e (s v)).val := by simp [table,v]
  rw [List.getElem_set]
  by_cases vb:v=b
  · subst b
    simp [ev,read,step_right]
  have nb : (e b).val≠k := by
    intro eq
    exact vb (e.injective (Fin.ext (ev.trans eq.symm)))
  simp only [nb,ite_false]
  rw [List.getElem_set]
  by_cases va:v=a
  · subst a
    simp [ev,read,step_left]
  have na : (e a).val≠k := by
    intro eq
    exact va (e.injective (Fin.ext (ev.trans eq.symm)))
  simp [na,read,step_fixed s va vb]

theorem table_fold (e : V ≃ Fin N) (s : V → V) (ps : List (V × V)) :
    (ps.map (pairCode e)).foldl applySwap (table e s)=table e (run s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,List.foldl_cons,table_step,run_cons,ih]

omit [DecidableEq V] in
theorem table_valid (e : V ≃ Fin N) (s : V → V) (bij : Function.Bijective s) (ps : List (V × V)) :
    WellFormed (table e s) (ps.map (pairCode e)) := by
  classical
  let σ : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.ofBijective s bij).trans e)
  constructor
  · rw [table_length,←table_id e]
    have h := (σ.map_finRange_perm).map Fin.val
    simpa [table,List.ofFn_eq_map,List.map_map,Function.comp_def,σ] using h
  intro p hp
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨by simp [pairCode],by simp [pairCode]⟩

theorem compiled_iff (e : V ≃ Fin N) (s : V → V) (bij : Function.Bijective s) (ps : List (V × V)) :
    swapLanguage (encodeInstance (table e s) (ps.map (pairCode e))) ↔
      ∃ xs, xs.Perm ps ∧ run id xs=s := by
  rw [language_encode,and_iff_right (table_valid e s bij ps)]
  constructor
  · rintro ⟨order,perm,done_⟩
    have rel := congrFun (congrFun (List.eq_map_comp_perm (pairCode e)) order) ps
    obtain ⟨xs,rfl,p⟩ := rel.symm ▸ perm
    refine ⟨xs,p,table_inj e ?_⟩
    rwa [table_length,←table_id e,table_fold] at done_
  · rintro ⟨xs,p,eq⟩
    exact ⟨xs.map (pairCode e),p.map _,by rw [table_length,←table_id e,table_fold,eq]⟩

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Network
open OrderedSwaps.Words OMA.S_mo_464686
variable {m n u : ℕ}

def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i=1)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

abbrev size (m n : ℕ) := (m+1)*n + m*2
def number (m n : ℕ) : Slot m n ≃ Fin (size m n) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.prodCongr (Equiv.refl (Fin m)) boolIndex).trans finProdFinEquiv)).trans finSumFinEquiv

/-- This source retains the order of the supplied switches and may skip any occurrence. -/
def Board.sourceWord (G : Board m n u) (π : Equiv.Perm (Fin n)) :=
  encodeInstance (List.ofFn fun j => (π j).val) (List.ofFn fun i => ((G.a i).val,(G.b i).val))

def Board.emit (G : Board m n u) (π : Equiv.Perm (Fin n)) :=
  let e := number (m+m) (n+n)
  encodeInstance (table e (G.doubled.goal (samePermutation π) (fun _ => false)))
    (G.doubled.raw.map (pairCode e))

theorem encoded_reduction (G : Board m n u) (π : Equiv.Perm (Fin n)) :
    G.optional π ↔ swapLanguage (G.emit π) := by
  let D := G.doubled
  let target := D.goal (samePermutation π) (fun _ => false)
  have inv := goal_perm D (samePermutation π) (fun _ => false)
  have bij : Function.Bijective target := ⟨inv.1.injective,inv.2.surjective⟩
  exact (typed_reduction G π).trans (compiled_iff _ _ bij _).symm

end OrderedSwaps.Network
end

section
namespace OrderedSwaps.Words
open OMA.S_mo_464686 Network

structure Input where
  target : List ℕ
  moves : List (ℕ × ℕ)
  perm : target.Perm (List.range target.length)
  legal : ∀ p ∈ moves, p.1<target.length ∧ p.2<target.length ∧ p.1≠p.2

def Input.tgt (s : Input) : Equiv.Perm (Fin s.target.length) where
  toFun j := ⟨s.target.get j,List.mem_range.mp (s.perm.mem_iff.mp (List.get_mem ..))⟩
  invFun j := ⟨s.target.idxOf j.val,List.idxOf_lt_length_of_mem (s.perm.mem_iff.mpr (List.mem_range.mpr j.isLt))⟩
  left_inv := by
    intro j
    apply List.nodup_iff_injective_get.mp (s.perm.nodup_iff.mpr List.nodup_range)
    exact List.idxOf_get _
  right_inv := by intro j; exact Fin.ext (List.idxOf_get _)

def Input.board (s : Input) : Board s.moves.length s.target.length 0 where
  a i := ⟨(s.moves.get i).1,(s.legal _ (List.get_mem ..)).1⟩
  b i := ⟨(s.moves.get i).2,(s.legal _ (List.get_mem ..)).2.1⟩
  distinct i := fun h => (s.legal _ (List.get_mem s.moves i)).2.2 (congrArg Fin.val h)
  correction := Fin.elim0

def checkInput (t : List ℕ) (ps : List (ℕ × ℕ)) : Option Input :=
  if hp : t.Perm (List.range t.length) then
    if hl : ∀ p ∈ ps, p.1<t.length ∧ p.2<t.length ∧ p.1≠p.2 then some ⟨t,ps,hp,hl⟩ else none
  else none

def parseInput (x : Word) : Option Input := do
  let (t,ps) ← read x
  if encodeInstance t ps=x then checkInput t ps else none

theorem parse_valid (s : Input) : parseInput (encodeInstance s.target s.moves)=some s := by
  cases s with
  | mk t ps hp hl =>
    simp [parseInput,read_encode,checkInput,hp]
    exact fun a b h => hl (a,b) h

theorem parse_roundtrip (w : Word) (s : Input) (h : parseInput w=some s) :
    encodeInstance s.target s.moves=w := by
  unfold parseInput at h
  cases eq:read w with
  | none => simp [eq] at h
  | some p =>
    obtain ⟨t,ps⟩ := p
    rw [eq] at h
    change (if encodeInstance t ps=w then checkInput t ps else none) = some s at h
    split at h
    next e =>
      unfold checkInput at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h; exact e
    contradiction

/-- The fixed-order source language, with a binary target list and binary endpoints.
Every input word must be the canonical serialization of its parsed data. -/
def optionalLanguage (w : Word) : Prop :=
  ∃ s : Input, parseInput w=some s ∧ s.board.optional s.tgt

def compile (w : Word) : Word :=
  match parseInput w with
  | none => []
  | some s => s.board.emit s.tgt

theorem empty_reject : ¬swapLanguage [] := by
  rintro ⟨t,ps,eq,_⟩
  have r := congrArg read eq
  rw [read_encode] at r
  change (none : Option (List ℕ × List (ℕ × ℕ)))=some (t,ps) at r
  cases r

theorem compile_exact (w : Word) : optionalLanguage w ↔ swapLanguage (compile w) := by
  cases h : parseInput w with
  | none => simp [optionalLanguage,compile,h,empty_reject]
  | some s => simp [optionalLanguage,compile,h,encoded_reduction]

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OMA.S_mo_464686 Network
variable {I : Type} [DecidableEq I]

theorem filter_to_sublist {xs ys : List I} (h : ys.Sublist xs) (unique : xs.Nodup) :
    xs.filter (fun i => decide (i∈ys))=ys := by
  induction h with
  | slnil => rfl
  | @cons l r x sub ih =>
    have xr := (List.nodup_cons.mp unique).1
    have xl : x∉l := fun hh => xr (sub.subset hh)
    simpa [List.filter_cons,xl] using ih (List.nodup_cons.mp unique).2
  | @cons_cons l r x sub ih =>
    have xr := (List.nodup_cons.mp unique).1
    simp only [List.filter_cons,List.mem_cons_self,decide_true,ite_true,List.cons.injEq,true_and]
    calc
      _ = r.filter (fun i => decide (i∈l)) := by
        apply List.filter_congr
        intro y hy
        have ne : y≠x := fun eq => xr (eq ▸ hy)
        simp [ne]
      _ = _ := ih (List.nodup_cons.mp unique).2

def optionalReach (t : List ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ order : List (ℕ × ℕ), order.Sublist ps ∧ order.foldl applySwap (List.range t.length)=t

def source (w : Word) : Prop := ∃ t ps, w=encodeInstance t ps ∧ WellFormed t ps ∧
  (∀ p ∈ ps, p.1≠p.2) ∧ optionalReach t ps

theorem moves_eq (s : Input) :
    (List.finRange s.moves.length).map (fun i => ((s.board.a i).val,(s.board.b i).val)) = s.moves := by
  rw [←List.ofFn_eq_map]
  simp [Input.board]

theorem target_eq (s : Input) : table (Equiv.refl _) s.tgt=s.target := by
  simp [table,Input.tgt]

theorem optional_fold (s : Input) (use : Fin s.moves.length → Bool) (xs : List (Fin s.moves.length))
    (r : Fin s.target.length → Fin s.target.length) :
    (((xs.filter use).map fun i => ((s.board.a i).val,(s.board.b i).val)).foldl applySwap (table (Equiv.refl _) r))
      = table (Equiv.refl _) (xs.foldl (s.board.choose use) r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih =>
    cases cut:use i
    · simp [cut,Board.choose,ih]
    simp only [List.filter_cons,cut,if_true,List.map_cons,List.foldl_cons]
    change List.foldl applySwap (applySwap (table (Equiv.refl _) r) (pairCode (Equiv.refl _) (s.board.a i,s.board.b i))) _ = _
    rw [table_step,ih]
    simp [Board.choose,cut,step]

theorem source_typed (s : Input) : optionalReach s.target s.moves ↔ s.board.optional s.tgt := by
  constructor
  · rintro ⟨order,sub,fin⟩
    rw [←moves_eq s,List.sublist_map_iff] at sub
    obtain ⟨ys,sy,rfl⟩ := sub
    let use (i : Fin s.moves.length) := decide (i∈ys)
    have fil : (List.finRange s.moves.length).filter use=ys := filter_to_sublist sy (List.nodup_finRange _)
    refine ⟨use,table_inj (Equiv.refl _) ?_⟩
    rw [←optional_fold,fil,table_id,target_eq]
    exact fin
  · rintro ⟨use,reach⟩
    let js := (List.finRange s.moves.length).filter use
    refine ⟨js.map (fun i => ((s.board.a i).val,(s.board.b i).val)),?_,?_⟩
    · conv_rhs => rw [←moves_eq s]
      exact List.filter_sublist.map _
    rw [←table_id (Equiv.refl (Fin s.target.length))]
    exact (optional_fold _ _ _ _).trans (by rw [reach,target_eq])

theorem source_exact (w : Word) : source w ↔ optionalLanguage w := by
  constructor
  · rintro ⟨t,ps,rfl,⟨perm,legal⟩,ne,reach⟩
    let s : Input := ⟨t,ps,perm,fun p h => ⟨(legal p h).1,(legal p h).2,ne p h⟩⟩
    exact ⟨s,parse_valid s,(source_typed s).mp reach⟩
  · rintro ⟨s,h,reach⟩
    exact ⟨s.target,s.moves,(parse_roundtrip _ _ h).symm,⟨s.perm,fun p hp => ⟨(s.legal p hp).1,(s.legal p hp).2.1⟩⟩,
      fun p hp => (s.legal p hp).2.2,(source_typed s).mpr reach⟩

theorem arbitrary_word (w : Word) : source w ↔ swapLanguage (compile w) :=
  (source_exact w).trans (compile_exact w)

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

/-- An arithmetic specification of the two-copy graph, suitable for a streaming
binary compiler. Vertices are numbered row by row, then by cleanup pair. -/
def written (t : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let n := t.length
  let m := ps.length
  let w := n+n
  let k := m+m
  let gates := ps ++ ps.map (fun p => (n+p.1,n+p.2))
  let pin (i : ℕ) := gates[i]?.getD (0,0)
  let pos (i j : ℕ) := w*i+j
  let port (i b : ℕ) := pos (k+1) 0+2*i+b
  let old := (List.range k).flatMap fun i =>
    (List.range w).map fun j => if j=(pin i).1 then port i 0 else if j=(pin i).2 then port i 1 else pos (i+1) j
  let last := t ++ t.map (n+·)
  let parked := (List.range k).flatMap fun i => [pos (i+1) (pin i).1,pos (i+1) (pin i).2]
  let layers := (List.range k).flatMap fun i =>
    ((List.range w).map fun j => (pos i j,pos (i+1) j)) ++
    [(pos i (pin i).1,pos i (pin i).2),(pos i (pin i).1,port i 0),(pos i (pin i).2,port i 1)]
  let cleanup := (List.range m).flatMap fun i =>
    let x := port i 0
    let c := (x,port (m+i) 0)
    let b := (x,port i 1)
    let d := (x,port (m+i) 1)
    [c,c,b,b,d,d]
  (old ++ last ++ parked,layers ++ cleanup)

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open Network
variable {m n : ℕ} {A : Type}

theorem nat_order (n : ℕ) : (List.finRange n).map Fin.val=List.range n := by
  rw [←List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  intro k h g
  simp

theorem ordered_map (f : ℕ → A) (n : ℕ) :
    (List.range n).map f=(List.finRange n).map (fun i => f i.val) := by
  rw [←nat_order,List.map_map]
  rfl
theorem ordered_flat (f : ℕ → List A) (n : ℕ) :
    (List.range n).flatMap f=(List.finRange n).flatMap (fun i => f i.val) := by
  rw [←nat_order,List.flatMap_map]

theorem enumerated_grid (f : Fin (m*n) → A) :
    List.ofFn f=(List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => f (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_mul,List.flatMap_def]
  simp only [←List.ofFn_eq_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  congr 1
  apply Fin.ext
  simp [add_comm,mul_comm]

theorem reg_number (k : Fin (m+1)) (j : Fin n) :
    (number m n (reg k j)).val=n*k.val+j.val := by
  change j.val+n*k.val=n*k.val+j.val
  omega
theorem clean_number (i : Fin m) (b : Bool) :
    (number m n (clean i b)).val=(m+1)*n+2*i.val+b.toNat := by
  cases b
  · change (m+1)*n+(0+2*i.val)=(m+1)*n+2*i.val+0
    omega
  · change (m+1)*n+(1+2*i.val)=(m+1)*n+2*i.val+1
    omega

theorem enumerate_slots (f : Slot m n → A) :
    List.ofFn (f ∘ (number m n).symm) =
    (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => f (reg i.castSucc j))) ++
    (List.finRange n).map (fun j => f (reg (Fin.last m) j)) ++
    (List.finRange m).flatMap (fun i => [f (clean i false),f (clean i true)]) := by
  change List.ofFn (n:=(m+1)*n+m*2) _=_
  rw [List.ofFn_add,enumerated_grid,enumerated_grid]
  have left (i : Fin (m+1)) (j : Fin n) :
      (number m n).symm (Fin.castLE (Nat.le_add_right _ _) (finProdFinEquiv (i,j)))=reg i j :=
    (number m n).symm_apply_apply (reg i j)
  have right (i : Fin m) (j : Fin 2) :
      (number m n).symm (Fin.natAdd ((m+1)*n) (finProdFinEquiv (i,j)))=clean i (boolIndex.symm j) := by
    apply (number m n).injective
    simp only [Equiv.apply_symm_apply]
    change Fin.natAdd _ (finProdFinEquiv (i,j))=Fin.natAdd _ (finProdFinEquiv (i,boolIndex (boolIndex.symm j)))
    rw [Equiv.apply_symm_apply]
  simp only [Function.comp_apply,left,right,List.finRange_succ_last (n:=m),List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OrderedSwaps.Network
variable {k : ℕ} {A : Type}

theorem array_halves (f : Fin (k+k) → A) :
    List.ofFn f=List.ofFn (fun i => f (copy false i)) ++ List.ofFn (fun i => f (copy true i)) := by
  rw [List.ofFn_add]
  rfl

def gateList (s : Input) := s.moves ++ s.moves.map (fun p => (s.target.length+p.1,s.target.length+p.2))

theorem gate_array (s : Input) : List.ofFn (fun i =>
    ((s.board.doubled.a i).val,(s.board.doubled.b i).val))=gateList s := by
  rw [array_halves]
  change List.ofFn (fun i => ((pairedWire s.board.a (copy false i)).val,(pairedWire s.board.b (copy false i)).val)) ++
    List.ofFn (fun i => ((pairedWire s.board.a (copy true i)).val,(pairedWire s.board.b (copy true i)).val))=_
  simp_rw [pairedWire_copy]
  let shift (p : ℕ × ℕ) := (s.target.length+p.1,s.target.length+p.2)
  have base : List.ofFn (fun i => ((s.board.a i).val,(s.board.b i).val)) = s.moves := by
    rw [List.ofFn_eq_map,moves_eq s]
  change List.ofFn _ ++ List.ofFn (fun i => shift ((s.board.a i).val,(s.board.b i).val)) = s.moves ++ s.moves.map shift
  apply congrArg₂ List.append base
  exact (List.map_ofFn ..).symm.trans (congrArg (List.map shift) base)

theorem gate_at (s : Input) (i : Fin (s.moves.length+s.moves.length)) :
    ((gateList s)[i.val]?).getD (0,0)=((s.board.doubled.a i).val,(s.board.doubled.b i).val) := by
  rw [←gate_array s,List.getElem?_eq_getElem (by simp)]
  simp

theorem final_array (s : Input) :
    List.ofFn (fun j => ((samePermutation s.tgt) j).val) =
      s.target ++ s.target.map (s.target.length+·) := by
  rw [array_halves]
  simp_rw [samePermutation_copy]
  have base : List.ofFn (fun j => (s.tgt j).val)=s.target := by simp [Input.tgt]
  change List.ofFn (fun j => (s.tgt j).val) ++ List.ofFn (fun j => s.target.length+(s.tgt j).val) = _
  apply congrArg₂ List.append base
  exact (List.map_ofFn ..).symm.trans (congrArg (List.map (s.target.length+·)) base)

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

abbrev K (s : Input) := s.moves.length+s.moves.length
abbrev W (s : Input) := s.target.length+s.target.length
abbrev D (s : Input) := s.board.doubled
abbrev label (s : Input) := number (K s) (W s)
abbrev goal (s : Input) := (D s).goal (samePermutation s.tgt) (fun _ => false)
def pos (s : Input) (i j : ℕ) := W s*i+j
def port (s : Input) (i b : ℕ) := pos s (K s+1) 0+2*i+b
def pin (s : Input) (i : ℕ) := ((gateList s)[i]?).getD (0,0)
def oldAt (s : Input) (i j : ℕ) :=
  if j=(pin s i).1 then port s i 0 else if j=(pin s i).2 then port s i 1 else pos s (i+1) j

theorem reg_pos (s : Input) (k : Fin (K s+1)) (j : Fin (W s)) :
    ((label s) (reg k j)).val=pos s k.val j.val := reg_number k j
theorem clean_port (s : Input) (i : Fin (K s)) (b : Bool) :
    ((label s) (clean i b)).val=port s i.val b.toNat := by
  rw [clean_number]; simp [port,pos,Nat.mul_comm]
theorem p_at (s : Input) (i : Fin (K s)) : pin s i.val=(((D s).a i).val,((D s).b i).val) := gate_at s i

theorem old_slot (s : Input) (i : Fin (K s)) (j : Fin (W s)) :
    ((label s) (goal s (reg i.castSucc j))).val=oldAt s i.val j.val := by
  rw [goal,goal_early,oldAt,p_at]
  by_cases ha:j=(D s).a i
  · subst j; simp [clean_port]
  by_cases hb:j=(D s).b i
  · subst j; simp [ha,mt Fin.ext ha,clean_port]
  simp [ha,hb,mt Fin.ext ha,mt Fin.ext hb,reg_pos]
theorem last_slot (s : Input) (j : Fin (W s)) :
    ((label s) (goal s (reg (Fin.last _) j))).val=((samePermutation s.tgt) j).val := by
  rw [goal,goal_last,reg_pos]; simp [pos]
theorem parked_slot (s : Input) (i : Fin (K s)) (b : Bool) :
    ((label s) (goal s (clean i b))).val=pos s (i.val+1) (if b then (pin s i.val).2 else (pin s i.val).1) := by
  rw [goal,goal_clean,reg_pos,p_at]
  cases b <;> rfl

theorem numeric_target (s : Input) :
    table (label s) (goal s)=(written s.target s.moves).1 := by
  change List.ofFn ((fun v => ((label s) (goal s v)).val) ∘ (number (K s) (W s)).symm)=_
  rw [enumerate_slots]
  change _ =
    (List.range (K s)).flatMap (fun i => (List.range (W s)).map (oldAt s i)) ++
      (s.target++s.target.map (s.target.length+·)) ++
      (List.range (K s)).flatMap (fun i => [pos s (i+1) (pin s i).1,pos s (i+1) (pin s i).2])
  simp_rw [old_slot,last_slot,parked_slot]
  rw [←final_array s,List.ofFn_eq_map]
  simp only [ordered_flat,ordered_map,Bool.false_eq_true,if_false,if_true]

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

def layerMoves (s : Input) (i : ℕ) :=
  ((List.range (W s)).map (fun j => (pos s i j,pos s (i+1) j))) ++
    [(pos s i (pin s i).1,pos s i (pin s i).2),(pos s i (pin s i).1,port s i 0),(pos s i (pin s i).2,port s i 1)]
def cleanupMoves (s : Input) (i : ℕ) :=
  let x := port s i 0
  let c := (x,port s (s.moves.length+i) 0)
  let b := (x,port s i 1)
  let d := (x,port s (s.moves.length+i) 1)
  [c,c,b,b,d,d]

theorem stage_serialized (s : Input) (i : Fin (K s)) :
    ((D s).stage i false).map (pairCode (label s))=layerMoves s i.val := by
  simp [layerMoves,Board.stage,Board.trunk,Board.switchEdge,Board.bridgeEdges,linksOf,matched,
    up,down,Board.wire,List.map_map,Function.comp_def,pairCode,reg_pos,clean_port,p_at,ordered_map]

theorem corr_index (s : Input) (i : Fin s.moves.length) (j : Fin 6) :
    (D s).edge (aux (finProdFinEquiv (i,j))) = mapEdge (pairSlot (W s) i) (corrSix j) := by
  simp [D,Board.doubled,Board.edge,aux,corrPair,mapEdge,pairSlot]
  exact ⟨rfl,rfl⟩

theorem quad_num (s : Input) (i : Fin s.moves.length) (a b : Bool) :
    ((label s) (pairSlot (W s) i (a,b))).val = port s (if a then s.moves.length+i.val else i.val) b.toNat := by
  change ((label s) (clean (copy a i) b)).val=_
  rw [clean_port]
  cases a <;> rfl

theorem cleanup_serialized (s : Input) (i : Fin s.moves.length) :
    (List.finRange 6).map (fun j => pairCode (label s) (mapEdge (pairSlot (W s) i) (corrSix j)))=cleanupMoves s i.val := by
  rw [←List.ofFn_eq_map]
  let f := fun p => pairCode (label s) (mapEdge (pairSlot (W s) i) p)
  change List.ofFn (f ∘ corrSix)=_
  rw [←List.map_ofFn,corrSix_list]
  simp [f,correctionEdges,cleanupMoves,pairCode,mapEdge,quad_num]

theorem numeric_moves (s : Input) : (D s).raw.map (pairCode (label s))=(written s.target s.moves).2 := by
  rw [Board.raw,List.map_append,Board.stages,List.map_flatMap,Board.extras,List.map_ofFn,enumerated_grid]
  change _ = (List.range (K s)).flatMap (layerMoves s) ++ (List.range s.moves.length).flatMap (cleanupMoves s)
  simp only [Function.comp_apply,corr_index,stage_serialized,cleanup_serialized,ordered_flat]

end OrderedSwaps.Words
end

section
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

theorem emit_arithmetic (s : Input) :
    s.board.emit s.tgt=encodeInstance (written s.target s.moves).1 (written s.target s.moves).2 := by
  change encodeInstance (table (label s) (goal s)) ((D s).raw.map (pairCode (label s)))=_
  rw [numeric_target,numeric_moves]

theorem correct_writer (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps)
    (ne : ∀ p ∈ ps, p.1≠p.2) : optionalReach t ps ↔ swapLanguage (encodeInstance (written t ps).1 (written t ps).2) := by
  let s : Input := ⟨t,ps,valid.1,fun p hp => ⟨(valid.2 p hp).1,(valid.2 p hp).2,ne p hp⟩⟩
  have e := (source_typed s).trans (encoded_reduction s.board s.tgt)
  rw [emit_arithmetic s] at e
  exact e

theorem written_size (t : List ℕ) (ps : List (ℕ × ℕ)) :
    (written t ps).1.length=4*ps.length*t.length+2*t.length+4*ps.length ∧
    (written t ps).2.length=4*ps.length*t.length+12*ps.length := by
  simp [written,List.length_flatMap]
  constructor <;> ring

end OrderedSwaps.Words
end

theorem OMA.solution : OMA.R_mo_464686_R1.H4 := OrderedSwaps.Words.correct_writer
