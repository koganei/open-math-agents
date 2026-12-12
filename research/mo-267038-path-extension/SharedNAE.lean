import StrictCNF
import NativeGraph

namespace PathExtension.ThreeCNF.SharedNAE
open CLRS.Chapter34 (Literal Clause CNF CNFSym evalLitBool evalClause evalCNF CnfSatisfiable encCNF)
open ClauseRecords

structure Triple where
  a : Literal
  b : Literal
  c : Literal
deriving DecidableEq, Repr

def lits (t : Triple) : Clause := [t.a,t.b,t.c]
def triples (c : Clause) : List Triple :=
  match c with
  | [a] => [⟨a,a,a⟩]
  | [a,b] => [⟨a,b,b⟩]
  | [a,b,c] => [⟨a,b,c⟩]
  | _ => [⟨.pos 0,.pos 0,.pos 0⟩,⟨.neg 0,.neg 0,.neg 0⟩]

theorem triples_repair (c : Clause) : (triples c).map lits=repair c := by
  rcases c with _|⟨a,(_|⟨b,(_|⟨d,(_|⟨e,rest⟩)⟩)⟩)⟩ <;> rfl

def strictTriples (f : CNF) := f.flatMap triples

theorem triples_strict (f : CNF) : (strictTriples f).map lits=strict f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (triples c++strictTriples cs).map lits=repair c++strict cs
    rw [List.map_append,triples_repair,ih]

/-- Use odd variable numbers for original variables, and reserve zero for the reference bit. -/
def promote : Literal → Literal
  | .pos i => .pos (2*i+1)
  | .neg i => .neg (2*i+1)

def tag : Literal → ℕ
  | .pos i => 2*(i+3)
  | .neg i => 2*(i+3)+1

theorem tag_injective : Function.Injective tag := by
  intro x y h
  cases x <;> cases y <;> simp only [tag] at h <;> (congr 1; omega)

/-- For a fixed sum s, the pair number lies in the disjoint interval [s²,s²+s]. -/
def pair (a b : ℕ) := (a+b)^2+a

theorem pair_sum_le {a b c d : ℕ} (h : pair a b ≤ pair c d) : a+b≤c+d := by
  by_contra! hn
  have square : (c+d+1)^2 ≤ (a+b)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold pair at h
  nlinarith

theorem pair_injective {a b c d : ℕ} (h : pair a b=pair c d) : a=c ∧ b=d := by
  have sums := Nat.le_antisymm (pair_sum_le h.le) (pair_sum_le h.ge)
  unfold pair at h
  rw [sums] at h
  omega

def aux (x y : Literal) := 2*(pair (tag x) (tag y)+1)
theorem aux_injective {x y z w : Literal} (e : aux x y=aux z w) : x=z ∧ y=w := by
  unfold aux at e
  have h : pair (tag x) (tag y)=pair (tag z) (tag w) := by omega
  exact ⟨tag_injective (pair_injective h).1,tag_injective (pair_injective h).2⟩

def left (t : Triple) : Triple := ⟨promote t.a,promote t.b,.pos (aux t.a t.b)⟩
def right (t : Triple) : Triple := ⟨.neg (aux t.a t.b),promote t.c,.pos 0⟩
def split (t : Triple) := [left t,right t]
def convert (ts : List Triple) := ts.flatMap split

def evalNae (β : ℕ → Bool) (t : Triple) := PathExtension.Clause.nae
  (evalLitBool β t.a) (evalLitBool β t.b) (evalLitBool β t.c)=true

theorem all_split (ts : List Triple) (β : ℕ → Bool) :
    (∀ t∈convert ts,evalNae β t) ↔ ∀ t∈ts,evalNae β (left t) ∧ evalNae β (right t) := by
  induction ts with
  | nil => simp [convert]
  | cons t ts ih =>
    change (∀ u ∈ left t :: right t :: convert ts, evalNae β u) ↔ _
    simp only [List.forall_mem_cons,ih,and_assoc]

/-- With the reference set to false, the same first two literals can always share
the same auxiliary bit, even when the third literals disagree. -/
theorem shared_choice (a b c : Bool) (h : a=true ∨ b=true ∨ c=true) :
    PathExtension.Clause.nae a b (!(a||b))=true ∧
    PathExtension.Clause.nae (!(!(a||b))) c false=true := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

noncomputable def extension (σ : ℕ → Bool) (i : ℕ) : Bool := by
  classical
  exact if i=0 then false else if i%2=1 then σ (i/2) else
    decide (∃ x y, aux x y=i ∧ (!(evalLitBool σ x || evalLitBool σ y))=true)

theorem extension_orig (σ : ℕ → Bool) (i : ℕ) : extension σ (2*i+1)=σ i := by
  have hp : (2*i+1)%2=1 := by omega
  have hd : (2*i+1)/2=i := by omega
  simp [extension,hp,hd]

theorem extension_aux (σ : ℕ → Bool) (x y : Literal) :
    extension σ (aux x y)=(!(evalLitBool σ x || evalLitBool σ y)) := by
  classical
  have hn : aux x y≠0 := by unfold aux; omega
  have hp : aux x y%2≠1 := by unfold aux; omega
  simp only [extension,if_neg hn,if_neg hp]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨z,w,e,h⟩
    obtain ⟨rfl,rfl⟩ := aux_injective e
    exact h
  · intro h; exact ⟨x,y,rfl,h⟩

theorem extension_promote (σ : ℕ → Bool) (l : Literal) :
    evalLitBool (extension σ) (promote l)=evalLitBool σ l := by
  cases l <;> simp [evalLitBool,promote,extension_orig]

theorem normalize_promote (β : ℕ → Bool) (f : Bool) (l : Literal) :
    evalLitBool (fun i => decide (β (2*i+1)≠f)) l=true ↔ evalLitBool β (promote l)≠f := by
  cases l with
  | pos i => simp [evalLitBool,promote]
  | neg i => cases f <;> cases e : β (2*i+1) <;> simp [evalLitBool,promote,e]

theorem disj (σ : ℕ → Bool) (t : Triple) : evalClause σ (lits t) ↔
    evalLitBool σ t.a=true ∨ evalLitBool σ t.b=true ∨ evalLitBool σ t.c=true := by
  simp [evalClause,lits]

theorem convert_sat (ts : List Triple) :
    (∃ β,∀ t∈convert ts,evalNae β t) ↔ CnfSatisfiable (ts.map lits) := by
  constructor
  · rintro ⟨β,h⟩
    refine ⟨fun i => decide (β (2*i+1)≠β 0),?_⟩
    intro xs hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    apply (disj _ _).mpr
    simp only [normalize_promote]
    exact (Formula.ref_normalize _ _ _ _).mp ⟨β (aux t.a t.b),(all_split ts β).mp h t ht⟩
  · rintro ⟨σ,h⟩
    refine ⟨extension σ,(all_split _ _).mpr (fun t ht => ?_)⟩
    have v := shared_choice _ _ _ ((disj _ _).mp (h _ (List.mem_map_of_mem ht)))
    have atZero : extension σ 0=false := by simp [extension]
    change PathExtension.Clause.nae (evalLitBool _ (promote t.a)) (evalLitBool _ (promote t.b)) (extension σ (aux t.a t.b))=true ∧
      PathExtension.Clause.nae (!(extension σ (aux t.a t.b))) (evalLitBool _ (promote t.c)) (extension σ 0)=true
    simpa only [extension_promote,extension_aux,atZero] using v

def encode (ts : List Triple) := encCNF (ts.map lits)

theorem encode_injective : Function.Injective encode := by
  intro xs ys eq
  have mapped : xs.map lits=ys.map lits := by
    simpa only [encode,CLRS.Chapter34.decodeCNF_encCNF] using congrArg CLRS.Chapter34.decodeCNF eq
  have inj : Function.Injective lits := by
    intro x y e
    cases x; cases y; simpa [lits] using e
  exact inj.list_map mapped

def language : Set (List CNFSym) := {w | ∃ ts, encode ts=w ∧ ∃ β,∀ t∈ts,evalNae β t}

theorem convert_exact (xs : List CNFSym) :
    encode (convert (strictTriples (CLRS.Chapter34.decodeCNF xs)))∈language ↔ xs∈CLRS.Chapter34.ThreeCNFSat := by
  let ts := strictTriples (CLRS.Chapter34.decodeCNF xs)
  constructor
  · rintro ⟨other,e,h⟩
    have eq := encode_injective e
    rw [eq] at h
    have yes := (convert_sat _).mp h
    rw [triples_strict] at yes
    exact (strict_sat _).mp yes
  · intro hx
    refine ⟨convert ts,rfl,(convert_sat _).mpr ?_⟩
    change CnfSatisfiable ((strictTriples _).map lits)
    rw [triples_strict]
    exact (strict_sat _).mpr hx

end PathExtension.ThreeCNF.SharedNAE

