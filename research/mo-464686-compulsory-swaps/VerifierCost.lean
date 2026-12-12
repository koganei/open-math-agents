import Acceptance
namespace OrderedSwaps.Verify
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost OrderedSwaps.Frames
open PaperLib.Computability (polyTime_list_append polyTime_list_replicate)

abbrev dataCode := encodeProdList (id : Word → Word) (id : Word → Word)
abbrev InputM {D A : Type} (e : D → List A) (x : D → Data) := ComputableInPolyTime e dataCode x
def readP (guess : Bool) (x : Data) := if guess then guessed x else given x
def side (b : Bool) (p : Pair) := if b then p.2 else p.1
variable {D A : Type} [Finite A] {e : D → List A} {x : D → Data} {i a b : D → ℕ}

theorem sizeM (X : InputM e x) : U e (fun d => size (x d)) := wiresM (X.comp qfst)
theorem countMachine (X : InputM e x) : U e (fun d => count (x d)) := stagesM (X.comp qfst)
theorem wantM (X : InputM e x) (I : U e i) : U e (fun d => want (x d) (i d)) := labelM (X.comp qfst) I

theorem readM (X : InputM e x) (I : U e i) (guess bit : Bool) :
    U e (fun d => side bit (readP guess (x d) (i d))) := by
  cases guess
  · cases bit
    · exact endpointM (X.comp qfst) I (qconst 0)
    · exact endpointM (X.comp qfst) I (qconst 1)
  · cases bit
    · exact bounded_reader (readField (X.comp qsnd) (qadd (qmul (qconst 2) I) (qconst 0))) (sizeM X)
    · exact bounded_reader (readField (X.comp qsnd) (qadd (qmul (qconst 2) I) (qconst 1))) (sizeM X)

theorem safeM (X : InputM e x) (guess : Bool) :
    B e (fun d => safe (size (x d)) (count (x d)) (readP guess (x d))) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let n := sizeM outer
  exact (countMachine X).forall_lt ((qlt (readM outer qsnd guess false) n).and (qlt (readM outer qsnd guess true) n))

theorem freqM (X : InputM e x) (A₁ : U e a) (B₁ : U e b) (guess : Bool) :
    U e (fun d => freq (count (x d)) (readP guess (x d)) (a d) (b d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let test := (qeq (readM outer qsnd guess false) (qfst.comp A₁)).and (qeq (readM outer qsnd guess true) (qfst.comp B₁))
  exact (countMachine X).count_lt test

theorem countsM (X : InputM e x) : B e (fun d => counts (x d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let inner := (qfst (eb:=unaryUnit)).comp outer
  let a := (qfst (eb:=unaryUnit)).comp (qsnd (ea:=e) (eb:=unaryUnit))
  let b := qsnd (ea:=withIndex e) (eb:=unaryUnit)
  exact (sizeM X).forall_lt ((sizeM outer).forall_lt (qeq (freqM inner a b false) (freqM inner a b true)))

theorem bounded_le (n : ℕ) (w : Word) : bounded n w≤n := by
  exact (List.length_filter_le _ _).trans List.length_range.le

theorem guess_le (x : Data) (i : ℕ) : (guessed x i).1 ≤ size x ∧ (guessed x i).2 ≤ size x :=
  ⟨bounded_le _ _,bounded_le _ _⟩
theorem cell_le (x : Data) (i k : ℕ) : iterate (guessed x) i k ≤ i+size x := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    obtain ⟨a,b⟩ := guess_le x k
    unfold iterate cross
    split <;> first | omega | split <;> omega

theorem simulateM (X : InputM e x) (I : U e i) :
    U e (fun d => iterate (guessed (x d)) (i d) (count (x d))) := by
  let init := fun d => List.replicate (i d) true
  let step := fun p : (D × ℕ) × Word => List.replicate (cross (guessed (x p.1.1) p.1.2) p.2.length) true
  have inv (d : D) (k : ℕ) : iterUnary step init d k=List.replicate (iterate (guessed (x d)) (i d) k) true := by
    induction k with
    | zero => rfl
    | succ k ih => simp [step,ih,iterate]
  let enc := encodeProdList (withIndex e) (id : Word → Word)
  let outer := (qfst (eb:=id (α:=Word))).comp ((qfst (eb:=unaryUnit)).comp X)
  let k := (qfst (eb:=id (α:=Word))).comp (qsnd (ea:=e) (eb:=unaryUnit))
  let curr := sizeOfWord (qsnd (ea:=withIndex e) (eb:=id (α:=Word)))
  let a := readM outer k true false
  let b := readM outer k true true
  let next := (qeq curr a).ite b ((qeq curr b).ite a curr)
  have run : Bin enc step := (polyTime_list_replicate next (qconst true)).of_eq (fun p => by simp [step,cross,readP,side])
  obtain ⟨p,hp⟩ := (qadd I (sizeM X)).exists_output_length_poly
  have whole := (countMachine X).iterate_unary (init:=init) (polyTime_list_replicate I (qconst true)) run p (fun d k _ => by
    rw [inv,List.length_replicate]; exact (cell_le _ _ _).trans (by simpa using hp d))
  exact (sizeOfWord whole).of_eq (fun d => by simp [inv])

theorem achievesM (X : InputM e x) : B e (fun d => achieves (x d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  exact (sizeM X).forall_lt (qeq (simulateM outer qsnd) (wantM outer qsnd))

end OrderedSwaps.Verify

