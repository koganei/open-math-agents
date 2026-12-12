import FirstChoice
namespace OrderedSwaps.Table
open OMA.S_mo_464686 OrderedSwaps.Search
abbrev Cell := Option (Option (Fin 3))
abbrev Grid (n : ℕ) := Fin n → Fin n → Cell
def bits : Cell → Word
  | none => [false,false,false]
  | some none => [true,false,false]
  | some (some k) => [true,decide (k≠0),decide (k≠1)]
def payload (n : ℕ) (T : Grid n) := (List.finRange (n*n)).flatMap fun p =>
  let e : Fin n × Fin n := finProdFinEquiv.symm p
  bits (T e.1 e.2)
def encode (n : ℕ) (T : Grid n) := List.replicate n true ++ false::payload n T
def dimension (w : Word) := pick w.length (fun i => !(w.getD i false))
def value (w : Word) (a b s : ℕ) := w.getD (dimension w+1+3*(a*dimension w+b)+s) false
def pinNumber (w : Word) (a b : ℕ) :=
  if value w a b 1 then (if value w a b 2 then 3 else 2)
  else if value w a b 2 then 1 else 0

@[simp] theorem bits_size (c : Cell) : (bits c).length=3 := by rcases c with _|(_|k) <;> rfl

theorem right_get {A : Type} (a b : List A) (k : ℕ) (d : A) :
    (a++b).getD (a.length+k) d=b.getD k d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : a.length≤a.length+k),Nat.add_sub_cancel_left]

theorem dimension_eq (n : ℕ) (T : Grid n) : dimension (encode n T)=n := by
  apply pick_at
  · refine ⟨by simp [encode],?_⟩
    have sep : (List.replicate n true++false::payload n T).getD ((List.replicate n true).length+0) false=false := right_get _ _ 0 false
    have atEnd : (encode n T).getD n false=false := by simpa only [encode,List.length_replicate,Nat.add_zero] using sep
    rw [atEnd]; rfl
  · intro j hj eq
    have early : (encode n T).getD j false=true := by
      simp [encode,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj : j<(List.replicate n true).length),hj]
    have no := eq.2
    rw [early] at no
    contradiction

theorem chunk_at {A : Type} (f : A → Word) (width : ∀ a,(f a).length=3)
    (xs : List A) (j s : ℕ) (hj : j<xs.length) (hs : s<3) :
    (xs.flatMap f).getD (3*j+s) false=(f xs[j]).getD s false := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero => simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa only [width] using hs : s<(f a).length)]
    | succ j =>
      rw [List.flatMap_cons,show 3*(j+1)+s=(f a).length+(3*j+s) by rw [width]; omega,right_get]
      exact ih j (by simpa using hj)

theorem value_eq (n : ℕ) (T : Grid n) (a b : Fin n) (s : Fin 3) :
    value (encode n T) a.val b.val s.val=(bits (T a b)).getD s.val false := by
  rw [value,dimension_eq]
  let p := finProdFinEquiv (a,b)
  have index : p.val=a.val*n+b.val := by change b.val+n*a.val=_; ring
  have out : (encode n T).getD (n+1+3*(a.val*n+b.val)+s.val) false=(payload n T).getD (3*p.val+s.val) false := by
    unfold encode
    rw [show n+1+3*(a.val*n+b.val)+s.val=(List.replicate n true).length+(3*p.val+s.val+1) by simp [index]; omega,right_get]
    rfl
  rw [out]
  unfold payload
  rw [chunk_at _ (fun _ => bits_size _) _ p.val s.val (by simp) s.isLt]
  simp only [List.getElem_finRange]
  change (bits (T (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)).getD s.val false=_
  rw [show finProdFinEquiv.symm p=(a,b) from finProdFinEquiv.symm_apply_apply _]

theorem live_eq (n : ℕ) (T : Grid n) (a b : Fin n) :
    value (encode n T) a.val b.val 0=(T a b).isSome := by
  rw [show value _ _ _ 0=_ from value_eq n T a b 0]
  rcases T a b with _|(_|k) <;> rfl

def pinValue (c : Cell) := c.join.elim 0 (fun k => k.val+1)
theorem pin_eq (n : ℕ) (T : Grid n) (a b : Fin n) :
    pinNumber (encode n T) a.val b.val=pinValue (T a b) := by
  unfold pinNumber
  rw [show value _ _ _ 1=_ from value_eq n T a b 1,show value _ _ _ 2=_ from value_eq n T a b 2]
  rcases T a b with _|(_|k) <;> try rfl
  fin_cases k <;> rfl

end OrderedSwaps.Table

