import Pipeline
namespace PathExtension.Pipeline
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (wire : B m ≃ A n)

theorem read_left (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m false) none x b y)=
    some (middle m n (carry m false x.head?) x.head? x.tail b y) := by
  apply congrArg some
  change (⟨_,_,_⟩ : (machine m n wire).Cfg)=_
  apply PathExtension.Frame.cfg_ext
  · change some (outerLabel m n (carry m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_left (z : B m) (x b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false (some z)) (some z) x b y)=
    some (middle m n (take m false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem finish_left (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m false none) none [] b y)=
    some (middle m n (take m true) none [] b y) := rfl

theorem read_buffer (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (take m true) none [] b y)=
    some (middle m n (carry m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · rfl
  · rfl
  · cases t; rfl

theorem put_right (z : B m) (b : List (B m)) (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true (some z)) (some z) [] b y)=
    some (middle m n (take m true) none [] b (wire z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Unit (Token m) _ _ _) (.inr (.inl n.k₀)) (wire z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem begin_right (y : List (A n)) :
    (machine m n wire).step (middle m n (carry m true none) none [] [] y)=
    some ((rightFrame m n).lift (initList n y)) := by
  rw [←before_right]
  unfold middle
  rw [only_empty]
  rfl

def rewind (x b : List (B m)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m false) none x b [])
      (some (middle m n (take m true) none [] (x.reverse++b) [])) (2*x.length+2) := by
  induction x generalizing b with
  | nil => exact PairMachine.prepend (read_left m n wire [] b []) (PairMachine.oneStep (finish_left m n wire b []))
  | cons z x ih =>
    have t := PairMachine.prepend (read_left m n wire (z::x) b [])
      (PairMachine.prepend (stash_left m n wire z x b []) (ih (z::b)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

def reload (b : List (B m)) (y : List (A n)) :
    EvalsToInTime (machine m n wire).step (middle m n (take m true) none [] b y)
      (some ((rightFrame m n).lift (initList n (b.reverse.map wire++y)))) (2*b.length+2) := by
  induction b generalizing y with
  | nil => exact PairMachine.prepend (read_buffer m n wire [] y) (PairMachine.oneStep (begin_right m n wire y))
  | cons z b ih =>
    have t := PairMachine.prepend (read_buffer m n wire (z::b) y)
      (PairMachine.prepend (put_right m n wire z b y) (ih (wire z::y)))
    simpa [FinTM2.Cfg,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ,Nat.add_assoc] using t

end PathExtension.Pipeline

