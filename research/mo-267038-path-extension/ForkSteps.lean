import Fork
namespace PathExtension.Fork
open Turing TM2 StateTransition Records
variable (m n : FinTM2) [Fintype (B m)] (input : A m ≃ A n) (output : B m ≃ B n)

theorem read_input (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false false) none x b y)=
    some (inputCfg m n (cin m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cin m false ((onlyStack m m.k₀ x) m.k₀).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,((onlyStack m m.k₀ x) m.k₀).head?,none)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₀) (((onlyStack m m.k₀ x) m.k₀).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_input (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m false (some z)) (some z) x b y)=
    some (inputCfg m n (take m false false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_input (b : List (A m)) :
    (machine m n input output).step (inputCfg m n (cin m false none) none [] b [])=
    some (inputCfg m n (take m false true) none [] b []) := rfl

theorem read_dup (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (take m false true) none x b y)=
    some (inputCfg m n (cin m true b.head?) b.head? x b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem duplicate (z : A m) (x b : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true (some z)) (some z) x b y)=
    some (inputCfg m n (take m false true) none (z::x) b (input z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  let s := Twin.store m n Bool (Token m) (onlyStack m m.k₀ x) (onlyStack n n.k₀ y) (buffers m b [])
  let t := Function.update s (.inl m.k₀) (z::(onlyStack m m.k₀ x) m.k₀)
  change Function.update t (.inr (.inl n.k₀)) (input z::t (.inr (.inl n.k₀))) k=_
  unfold t s
  rw [only_at,Twin.updateL]
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₀)) (input z::(onlyStack n n.k₀ y) n.k₀) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem,Function.update_idem]
  rfl

theorem begin_left (x : List (A m)) (y : List (A n)) :
    (machine m n input output).step (inputCfg m n (cin m true none) none x [] y)=
    some ((leftFrame m n y).lift (initList m x)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  change onlyStack m m.k₀ x k=(initList m x).stk k
  rw [init_store]

theorem read_output (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true false) none x b y)=
    some (outputCfg m n (cout m false x.head?) x.head? x.tail b y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext
  · change some (label m n (cout m false ((onlyStack m m.k₁ x) m.k₁).head?))=_
    rw [only_at]; rfl
  · change (m.initialState,n.initialState,none,((onlyStack m m.k₁ x) m.k₁).head?)=_
    rw [only_at]; rfl
  · intro k
    change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inl m.k₁) (((onlyStack m m.k₁ x) m.k₁).tail) k=_
    rw [only_at,Twin.updateL]
    unfold onlyStack
    rw [Function.update_idem]
    rfl

theorem stash_output (z : B m) (x b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false (some z)) (some z) x b y)=
    some (outputCfg m n (take m true false) none x (z::b) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem flip_output (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m false none) none [] b y)=
    some (outputCfg m n (take m true true) none [] b y) := rfl

theorem read_join (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (take m true true) none [] b y)=
    some (outputCfg m n (cout m true b.head?) b.head? [] b.tail y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t)) <;> try rfl
  cases t <;> rfl

theorem prepend_output (z : B m) (b : List (B m)) (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true (some z)) (some z) [] b y)=
    some (outputCfg m n (take m true true) none [] b (output z::y)) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  intro k
  change Function.update (Twin.store m n Bool (Token m) _ _ _) (.inr (.inl n.k₁)) (output z::(onlyStack n n.k₁ y) n.k₁) k=_
  rw [only_at,Twin.updateR]
  unfold onlyStack
  rw [Function.update_idem]
  rfl

theorem finished (y : List (B n)) :
    (machine m n input output).step (outputCfg m n (cout m true none) none [] [] y)=some (haltList (machine m n input output) y) := by
  apply congrArg some; apply PathExtension.Frame.cfg_ext <;> try rfl
  rintro (k|(j|t))
  · change onlyStack m m.k₁ [] k=[]
    rw [only_empty]; rfl
  · by_cases h : j=n.k₁
    · subst j; simp [haltList,only_at,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
    · simp [haltList,h,onlyStack,emptyInner,Twin.store,TM2.stepAux,outer,program,Twin.program,label,cout]
  · cases t <;> rfl

end PathExtension.Fork

