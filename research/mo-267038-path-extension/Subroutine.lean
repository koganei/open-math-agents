import RecordPoly
namespace PathExtension.Subroutine
open Turing TM2 StateTransition
variable {K L V : Type} {Γ : K → Type} [DecidableEq K]

/-- A caller designates private stack names, labels, and a control-state field for a callee. -/
structure Link (m : FinTM2) (Γ : K → Type) (L V : Type) where
  key : m.K → K
  symbol : (j : m.K) → m.Γ j ≃ Γ (key j)
  entry : m.Λ → L
  resume : L
  read : V → m.σ
  set : V → m.σ → V

variable {m : FinTM2} (a : Link m Γ L V)

def compile : TM2.Stmt m.Γ m.Λ m.σ → TM2.Stmt Γ L V
  | .push j f q => .push (a.key j) (fun s => a.symbol j (f (a.read s))) (compile q)
  | .peek j f q => .peek (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .pop j f q => .pop (a.key j) (fun s v => a.set s (f (a.read s) (v.map (a.symbol j).symm))) (compile q)
  | .load f q => .load (fun s => a.set s (f (a.read s))) (compile q)
  | .branch f p q => .branch (fun s => f (a.read s)) (compile p) (compile q)
  | .goto f => .goto (fun s => a.entry (f (a.read s)))
  | .halt => .goto (fun _ => a.resume)

/-- The inactive stacks and control fields may have arbitrary, fixed contents. -/
structure Frame (a : Link m Γ L V) where
  mem : m.σ → V
  stack : (∀ j,List (m.Γ j)) → ∀ k,List (Γ k)
  read_mem : ∀ v,a.read (mem v)=v
  set_mem : ∀ v w,a.set (mem v) w=mem w
  at_key : ∀ s j,stack s (a.key j)=(s j).map (a.symbol j)
  update : ∀ s j w,Function.update (stack s) (a.key j) (w.map (a.symbol j))=stack (Function.update s j w)

namespace Frame

variable {a} (F : Frame a)

def lift (c : m.Cfg) : TM2.Cfg Γ L V :=
  ⟨some (c.l.elim a.resume a.entry),F.mem c.var,F.stack c.stk⟩

theorem head (s : ∀ j,List (m.Γ j)) (j : m.K) :
    ((F.stack s (a.key j)).head?).map (a.symbol j).symm=(s j).head? := by
  rw [F.at_key]
  cases s j <;> simp

theorem stepAux (q : TM2.Stmt m.Γ m.Λ m.σ) (v : m.σ) (s : ∀ j,List (m.Γ j)) :
    TM2.stepAux (compile a q) (F.mem v) (F.stack s)=F.lift (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    change TM2.stepAux _ _ (Function.update (F.stack s) (a.key k) (_::F.stack s (a.key k)))=_
    simp only [F.read_mem,F.at_key]
    rw [←List.map_cons,F.update]
    exact ih _ _
  | pop k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) (Function.update (F.stack s) (a.key k) (F.stack s (a.key k)).tail)=_
    have t : ((s k).map (a.symbol k)).tail=(s k).tail.map (a.symbol k) := by cases s k <;> rfl
    rw [F.read_mem,F.head,F.set_mem,F.at_key,t,F.update]
    exact ih _ _
  | peek k f q ih =>
    change TM2.stepAux _ (a.set _ (f _ _)) _=_
    rw [F.read_mem,F.head,F.set_mem]
    exact ih _ _
  | load f q ih =>
    change TM2.stepAux _ (a.set _ (f _)) _=_
    rw [F.read_mem,F.set_mem]
    exact ih _ _
  | branch f p q ip iq =>
    cases b : f v <;> simp only [compile,TM2.stepAux,F.read_mem,b,cond_false,cond_true]
    · exact iq _ _
    · exact ip _ _
  | goto f => simp [compile,TM2.stepAux,lift,F.read_mem]
  | halt => rfl

theorem step (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    (c d : m.Cfg) (h : m.step c=some d) : TM2.step prog (F.lift c)=some (F.lift d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (m.m l) v s)=some d at h
    cases h
    change some (TM2.stepAux (prog (a.entry l)) (F.mem v) (F.stack s))=_
    rw [hprog]
    exact congrArg some (F.stepAux (m.m l) v s)

def invoke (prog : L → TM2.Stmt Γ L V) (hprog : ∀ l,prog (a.entry l)=compile a (m.m l))
    {c d : m.Cfg} {t : ℕ} (h : EvalsToInTime m.step c (some d) t) :
    EvalsToInTime (TM2.step prog) (F.lift c) (some (F.lift d)) t :=
  Records.liftRun F.lift (F.step prog hprog) h

end Frame
end PathExtension.Subroutine

