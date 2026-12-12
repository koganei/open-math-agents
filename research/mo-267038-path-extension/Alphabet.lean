import OMAStatements.S_mo_267038

/-! Restrict the working alphabets of a Mathlib TM2 to the finitely many symbols it can
push. Retain all input and output letters so the alphabet equivalences are preserved. -/
namespace PathExtension.FiniteAlphabet
open Turing TM2 StateTransition
noncomputable section
open scoped Classical

section Instructions
variable {K Λ σ : Type} {Γ : K → Type} [Fintype σ]

/-- Every symbol a syntactic push instruction could write at any control state. -/
def writes : Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f q => Finset.univ.image (fun v => ⟨k,f v⟩) ∪ writes q
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => writes q ∪ writes r
  | .goto _ | .halt => ∅

variable (P : Finset (Sigma Γ))
abbrev Letter (k : K) := { x : Γ k // (⟨k,x⟩ : Sigma Γ) ∈ P }

instance letterFinite (k : K) : Finite (Letter P k) :=
  Finite.of_injective (fun x : Letter P k => (⟨⟨k,x.1⟩,x.2⟩ : P)) (by
    intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h))

def restrict : (q : Stmt Γ Λ σ) → writes q ⊆ P → Stmt (Letter P) Λ σ
  | .push k f q,h => .push k
      (fun v => ⟨f v,h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))⟩)
      (restrict q (Finset.Subset.trans Finset.subset_union_right h))
  | .peek k f q,h => .peek k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .pop k f q,h => .pop k (fun v x => f v (x.map Subtype.val)) (restrict q h)
  | .load f q,h => .load f (restrict q h)
  | .branch f q r,h => .branch f (restrict q (Finset.Subset.trans Finset.subset_union_left h))
      (restrict r (Finset.Subset.trans Finset.subset_union_right h))
  | .goto f,_ => .goto f
  | .halt,_ => .halt

def eraseStacks (s : ∀ k, List (Letter P k)) (k : K) : List (Γ k) := (s k).map Subtype.val

def erase (c : TM2.Cfg (Letter P) Λ σ) : TM2.Cfg Γ Λ σ := ⟨c.l,c.var,eraseStacks P c.stk⟩

omit [Fintype σ] in
theorem erase_injective : Function.Injective (erase (Λ := Λ) (σ := σ) P) := by
  intro a b e
  cases a with | mk al av a =>
    cases b with | mk bl bv b =>
      obtain ⟨rfl,rfl,h⟩ := TM2.Cfg.mk.inj e
      congr
      funext k
      exact (List.map_injective_iff.mpr Subtype.val_injective) (congrFun h k)

variable [DecidableEq K]

theorem erase_update (s : ∀ k, List (Letter P k)) (j : K) (t : List (Letter P j)) :
    eraseStacks P (Function.update s j t) = Function.update (eraseStacks P s) j (t.map Subtype.val) := by
  funext k
  by_cases h : k=j
  · subst k; simp [eraseStacks]
  · simp [eraseStacks, Function.update_of_ne h]

theorem restrict_step (q : Stmt Γ Λ σ) (h : writes q ⊆ P) (v : σ) (s : ∀ k, List (Letter P k)) :
    erase P (TM2.stepAux (restrict P q h) v s) = TM2.stepAux q v (eraseStacks P s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [restrict,TM2.stepAux,ih,erase_update,List.map_cons]
    rfl
  | peek k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h]
    cases e : s k <;> simp [eraseStacks,e]
  | pop k f q ih =>
    simp only [restrict,TM2.stepAux]
    rw [ih h,erase_update]
    cases e : s k <;> simp [eraseStacks,e]
  | load f q ih => exact ih _ _ _
  | branch f q r iq ir =>
    cases hfv : f v <;> simp [restrict,TM2.stepAux,hfv,iq,ir]
  | goto f => rfl
  | halt => rfl
end Instructions

section Bundle
variable (tm : FinTM2) [outFin : Fintype (tm.Γ tm.k₁)]
local instance stateFintype (t : FinTM2) : Fintype t.σ := t.σFin
local instance labelFintype (t : FinTM2) : Fintype t.Λ := t.ΛFin
local instance inputFintype (t : FinTM2) : Fintype (t.Γ t.k₀) := t.Γk₀Fin

def palette : Finset (Sigma tm.Γ) :=
  (Finset.univ.biUnion fun l => writes (tm.m l)) ∪
    Finset.univ.image (fun x : tm.Γ tm.k₀ => ⟨tm.k₀,x⟩) ∪
    Finset.univ.image (fun y : tm.Γ tm.k₁ => ⟨tm.k₁,y⟩)

theorem writes_sub (l : tm.Λ) : writes (tm.m l) ⊆ palette tm := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hx⟩))

theorem input_mem (x : tm.Γ tm.k₀) : (⟨tm.k₀,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))

theorem output_mem (x : tm.Γ tm.k₁) : (⟨tm.k₁,x⟩ : Sigma tm.Γ) ∈ palette tm :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

def compact : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := Letter (palette tm)
  Γk₀Fin := Fintype.ofFinite _
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  m l := restrict (palette tm) (tm.m l) (writes_sub tm l)

def inputEquiv : (compact tm).Γ (compact tm).k₀ ≃ tm.Γ tm.k₀ where
  toFun := Subtype.val
  invFun x := ⟨x,input_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outputEquiv : (compact tm).Γ (compact tm).k₁ ≃ tm.Γ tm.k₁ where
  toFun := Subtype.val
  invFun x := ⟨x,output_mem tm x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def forget (c : (compact tm).Cfg) : tm.Cfg := erase (palette tm) c

theorem forget_step (c : (compact tm).Cfg) :
    ((compact tm).step c).map (forget tm) = tm.step (forget tm c) := by
  obtain ⟨_|l,v,s⟩ := c
  · rfl
  · exact congrArg some (restrict_step (palette tm) _ _ v s)

theorem initList_same (t : FinTM2) (xs : List (t.Γ t.k₀)) : (initList t xs).stk t.k₀ = xs := by
  unfold initList
  dsimp only
  rw [dif_pos (rfl : t.k₀=t.k₀)]
  rfl

theorem haltList_same (t : FinTM2) (xs : List (t.Γ t.k₁)) : (haltList t xs).stk t.k₁ = xs := by
  unfold haltList
  dsimp only
  rw [dif_pos (rfl : t.k₁=t.k₁)]
  rfl

theorem forget_init (w : List (tm.Γ tm.k₀)) :
    forget tm (initList (compact tm) (w.map (inputEquiv tm).symm)) = initList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₀
  · subst k
    change (((initList (compact tm) _).stk (compact tm).k₀).map Subtype.val) = (initList tm w).stk tm.k₀
    rw [initList_same,initList_same]
    exact (Equiv.listEquivOfEquiv (inputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,initList,compact,h]

theorem forget_halt (w : List (tm.Γ tm.k₁)) :
    forget tm (haltList (compact tm) (w.map (outputEquiv tm).symm)) = haltList tm w := by
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  by_cases h : k=tm.k₁
  · subst k
    change (((haltList (compact tm) _).stk (compact tm).k₁).map Subtype.val) = (haltList tm w).stk tm.k₁
    rw [haltList_same,haltList_same]
    exact (Equiv.listEquivOfEquiv (outputEquiv tm)).apply_symm_apply w
  · simp [eraseStacks,haltList,compact,h]

theorem forget_iterate (c : Option (compact tm).Cfg) (n : ℕ) :
    ((flip bind (compact tm).step)^[n] c).map (forget tm) = (flip bind tm.step)^[n] (c.map (forget tm)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases c with
    | none => rfl
    | some c => rw [show (flip bind (compact tm).step) (some c) = (compact tm).step c from rfl,forget_step]; rfl

def compactRun {x : List (tm.Γ tm.k₀)} {y : List (tm.Γ tm.k₁)} {m : ℕ}
    (r : TM2OutputsInTime tm x (some y) m) :
    TM2OutputsInTime (compact tm) (x.map (inputEquiv tm).symm) (some (y.map (outputEquiv tm).symm)) m := by
  refine ⟨⟨r.steps,?_⟩,r.steps_le_m⟩
  let steps := r.steps
  change (flip bind (compact tm).step)^[steps] _ = _
  apply Option.map_injective (erase_injective (palette tm))
  change ((flip bind (compact tm).step)^[steps] _).map (forget tm) = some (forget tm (haltList _ _))
  simp only [forget_iterate,Option.map_some,forget_init,forget_halt]
  exact r.evals_in_steps

end Bundle

/-- Over finite output alphabets, Mathlib machines need no separate working-alphabet assumption. -/
def normalize {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) : TM2ComputableInPolyTime ea eb f := by
  letI : Fintype (m.tm.Γ m.tm.k₁) := Fintype.ofEquiv B m.outputAlphabet.symm
  exact {
    tm := compact m.tm
    inputAlphabet := (inputEquiv m.tm).trans m.inputAlphabet
    outputAlphabet := (outputEquiv m.tm).trans m.outputAlphabet
    time := m.time
    outputsFun := fun a => by
      have r := compactRun m.tm (m.outputsFun a)
      simp only [List.map_map] at r
      exact r }

theorem normalize_finite {α β A B : Type} [Fintype B] {ea : α → List A} {eb : β → List B} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (s : (normalize m).tm.K) : Finite ((normalize m).tm.Γ s) :=
  letterFinite _ _

theorem poly_iff {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} :
    OMA.S_mo_267038.PolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) :=
  ⟨fun ⟨m,_⟩ => ⟨m⟩,fun ⟨m⟩ => ⟨normalize m,normalize_finite m⟩⟩

end
end PathExtension.FiniteAlphabet
