import FialaPlacement
import FiniteChoice
namespace PathExtension.FialaClause
open Turing BoundedRows WordOps UnaryOps ThreeCNF.SharedNAE FialaPlacement Formula

def coreAt (r : Fin 9) (k : ℕ) : Symbol :=
  FiniteChoice.choose (List.finRange 6) (fun j => decide (k=j.val)) (Clause.core r) none

theorem core_exact (r : Fin 9) (k : Fin 6) : coreAt r k.val=Clause.core r k :=
  FiniteChoice.hit _ _ _ _ k (List.mem_finRange _) (fun j => by simp [Fin.ext_iff,eq_comm])

def entry (ts : List ThreeCNF.SharedNAE.Triple) (u c k : ℕ) : Symbol :=
  FiniteChoice.choose (List.finRange 9) (fun r => decide (put ts c r=u)) (fun r => coreAt r k) none

theorem put_iff (ts : List ThreeCNF.SharedNAE.Triple) (u : Row (vars ts) (num ts)) (c : Fin (num ts)) (r : Fin 9) :
    put ts c.val r=(rowIndex (vars ts) (num ts) u).val ↔ placeClause (instanceOf ts) (c,r)=u := by
  rw [put_exact,←Fin.ext_iff,(rowIndex (vars ts) (num ts)).injective.eq_iff]
  rfl

theorem entry_correct (ts : List ThreeCNF.SharedNAE.Triple) (u : Row (vars ts) (num ts)) (c : Fin (num ts)) (k : Fin 6) :
    entry ts (rowIndex (vars ts) (num ts) u).val c.val k.val=rightBoard (instanceOf ts) u (c,k) := by
  let φ := instanceOf ts
  let P := cPlace φ
  let t := Splice.blocks (fun _ : Fin (num ts) => Clause.core)
  cases h : P.get u with
  | none =>
    have empty := P.rows_none t u h
    change _=P.rows t u (c,k)
    rw [empty]
    apply FiniteChoice.miss
    intro r _
    apply decide_eq_false
    intro heq
    have placed := (put_iff ts u c r).mp heq
    have hit := P.get_put (c,r)
    change P.get (placeClause φ (c,r))=some (c,r) at hit
    rw [←placed] at h
    cases h.symm.trans hit
  | some x =>
    obtain ⟨d,r⟩ := x
    have placed := P.put_get u (d,r) h
    change placeClause φ (d,r)=u at placed
    subst u
    rw [right_at]
    change _=if d=c then Clause.core r k else none
    by_cases same : d=c
    · subst d
      rw [if_pos rfl,←core_exact]
      apply FiniteChoice.hit _ _ _ _ r (List.mem_finRange _)
      intro q
      rw [decide_eq_true_eq,put_iff]
      constructor
      · intro matchEq
        exact congrArg Prod.snd (place_inj φ matchEq)
      · rintro rfl; rfl
    · rw [if_neg same]
      apply FiniteChoice.miss
      intro q _
      apply decide_eq_false
      intro eq
      have paired := place_inj φ ((put_iff ts _ c q).mp eq)
      exact same (congrArg Prod.fst paired).symm

noncomputable def coreCode {D X : Type} [Fintype X] {e : D → List X} {k : D → ℕ}
    (K : Unary e k) (r : Fin 9) : TM2ComputableInPolyTime e id (fun d => [coreAt r (k d)]) :=
  FiniteChoice.machine (fun j : Fin 6 => eqNat K (constNat e j.val))
    (fun j => constant e [Clause.core r j]) (constant e [none]) (List.finRange 6)

noncomputable def query {D X : Type} [Fintype X] {e : D → List X} {s : D → List ThreeCNF.SharedNAE.Triple} {u c k : D → ℕ}
    (S : TM2ComputableInPolyTime e encode s) (U : Unary e u) (C : Unary e c) (K : Unary e k) :
    TM2ComputableInPolyTime e id (fun d => [entry (s d) (u d) (c d) (k d)]) :=
  FiniteChoice.machine (fun r => eqNat (putCode S C r) U)
    (fun r => coreCode K r) (constant e [none]) (List.finRange 9)

end PathExtension.FialaClause

