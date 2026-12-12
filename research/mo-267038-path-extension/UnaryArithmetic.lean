import UnaryLogic
namespace PathExtension.UnaryOps
open Turing WordOps BoundedRows
open ThreeCNF.SharedNAE (uniform)

noncomputable def sub {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d-g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let test := orTest (andTest (le a b) (eqNat i zero)) (eqNat (add i b) a)
  refine findNat (succ F) test (fun d => by omega) (fun q => ?_)
  change (decide (f q.1≤g q.1) && decide (q.2.val=0) || decide (q.2.val+g q.1=f q.1))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]; omega

theorem quotient_test (a b i : ℕ) :
    (b=0 ∧ i=0 ∨ 0<b ∧ i*b≤a ∧ a<(i+1)*b) ↔ i=a/b := by
  by_cases eq : b=0
  · subst b; simp
  · have pos := Nat.pos_of_ne_zero eq
    simp only [eq,false_and,false_or,pos,true_and]
    constructor
    · rintro ⟨lo,hi⟩; exact (Nat.div_eq_of_lt_le lo hi).symm
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

noncomputable def div {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d/g d) := by
  let bound := fun d => f d+1
  let i := counter e bound
  let a := lift bound F
  let b := lift bound G
  let zero := constNat (BoundedRows.inner e bound) 0
  let none := andTest (eqNat b zero) (eqNat i zero)
  let some := andTest (lt zero b) (andTest (le (mul i b) a) (lt a (mul (succ i) b)))
  refine findNat (succ F) (orTest none some) (fun d => Nat.lt_succ_of_le (Nat.div_le_self _ _)) (fun q => ?_)
  change (decide (g q.1=0) && decide (q.2.val=0) ||
    (decide (0<g q.1) && (decide (q.2.val*g q.1≤f q.1) && decide (f q.1<(q.2.val+1)*g q.1))))=true ↔ _
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact quotient_test _ _ _

noncomputable def mod {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Unary e (fun d => f d%g d) := by
  let M := sub F (mul G (div F G))
  have eq : (fun d => f d-g d*(f d/g d))=(fun d => f d%g d) := by
    funext d
    have h := Nat.mod_add_div (f d) (g d)
    omega
  exact eq ▸ M

end PathExtension.UnaryOps

