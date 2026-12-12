import WordArrays
namespace PathExtension.FiniteTests
open Turing WordOps BoundedRows
open ThreeCNF.SharedNAE (uniform)
noncomputable section
open Classical in
abbrev Check {D X : Type} (e : D → List X) (p : D → Prop) := Test e (fun d => decide (p d))

def ofTest {D X : Type} {e : D → List X} {p : D → Prop} {b : D → Bool}
    (B : Test e b) (truth : ∀ d,b d=true ↔ p d) : Check e p := by
  classical
  refine uniform B (fun d => congrArg List.singleton ?_)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using truth d

def both {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d ∧ q d) := ofTest (andTest P Q) (fun d => by simp)

def either {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d ∨ q d) := ofTest (orTest P Q) (fun d => by simp)

def neg {D X : Type} {e : D → List X} {p : D → Prop} (P : Check e p) :
    Check e (fun d => ¬p d) := ofTest (notTest P) (fun d => by simp)

def implies {D X : Type} [Fintype X] {e : D → List X} {p q : D → Prop} (P : Check e p) (Q : Check e q) :
    Check e (fun d => p d → q d) := ofTest (orTest (notTest P) Q) (fun d => by classical simp [imp_iff_not_or])

def someN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Prop}
    (B : Unary e b) (P : Check (BoundedRows.inner e b) p) : Check e (fun d => ∃ i : Fin (b d),p ⟨d,i⟩) :=
  ofTest (UnaryOps.existsN B P) (fun d => by simp [List.any_eq_true])

def everyN {D X : Type} [Fintype X] {e : D → List X} {b : D → ℕ} {p : Ix b → Prop}
    (B : Unary e b) (P : Check (BoundedRows.inner e b) p) : Check e (fun d => ∀ i : Fin (b d),p ⟨d,i⟩) :=
  ofTest (neg (someN B (neg P))) (fun d => by classical simp)

def eqNat {D X : Type} [Fintype X] {e : D → List X} {f g : D → ℕ} (F : Unary e f) (G : Unary e g) :
    Check e (fun d => f d=g d) := ofTest (UnaryOps.eqNat F G) (fun _ => by simp)

def relabel {D X : Type} {e : D → List X} {p q : D → Prop} (P : Check e p) (equiv : ∀ d,p d ↔ q d) :
    Check e q := ofTest P (fun d => by simpa only [decide_eq_true_eq] using equiv d)

end
end PathExtension.FiniteTests

