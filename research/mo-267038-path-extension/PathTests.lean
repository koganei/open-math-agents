import FiniteTests
import GraphView
namespace PathExtension.PathTests
open Turing BoundedRows WordOps FiniteTests
open OMA.S_mo_267038 (pathEdges IsPath)

noncomputable def allList {D X A : Type} [Fintype X] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) (xs : List A) : Check e (fun d => ∀ a∈xs,p a d) := by
  induction xs with
  | nil => exact ofTest (constant e [true]) (fun _ => by simp)
  | cons a xs ih => exact relabel (both (P a) ih) (fun d => by simp)

noncomputable def allFixed {D X A : Type} [Fintype X] [Fintype A] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) : Check e (fun d => ∀ a,p a d) := by
  classical
  exact relabel (allList P (Finset.univ : Finset A).toList) (fun d => by simp)

noncomputable def someFixed {D X A : Type} [Fintype X] [Fintype A] {e : D → List X} {p : A → D → Prop}
    (P : ∀ a,Check e (p a)) : Check e (fun d => ∃ a,p a d) := by
  classical
  exact relabel (neg (allFixed (fun a => neg (P a)))) (fun d => by simp)

def edgeSet {A : Type} [DecidableEq A] (a : Fin 4 → A) : Finset (Sym2 A) :=
  {s(a 0,a 1),s(a 1,a 2),s(a 2,a 3)}

def segment {A : Type} (a : Fin 4 → A) (j : Fin 3) := s(a j.castSucc,a j.succ)

theorem member_iff {A : Type} [DecidableEq A] (a : Fin 4 → A) (z : Sym2 A) :
    z∈edgeSet a ↔ ∃ j : Fin 3,z=segment a j := by
  simp [edgeSet,Fin.exists_fin_succ,segment]

theorem covers_iff {A : Type} [DecidableEq A] (a : Fin 4 → A) (u v : A) :
    s(u,v)∈edgeSet a ↔ ∃ j : Fin 3,(u=a j.castSucc ∧ v=a j.succ) ∨ (u=a j.succ ∧ v=a j.castSucc) := by
  rw [member_iff]
  apply exists_congr
  intro j
  exact Sym2.eq_iff

theorem subset_iff {A : Type} [DecidableEq A] (a b : Fin 4 → A) :
    edgeSet a⊆edgeSet b ↔ ∀ j : Fin 3,segment a j∈edgeSet b := by
  constructor
  · intro h j; exact h ((member_iff a _).mpr ⟨j,rfl⟩)
  · intro h z hz; obtain ⟨j,rfl⟩ := (member_iff a _).mp hz; exact h j

abbrev Access {D X : Type} (e : D → List X) (a : D → Fin 4 → ℕ) := ∀ j, Unary e (fun d => a d j)

noncomputable def covers {D X : Type} [Fintype X] {e : D → List X} {a : D → Fin 4 → ℕ} {u v : D → ℕ}
    (A : Access e a) (U : Unary e u) (V : Unary e v) :
    Check e (fun d => s(u d,v d)∈edgeSet (a d)) := by
  let test (j : Fin 3) := either (both (eqNat U (A j.castSucc)) (eqNat V (A j.succ)))
    (both (eqNat U (A j.succ)) (eqNat V (A j.castSucc)))
  exact relabel (someFixed test) (fun d => (covers_iff ..).symm)

noncomputable def subset {D X : Type} [Fintype X] {e : D → List X} {a b : D → Fin 4 → ℕ}
    (A : Access e a) (B : Access e b) : Check e (fun d => edgeSet (a d)⊆edgeSet (b d)) :=
  relabel (allFixed (fun j : Fin 3 => covers B (A j.castSucc) (A j.succ))) (fun _ => (subset_iff ..).symm)

noncomputable def same {D X : Type} [Fintype X] {e : D → List X} {a b : D → Fin 4 → ℕ}
    (A : Access e a) (B : Access e b) : Check e (fun d => edgeSet (a d)=edgeSet (b d)) :=
  relabel (both (subset A B) (subset B A)) (fun _ => ⟨fun h => Finset.Subset.antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩)

def valid (adj : ℕ → ℕ → Bool) (a : Fin 4 → ℕ) :=
  Function.Injective a ∧ ∀ j : Fin 3,adj (a j.castSucc) (a j.succ)=true

noncomputable def validCode {D X : Type} [Fintype X] {e : D → List X} {a : D → Fin 4 → ℕ} {adj : D → ℕ → ℕ → Bool}
    (A : Access e a) (E : ∀ j : Fin 3, Test e (fun d => adj d (a d j.castSucc) (a d j.succ))) :
    Check e (fun d => valid (adj d) (a d)) := by
  let distinct (i j : Fin 4) := implies (eqNat (A i) (A j)) (ofTest (constant e [decide (i=j)]) (p:=fun _ => i=j) (fun _ => by simp))
  let injective := allFixed (fun i => allFixed (distinct i))
  exact both injective (allFixed (fun j => ofTest (E j) (fun _ => Iff.rfl)))

def numbers {n : ℕ} (a : Fin 4 → Fin n) := fun j => (a j).val

theorem typed_cover {n : ℕ} (a : Fin 4 → Fin n) (u v : Fin n) :
    s(u.val,v.val)∈edgeSet (numbers a) ↔ s(u,v)∈pathEdges a := by
  change _ ↔ s(u,v)∈edgeSet a
  simp only [covers_iff,numbers,←Fin.ext_iff]

theorem typed_same {n : ℕ} (a b : Fin 4 → Fin n) :
    edgeSet (numbers a)=edgeSet (numbers b) ↔ pathEdges a=pathEdges b := by
  change _ ↔ edgeSet a=edgeSet b
  have inc (x y : Fin 4 → Fin n) : edgeSet (numbers x)⊆edgeSet (numbers y) ↔ edgeSet x⊆edgeSet y := by
    rw [subset_iff,subset_iff]
    apply forall_congr'
    intro j
    exact typed_cover y (x j.castSucc) (x j.succ)
  constructor
  · intro h
    exact Finset.Subset.antisymm ((inc a b).mp h.le) ((inc b a).mp h.ge)
  · intro h
    exact Finset.Subset.antisymm ((inc a b).mpr h.le) ((inc b a).mpr h.ge)

theorem typed_valid {n : ℕ} (G : SimpleGraph (Fin n)) (ad : ℕ → ℕ → Bool)
    (ok : ∀ u v : Fin n,ad u.val v.val=true ↔ G.Adj u v) (a : Fin 4 → Fin n) :
    valid ad (numbers a) ↔ IsPath G a := by
  have inj : Function.Injective (numbers a) ↔ Function.Injective a := by
    change Function.Injective (Fin.val ∘ a) ↔ Function.Injective a
    exact Fin.val_injective.of_comp_iff a
  simp only [valid,inj,numbers,ok,IsPath]
  apply and_congr_right'
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ j; fin_cases j
    · exact h0
    · exact h1
    · exact h2

end PathExtension.PathTests

