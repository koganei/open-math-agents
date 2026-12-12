import WordArrays
namespace PathExtension.GraphLayer
open Turing BoundedRows WordOps UnaryOps
open ThreeCNF.SharedNAE (uniform thenWord substitute)

/-- A graph accessed by its order, a distinguished vertex and a local adjacency query.
The transition also works for directed graphs. -/
structure Network (D : Type) where
  n : D → ℕ
  target : D → ℕ
  edge : D → ℕ → ℕ → Bool

structure Network.Code {D X : Type} (G : Network D) (e : D → List X) where
  order : Unary e G.n
  target : Unary e G.target
  edge : ∀ {C A : Type} [Fintype A] {enc : C → List A} {s : C → D} {u v : C → ℕ},
    TM2ComputableInPolyTime enc e s → Unary enc u → Unary enc v → Test enc (fun d => G.edge (s d) (u d) (v d))

abbrev State {D : Type} (G : Network D) := (d : D) × (Fin (G.n d) → Bool)

def bits {D : Type} (G : Network D) (s : State G) := (List.finRange (G.n s.1)).map s.2
def stateCode {D X : Type} (G : Network D) (e : D → List X) (s : State G) : List (X ⊕ Bool) :=
  (e s.1).map Sum.inl++(bits G s).map Sum.inr

def initial {D : Type} (G : Network D) (d : D) : State G := ⟨d,fun i => decide (i.val=G.target d)⟩
def next {D : Type} (G : Network D) (s : State G) : State G :=
  ⟨s.1,fun i => s.2 i || (List.finRange (G.n s.1)).any (fun j => s.2 j && G.edge s.1 i.val j.val)⟩

theorem fixed_space {D X : Type} (G : Network D) (e : D → List X) (s : State G) :
    (stateCode G e (next G s)).length=(stateCode G e s).length := by simp [stateCode,bits,next]

def leftLetter {X : Type} : X ⊕ Bool → List X | .inl x => [x] | .inr _ => []
def rightLetter {X : Type} : X ⊕ Bool → List Bool | .inl _ => [] | .inr b => [b]

theorem left_read {X : Type} (xs : List X) (bs : List Bool) :
    (xs.map Sum.inl++bs.map Sum.inr).flatMap leftLetter=xs := by
  simp only [List.flatMap_append,List.flatMap_map]
  have ones : xs.flatMap (fun x => leftLetter (Sum.inl x))=xs := by induction xs <;> simp_all [leftLetter]
  have zero : bs.flatMap (fun b => @leftLetter X (Sum.inr b))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  rw [ones,zero,List.append_nil]

theorem right_read {X : Type} (xs : List X) (bs : List Bool) :
    (xs.map Sum.inl++bs.map Sum.inr).flatMap rightLetter=bs := by
  simp only [List.flatMap_append,List.flatMap_map]
  have zero : xs.flatMap (fun x => rightLetter (Sum.inl x))=[] := List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  have ones : bs.flatMap (fun b => @rightLetter X (Sum.inr b))=bs := by induction bs <;> simp_all [rightLetter]
  rw [zero,ones,List.nil_append]

noncomputable def context {D X : Type} [Fintype X] (G : Network D) (e : D → List X) :
    TM2ComputableInPolyTime (stateCode G e) e Sigma.fst := by
  let raw := uniform (Interop.reindex (stateCode G e) (substitute (@leftLetter X))) (fun s => left_read (e s.1) (bits G s))
  exact {raw with outputsFun := raw.outputsFun}

noncomputable def values {D X : Type} [Fintype X] (G : Network D) (e : D → List X) :
    TM2ComputableInPolyTime (stateCode G e) id (bits G) :=
  uniform (Interop.reindex (stateCode G e) (substitute (@rightLetter X))) (fun s => right_read (e s.1) (bits G s))

noncomputable def joinState {C D X A : Type} [Fintype X] [Fintype A] {G : Network D} {e : D → List X}
    {enc : C → List A} {s : C → State G} (S : TM2ComputableInPolyTime enc e (fun c => (s c).1))
    (V : TM2ComputableInPolyTime enc id (fun c => bits G (s c))) :
    TM2ComputableInPolyTime enc (stateCode G e) s := by
  let raw : TM2ComputableInPolyTime enc id (fun c => e (s c).1) := {S with outputsFun := S.outputsFun}
  let M := append (thenWord raw (mapLetters (Sum.inl : X → X ⊕ Bool))) (thenWord V (mapLetters (Sum.inr : Bool → X ⊕ Bool)))
  exact {M with outputsFun := M.outputsFun}

theorem bit_at {D : Type} (G : Network D) (s : State G) (j : Fin (G.n s.1)) : WordArrays.bit (bits G s) j.val=s.2 j := by
  simp [WordArrays.bit,bits]

theorem mapped {n : ℕ} (f : Fin n → Bool) :
    (List.finRange n).flatMap (fun i => [f i])=(List.finRange n).map f := GraphLayout.Layout.singles _ _

noncomputable def initialCode {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime e (stateCode G e) (initial G) := by
  let v := eqNat (counter e G.n) (lift G.n C.target)
  let word := uniform (loop C.order v) (g:=fun d => bits G (initial G d)) (fun d => mapped _)
  exact joinState (s:=initial G) (BoardAccess.identity e) word

noncomputable def nextCode {D X : Type} [Fintype X] {G : Network D} {e : D → List X} (C : G.Code e) :
    TM2ComputableInPolyTime (stateCode G e) (stateCode G e) (next G) := by
  let enc := stateCode G e
  let b := fun s : State G => G.n s.1
  let bb := fun i : Ix b => b i.1
  let bnd := RectGrid.compose (context G e) C.order
  let i := counter enc b
  let data := lift b (context G e)
  let prior := lift b (values G e)
  let j := counter (BoundedRows.inner enc b) bb
  let edge := C.edge (lift bb data) (lift bb i) j
  let reach := andTest (WordLookup.bit (lift bb prior) j) edge
  let any := existsN (lift b bnd) reach
  let value := orTest (WordLookup.bit prior i) any
  let precise := uniform value (g:=fun q : Ix b => [(next G q.1).2 q.2]) (fun q => by
    change [WordArrays.bit (bits G q.1) q.2.val || (List.finRange (b q.1)).any (fun j => WordArrays.bit (bits G q.1) j.val && G.edge q.1.1 q.2.val j.val)]=_
    simp only [bit_at]
    rfl)
  let word := uniform (loop bnd precise) (g:=fun d => bits G (next G d)) (fun d => mapped _)
  exact joinState (s:=next G) (context G e) word

end PathExtension.GraphLayer

