import BoardWriter
import GridModel
namespace PathExtension.RectGrid
open Turing BoundedRows WordOps UnaryOps
open ThreeCNF.SharedNAE (uniform thenWord)
open Completion (Table)

/-- A family of rectangular precoloring tables with word-computable dimensions
and random-access cells. Indices outside the rectangle may have arbitrary values. -/
structure Grid.Code {D X : Type} (g : Grid D) (e : D → List X) where
  height : Unary e g.height
  width : Unary e g.width
  cell : ∀ {C A : Type} [Fintype A] {enc : C → List A} {base : C → D} {i j : C → ℕ},
    TM2ComputableInPolyTime enc e base → Unary enc i → Unary enc j →
      TM2ComputableInPolyTime enc id (fun c => [g.cell (base c) (i c) (j c)])

noncomputable def compose {C D E X Y Z : Type} {e : C → List X} {i : D → List Y} {o : E → List Z}
    {f : C → D} {h : D → E} (M : TM2ComputableInPolyTime e i f) (N : TM2ComputableInPolyTime i o h) :
    TM2ComputableInPolyTime e o (fun c => h (f c)) :=
  Classical.choice (TM2Comp.TM2ComputableInPolyTime.comp_scratch M N)

noncomputable def chooseWord {C X Y : Type} [Fintype X] [Fintype Y] {e : C → List X} {p : C → Bool}
    {f g : C → List Y} (P : Test e p) (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e id (fun c => if p c then f c else g c) := by
  refine uniform (append (guarded P F) (guarded (notTest P) G)) (fun c => ?_)
  cases p c <;> simp

noncomputable def cellPresent {C X : Type} {e : C → List X} {f : C → Symbol}
    (M : TM2ComputableInPolyTime e id (fun c => [f c])) : Test e (fun c => (f c).isSome) :=
  uniform (thenWord M (mapLetters (fun s : Symbol => s.isSome))) (fun _ => rfl)

noncomputable def rowCount {D X C A : Type} [Fintype A] {g : Grid D} {e : D → List X} (G : g.Code e)
    {enc : C → List A} {s : C → D} {i : C → ℕ} (S : TM2ComputableInPolyTime enc e s) (I : Unary enc i) :
    Unary enc (fun c => rowDegree g (s c) (i c)) := by
  let b := fun c => g.width (s c)
  exact UnaryOps.count (compose S G.width) (cellPresent (G.cell (lift b S) (lift b I) (counter enc b)))

noncomputable def colCount {D X C A : Type} [Fintype A] {g : Grid D} {e : D → List X} (G : g.Code e)
    {enc : C → List A} {s : C → D} {j : C → ℕ} (S : TM2ComputableInPolyTime enc e s) (J : Unary enc j) :
    Unary enc (fun c => colDegree g (s c) (j c)) := by
  let b := fun c => g.height (s c)
  exact UnaryOps.count (compose S G.height) (cellPresent (G.cell (lift b S) (counter enc b) (lift b J)))

noncomputable def diagonalCode {C A : Type} [Fintype A] {enc : C → List A} {a b n : C → ℕ}
    (A₁ : Unary enc a) (B : Unary enc b) (N : Unary enc n) :
    TM2ComputableInPolyTime enc id (fun c => [diagonal (a c) (b c) (n c)]) := by
  let P := andTest (eqNat B A₁) (lt N (constNat enc 3))
  let M := chooseWord P (constant enc ([some none] : List Symbol)) (constant enc [none])
  refine uniform M (fun c => ?_)
  change (if decide (b c=a c) && decide (n c<3) then [some none] else [none])=[diagonal (a c) (b c) (n c)]
  by_cases h : b c=a c ∧ n c<3 <;> simp [diagonal,h]

noncomputable def growCode {D X : Type} [Fintype X] {g : Grid D} {e : D → List X} (G : g.Code e) : (grown g).Code e where
  height := add G.height G.width
  width := add G.height G.width
  cell {C A} _ {enc s i j} S I J := by
    let h := compose S G.height
    let w := compose S G.width
    let u := sub I h
    let v := sub J w
    let r := diagonalCode I v (rowCount G S I)
    let c := diagonalCode u J (colCount G S u)
    let M := chooseWord (lt I h) (chooseWord (lt J w) (G.cell S I J) r) (chooseWord (lt J w) c (G.cell S v u))
    refine uniform M (fun z => ?_)
    by_cases hi : i z<g.height (s z) <;> by_cases hj : j z<g.width (s z) <;> simp [grown,hi,hj]

end PathExtension.RectGrid

