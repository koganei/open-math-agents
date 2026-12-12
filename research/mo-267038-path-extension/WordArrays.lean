import RegisteredHardness
namespace PathExtension.WordArrays
open Turing BoundedRows WordOps UnaryOps
open ThreeCNF.SharedNAE (uniform thenWord)
open CLRS.Chapter34.Turing.PolyBuilder

abbrev Pair := List Bool × List Bool
abbrev pairCode := OMA.S_mo_267038.encodePair

def halfSpec (want : Bool) : StatefulFlatMapSpec Bool (Option Bool) Bool where
  initial := false
  action phase s := match s with
    | none => ([],true)
    | some b => (if phase=want then [b] else [],phase)
  finish _ := []

theorem half_prefix (want ph : Bool) (w : List Bool) (tail : List (Option Bool)) :
    rewriteStatefulFlatMapFrom (halfSpec want) ph (w.map some++tail)=
      (if ph=want then w else [])++rewriteStatefulFlatMapFrom (halfSpec want) ph tail := by
  induction w with
  | nil => simp
  | cons b w ih =>
    change (if ph=want then [b] else [])++rewriteStatefulFlatMapFrom (halfSpec want) ph (w.map some++tail)=_
    rw [ih]
    by_cases eq : ph=want <;> simp [eq]

theorem half_pair (want : Bool) (p : Pair) :
    rewriteStatefulFlatMap (halfSpec want) (Frame.separated p)=if want then p.1 else p.2 := by
  change rewriteStatefulFlatMapFrom (halfSpec want) false ((p.2.map some++[none])++p.1.map some)=_
  rw [List.append_assoc,half_prefix]
  change (if false=want then p.2 else [])++rewriteStatefulFlatMapFrom (halfSpec want) true (p.1.map some)=_
  have last := half_prefix want true p.1 []
  simp only [List.append_nil] at last
  rw [last]
  cases want <;> simp [rewriteStatefulFlatMapFrom,halfSpec]

noncomputable def half (want : Bool) : TM2ComputableInPolyTime pairCode id (fun p => if want then p.1 else p.2) := by
  let read := Interop.reindex Frame.separated (statefulFlatMap_computableInPolyTime (halfSpec want))
  exact uniform (RectGrid.compose Frame.ToSeparator.compiler read) (half_pair want)

noncomputable def first : TM2ComputableInPolyTime pairCode id (@Prod.fst (List Bool) (List Bool)) := half true
noncomputable def second : TM2ComputableInPolyTime pairCode id (@Prod.snd (List Bool) (List Bool)) := half false

noncomputable def makePair {D X : Type} [Fintype X] {e : D → List X} {f g : D → List Bool}
    (F : TM2ComputableInPolyTime e id f) (G : TM2ComputableInPolyTime e id g) :
    TM2ComputableInPolyTime e pairCode (fun d => (f d,g d)) := by
  let head := thenWord F (mapLetters (fun _ => true))
  let M := append (append (append head (constant e [false])) F) G
  let enc := uniform M (g:=fun d => pairCode (f d,g d)) (fun d => by
    change ((List.map _ (f d)++[false])++f d)++g d=_
    simp [pairCode,OMA.S_mo_267038.encodePair,List.append_assoc])
  exact {enc with outputsFun := enc.outputsFun}

def dimension (w : List Bool) := (w.takeWhile id).length

theorem dimension_run (w : List Bool) :
    rewriteStatefulFlatMapFrom BoardAccess.prefixSpec true w=ticks (dimension w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact BoardAccess.prefix_tail w
    | true => exact congrArg (()::·) ih

noncomputable def dimensionCode : Unary id dimension :=
  typed (uniform (statefulFlatMap_computableInPolyTime BoardAccess.prefixSpec) dimension_run)

def bit (w : List Bool) (i : ℕ) := w[i]?.getD false

def matrixPos (n u v : ℕ) := n+1+u*n+v
def matrixBit (w : List Bool) (n u v : ℕ) := bit w (matrixPos n u v)

def base (n : ℕ) := n+1+n*n
def requests (w : List Bool) (n : ℕ) := (w.length-base n)/(4*n)
def labelPos (n p j v : ℕ) := base n+(p*4+j)*n+v
def labelBit (w : List Bool) (n p j v : ℕ) := bit w (labelPos n p j v)
def chosen (w : List Bool) (n p j : ℕ) := RankSelect.nth (labelBit w n p j) n 0

noncomputable def matrixAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n u v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (U : Unary e u) (V : Unary e v) :
    Test e (fun d => matrixBit (w d) (n d) (u d) (v d)) :=
  WordLookup.bit W (add (add (succ N) (mul U N)) V)

noncomputable def startAt {D X : Type} [Fintype X] {e : D → List X} {n : D → ℕ} (N : Unary e n) :
    Unary e (fun d => base (n d)) := add (succ N) (mul N N)

noncomputable def requestCount {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) :
    Unary e (fun d => requests (w d) (n d)) :=
  div (sub (RectGrid.compose W (size id)) (startAt N)) (mul (constNat e 4) N)

noncomputable def labelAt {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n p j v : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (P : Unary e p) (J : Unary e j) (V : Unary e v) :
    Test e (fun d => labelBit (w d) (n d) (p d) (j d) (v d)) :=
  WordLookup.bit W (add (add (startAt N) (mul (add (mul P (constNat e 4)) J) N)) V)

noncomputable def readLabel {D X : Type} [Fintype X] {e : D → List X} {w : D → List Bool} {n p j : D → ℕ}
    (W : TM2ComputableInPolyTime e id w) (N : Unary e n) (P : Unary e p) (J : Unary e j) :
    Unary e (fun d => chosen (w d) (n d) (p d) (j d)) := by
  let mask : RankSelect.Mask e (fun d => labelBit (w d) (n d) (p d) (j d)) :=
    {test := fun S V => labelAt (RectGrid.compose S W) (RectGrid.compose S N) (RectGrid.compose S P) (RectGrid.compose S J) V}
  exact RankSelect.selectMachine mask (BoardAccess.identity e) N (constNat e 0)

end PathExtension.WordArrays

