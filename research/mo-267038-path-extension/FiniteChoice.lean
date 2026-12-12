import RectGrid
namespace PathExtension.FiniteChoice
open Turing BoundedRows WordOps UnaryOps ThreeCNF.SharedNAE

def choose {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y) :=
  (xs.find? check).elim fallback emit

theorem miss {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y)
    (no : ∀ a∈xs,check a=false) : choose xs check emit fallback=fallback := by
  have h : xs.find? check=none := List.find?_eq_none.mpr (fun a ha => by simp [no a ha])
  simp [choose,h]

theorem hit {A Y : Type} (xs : List A) (check : A → Bool) (emit : A → Y) (fallback : Y)
    (a : A) (ha : a∈xs) (only : ∀ x,check x=true ↔ x=a) : choose xs check emit fallback=emit a := by
  have found := List.find?_isSome.mpr ⟨a,ha,(only a).mpr rfl⟩
  cases h : xs.find? check with
  | none => simp [h] at found
  | some x =>
    obtain rfl := (only x).mp (List.find?_some h)
    simp [choose,h]

noncomputable def machine {D X A Y : Type} [Fintype X] [Fintype Y] {e : D → List X}
    {check : A → D → Bool} {emit : A → D → Y} {fallback : D → Y}
    (P : ∀ a,Test e (check a)) (M : ∀ a,TM2ComputableInPolyTime e id (fun d => [emit a d]))
    (F : TM2ComputableInPolyTime e id (fun d => [fallback d])) (xs : List A) :
    TM2ComputableInPolyTime e id (fun d => [choose xs (fun a => check a d) (fun a => emit a d) (fallback d)]) := by
  induction xs with
  | nil => exact F
  | cons a xs ih =>
    refine uniform (RectGrid.chooseWord (P a) (M a) ih) (fun d => ?_)
    cases h : check a d <;> simp [choose,h]

end PathExtension.FiniteChoice

