import UnaryOps
import NativeGraph
namespace PathExtension.GraphLayout
open BoundedRows
/-- Each candidate either names a real vertex or is skipped. Path candidates work
the same way. The ordering condition fixes the project's unary and one-hot encoding. -/
structure Layout (D : Type) where
  n : D → ℕ
  vbound : D → ℕ
  pbound : D → ℕ
  vertex : (d : D) → Fin (vbound d) → Option (Fin (n d))
  vertex_order : ∀ d,(List.finRange (vbound d)).filterMap (vertex d)=List.finRange (n d)
  path : (d : D) → Fin (pbound d) → Option (Fin 4 → Fin (n d))
  edge : (d : D) → Fin (n d) → Fin (n d) → Bool

namespace Layout
variable {D : Type} (L : Layout D)
def paths (d : D) := (List.finRange (L.pbound d)).filterMap (L.path d)
def header (q : Ix L.vbound) := (L.vertex q.1 q.2).elim [] (fun _ => [true])
def afterV (q : Ix L.vbound) := L.vbound q.1
def afterP (q : Ix L.pbound) := L.vbound q.1

def cell (q : Ix L.afterV) : List Bool :=
  (L.vertex q.1.1 q.1.2).elim [] fun u => (L.vertex q.1.1 q.2).elim [] fun v => [L.edge q.1.1 u v]

def label (j : Fin 4) (q : Ix L.afterP) : List Bool :=
  (L.path q.1.1 q.1.2).elim [] fun p => (L.vertex q.1.1 q.2).elim [] fun v => [decide (v=p j)]

def row (q : Ix L.vbound) := collect L.afterV L.cell q
def oneLabel (j : Fin 4) (q : Ix L.pbound) := collect L.afterP (L.label j) q
def labels (q : Ix L.pbound) := L.oneLabel 0 q ++ L.oneLabel 1 q ++ L.oneLabel 2 q ++ L.oneLabel 3 q

def word (d : D) := collect L.vbound L.header d ++ [false] ++ collect L.vbound L.row d ++ collect L.pbound L.labels d

theorem selected {A B Y : Type} (xs : List A) (get : A → Option B) (f : B → List Y) :
    xs.flatMap (fun x => (get x).elim [] f)=(xs.filterMap get).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : get x <;> simp [List.flatMap_cons,h,ih]

theorem singles {A Y : Type} (xs : List A) (f : A → Y) : xs.flatMap (fun x => [f x])=xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x::·) ih

theorem header_exact (d : D) : collect L.vbound L.header d=List.replicate (L.n d) true := by
  change (List.finRange (L.vbound d)).flatMap (fun i => (L.vertex d i).elim [] (fun _ => [true]))=_
  rw [selected,L.vertex_order,singles _ (fun _ => true)]
  simp

theorem row_exact (d : D) (i : Fin (L.vbound d)) :
    L.row ⟨d,i⟩=(L.vertex d i).elim [] (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  unfold row collect cell afterV
  cases h : L.vertex d i with
  | none => simp [h]
  | some u =>
    simp only [h,Option.elim_some]
    rw [selected,L.vertex_order,singles]

theorem matrix_exact (d : D) : collect L.vbound L.row d =
    (List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u)) := by
  simp only [collect,L.row_exact]
  rw [selected,L.vertex_order]

theorem oneLabel_exact (j : Fin 4) (d : D) (i : Fin (L.pbound d)) :
    L.oneLabel j ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange (L.n d)).map (fun v => decide (v=p j))) := by
  unfold oneLabel collect label afterP
  cases h : L.path d i with
  | none => simp [h]
  | some p =>
    simp only [h,Option.elim_some]
    rw [selected _ (L.vertex d) (fun v => [decide (v=p j)]),L.vertex_order,singles _ (fun v => decide (v=p j))]

theorem labels_exact (d : D) (i : Fin (L.pbound d)) :
    L.labels ⟨d,i⟩=(L.path d i).elim [] (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [labels,oneLabel_exact]
  cases h : L.path d i with
  | none => rfl
  | some p =>
    change (_++_++_++_)=List.flatMap _ [0,1,2,3]
    simp [List.append_assoc]

theorem paths_exact (d : D) : collect L.pbound L.labels d = (L.paths d).flatMap (fun p =>
    (List.finRange 4).flatMap fun j => (List.finRange (L.n d)).map fun v => decide (v=p j)) := by
  simp only [collect,L.labels_exact,paths]
  rw [selected]

theorem word_order (d : D) : L.word d = List.replicate (L.n d) true ++ [false] ++
    ((List.finRange (L.n d)).flatMap (fun u => (List.finRange (L.n d)).map (L.edge d u))) ++
    ((L.paths d).flatMap (fun p => (List.finRange 4).flatMap fun j =>
      (List.finRange (L.n d)).map fun v => decide (v=p j))) := by
  rw [word,header_exact,matrix_exact,paths_exact]

theorem registered (d : D) (G : SimpleGraph (Fin (L.n d))) (adj : ∀ u v,L.edge d u v=true ↔ G.Adj u v) :
    L.word d=OMA.S_mo_267038.encode G (L.paths d) := by
  classical
  have eq (u : Fin (L.n d)) : L.edge d u=(fun v => decide (G.Adj u v)) := by
    funext v; apply Bool.eq_iff_iff.mpr; simp [adj]
  rw [word_order,OMA.S_mo_267038.encode]
  simp only [eq,List.append_assoc]

end Layout
end PathExtension.GraphLayout

