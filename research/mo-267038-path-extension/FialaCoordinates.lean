import FialaRing
namespace PathExtension.FialaCoordinates
open Turing BoundedRows WordOps UnaryOps Formula Variable
open ThreeCNF.SharedNAE (uniform)

def layers (m : ℕ) := m*3+1
def span (m : ℕ) := 4*layers m
def splitAt (v m : ℕ) := v*span m
def owner (m u : ℕ) := u/span m
def tag (m u : ℕ) := (u%span m)/layers m
def level (m u : ℕ) := (u%span m)%layers m

theorem fields {v m : ℕ} (a : VRow v m) :
    owner m (varIndex v m a).val=a.1.val ∧ tag m (varIndex v m a).val=(tagIndex a.2.1).val ∧
    level m (varIndex v m a).val=a.2.2.val := by
  have high := finProdFinEquiv.symm_apply_apply (a.1,nodeIndex (m*3) a.2)
  have low := finProdFinEquiv.symm_apply_apply (tagIndex a.2.1,a.2.2)
  have outer : owner m (varIndex v m a).val=a.1.val :=
    congrArg (fun p : Fin v × Fin (span m) => p.1.val) high
  have inner : (varIndex v m a).val%span m=(nodeIndex (m*3) a.2).val :=
    congrArg (fun p : Fin v × Fin (span m) => p.2.val) high
  refine ⟨outer,?_,?_⟩
  · rw [tag,inner]
    exact congrArg (fun p : Fin 4 × Fin (layers m) => p.1.val) low
  · rw [level,inner]
    exact congrArg (fun p : Fin 4 × Fin (layers m) => p.2.val) low

def ringBlock (m u v : ℕ) : Symbol :=
  if owner m u=owner m v then FialaRing.cell (layers m) (tag m u) (tag m v) (level m u) (level m v) else none

theorem ringBlock_correct {v m : ℕ} (x y : VRow v m) :
    ringBlock m (varIndex v m x).val (varIndex v m y).val=
      Splice.blocks (fun _ : Fin v => @Variable.raw (m*3)) x y := by
  simp only [ringBlock,(fields x).1,(fields y).1,(fields x).2.1,(fields y).2.1,(fields x).2.2,(fields y).2.2,
    ←Fin.ext_iff,Splice.blocks,layers,FialaRing.cell_ring]

noncomputable def layerCode {C X : Type} [Fintype X] {e : C → List X} {m : C → ℕ} (M : Unary e m) :
    Unary e (fun d => layers (m d)) := succ (mul M (constNat e 3))

noncomputable def spanCode {C X : Type} [Fintype X] {e : C → List X} {m : C → ℕ} (M : Unary e m) :
    Unary e (fun d => span (m d)) := mul (constNat e 4) (layerCode M)

noncomputable def blockCode {C X : Type} [Fintype X] {e : C → List X} {m u v : C → ℕ}
    (M : Unary e m) (U : Unary e u) (V : Unary e v) :
    TM2ComputableInPolyTime e id (fun d => [ringBlock (m d) (u d) (v d)]) := by
  let size := spanCode M
  let n := layerCode M
  let a := mod U size
  let b := mod V size
  let inner := FialaRing.query n (div a n) (div b n) (mod a n) (mod b n)
  let mach := RectGrid.chooseWord (eqNat (div U size) (div V size)) inner (constant e ([none] : List Symbol))
  refine uniform mach (fun d => ?_)
  by_cases h : owner (m d) (u d)=owner (m d) (v d) <;> simp [ringBlock,owner] at h ⊢ <;> simp [h,tag,level]

end PathExtension.FialaCoordinates

