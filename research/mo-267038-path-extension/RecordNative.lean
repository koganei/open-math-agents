import RecordPoly
import NativeAnchor
namespace PathExtension.Records
open Turing

/-- The declared running time supplies the output-length bound as well. A TM2 statement
can push at most a fixed number of symbols per transition, uniformly over its labels. -/
noncomputable def mapPolynomial {D E X Y : Type} [Inhabited X] [Fintype Y]
    {ea : D → List X} {eb : E → List Y} {f : D → E} (M : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (framed ea) (framed eb) (List.map f) := by
  let k := TM2Comp.maxPushCount₁ M
  let q := Polynomial.X + Polynomial.C k * M.time
  apply mapMachine M q
  intro d
  have h := TM2Comp.evalsTo_out_len_le M d
  rw [List.length_map] at h
  have steps := (M.outputsFun d).steps_le_m
  have bound := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k steps) _)
  simpa [q,k] using bound

end PathExtension.Records
