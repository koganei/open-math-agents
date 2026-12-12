import FrameCost
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686 P156 OrderedSwaps.Frames

variable {D A : Type} [Finite A] {e : D → List A}
theorem wordEq {u w : D → Word} (U₀ : Bin e u) (W : Bin e w) :
    B e (fun d => decide (u d=w d)) := by
  let index := qsnd (ea:=e) (eb:=unaryUnit)
  let a := atBit (qfst.comp U₀) index
  let b := atBit (qfst.comp W) index
  have byBit := (sizeOfWord U₀).forall_lt (a.ite b b.not)
  apply ((qeq (sizeOfWord U₀) (sizeOfWord W)).and byBit).of_eq
  intro d
  apply Bool.eq_iff_iff.mpr
  change ((decide ((u d).length=(w d).length) &&
    (List.range (u d).length).all (fun i => if (u d).getD i false then (w d).getD i false else !((w d).getD i false)))=true) ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  have bits (i : ℕ) : (if (u d).getD i false then (w d).getD i false else !(w d).getD i false)=true ↔
      (u d).getD i false=(w d).getD i false := by cases (u d).getD i false <;> cases (w d).getD i false <;> decide
  simp only [bits]
  constructor
  · rintro ⟨len,equal⟩
    apply List.ext_getElem len
    intro i hi hj
    simpa [List.getD_eq_getElem?_getD,hi,hj] using equal i hi
  · intro h; simp [h]

/-- Recover a binary number below a supplied bound. On every other word the result is zero. -/
def bounded (lim : ℕ) (w : Word) := ((List.range lim).filter (fun j =>
  (List.range lim).any (fun k => decide (j<k) && decide (Computability.encodeNat k=w)))).length

theorem bounded_correct (lim n : ℕ) (h : n<lim) : bounded lim (Computability.encodeNat n)=n := by
  unfold bounded
  rw [show (fun j => (List.range lim).any (fun k => decide (j<k) && decide (Computability.encodeNat k=Computability.encodeNat n))) =
     (fun j => decide (j<n)) from ?good]
  case good =>
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨k,_,jk,eq⟩
      have kn := congrArg Computability.decodeNat eq
      have eqkn : k=n := by simpa using kn
      exact eqkn ▸ jk
    · intro jn; exact ⟨n,h,jn,rfl⟩
  exact count_initial _ _ h.le

theorem bounded_reader {w : D → Word} {lim : D → ℕ} (W : Bin e w) (L : U e lim) :
    U e (fun d => bounded (lim d) (w d)) := by
  let i := qsnd (ea:=e) (eb:=unaryUnit)
  let j := qsnd (ea:=withIndex e) (eb:=unaryUnit)
  let p := (qlt (qfst.comp i) j).and (wordEq (binary j) (qfst.comp (qfst.comp W)))
  exact L.count_lt ((qfst.comp L).exists_lt p)

end OrderedSwaps.Cost

