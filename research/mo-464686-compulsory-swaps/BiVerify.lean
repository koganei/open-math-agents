import TwoColors
namespace OrderedSwaps.Bipartite
open OMA.S_mo_464686 OrderedSwaps.Cost OrderedSwaps.Verify OrderedSwaps.Private
open Computability P156
open OrderedSwaps.Frames (first rest first_correct rest_correct bodyLen)
open OrderedSwaps.Network (Sparse)

def language (w : Word) : Prop :=
  ∃ t ps,w=encodeInstance t ps ∧ WellFormed t ps ∧ Sparse t.length ps ∧ Bi ps ∧ Reachable t ps

def different (a b : Bool) := (a && !b) || (!a && b)
theorem different_iff (a b : Bool) : different a b=true ↔ a≠b := by cases a <;> cases b <;> decide
def shades (x : Data) (i : ℕ) := (rest x.2).getD i false
def colored (x : Data) := (List.range (count x)).all fun i =>
  different (shades x (given x i).1) (shades x (given x i).2)
def check (x : Data) := accepts (x.1,first x.2) && Subcubic.test x && colored x

theorem colored_iff (x : Data) :
    colored x=true ↔ ∀ p∈original x, shades x p.1≠shades x p.2 := by
  simp [colored,different_iff,original,stream]
theorem check_input (t : List ℕ) (ps : List Pair) (valid : WellFormed t ps) (v : Word) :
    check (encodeInstance t ps,v)=true ↔
    accepts (encodeInstance t ps,first v)=true ∧ Sparse t.length ps ∧
      ∀ p∈ps,(rest v).getD p.1 false ≠ (rest v).getD p.2 false := by
  simp only [check,Bool.and_eq_true,Subcubic.test_input _ _ valid,colored_iff,(on_input t ps valid v).2,shades,and_assoc]

theorem check_sound (w v : Word) (ok : check (w,v)=true) : language w := by
  have acc := (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _).mp ok).1).1
  obtain ⟨t,ps,rfl,valid,hit⟩ := sound (w,first v) acc
  obtain ⟨_,sp,color⟩ := (check_input t ps valid v).mp ok
  exact ⟨t,ps,rfl,valid,sp,⟨fun i => (rest v).getD i false,color⟩,hit⟩

theorem wires_bound (w : Word) : wires w ≤ w.length := by
  have a : wires w ≤ (first w).length := by
    unfold wires Frames.fields
    exact (List.length_filter_le _ _).trans List.length_range.le
  apply a.trans
  rw [Frames.first,List.length_map,List.length_range,Frames.width]
  exact (List.length_filter_le _ _).trans List.length_range.le

theorem check_complete (w : Word) (h : language w) :
    ∃ v : Word, v.length ≤ 3*w.length+1 ∧ check (w,v)=true := by
  obtain ⟨t,ps,rfl,valid,sp,⟨f,hf⟩,hit⟩ := h
  obtain ⟨v,len,acc⟩ := complete (encodeInstance t ps) ⟨t,ps,rfl,valid,hit⟩
  let colors := (List.range t.length).map f
  have get (i : ℕ) (hi : i<t.length) : colors.getD i false=f i := by
    simp [colors,List.getD_eq_getElem?_getD,hi]
  refine ⟨delimit v ++ colors,?_,?_⟩
  · have h := wires_bound (encodeInstance t ps)
    rw [wires_eq] at h
    simp only [List.length_append,bodyLen,colors,List.length_map,List.length_range]
    omega
  rw [check_input t ps valid,first_correct,rest_correct]
  refine ⟨acc,sp,?_⟩
  intro p hp
  rw [get p.1 (valid.2 p hp).1,get p.2 (valid.2 p hp).2]
  exact hf p hp

variable {D A : Type} [Finite A] {e : D → List A} {x : D → Data}
theorem coloredM (X : InputM e x) : B e (fun d => colored (x d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let word := restPart (outer.comp qsnd)
  let a := atBit word (readM outer qsnd false false)
  let b := atBit word (readM outer qsnd false true)
  exact (countMachine X).forall_lt ((a.and b.not).or (a.not.and b))

theorem checkM (X : InputM e x) : B e (fun d => check (x d)) := by
  have witness : InputM e (fun d => ((x d).1,first (x d).2)) :=
    (X.comp qfst).prodMk (firstPart (X.comp qsnd))
  exact ((acceptMachine witness).and (Subcubic.testM X)).and (coloredM X)

theorem member : InNP language := by
  obtain ⟨alg⟩ := checkM pairInput
  refine ⟨3*Polynomial.X+1,check,TM2Fin.finitize alg,?_⟩
  intro w
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact ⟨check_complete w,fun ⟨v,_,ok⟩ => check_sound w v ok⟩
end OrderedSwaps.Bipartite
