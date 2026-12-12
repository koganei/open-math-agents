import ThreeBoard
import Verifier
namespace OrderedSwaps.Subcubic
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost OrderedSwaps.Verify OrderedSwaps.Network

/-- A simple graph of maximum degree three, with a prescribed permutation. -/
def simpleLanguage (w : Word) : Prop :=
  ∃ t ps, w=encodeInstance t ps ∧ WellFormed t ps ∧ Sparse t.length ps ∧ Reachable t ps

def occ (m : ℕ) (f : ℕ → Pair) (a : ℕ) (b : Bool) :=
  ((List.range m).filter fun i => decide (OrderedSwaps.Verify.side b (f i) = a)).length

def test (x : Data) :=
  (List.range (size x)).all fun a =>
    ((List.range (size x)).all fun b =>
       decide (freq (count x) (given x) a b + freq (count x) (given x) b a ≤ 1)) &&
    decide (occ (count x) (given x) a false + occ (count x) (given x) a true ≤ 3)

theorem test_spec (x : Data) : test x=true ↔ Sparse (size x) (original x) := by
  have toEq (a b : ℕ) : (a==b)=decide (a=b) := by rw [Bool.eq_iff_iff]; simp
  have fst (a : ℕ) : occ (count x) (given x) a false=((original x).map Prod.fst).count a := by
    simp [occ,OrderedSwaps.Verify.side,original,stream,List.count_eq_length_filter,List.filter_map,Function.comp_def,toEq]
  have snd (a : ℕ) : occ (count x) (given x) a true=((original x).map Prod.snd).count a := by
    simp [occ,OrderedSwaps.Verify.side,original,stream,List.count_eq_length_filter,List.filter_map,Function.comp_def,toEq]
  simp only [test,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,freq_count,
    fst,snd,Sparse,original]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha,h.2 a ha⟩⟩

theorem test_input (t : List ℕ) (ps : List Pair) (valid : WellFormed t ps) (v : Word) :
    test (encodeInstance t ps,v)=true ↔ Sparse t.length ps := by
  rw [test_spec,(on_input t ps valid v).2]
  change Sparse (wires (encodeInstance t ps)) _ ↔ _
  rw [wires_eq]

theorem part (w : Word) (v : Word) :
    simpleLanguage w ↔ swapLanguage w ∧ test (w,v)=true := by
  constructor
  · rintro ⟨t,ps,rfl,valid,sp,hit⟩
    exact ⟨⟨t,ps,rfl,valid,hit⟩,(test_input t ps valid v).mpr sp⟩
  · rintro ⟨⟨t,ps,rfl,valid,hit⟩,ok⟩
    exact ⟨t,ps,rfl,valid,(test_input t ps valid v).mp ok,hit⟩

variable {D A : Type} [Finite A] {e : D → List A} {x : D → Data} {a : D → ℕ}
theorem occM (X : InputM e x) (A₁ : U e a) (b : Bool) :
    U e (fun d => occ (count (x d)) (given (x d)) (a d) b) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  exact (countMachine X).count_lt (qeq (readM outer qsnd false b) (qfst.comp A₁))

theorem testM (X : InputM e x) : B e (fun d => test (x d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp X
  let inner := (qfst (eb:=unaryUnit)).comp outer
  let a := (qfst (eb:=unaryUnit)).comp (qsnd (ea:=e) (eb:=unaryUnit))
  let b := qsnd (ea:=withIndex e) (eb:=unaryUnit)
  let once := (sizeM outer).forall_lt (qle (qadd (freqM inner a b false) (freqM inner b a false)) (qconst 1))
  let deg := qle (qadd (occM outer qsnd false) (occM outer qsnd true)) (qconst 3)
  exact (sizeM X).forall_lt (once.and deg)

theorem member : InNP simpleLanguage := by
  obtain ⟨M⟩ := (acceptMachine pairInput).and (testM pairInput)
  refine ⟨Polynomial.X,fun p => accepts p && test p,TM2Fin.finitize M,?_⟩
  intro w
  simp only [Polynomial.eval_X,Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨v,len,ok⟩ := complete w ((part w []).mp h).1
    exact ⟨v,len,ok,((part w v).mp h).2⟩
  · rintro ⟨v,_,pass,sp⟩
    exact (part w v).mpr ⟨sound (w,v) pass,sp⟩

end OrderedSwaps.Subcubic
