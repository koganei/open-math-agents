import ChoosePorts
namespace OrderedSwaps.Table
open OMA.S_mo_464686 Computability P156 OrderedSwaps.Cost OrderedSwaps.Search
variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {a b i j c : D → ℕ}

theorem dimensionM (W : Bin e w) : U e (fun d => dimension (w d)) :=
  pickM (sizeOfWord W) (atBit (qfst.comp W) qsnd).not

theorem valueM (W : Bin e w) (A₁ : U e a) (B₁ : U e b) (C₁ : U e c) :
    B e (fun d => value (w d) (a d) (b d) (c d)) := by
  let n := dimensionM W
  exact atBit W (qadd (qadd (qadd n (qconst 1)) (qmul (qconst 3) (qadd (qmul A₁ n) B₁))) C₁)

theorem pinNumberM (W : Bin e w) (A₁ : U e a) (B₁ : U e b) :
    U e (fun d => pinNumber (w d) (a d) (b d)) :=
  (valueM W A₁ B₁ (qconst 1)).ite ((valueM W A₁ B₁ (qconst 2)).ite (qconst 3) (qconst 2))
    ((valueM W A₁ B₁ (qconst 2)).ite (qconst 1) (qconst 0))

theorem coordM {n : D → ℕ} (N : U e n) (J : U e j) (C : U e c) :
    U e (fun d => coord (n d) (j d) (c d)) := by
  let sq := qmul N N
  let rest := qmod J sq
  exact ((qeq C (qconst 0)).ite (qdiv J sq) ((qeq C (qconst 1)).ite (qdiv rest N) (qmod rest N))).of_eq
    (fun d => by simp [coord])

theorem limitM (W : Bin e w) : U e (fun d => limit (w d)) :=
  qmul (dimensionM W) (qmul (dimensionM W) (dimensionM W))

theorem suitableM (W : Bin e w) (left : Bool) (I : U e i) (J : U e j) (C : U e c) :
    B e (fun d => suitable (w d) left (i d) (j d) (c d)) := by
  let slot := coordM (dimensionM W) J C
  cases left with
  | true =>
    let pin := pinNumberM W I slot
    exact (valueM W I slot (qconst 0)).and ((qeq pin (qconst 0)).or (qeq pin (qadd C (qconst 1))))
  | false =>
    exact ((valueM W slot I (qconst 0)).and (qconst (eb:=encodeBool) true)).of_eq (fun d => by simp [suitable,active,mark])

theorem candidateM (W : Bin e w) (left : Bool) (I : U e i) (J : U e j) :
    B e (fun d => candidate (w d) left (i d) (j d)) := by
  let slot (k : ℕ) := coordM (dimensionM W) J (qconst k)
  let ne (a b : ℕ) := (qeq (slot a) (slot b)).not
  let distinct := ((ne 0 1).and (ne 0 2)).and (ne 1 2)
  let okay := (qconst (ea:=e) (eb:=unaryUnit) 3).forall_lt (suitableM (qfst.comp W) left (qfst.comp I) (qfst.comp J) qsnd)
  apply (distinct.and okay).of_eq
  intro d
  simp only [candidate,distinct3,decide_not,Function.comp_apply]

theorem choiceM (W : Bin e w) (left : Bool) (I : U e i) : U e (fun d => choice (w d) left (i d)) :=
  pickM (limitM W) (candidateM (qfst.comp W) left (qfst.comp I) qsnd)

theorem allRowsM (W : Bin e w) : B e (fun d => allRows (w d)) := by
  let outer := (qfst (eb:=unaryUnit)).comp W
  let test (b : Bool) := qlt (choiceM outer b qsnd) (limitM outer)
  exact (dimensionM W).forall_lt ((test true).and (test false))

end OrderedSwaps.Table

