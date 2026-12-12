import MachineBase
import OMAStatements.S_mo_464686
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686
open P156
open PaperLib.Computability (polyTime_list_append polyTime_list_replicate)

abbrev Bin {D A : Type} (e : D → List A) (f : D → Word) :=
  ComputableInPolyTime e (id : Word → Word) f
abbrev U {D A : Type} (e : D → List A) (f : D → ℕ) := ComputableInPolyTime e unaryUnit f
abbrev B {D A : Type} (e : D → List A) (f : D → Bool) := ComputableInPolyTime e encodeBool f
abbrev withIndex {D A : Type} (e : D → List A) := encodeProdList e unaryUnit

variable {D A : Type} {e : D → List A}
theorem sizeOfWord {w : D → Word} (W : Bin e w) : U e (fun d => (w d).length) :=
  W.comp (computableInPolyTime_length (id : Word → Word))
theorem atBit {w : D → Word} {i : D → ℕ} (W : Bin e w) (I : U e i) :
    B e (fun d => (w d).getD (i d) false) := (W.prodMk I).comp computableInPolyTime_list_getD
theorem bitWord {b : D → Bool} (h : B e b) : Bin e (fun x => [b x]) :=
  h.comp computableInPolyTime_list_encodeBool_to_list

def halve (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => halve n k / 2

theorem halve_le (n j : ℕ) : halve n j ≤ n := by
  induction j with
  | zero => rfl
  | succ k ih => exact (Nat.div_le_self _ 2).trans ih

theorem halve_shift (n j : ℕ) : halve n (j+1)=halve (n/2) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (·/2) ih

variable [Finite A]

theorem quotient {v k : D → ℕ} (V : U e v) (K : U e k) : U e (fun d => halve (v d) (k d)) := by
  let init := fun d => List.replicate (v d) true
  let step := fun p : (D × ℕ) × Word => List.replicate (p.2.length/2) true
  have inv (d : D) (j : ℕ) : iterUnary step init d j = List.replicate (halve (v d) j) true := by
    induction j with
    | zero => rfl
    | succ j ih => simp [iterUnary_succ,step,ih,halve]
  obtain ⟨p,hp⟩ := V.exists_output_length_poly
  have st : Bin (encodeProdList (withIndex e) (id : Word → Word)) step :=
    polyTime_list_replicate (qdiv (sizeOfWord qsnd) (qconst 2)) (qconst true)
  have iter := K.iterate_unary (init:=init) (polyTime_list_replicate V (qconst true)) st p (fun d j _ => by
    rw [inv,List.length_replicate]; exact (halve_le _ _).trans (by simpa using hp d))
  exact (sizeOfWord iter).of_eq (fun d => by simp [inv])

def digit (n : ℕ) : Word := if n=0 then [] else [decide (n%2=1)]

theorem digits (n fuel : ℕ) (bound : n≤fuel) :
    (List.range fuel).flatMap (fun j => digit (halve n j))=n.bits := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change digit n++(List.range k).flatMap (fun j => digit (halve n (j+1)))=n.bits
    simp only [halve_shift]
    rw [ih _ (by omega)]
    by_cases z:n=0
    · subst n; rfl
    by_cases odd:n%2=1
    · rw [show n.bits=(2*(n/2)+1).bits from congrArg Nat.bits (by omega : n=2*(n/2)+1), Nat.bit1_bits]
      simp [digit,z,odd]
    · rw [show n.bits=(2*(n/2)).bits from congrArg Nat.bits (by omega : n=2*(n/2)),Nat.bit0_bits _ (by omega)]
      simp [digit,z,odd]

theorem positiveBits (v : PosNum) : Computability.encodePosNum v=(v : ℕ).bits := by
  induction v with
  | one => rfl
  | bit0 v ih =>
    change false :: Computability.encodePosNum v=(↑v+↑v : ℕ).bits
    rw [←two_mul,Nat.bit0_bits _ (Nat.ne_of_gt (PosNum.to_nat_pos _)),ih]
  | bit1 v ih =>
    change true :: Computability.encodePosNum v=(↑v+↑v+1 : ℕ).bits
    rw [←two_mul,Nat.bit1_bits,ih]

theorem natBits (n : ℕ) : Computability.encodeNat n=n.bits := by
  generalize h : (n : Num)=v
  have cast : (v : ℕ)=n := by rw [←h,Num.to_of_nat]
  unfold Computability.encodeNat
  rw [h,←cast]
  cases v with
  | zero => rfl
  | pos v => exact positiveBits v

theorem binary {v : D → ℕ} (V : U e v) : Bin e (fun d => Computability.encodeNat (v d)) := by
  let divs := quotient (qfst.comp V) (qsnd (ea:=e) (eb:=unaryUnit))
  have hDigit : Bin (withIndex e) (fun p : D × ℕ => digit (halve (v p.1) p.2)) :=
    ((qeq divs (qconst 0)).ite (qconst []) (bitWord (qeq (qmod divs (qconst 2)) (qconst 1)))).of_eq (by intro p; simp [digit])
  exact (V.build_flatMap_bool hDigit).of_eq (fun d => (digits (v d) (v d) le_rfl).trans (natBits (v d)).symm)

end OrderedSwaps.Cost

