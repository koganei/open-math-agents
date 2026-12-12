import BoundDecode
namespace OrderedSwaps.Cost
open Computability OMA.S_mo_464686 P156 OrderedSwaps.Frames

def ends (ps : List (ℕ × ℕ)) := ps.flatMap (fun p => [p.1,p.2])
def encoded (xs : List ℕ) := records (xs.map Computability.encodeNat)
theorem encoded_eq (xs : List ℕ) : encoded xs=xs.flatMap encodeIndex := by
  simp only [encoded,records,List.flatMap_map]
  rfl
theorem word_eq (t : List ℕ) (ps : List (ℕ × ℕ)) :
    encodeInstance t ps=delimit (encoded t)++encoded (ends ps) := by
  rw [encoded_eq,encoded_eq]
  simp [encodeInstance,encodeWords,ends,List.flatMap_assoc]
@[simp] theorem ends_len (ps : List (ℕ × ℕ)) : (ends ps).length=2*ps.length := by
  simp [ends,List.length_flatMap,Nat.mul_comm]

def wires (w : Word) := fields (first w)
def stages (w : Word) := fields (rest w)/2
def label (w : Word) (i : ℕ) := bounded (wires w) (field (first w) i)
def endpoint (w : Word) (i side : ℕ) := bounded (wires w) (field (rest w) (2*i+side))

@[simp] theorem wires_eq (t : List ℕ) (ps : List (ℕ × ℕ)) : wires (encodeInstance t ps)=t.length := by
  simp [wires,word_eq,encoded]
@[simp] theorem stages_eq (t : List ℕ) (ps : List (ℕ × ℕ)) : stages (encodeInstance t ps)=ps.length := by
  simp [stages,word_eq,encoded]

theorem load_value (n : ℕ) (xs : List ℕ) (legal : ∀ x∈xs,x<n) (i : ℕ) :
    bounded n (field (encoded xs) i)=xs[i]?.getD 0 := by
  simp only [encoded,field_correct,List.getElem?_map]
  cases h:xs[i]? with
  | none =>
    change bounded n (Computability.encodeNat 0)=0
    cases n with
    | zero => rfl
    | succ n => exact bounded_correct _ _ (by omega)
  | some x =>
    exact bounded_correct _ _ (legal x (List.mem_of_getElem? h))

theorem labels_eq (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps) (i : ℕ) :
    label (encodeInstance t ps) i=t[i]?.getD 0 := by
  rw [label,wires_eq,word_eq,first_correct]
  exact load_value _ _ (fun x hx => List.mem_range.mp (valid.1.mem_iff.mp hx)) i

theorem ends_get (ps : List (ℕ × ℕ)) (i : ℕ) :
    ((ends ps)[2*i]?.getD 0,(ends ps)[2*i+1]?.getD 0)=ps[i]?.getD (0,0) := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)=2*i+2 by omega, show 2*i+2+1=(2*i+1)+2 by omega]
      exact ih i

theorem lookupEnds (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps) (j : ℕ) :
    bounded (wires (encodeInstance t ps)) (field (rest (encodeInstance t ps)) j)=(ends ps)[j]?.getD 0 := by
  rw [wires_eq,word_eq,rest_correct]
  apply load_value
  intro x h
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact (valid.2 p hp).1
  · exact (valid.2 p hp).2

theorem endpoints_eq (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps) (i : ℕ) :
    (endpoint (encodeInstance t ps) i 0, endpoint (encodeInstance t ps) i 1)=ps[i]?.getD (0,0) := by
  simp only [endpoint,lookupEnds t ps valid,Nat.add_zero]
  exact ends_get ps i

variable {D A : Type} [Finite A] {e : D → List A} {w : D → Word} {i side : D → ℕ}
theorem wiresM (W : Bin e w) : U e (fun d => wires (w d)) := countFields (firstPart W)
theorem stagesM (W : Bin e w) : U e (fun d => stages (w d)) := qdiv (countFields (restPart W)) (qconst 2)
theorem labelM (W : Bin e w) (I : U e i) : U e (fun d => label (w d) (i d)) :=
  bounded_reader (readField (firstPart W) I) (wiresM W)
theorem endpointM (W : Bin e w) (I : U e i) (S : U e side) :
    U e (fun d => endpoint (w d) (i d) (side d)) :=
  bounded_reader (readField (restPart W) (qadd (qmul (qconst 2) I) S)) (wiresM W)
end OrderedSwaps.Cost

