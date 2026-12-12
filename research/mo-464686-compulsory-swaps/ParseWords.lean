import Mathlib
import OMAStatements.S_mo_464686
namespace OrderedSwaps.Words
open OMA.S_mo_464686

def split : Word → Option (Word × Word)
  | false::xs => some ([],xs)
  | true::b::xs => (split xs).map (fun p => (b::p.1,p.2))
  | _ => none

theorem split_delimited (w rest : Word) : split (delimit w++rest)=some (w,rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change (split (delimit bs++rest)).map _ = _
    rw [ih]; rfl

def chunks (back : Word) : Word → Option (List Word)
  | [] => if back=[] then some [] else none
  | false::xs => (chunks [] xs).map (back.reverse::·)
  | true::b::xs => chunks (b::back) xs
  | [true] => none

theorem chunks_delimited (back w rest : Word) : chunks back (delimit w++rest) =
    (chunks [] rest).map ((back.reverse++w)::·) := by
  induction w generalizing back with
  | nil => simp [delimit,chunks]
  | cons b bs ih =>
    change chunks (b::back) (delimit bs++rest)=_
    rw [ih]
    simp [List.append_assoc]

def readIndices (w : Word) : Option (List ℕ) := (chunks [] w).map (List.map Computability.decodeNat)

theorem chunks_indices (ns : List ℕ) : chunks [] (ns.flatMap encodeIndex) =
    some (ns.map Computability.encodeNat) := by
  induction ns with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,encodeIndex,chunks_delimited,List.reverse_nil,List.nil_append,ih]
    rfl

theorem read_indices (ns : List ℕ) : readIndices (ns.flatMap encodeIndex) = some ns := by
  simp [readIndices,chunks_indices,List.map_map,Function.comp_def]

def pairs : List ℕ → Option (List (ℕ × ℕ))
  | [] => some []
  | a::b::xs => (pairs xs).map ((a,b)::·)
  | [_] => none

def ends (p : ℕ × ℕ) := [p.1,p.2]
theorem pairs_ends (ps : List (ℕ × ℕ)) : pairs (ps.flatMap ends)=some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; simp [ends,pairs,ih]

theorem pair_encoding (ps : List (ℕ × ℕ)) :
    ps.flatMap (fun s => encodeIndex s.1 ++ encodeIndex s.2) = (ps.flatMap ends).flatMap encodeIndex := by
  simp [List.flatMap_assoc,ends]

def read (w : Word) : Option (List ℕ × List (ℕ × ℕ)) := do
  let fields ← split w
  let target ← readIndices fields.1
  let xs ← readIndices fields.2
  let ps ← pairs xs
  return (target,ps)

theorem read_encode (t : List ℕ) (ps : List (ℕ × ℕ)) : read (encodeInstance t ps)=some (t,ps) := by
  simp [read,encodeInstance,encodeWords,split_delimited,pair_encoding,read_indices,pairs_ends]

theorem language_encode (t : List ℕ) (ps : List (ℕ × ℕ)) :
    swapLanguage (encodeInstance t ps) ↔ WellFormed t ps ∧ Reachable t ps := by
  constructor
  · rintro ⟨t',ps',eq,hw,hr⟩
    have h := congrArg read eq
    simp only [read_encode,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hw,hr⟩
  · exact fun h => ⟨t,ps,rfl,h⟩

end OrderedSwaps.Words
