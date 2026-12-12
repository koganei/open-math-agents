import NativeAnchor

namespace PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym)

def unpack3 : Bool → Bool → Bool → Option CNFSym
  | false,false,false => some .clauseMark
  | false,false,true => some .posMark
  | false,true,false => some .negMark
  | false,true,true => some .varMark
  | true,false,false => some .endMark
  | _,_,_ => none

def readBits : List Bool → Option (List CNFSym)
  | [] => some []
  | a::b::c::rest => do
    let s ← unpack3 a b c
    let tail ← readBits rest
    return s :: tail
  | _ => none

theorem read_word (xs : List CNFSym) : readBits (BlockCode.word columns xs)=some xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have step : readBits (BlockCode.word columns (s::xs)) =
        (readBits (BlockCode.word columns xs)).bind (fun ys => some (s::ys)) := by cases s <;> rfl
    rw [step,ih]; rfl


theorem read_sound {bits : List Bool} {xs : List CNFSym} (ok : readBits bits=some xs) :
    BlockCode.word columns xs=bits := by
  match bits with
  | [] =>
    change some []=some xs at ok
    cases ok; rfl
  | [a] => cases ok
  | [a,b] => cases ok
  | a::b::c::tail =>
    cases p : unpack3 a b c with
    | none => simp [readBits,p] at ok
    | some s =>
      cases q : readBits tail with
      | none => simp [readBits,p,q] at ok
      | some ys =>
        have eq : s::ys=xs := by simpa [readBits,p,q] using ok
        subst xs
        have head : columns.map (fun f => f s)=[a,b,c] := by
          cases a <;> cases b <;> cases c <;> simp [unpack3] at p <;> subst s <;> decide
        change columns.map (fun f => f s) ++ BlockCode.word columns ys = _
        rw [head,read_sound q]; rfl
termination_by bits.length

end PathExtension.ThreeCNF
