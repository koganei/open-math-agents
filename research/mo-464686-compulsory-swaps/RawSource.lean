import Output
namespace OrderedSwaps.Words
open OMA.S_mo_464686 Network

structure Input where
  target : List ℕ
  moves : List (ℕ × ℕ)
  perm : target.Perm (List.range target.length)
  legal : ∀ p ∈ moves, p.1<target.length ∧ p.2<target.length ∧ p.1≠p.2

def Input.tgt (s : Input) : Equiv.Perm (Fin s.target.length) where
  toFun j := ⟨s.target.get j,List.mem_range.mp (s.perm.mem_iff.mp (List.get_mem ..))⟩
  invFun j := ⟨s.target.idxOf j.val,List.idxOf_lt_length_of_mem (s.perm.mem_iff.mpr (List.mem_range.mpr j.isLt))⟩
  left_inv := by
    intro j
    apply List.nodup_iff_injective_get.mp (s.perm.nodup_iff.mpr List.nodup_range)
    exact List.idxOf_get _
  right_inv := by intro j; exact Fin.ext (List.idxOf_get _)

def Input.board (s : Input) : Board s.moves.length s.target.length 0 where
  a i := ⟨(s.moves.get i).1,(s.legal _ (List.get_mem ..)).1⟩
  b i := ⟨(s.moves.get i).2,(s.legal _ (List.get_mem ..)).2.1⟩
  distinct i := fun h => (s.legal _ (List.get_mem s.moves i)).2.2 (congrArg Fin.val h)
  correction := Fin.elim0

def checkInput (t : List ℕ) (ps : List (ℕ × ℕ)) : Option Input :=
  if hp : t.Perm (List.range t.length) then
    if hl : ∀ p ∈ ps, p.1<t.length ∧ p.2<t.length ∧ p.1≠p.2 then some ⟨t,ps,hp,hl⟩ else none
  else none

def parseInput (x : Word) : Option Input := do
  let (t,ps) ← read x
  if encodeInstance t ps=x then checkInput t ps else none

theorem parse_valid (s : Input) : parseInput (encodeInstance s.target s.moves)=some s := by
  cases s with
  | mk t ps hp hl =>
    simp [parseInput,read_encode,checkInput,hp]
    exact fun a b h => hl (a,b) h

theorem parse_roundtrip (w : Word) (s : Input) (h : parseInput w=some s) :
    encodeInstance s.target s.moves=w := by
  unfold parseInput at h
  cases eq:read w with
  | none => simp [eq] at h
  | some p =>
    obtain ⟨t,ps⟩ := p
    rw [eq] at h
    change (if encodeInstance t ps=w then checkInput t ps else none) = some s at h
    split at h
    next e =>
      unfold checkInput at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h; exact e
    contradiction

/-- The fixed-order source language, with a binary target list and binary endpoints.
Every input word must be the canonical serialization of its parsed data. -/
def optionalLanguage (w : Word) : Prop :=
  ∃ s : Input, parseInput w=some s ∧ s.board.optional s.tgt

def compile (w : Word) : Word :=
  match parseInput w with
  | none => []
  | some s => s.board.emit s.tgt

theorem empty_reject : ¬swapLanguage [] := by
  rintro ⟨t,ps,eq,_⟩
  have r := congrArg read eq
  rw [read_encode] at r
  change (none : Option (List ℕ × List (ℕ × ℕ)))=some (t,ps) at r
  cases r

theorem compile_exact (w : Word) : optionalLanguage w ↔ swapLanguage (compile w) := by
  cases h : parseInput w with
  | none => simp [optionalLanguage,compile,h,empty_reject]
  | some s => simp [optionalLanguage,compile,h,encoded_reduction]

end OrderedSwaps.Words
