import NumericMoves
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

theorem emit_arithmetic (s : Input) :
    s.board.emit s.tgt=encodeInstance (written s.target s.moves).1 (written s.target s.moves).2 := by
  change encodeInstance (table (label s) (goal s)) ((D s).raw.map (pairCode (label s)))=_
  rw [numeric_target,numeric_moves]

theorem correct_writer (t : List ℕ) (ps : List (ℕ × ℕ)) (valid : WellFormed t ps)
    (ne : ∀ p ∈ ps, p.1≠p.2) : optionalReach t ps ↔ swapLanguage (encodeInstance (written t ps).1 (written t ps).2) := by
  let s : Input := ⟨t,ps,valid.1,fun p hp => ⟨(valid.2 p hp).1,(valid.2 p hp).2,ne p hp⟩⟩
  have e := (source_typed s).trans (encoded_reduction s.board s.tgt)
  rw [emit_arithmetic s] at e
  exact e

theorem written_size (t : List ℕ) (ps : List (ℕ × ℕ)) :
    (written t ps).1.length=4*ps.length*t.length+2*t.length+4*ps.length ∧
    (written t ps).2.length=4*ps.length*t.length+12*ps.length := by
  simp [written,List.length_flatMap]
  constructor <;> ring

end OrderedSwaps.Words
