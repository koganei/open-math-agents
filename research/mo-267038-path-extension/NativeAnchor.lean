import BinarySource
import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.Completeness

namespace PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym ThreeCNFSat)
open OMA.S_mo_267038

/-- Clause, positive, negative, variable and end markers have codes 000,001,010,011,100. -/
def columns : List (CNFSym → Bool) := [
  fun s => decide (s = .endMark),
  fun s => decide (s = .negMark ∨ s = .varMark),
  fun s => decide (s = .posMark ∨ s = .varMark)]

theorem columns_injective : Function.Injective (fun a => columns.map (fun f => f a)) := by
  unfold Function.Injective
  decide

def binarySAT : List Bool → Prop := BlockCode.binaryLanguage columns ThreeCNFSat

theorem three_bits (xs : List CNFSym) : (BlockCode.word columns xs).length=xs.length*3 :=
  BlockCode.length_word columns xs

theorem decode_agrees (xs : List CNFSym) :
    binarySAT (BlockCode.word columns xs) ↔ xs ∈ ThreeCNFSat :=
  BlockCode.word_mem columns _ (by decide) columns_injective xs

/-- Unconditional hardness in the exact Boolean model of the registered graph question. -/
theorem binary_three_cnf_hard : NPHard binarySAT :=
  BlockCode.binary_hard columns _ (by decide) columns_injective CLRS.Chapter34.threeCNFSat_npHard

end PathExtension.ThreeCNF

#print axioms CLRS.Chapter34.threeCNFSat_npHard
#print axioms PathExtension.ThreeCNF.decode_agrees
#print axioms PathExtension.ThreeCNF.binary_three_cnf_hard
