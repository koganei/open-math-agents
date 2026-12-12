import NativeGraph
import DecodeMachine
import NormalizeCNF

open PathExtension
open PathExtension.ThreeCNF
open CLRS.Chapter34 (CNFSym decodeCNF encCNF)
open CLRS.Chapter34.Turing.PolyBuilder

def naeTest {v m} (φ : Formula.Instance v m) : Bool :=
  (List.finRange (2^v)).any fun mask =>
    let α := fun i : Fin v => Nat.testBit mask.val i.val
    (List.finRange m).all fun c => Clause.nae (Formula.value α (φ c 0)) (Formula.value α (φ c 1)) (Formula.value α (φ c 2))

def testCNF (xs : List CNFSym) : Bool :=
  match Formula.padded (toCNF (decodeCNF xs)) with
  | none => false
  | some ts => naeTest (Formula.splitOr (Formula.fromTriples ts))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the binary CNF vectors")
  let mut count := 0
  let mut yes := 0
  let mut invalid := 0
  for row in (← IO.FS.readFile file).splitOn "\n" do
    unless row.isEmpty do
      let [input,expected,accept] := row.splitOn "," | throw (IO.userError "invalid vector format")
      let bits := input.toList.map (·=='1')
      let decoded := readBits bits
      let checkedPackets := rewriteStatefulFlatMap groupMachine bits
      unless checkedPackets.mapM id == decoded do throw (IO.userError s!"Packet mismatch at {count+1}")
      match decoded with
      | none =>
        unless expected=="x" && accept=="0" do throw (IO.userError s!"False rejection at {count+1}")
        invalid := invalid+1
      | some xs =>
        let rebuilt := encCNF (decodeCNF xs)
        unless Normalize.run Normalize.Mode.outside xs==rebuilt do throw (IO.userError s!"Canonicalizer mismatch at {count+1}")
        unless expected != "x" && BlockCode.word columns rebuilt==expected.toList.map (·=='1') do
          throw (IO.userError s!"Decoded clauses disagree at {count+1}")
        let observed := testCNF xs
        unless observed==(accept=="1") do throw (IO.userError s!"Satisfiability mismatch at {count+1}")
        if observed then yes := yes+1
      count := count+1
  IO.println s!"{count} binary words matched independent parsing and satisfiability checks: {yes} accepted, {count-yes} rejected, including {invalid} invalid binary encodings."
