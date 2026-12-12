import CanonicalReduction
namespace PathExtension.CanonicalNAE.Examples
open Turing

def value (s : ℕ → Bool) (t : Triple) : Bool :=
  Clause.nae (Formula.truth s t.1) (Formula.truth s t.2.1) (Formula.truth s t.2.2)

def search (ts : List Triple) : Bool :=
  let indices := ((ts.flatMap lits).map Prod.fst).eraseDups
  (List.range (2^indices.length)).any fun n => ts.all (value (fun i => n.testBit (indices.idxOf i)))

def tag (l : Lit) := 2*l.1+if l.2 then 1 else 0

def checkWords (file : String) : IO Unit := do
  let mut count := 0
  let mut yes := 0
  let mut bad := 0
  for row in (← IO.FS.readFile file).splitOn "\n" do
    unless row.isEmpty do
      let [input,answer,sat] := row.splitOn "," | throw (IO.userError "invalid language vector")
      let w := input.toList.map (·=='1')
      let result := parse w
      let tags := result.map (fun ts => (ts.flatMap lits).map tag)
      let expected := if answer=="-" then none else some (if answer.isEmpty then [] else (answer.splitOn " ").filterMap String.toNat?)
      unless tags==expected && valid w==expected.isSome do throw (IO.userError s!"parse mismatch for {input}")
      let stream := Stream.run (PointQuery.scanSpec start next (fun q => [decide (q=start)])) w
      unless stream==[expected.isSome] do throw (IO.userError "regular validity machine disagrees")
      let ts := complete w
      unless (encode ts)==(if expected.isSome then w else encode reject) do throw (IO.userError "repair mismatch")
      unless search ts==(sat=="1") do throw (IO.userError "truth table disagrees")
      count := count+1
      if result.isNone then bad := bad+1
      if sat=="1" then yes := yes+1
  IO.println s!"{count} raw binary words: {bad} malformed, {yes} satisfiable; parser, recognizer, repair and semantics agreed."

def checkCells (file : String) : IO Unit := do
  let mut count := 0
  let mut cells := 0
  for row in (← IO.FS.readFile file).splitOn "\n" do
    unless row.isEmpty do
      let [sv,sm,input,expected] := row.splitOn "," | throw (IO.userError "invalid grid vector")
      let some v := sv.toNat? | throw (IO.userError "invalid variable count")
      let some m := sm.toNat? | throw (IO.userError "invalid clause count")
      let tags := if input.isEmpty then [] else (input.splitOn " ").filterMap String.toNat?
      let wire := tags.flatMap fun n => (decide (n%2=1)) :: (List.replicate (n/2) true++[false])
      let some ts := parse wire | throw (IO.userError "grid source rejected")
      unless FialaPlacement.num ts==m && FialaPlacement.vars ts==v do throw (IO.userError "source dimensions disagree")
      for c in [:m] do
        for j in [:3] do
          let lit := (varNat ts c j,positive ts c j)
          unless tags[c*3+j]? == some (tag lit) do throw (IO.userError "incorrect source field")
      let h := FialaGrid.grid.height ts
      let w := FialaGrid.grid.width ts
      let actual := (List.range h).flatMap (fun i => (List.range w).flatMap (fun j => symbolBits (FialaGrid.cell ts i j)))
      unless actual==expected.toList.map (·=='1') do throw (IO.userError s!"incorrect Fiala entry on formula {count+1}")
      count := count+1
      cells := cells+h*w
  IO.println s!"{cells} graph table cells agreed on {count} canonical source formulas."

end PathExtension.CanonicalNAE.Examples

def main (args : List String) : IO Unit := do
  let [words,tables] := args | throw (IO.userError "pass the source words and the grid vectors")
  PathExtension.CanonicalNAE.Examples.checkWords words
  PathExtension.CanonicalNAE.Examples.checkCells tables
