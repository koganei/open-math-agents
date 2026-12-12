import EmitCost
open OrderedSwaps.Cost

def readBits (s : String) := s.toList.map (· == '1')
def showBits (xs : List Bool) := String.ofList (xs.map fun b => if b then '1' else '0')
def main (args : List String) : IO Unit := do
  let file ← IO.FS.readFile args[0]!
  let mut n := 0
  let mut bits := 0
  for line in file.splitOn "\n" do
    if line.isEmpty then continue
    let [input,expected] := line.splitOn "," | throw (IO.userError "invalid vector")
    let actual := showBits (write (readBits input))
    unless actual==expected do throw (IO.userError s!"writer disagreed on {input}")
    n := n+1
    bits := bits+actual.length
  IO.println s!"{n} raw inputs and {bits} output bits for the bounded binary writer."

