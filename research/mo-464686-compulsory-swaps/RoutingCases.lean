import Routing

def parseBits (s : String) := s.toList.map (· == '1')
def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args[0]!
  let mut n := 0
  let mut digits := 0
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [source,expected] := line.splitOn "," | throw (IO.userError "bad test case")
    let out := OrderedSwaps.Table.write (parseBits source)
    unless out==parseBits expected do throw (IO.userError s!"wrong optional switches for {source}")
    n := n+1
    digits := digits+out.length
  IO.println s!"Lean matched all {digits} optional-switch output bits for {n} cubic tables."
