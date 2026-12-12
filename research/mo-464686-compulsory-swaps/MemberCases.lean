import RegisteredMember
open OrderedSwaps.Verify

def unpackBits (s : String) := s.toList.map (· == '1')
def main (args : List String) : IO Unit := do
  let file ← IO.FS.readFile args[0]!
  let mut yes := 0
  let mut no := 0
  for line in file.splitOn "\n" do
    if line.isEmpty then continue
    let [w,c,expected] := line.splitOn "," | throw (IO.userError "invalid vector")
    let v := accepts (unpackBits w,unpackBits c)
    unless v==(expected=="1") do throw (IO.userError s!"certificate decision disagreed on {w},{c}")
    if v then yes := yes+1 else no := no+1
  IO.println s!"Lean matched {yes} accepted and {no} rejected input/certificate pairs."

