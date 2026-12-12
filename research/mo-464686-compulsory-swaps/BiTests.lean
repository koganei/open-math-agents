import BiConclusion
open OrderedSwaps OMA.S_mo_464686

def unpack (s : String) := s.toList.map (· == '1')
def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args[0]!
  let mut count := 0
  let mut outputs := 0
  let mut pass := 0
  let mut fail := 0
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [tag,src,a,b] := line.splitOn "," | throw (IO.userError "bad vector")
    let w := unpack src
    if tag=="W" then
      let lifted := Private.write w
      unless lifted == unpack a do throw (IO.userError s!"private switch mismatch on {src}")
      let some s := Words.parseInput lifted | throw (IO.userError "invalid private switch output")
      let g := Words.plan s
      let final := encodeInstance g.target3 g.moves3
      unless final == unpack b do throw (IO.userError s!"compiler mismatch on {src}")
      outputs := outputs+1
      count := count+final.length
    else
      let ok := Bipartite.check (w,unpack a)
      unless tag=="C" && ok==(b=="1") do throw (IO.userError s!"verifier mismatch on {src} and {a}")
      if ok then pass := pass+1 else fail := fail+1
  IO.println s!"Lean matched {outputs} private-switch outputs and {count} final bits."
  IO.println s!"Lean matched {pass} accepting and {fail} rejecting two-color witness tests."
