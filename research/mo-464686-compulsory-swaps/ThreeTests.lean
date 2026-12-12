import ThreeConclusion
open OrderedSwaps.Words OrderedSwaps.Network

def bits (s : String) : List Bool := s.toList.map (· == '1')
def optionalTest (x : Input) : Bool :=
  (List.range (2^x.moves.length)).any fun k =>
    let row := (List.finRange x.moves.length).foldl (x.board.choose (fun i => k.testBit i.val)) id
    (List.ofFn fun j => (row j).val) == x.target

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args[0]!
  let mut yes := 0
  let mut no := 0
  let mut bad := 0
  let mut count := 0
  let mut pass := 0
  let mut fail := 0
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [kind,source,b,c] := line.splitOn "," | throw (IO.userError "invalid vector")
    let w := bits source
    if kind=="W" then
      let output := match parseInput w with
        | none => []
        | some s => OMA.S_mo_464686.encodeInstance (table (num s) (finish3 s)) ((G3 s).raw3.map (pairCode (num s)))
      unless output == bits c do throw (IO.userError s!"serializer disagreed on {source}")
      count := count + output.length
      match parseInput w with
      | none =>
        unless b=="-1" do throw (IO.userError s!"parser rejected {source}")
        bad := bad+1
      | some x =>
        let accepted := optionalTest x
        unless b==(if accepted then "1" else "0") do throw (IO.userError "optional solver mismatch")
        unless OrderedSwaps.Cost.write3 w == output do throw (IO.userError "clocked writer mismatch")
        if accepted then yes := yes+1 else no := no+1
    else
      let p := (w,bits b)
      unless kind=="V" && OrderedSwaps.Verify.accepts p do throw (IO.userError "invalid unrestricted witness")
      let ok := OrderedSwaps.Subcubic.test p
      unless ok==(c=="1") do throw (IO.userError s!"degree or multiplicity mismatch on {source}")
      if ok then pass := pass+1 else fail := fail+1
  IO.println s!"Lean matched {yes} yes, {no} no and {bad} invalid inputs and {count} output bits."
  IO.println s!"Of {pass+fail} valid unrestricted witnesses, the subcubic verifier accepted {pass} and rejected {fail}."
