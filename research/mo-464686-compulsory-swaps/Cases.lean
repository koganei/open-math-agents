import RawSource
open OrderedSwaps.Words OrderedSwaps.Network

def bits (s : String) : List Bool := s.toList.map (· == '1')
def emitString (xs : List Bool) := String.ofList (xs.map fun b => if b then '1' else '0')

def optionalTest (x : Input) : Bool :=
  (List.range (2^x.moves.length)).any (fun k =>
    let row := (List.finRange x.moves.length).foldl (x.board.choose (fun i => k.testBit i.val)) id
    (List.ofFn fun j => (row j).val) == x.target)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args[0]!
  let mut yes := 0
  let mut no := 0
  let mut bad := 0
  let mut count := 0
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let [source,label,expected] := line.splitOn "," | throw (IO.userError "invalid vector")
    let word := bits source
    let output := compile word
    unless emitString output == expected do throw (IO.userError s!"serializer disagreed on {source}")
    count := count + output.length
    match parseInput word with
    | none =>
      unless label=="-1" do throw (IO.userError s!"parser rejected {source}")
      bad := bad+1
    | some x =>
      let accepted := optionalTest x
      unless label==(if accepted then "1" else "0") do throw (IO.userError s!"optional solver disagreed on {source}")
      if accepted then yes := yes+1 else no := no+1
  IO.println s!"Lean matched the source classification for {yes} yes, {no} no and {bad} malformed or illegal inputs, and all {count} target bits."

