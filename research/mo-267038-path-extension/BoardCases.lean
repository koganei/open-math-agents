import BoardWriter
open PathExtension PathExtension.BoardAccess

def numericOutput (d : Data) :=
  let n := total d
  List.replicate n true ++ [false] ++ ((List.range n).flatMap fun u => (List.range n).map (fun v => rawAdj d u v)) ++
    ((List.range (numPaths d)).flatMap fun k => (List.finRange 4).flatMap fun j =>
      (List.range n).map fun v => decide (v=labelNat d k j))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the independently generated graph outputs")
  let mut count := 0
  let mut bits := 0
  let mut paths := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let [valid,source,expected] := line.splitOn "," | throw (IO.userError "bad vector format")
      if valid=="1" then
        let some (n,w) := readHeader (source.toList.map (·=='1')) | throw (IO.userError "bad source header")
        let some cells := sourcePayload n w | throw (IO.userError "bad source cell table")
        let d : Data := ⟨n,cells⟩
        unless input d == source.toList.map (·=='1') do throw (IO.userError "source table failed to round-trip")
        let out := numericOutput d
        unless out==expected.toList.map (·=='1') do throw (IO.userError s!"Graph writer mismatch at source {count+1}")
        count := count+1
        bits := bits+out.length
        paths := paths+numPaths d
  IO.println s!"The indexed graph writer matched every one of {bits} bits on {count} independent cubic tables with {paths} prescribed paths."

