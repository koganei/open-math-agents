import CubeWriter
open PathExtension PathExtension.PlanarCube.Writer
open PathExtension.BoardAccess (Data input numPaths)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the independently generated cube outputs")
  let mut count := 0
  let mut bits := 0
  let mut paths := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let [source,expected] := line.splitOn "," | throw (IO.userError "invalid cube vector")
      let word := source.toList.map (·=='1')
      let some (n,w) := readHeader word | throw (IO.userError "invalid cubic source header")
      let some cells := sourcePayload n w | throw (IO.userError "invalid source table")
      let d : Data := ⟨n,cells⟩
      unless input d == word do throw (IO.userError "source table failed to round-trip")
      let out := layout.word d
      unless out==expected.toList.map (·=='1') do throw (IO.userError s!"incorrect cube serialization on case {count+1}")
      count := count+1
      bits := bits+out.length
      paths := paths+numPaths d
  IO.println s!"All {bits} output bits matched on {count} independently constructed cubic tables with {paths} prescribed paths."

