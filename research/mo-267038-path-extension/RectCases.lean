import RectWriter
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the completion test vectors")
  let mut checked := 0
  let mut bits := 0
  for row in (← IO.FS.readFile file).splitOn "\n" do
    unless row.isEmpty do
      let [sm,sn,source,expected] := row.splitOn "," | throw (IO.userError "invalid vector")
      let some m := sm.toNat? | throw (IO.userError "invalid row count")
      let some n := sn.toNat? | throw (IO.userError "invalid column count")
      let input := source.toList.map (· == '1')
      unless input.length==3*m*n do throw (IO.userError "bad input length")
      let cells := (PathExtension.blocks 3 (m*n) input).map PathExtension.readSymbol
      unless cells.all Option.isSome do throw (IO.userError "bad input symbol")
      let g : PathExtension.RectGrid.Grid Unit :=
        { height := fun _ => m, width := fun _ => n,
          cell := fun _ i j => ((cells[i*n+j]?).join).getD none }
      let d := PathExtension.RectGrid.asData (PathExtension.RectGrid.completed g) ()
      let actual := PathExtension.BoardAccess.input d
      unless actual == expected.toList.map (· == '1') do
        throw (IO.userError s!"Computed rectangular completion differs at row {checked+1}")
      bits := bits+actual.length
      checked := checked+1
  IO.println s!"All {bits} computed completion bits matched on {checked} independent rectangular tables, including empty sides and prescribed colors."
