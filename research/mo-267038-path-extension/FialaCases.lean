import RegisteredHardness
open PathExtension PathExtension.ThreeCNF.SharedNAE PathExtension.FialaPlacement
open CLRS.Chapter34 (Literal)

def readLit (n : ℕ) : Literal := if n%2=1 then .pos (n/2) else .neg (n/2)

def readTriples : List ℕ → Option (List Triple)
  | [] => some []
  | a::b::c::tail => (readTriples tail).map (⟨readLit a,readLit b,readLit c⟩::·)
  | _ => none

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the canonical formula vectors")
  let mut checked := 0
  let mut cells := 0
  for row in (← IO.FS.readFile file).splitOn "\n" do
    unless row.isEmpty do
      let [sv,sm,input,expected] := row.splitOn "," | throw (IO.userError "invalid row")
      let some v := sv.toNat? | throw (IO.userError "invalid variable count")
      let some m := sm.toNat? | throw (IO.userError "invalid clause count")
      let data := if input.isEmpty then [] else (input.splitOn " ").filterMap String.toNat?
      let some ts := readTriples data | throw (IO.userError "incomplete triple")
      unless num ts==m && vars ts==v do throw (IO.userError "incorrect canonical dimensions")
      for c in [:m] do
        for j in [:3] do
          let word := RecordSelect.scan (Records.framed (fun t => CLRS.Chapter34.encLit (atSlot t (Fin.ofNat 3 j))) ts) 0 c
          unless word==LiteralAccess.word ts c j do throw (IO.userError "record access mismatch")
          let val := 2*LiteralAccess.varNat ts c j+(if LiteralAccess.positive ts c j then 1 else 0)
          unless data[c*3+j]? == some val do throw (IO.userError "literal access mismatch")
      let h := FialaGrid.grid.height ts
      let w := FialaGrid.grid.width ts
      let bits := (List.range h).flatMap (fun i => (List.range w).flatMap (fun j => symbolBits (FialaGrid.cell ts i j)))
      unless bits==expected.toList.map (·=='1') do throw (IO.userError s!"incorrect Fiala table at formula {checked+1}")
      checked := checked+1
      cells := cells+h*w
  IO.println s!"The polynomial-time construction's cell queries matched all {cells} cells on {checked} independently generated canonical formula tables."

