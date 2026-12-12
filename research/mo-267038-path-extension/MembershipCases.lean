import VerifierExecution
private def parseWord (s : String) : List Bool := s.toList.map (· == '1')

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "pass a CSV test vector file")
  let contents ← IO.FS.readFile input
  let mut total := 0
  let mut yes := 0
  for row in contents.splitOn "\n" do
    unless row.isEmpty do
      let [expected,x,w] := row.splitOn "," | throw (IO.userError "invalid vector")
      let actual := PathExtension.VerifierExecution.run (parseWord x,parseWord w)
      if actual != (expected == "1") then
        throw (IO.userError s!"verifier disagreement at row {total+1}")
      total := total+1
      if actual then yes := yes+1
  IO.println s!"The indexed polynomial verifier agreed on {total} raw-word pairs, including {yes} accepting transcripts and {total-yes} rejections."
