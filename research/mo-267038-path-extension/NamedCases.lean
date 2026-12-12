import NamedGraph

open PathExtension PathExtension.ThreeCNF
open PathExtension.ThreeCNF.ClauseRecords PathExtension.ThreeCNF.SharedNAE
open CLRS.Chapter34 (CNFSym Literal encLit encCNF encClause decodeCNF)
open CLRS.Chapter34.CNFSym
open CLRS.Chapter34.Turing.PolyBuilder

def showLit : Literal → String
  | .pos i => "+"++toString i
  | .neg i => "-"++toString i

def showTs (xs : List Triple) :=
  String.intercalate ";" (xs.map fun t => String.intercalate "," ((lits t).map showLit))

def selectParts (c : CLRS.Chapter34.Clause) : List (List CNFSym) :=
  let hdr := rewriteStatefulFlatMap widthSpec (payload c) ++ payload c
  [rewriteStatefulFlatMap firstSpec hdr] ++
    (List.finRange 3).map (fun j => rewriteStatefulFlatMap (selectSpec j) hdr)

def actualSplit (t : Triple) : List CNFSym :=
  let hdr := rewriteStatefulFlatMap widthSpec (body t) ++ body t
  let get (j : Fin 3) := rewriteStatefulFlatMap (selectSpec j) hdr
  let a := (get 0).flatMap tagging
  let b := (get 1).flatMap tagging
  let n := [endMark,endMark,endMark] ++ List.replicate (2*(a++b).length^2) endMark ++ a.flatMap (fun _ => [endMark,endMark])
  [clauseMark] ++ (get 0).flatMap doubled ++ (get 1).flatMap doubled ++ [posMark,varMark] ++ n ++
    [clauseMark,negMark,varMark] ++ n ++ (get 2).flatMap doubled ++ encLit (.pos 0)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the shared-name NAE vectors")
  let mut count := 0
  let mut yes := 0
  let mut repeated := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let [bits,expected,strictExpected,naeExpected] := line.splitOn "|" | throw (IO.userError "bad vector")
      let some xs := readBits (bits.toList.map (·=='1')) | throw (IO.userError "invalid binary blocks in case data")
      let f := decodeCNF xs
      let ts := strictTriples f
      unless rewriteStatefulFlatMap framing (rewriteStatefulFlatMap Normalize.spec xs) == Records.framed payload f do
        throw (IO.userError s!"Clause framing differs in case {count+1}")
      unless f.flatMap (fun c => (selectParts c).flatten) == SharedNAE.encode ts && showTs ts == strictExpected do
        throw (IO.userError s!"Clause repair differs in case {count+1}")
      unless showTs (convert ts) == naeExpected && ts.flatMap actualSplit == SharedNAE.encode (convert ts) do
        throw (IO.userError s!"Named output differs in case {count+1}")
      if ts.any (fun t => (ts.filter (fun u => u.a==t.a && u.b==t.b)).length>1) then repeated := repeated+1
      if expected=="1" then yes := yes+1
      count := count+1
  IO.println s!"{count} raw source words matched independent exact-clause and NAE encodings and truth tables: {yes} accepted, {count-yes} rejected, {repeated} with a reused ordered literal pair."

