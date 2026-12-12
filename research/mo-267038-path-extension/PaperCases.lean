import PaperBridge
namespace PathExtension.PaperBridge.Cases
open Computability

def lit? (n code : ℕ) : Option (Fin n × Bool) :=
  if h : code/2<n then some (⟨code/2,h⟩,decide (code%2=1)) else none

def triples? (n : ℕ) : List ℕ → Option (List ((Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)))
  | [] => some []
  | x::y::z::xs => return (←lit? n x,←lit? n y,←lit? n z)::(←triples? n xs)
  | _ => none

def check (path : String) : IO Unit := do
  let lines := (←IO.FS.readFile path).splitOn "\n"
  let mut count := 0
  let mut bits := 0
  let mut impossible := 0
  for line in lines do
    unless line.isEmpty do
      let [num,raw,expected,answer] := line.splitOn "," | throw (IO.userError "invalid vector")
      let some n := num.toNat? | throw (IO.userError "invalid variable count")
      let tags := if raw.isEmpty then [] else (raw.splitOn " ").filterMap String.toNat?
      let some cs := triples? n tags | throw (IO.userError "invalid triple")
      let F : ThreeSATInstance := ⟨n,cs⟩
      let w := write F
      unless w==expected.toList.map (·=='1') do throw (IO.userError s!"wrong output on formula {count}")
      unless CanonicalNAE.parse w==some (clauses F) do throw (IO.userError s!"round trip on formula {count}")
      count := count+1
      bits := bits+w.length
      if answer=="0" then impossible := impossible+1
  IO.println s!"{count} independent 3-SAT/NAE truth-table comparisons, including {impossible} unsatisfiable formulas; Lean reproduced all {bits} output bits."

end PathExtension.PaperBridge.Cases

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "pass the independently generated vectors")
  PathExtension.PaperBridge.Cases.check path

