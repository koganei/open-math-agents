import Subsequence
namespace OrderedSwaps.Words
open OrderedSwaps.Network OMA.S_mo_464686

/-- An arithmetic specification of the two-copy graph, suitable for a streaming
binary compiler. Vertices are numbered row by row, then by cleanup pair. -/
def written (t : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let n := t.length
  let m := ps.length
  let w := n+n
  let k := m+m
  let gates := ps ++ ps.map (fun p => (n+p.1,n+p.2))
  let pin (i : ℕ) := gates[i]?.getD (0,0)
  let pos (i j : ℕ) := w*i+j
  let port (i b : ℕ) := pos (k+1) 0+2*i+b
  let old := (List.range k).flatMap fun i =>
    (List.range w).map fun j => if j=(pin i).1 then port i 0 else if j=(pin i).2 then port i 1 else pos (i+1) j
  let last := t ++ t.map (n+·)
  let parked := (List.range k).flatMap fun i => [pos (i+1) (pin i).1,pos (i+1) (pin i).2]
  let layers := (List.range k).flatMap fun i =>
    ((List.range w).map fun j => (pos i j,pos (i+1) j)) ++
    [(pos i (pin i).1,pos i (pin i).2),(pos i (pin i).1,port i 0),(pos i (pin i).2,port i 1)]
  let cleanup := (List.range m).flatMap fun i =>
    let x := port i 0
    let c := (x,port (m+i) 0)
    let b := (x,port i 1)
    let d := (x,port (m+i) 1)
    [c,c,b,b,d,d]
  (old ++ last ++ parked,layers ++ cleanup)

end OrderedSwaps.Words
