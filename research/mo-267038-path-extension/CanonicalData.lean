import OfficialGraphFacts
namespace PathExtension.CanonicalNAE
abbrev Lit := Formula.Lit
abbrev Triple := Formula.Triple

def litBits (l : Lit) : List Bool := l.2 :: (List.replicate l.1 true ++ [false])
def lits (t : Triple) : List Lit := [t.1,t.2.1,t.2.2]
def slot (t : Triple) (j : Fin 3) : Lit := ![t.1,t.2.1,t.2.2] j
def body (t : Triple) : List Bool := (lits t).flatMap litBits
def encode (ts : List Triple) : List Bool := ts.flatMap body

abbrev State := Bool × Fin 3
def start : State := (true,0)
def advance (j : Fin 3) : Fin 3 := j+1
def next (q : State) (b : Bool) : State :=
  if q.1 then (false,q.2) else if b then q else (true,advance q.2)

end PathExtension.CanonicalNAE
