"""Specialize the checked Fiala cell formulas to the public binary NAE encoding."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
def src(name):
    return (p/(name+'.lean')).read_text()

placement=src('FialaPlacement')
a=placement.index('open Turing')
b=placement.index('def put (')
placement=placement[:a]+'''open Turing BoundedRows WordOps UnaryOps WordProgram FialaCoordinates CanonicalNAE

abbrev num := @List.length CanonicalNAE.Triple
abbrev vars (ts : List CanonicalNAE.Triple) := biggest ts+1
abbrev instanceOf := Formula.fromTriples

noncomputable def numCode : Unary encode num := clauses
noncomputable def varsCode : Unary encode vars := succ biggestMachine

theorem read_pair (ts : List CanonicalNAE.Triple) (c : Fin (num ts)) (j : Fin 3) :
    ((instanceOf ts c j).1.val,(instanceOf ts c j).2)=(varNat ts c.val j.val,positive ts c.val j.val) := by
  rw [valid_index,valid_sign]
  have limits := Formula.bounds (ts.get_mem c)
  have bound : (slot (ts.get c) j).1 < biggest ts+1 := by
    fin_cases j
    · exact Nat.lt_succ_of_le limits.1
    · exact Nat.lt_succ_of_le limits.2.1
    · exact Nat.lt_succ_of_le limits.2.2
  have value : (instanceOf ts c j)=(Fin.ofNat (biggest ts+1) (slot (ts.get c) j).1,(slot (ts.get c) j).2) := by
    fin_cases j <;> rfl
  rw [value]
  exact Prod.ext (Nat.mod_eq_of_lt bound) rfl

'''+placement[b:]
clause=src('FialaClause').replace('ThreeCNF.SharedNAE','CanonicalNAE').replace('UnaryOps CanonicalNAE','UnaryOps WordProgram CanonicalNAE')
clause=clause.replace('injective.eq_iff]\n  rfl','injective.eq_iff]')
grid=src('FialaGrid')
grid=grid[:grid.index('/-- NP-hardness of the exact binary recognition')]+'end PathExtension.FialaGrid\n'
grid=grid.replace('open ThreeCNF.SharedNAE (Triple encode graph uniform)','open CanonicalNAE (Triple encode)\nopen WordProgram (uniform)')
grid=grid.replace('ThreeCNF.SharedNAE.graph','Formula.naeGraph')
parts=['import CanonicalAccess']
for s in [placement,clause,grid]:
    parts.append('\n'.join(l for l in s.splitlines() if not l.startswith('import ')).strip())
(Path(sys.argv[1]) if len(sys.argv)>1 else p/'CanonicalGrid.lean').write_text('\n\n'.join(parts)+'\n')

