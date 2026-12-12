"""Stage the upstream Mathlib-only Cook–Levin and monotone NAE proofs for this problem."""
from pathlib import Path
import argparse
import hashlib

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
raw = args.source.read_bytes()
assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == '724300db3f54f2828fe3ad8960f5034375f26ef2'
lines = raw.decode().splitlines(keepends=True)
def part(start, end):
    return ''.join(lines[start-1:end])
notice = """/-!
Adapted from @jonradoff’s Mathlib-only proof of mo-156324.R1.H2
(upstream Git blob 724300db3f54f2828fe3ad8960f5034375f26ef2).
Its machine and Cook–Levin library is adapted from Google DeepMind’s formal-papers
(PaperLib, commit e40841e338), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). This extraction reuses the upstream
proofs of 3-SAT hardness and the monotone NAE conversion, omits the directed-cycle
gadgets, and specializes the source bridge to the registered path language.
-/"""
components = [part(31, 7750), part(7898, 7911), 'end Ring\nend P156\n',
              part(8051, 8338), 'end V\nend P156\n', part(8403, 8478)]
body = '\n'.join(components).replace('OMA.S_mo_156324', 'OMA.S_mo_267038')
# Apply the project linter's local fixes where the accepted source carries warnings.
body = body.replace('simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]',
                    'simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]', 1)
first, rest = body.split('namespace TM2Fin', 1)
finite, last = rest.split('end TM2Fin', 1)
finite = finite.replace('fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr', 'fun _ hs => Or.inr (Or.inr (Set.mem_iUnion.mpr')
for instance in ('tm.σFin', 'tm.ΛFin', 'tm.Γk₀Fin', 'tm.kDecidableEq'):
    finite = finite.replace('letI := ' + instance, 'let := ' + instance)
finite = finite.replace('haveI : Finite (tm.Γ tm.k₁)', 'have : Finite (tm.Γ tm.k₁)')
body = first + 'namespace TM2Fin' + finite + 'end TM2Fin' + last
body = body.replace('simp [toS3] <;> rfl', 'simp [toS3]; rfl')
for name in ('cnv','cnm','clv','c1v','c2v','c3v','c1p','c2p','c3p'):
    body = body.replace('\ntheorem '+name+' ', '\nomit [Finite αΓ] in\ntheorem '+name+' ')
args.output.write_text('import OMAReductions.R_mo_267038_R2\n\n' + notice + '\n\n' + body)

