#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$src/proofs" "$src/reductions" "$src/statements" "$tmp/"
cd "$tmp"
if ! tools/check.sh proofs/mo-267038.R2.H3.lean verdict.json; then cat verdict.json; exit 1; fi
python3 -I - "$src" <<'PY'
import json,sys
from pathlib import Path
r=json.loads(Path('verdict.json').read_text())
assert r['verdict']=='accepted' and 'warning:' not in r['log'],r
print(r['file'],r['reason'])
h3=Path('proofs/mo-267038.R2.H3.lean').read_text()
for name in ['PlanarCube','CubeGraft','CubeOutput','CubeDrawing','CubeCounting','CubeBijection']:
    source=(Path(sys.argv[1])/(name+'.lean')).read_text().splitlines()
    checked='\n'.join(l for l in source if not l.startswith(('import ','#print '))).strip()
    assert h3.count(checked)==1,name
PY
mkdir -p OMAStatements OMAReductions
cp statements/mo-267038.lean OMAStatements/S_mo_267038.lean
cp reductions/mo-267038.R2.lean OMAReductions/R_mo_267038_R2.lean
cp proofs/mo-267038.R2.H1.lean H1Candidate.lean
sed 's/^theorem OMA.solution :/theorem PathExtension.project_equivalence :/' proofs/mo-267038.R2.H3.lean >OfficialGraphFacts.lean
printf '%s\n' 'import OfficialGraphFacts' >CubeOutput.lean
cp CubeOutput.lean CubeDrawing.lean
cp CubeOutput.lean CubeBijection.lean
python3 "$src/prepare_board433.py" "$tmp/Board433.lean"
cp "$src"/{CubeBits,CubeQueries,CubeWriter,CubeWriterCases,PlaneNeighborhoods,CubeChart,CubeInterior,PlaneSubstitution,PlaneBoard,PlaneWord,RegisteredCounting}.lean "$tmp/"
python3 -I "$src/planar_cube_cases.py" >counts.log
diff -u "$src/planar-counts.log" counts.log
cat counts.log
python3 -I "$src/planar_cube_cases.py" --vectors >vectors.csv
cd "$OMA_FC"
lake env bash -s -- "$tmp" "$src" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${LEAN_PATH:-}"
for m in OMAStatements/S_mo_267038 OMAReductions/R_mo_267038_R2 H1Candidate OfficialGraphFacts CubeOutput CubeDrawing CubeBijection Board433 CubeBits CubeQueries CubeWriter CubeWriterCases PlaneNeighborhoods CubeChart CubeInterior PlaneSubstitution PlaneBoard PlaneWord RegisteredCounting; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - "$2" <<'PY'
from pathlib import Path
import sys
src=Path(sys.argv[1])
proofs=['construct','recover','equivalence','order','word_iff','promise','Writer.machine','Writer.result','Writer.output_promise',
        'Counting.pathEquiv','Counting.partitionEquiv','Counting.equal_counts','Drawing.cube_edges','Drawing.vertices_injective','Drawing.no_crossing','Drawing.no_foreign_vertex','Drawing.ports_on_boundary','Plane.disjoint_neighborhoods','Plane.insert_cubes','Plane.board_plane',
        'Plane.graph_plane','Plane.serialized_plane','Counting.wirePartsEquiv','Counting.freeColorEquiv','Counting.unmarked_counts']
p=Path('PlanarAudit.lean')
p.write_text('import PlaneWord\nimport RegisteredCounting\n'+'\n'.join('#print axioms PathExtension.PlanarCube.'+n for n in proofs)+'\n')
PY
lean PlanarAudit.lean >audit.log
python3 -I - <<'PY'
from pathlib import Path
for f in [*Path('.').glob('*.log'),*Path('OMAReductions').glob('*.log')]:
    log=f.read_text()
    assert not any(x in log for x in ['error:', 'warning:', 'sorryAx']), (f,log)
names=[l.split()[-1] for l in Path('PlanarAudit.lean').read_text().splitlines() if l.startswith('#print axioms ')]
for name,l in zip(names,Path('audit.log').read_text().splitlines(),strict=True):
    assert l.startswith("'"+name+"' "),l
    if 'depends on axioms:' in l:
        assert set(l.split('[')[1].split(']')[0].split(', '))<={'Classical.choice','propext','Quot.sound'},l
    else:
        assert 'does not depend on any axioms' in l,l
print(Path('audit.log').read_text(),end='')
PY
lean --run CubeWriterCases.lean vectors.csv >serialization.log
diff -u "$2/planar-writer.log" serialization.log
cat serialization.log
BUILD
