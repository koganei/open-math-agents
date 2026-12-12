#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$src/reductions" "$src/statements" "$tmp/"
python3 -I "$src/prepare_models.py" "$src" "$tmp"
(cd "$tmp" && { tools/check.sh proofs/mo-267038.R2.H4.lean official.json || { cat official.json; exit 1; }; })
python3 -I - "$tmp/official.json" <<'PY'
import json,sys
r=json.load(open(sys.argv[1]))
assert r['verdict']=='accepted' and 'warning:' not in r['log'],r
print(r['file'],r['reason'])
PY
upstream='https://raw.githubusercontent.com/TankTechnology/CLRS-Lean/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_1_Polynomial_Time/Composition.lean'
curl --fail --silent --show-error --location --retry 2 "$upstream" > "$tmp/PriorComposition.lean"
python3 -I "$src/adapt_composition.py" "$tmp/PriorComposition.lean"
python3 -I "$src/extract_clrs_definitions.py" "$tmp/CLRSDefs.lean"
(cd "$OMA_FC" && lake env bash -s -- "$tmp" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${LEAN_PATH:-}"
for m in Machine PriorComposition CLRSDefs Alphabet Frame Unframe Blocks Interoperability BinarySource MachineAudit; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
for p in Path('.').glob('*.log'):
    if p.stem=='PriorComposition':continue
    assert not any(s in p.read_text() for s in ('warning:','error:','sorryAx')),p.read_text()
expected=[line.split()[-1] for line in Path('MachineAudit.lean').read_text().splitlines() if line.startswith('#print axioms ')]
report=Path('MachineAudit.log').read_text()
for name in expected:
    line=next(t for t in report.splitlines() if t.startswith("'"+name+"' "))
    if 'depends on axioms:' in line:
        assert set(line.split('[',1)[1].split(']',1)[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
    else: assert 'does not depend on any axioms' in line,line
print(report.strip())
PY
lean --run FrameDriver.lean
BUILD
)

