#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass the open-math-agents checkout directory}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$source_dir/proofs" "$source_dir/reductions" "$tmp/"
mkdir "$tmp/statements"
cp "$project/statements/mo-479342.lean" "$tmp/statements/"
cp "$project/reductions/mo-479342.R1.lean" "$tmp/reductions/"
cd "$tmp"
sha256sum --check - <<'HASHES'
7955ca6d692cefd47d811c8908cf2aed69d2a53ef412cc1cea8e741aa426211f  statements/mo-479342.lean
c22dd12e2fb7ddd04186b77a9243e1a558bb76160ca0e61e4b69e60a15f7227b  reductions/mo-479342.R1.lean
005874dc2f4b9470be6ff869058c6a0546ccb1794b2c325ae47979d46fad0d35  reductions/mo-479342.R1.H1.R1.lean
2536badf4895e47b9491217e94c2a9b2c98057c5d459cecd38b192942149892a  proofs/mo-479342.R1.H1.R1.H1.lean
HASHES
if ! tools/check.sh proofs/mo-479342.R1.H1.R1.H1.lean verdict.json; then cat verdict.json; exit 1; fi
python3 -I - <<'PY'
import json
v=json.load(open('verdict.json'))
assert v['verdict']=='accepted' and 'warning' not in v['log']
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in v['log']
print(v['file'],v['reason'])
PY
cp proofs/mo-479342.R1.H1.R1.H1.lean Audit.lean
printf '\n#print axioms SunBand.quartic_even\n#print axioms SunBand.signed_top\n#print axioms NewtonStride.large_strides\n' >> Audit.lean
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - <<'PY'
from pathlib import Path
s=Path('audit.log').read_text()
assert 'warning' not in s
for n in ['SunBand.quartic_even','SunBand.signed_top','NewtonStride.large_strides']:
    assert "'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s
print(s.strip())
PY
python3 -I "$source_dir/verify.py" > compare.log
diff -u "$source_dir/compare.log" compare.log
cat compare.log
