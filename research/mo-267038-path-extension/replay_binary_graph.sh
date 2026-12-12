#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
fc=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/OMAReductions" "$tmp/OMAStatements"
cp "$src/reductions/mo-267038.R2.lean" "$tmp/OMAReductions/R_mo_267038_R2.lean"
cp "$src/statements/mo-267038.lean" "$tmp/OMAStatements/S_mo_267038.lean"
cp "$src/proofs/mo-267038.R2.H1.lean" "$tmp/H1Candidate.lean"
sed 's/^theorem OMA.solution :/theorem PathExtension.project_equivalence :/' "$src/proofs/mo-267038.R2.H3.lean" >"$tmp/OfficialGraphFacts.lean"
python3 "$src/prepare_board433.py" "$tmp/Board433.lean"
python3 "$src/prepare_canonical_grid.py" "$tmp/CanonicalGrid.lean"
cp "$src"/{CanonicalData,CanonicalParser,CanonicalLanguage,CanonicalBits,CanonicalAccess,CanonicalReduction,CanonicalSourceCases}.lean "$tmp/"
python3 -I "$src/canonical_source_cases.py" >"$tmp/words.csv"
python3 -I "$src/canonical_grid_cases.py" >"$tmp/grid.csv"
cd "$fc"
lake env bash -s -- "$tmp" "$src" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${LEAN_PATH:-}"
for m in OMAStatements/S_mo_267038 OMAReductions/R_mo_267038_R2 H1Candidate OfficialGraphFacts Board433 CanonicalData CanonicalParser CanonicalLanguage CanonicalBits CanonicalAccess CanonicalGrid CanonicalReduction CanonicalSourceCases; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
for f in Path('.').rglob('*.log'):
    if f.as_posix() == 'OMAStatements/S_mo_267038.log':
        # The registered question has the standard placeholder in its original conclusion.
        continue
    out = f.read_text()
    assert not any(s in out for s in ['warning:', 'error:', 'sorryAx']), (f, out)
source = Path('CanonicalReduction.lean').read_text()
names = [l.split()[-1] for l in source.splitlines() if l.startswith('#print axioms ')]
for name, line in zip(names, Path('CanonicalReduction.log').read_text().splitlines(), strict=True):
    assert line == "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]", line
    print(line)
PY
lean --run CanonicalSourceCases.lean words.csv grid.csv >cases.log
diff -u "$2/binary-graph-expected.log" cases.log
cat cases.log
BUILD
