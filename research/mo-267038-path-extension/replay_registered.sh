#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass the initialized open-math-agents checkout}" && pwd)
fc=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 "$src/prepare_registered_replay.py" "$work"
python3 -I "$src/paper_source_cases.py" >"$work/vectors.csv"
cd "$fc"
lake env bash -s -- "$work" "$src" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${LEAN_PATH:-}"
lean --version
for m in OMAStatements/S_mo_267038 OMAReductions/R_mo_267038_R2 OMAReductions/R_mo_267038_R2_H2_R1 H1Candidate OfficialGraphFacts Board433 CanonicalData CanonicalParser CanonicalLanguage CanonicalBits CanonicalAccess CanonicalGrid CanonicalReduction PaperSource PaperBridge PaperCases RegisteredRoot; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
for p in Path('.').rglob('*.log'):
    if p.as_posix()=='OMAStatements/S_mo_267038.log':
        continue
    lines=p.read_text()
    assert not any(s in lines for s in ('error:', 'warning:', 'sorryAx')), (p,lines)
names=['source_step','writer_step','registered_hardness','registered_root']
audit=Path('RegisteredRoot.log').read_text().splitlines()
for name,line in zip(names,audit,strict=True):
    assert line==f"'PathExtension.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",line
    print(line)
PY
lean --run PaperCases.lean vectors.csv >cases.log
diff -u "$2/paper-cases.log" cases.log
cat cases.log
BUILD

