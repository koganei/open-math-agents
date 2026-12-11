#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass the open-math-agents checkout directory}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
temporary=$(mktemp -d)
trap 'rm -rf -- "$temporary"' EXIT
cp -a "$project/tools" "$project/data" "$source_dir/statements" "$source_dir/proofs" "$temporary/"
cd "$temporary"
mkdir reductions
printf '%s  %s\n' 'fb563a417688f58e61bc6b1e2e7787ba30025e1b08677ab9927879cddc8f4c1e' 'statements/mo-348907.lean' '5c3b90cf2bc759042d0f3f5c03179ce044b3a0bb0f3dc0ab9fe4ed7393006011' 'proofs/mo-348907.lean' | sha256sum --check -
if ! tools/check.sh proofs/mo-348907.lean verdict.json; then cat verdict.json; exit 1; fi
python3 -I - <<'PY'
import json
v=json.load(open('verdict.json'))
assert v['verdict']=='accepted' and 'warning' not in v['log']
assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in v['log']
print(v['file'],v['reason'])
PY
cp proofs/mo-348907.lean "$temporary/Audit.lean"
printf '\n#print axioms Sulanke.all_sizes\n#print axioms Sulanke.deletionEquiv\n' >> "$temporary/Audit.lean"
(cd "$OMA_FC" && lake env lean "$temporary/Audit.lean") > "$temporary/audit.log"
python3 -I - <<'PY'
from pathlib import Path
text=Path('audit.log').read_text()
assert 'warning' not in text
for theorem in ['Sulanke.all_sizes','Sulanke.deletionEquiv']:
    assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
print(text.strip())
PY
python3 -I "$source_dir/compare.py" 9 > observed.log
diff -u "$source_dir/compare.log" observed.log
cat observed.log
