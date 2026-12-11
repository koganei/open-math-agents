#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/open-math-agents
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?pass the project checkout directory}" && pwd)
: "${OMA_FC:=$repo/.oma/formal-conjectures}"
export OMA_FC
fc=$(cd "$OMA_FC" && pwd)
export OMA_FC="$fc"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$repo/tools" "$repo/data" "$tmp/"
mkdir "$tmp/reductions" "$tmp/proofs" "$tmp/statements"
for dir in statements proofs; do
  cp "$src/$dir/mo-195198.lean" "$tmp/$dir/"
done
cd "$tmp"
for dir in statements proofs; do
  if ! tools/check.sh "$dir/mo-195198.lean" "$dir.json"; then
    cat "$dir.json"
    exit 1
  fi
  python3 -I - "$dir" <<'PY'
import json, sys
kind = sys.argv[1]
r = json.load(open(kind + '.json'))
assert r['verdict'] == 'accepted', r
print(kind, r['reason'])
if kind == 'proofs':
    assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in r['log']
    print(r['log'].splitlines()[-1])
PY
done
py=$(command -v "${PYTHON:-python3}")
"$py" -I "$src/certificate.py" > certificate.log
diff -u "$src/certificate.log" certificate.log
"$py" -I - "$src" > repair-audit.log <<'PYRUN'
import os, runpy, sys
sys.path.insert(0, sys.argv[1])
runpy.run_path(os.path.join(sys.argv[1], 'audit_repair.py'), run_name='__main__')
PYRUN
diff -u "$src/repair-audit.log" repair-audit.log
cat certificate.log repair-audit.log
echo "Both exact certificate replays matched."
