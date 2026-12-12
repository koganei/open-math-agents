#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/statements"
cp -a "$project/tools" "$project/data" "$src/proofs" "$src/reductions" "$src/statement.lean" "$src/complete.sha256" "$tmp/"
cd "$tmp"
sha256sum -c complete.sha256
cp statement.lean statements/mo-464686.lean
for path in reductions/mo-464686.R1.lean reductions/mo-464686.R1.H2.R1.lean proofs/mo-464686.R1.*.lean; do
  printf 'Checking %s\n' "$path"
  if ! tools/check.sh "$path" verdict.json; then cat verdict.json; exit 1; fi
  python3 -I - "$path" <<'PY'
import json,sys
with open('verdict.json') as f:
    v=json.load(f)
assert v['file']==sys.argv[1] and v['ok'] and v['verdict']=='accepted',v
assert 'warning' not in v['log'] and 'sorryAx' not in v['log'],v
print(v['file'],v['reason'])
PY
done
