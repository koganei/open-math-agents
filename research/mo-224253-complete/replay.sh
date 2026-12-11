#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/open-math-agents
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass the project checkout directory}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
temporary=$(mktemp -d)
trap 'rm -rf -- "$temporary"' EXIT
cp -a "$project/tools" "$project/data" "$temporary/"
cd "$temporary"
mkdir proofs reductions statements
cp "$source_dir/statements/mo-224253.lean" statements/
cp "$source_dir/reductions/mo-224253.R1.lean" reductions/
cp "$source_dir/proofs/mo-224253.R1.H3.lean" "$source_dir/proofs/mo-224253.lean" proofs/
printf '%s  %s\n' 'e8f633ba9e91fcfc88493a1dbd935f331478ae1bbbaf659bfe570c4cddcc64ec' 'statements/mo-224253.lean' '4e3c862deb713dfacfe2a06a56d2a5ee27d3f0cc40a4c506075576b10f2f9aa0' 'reductions/mo-224253.R1.lean' | sha256sum --check -
printf '%s  %s\n' '72422a90f9f48a4fa04b21cdfc9e870a84c863d1d1dd25fd530685f7ba15a283' 'proofs/mo-224253.R1.H3.lean' '738a19d898f105e0bcaf983873a562bbad2228aea5fa4e99a955e65b9f6b3d29' 'proofs/mo-224253.lean' | sha256sum --check -
for file in reductions/mo-224253.R1.lean proofs/mo-224253.R1.H3.lean proofs/mo-224253.lean; do
  if ! tools/check.sh "$file" verdict.json; then cat verdict.json; exit 1; fi
  python3 -I - <<'PY'
import json
v=json.load(open('verdict.json'))
assert v['verdict']=='accepted' and 'warning' not in v['log']
assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in v['log']
print(v['file'],v['reason'])
print(v['log'].splitlines()[-1])
PY
done
"${PYTHON:-python3}" -I "$source_dir/compare.py" > compare.log
diff -u "$source_dir/compare.log" compare.log
cat compare.log

