#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
cd "$src"
sha256sum -c complete.sha256
if [ -n "${2:-}" ]; then
  mkdir -p "$2"
  work=$(cd "$2" && pwd)
else
  work=$(mktemp -d)
  trap 'rm -rf -- "$work"' EXIT
fi
python3 -I joint.py "$work"
cd "$OMA_FC"
lake env bash -euo pipefail -c '
  work=$1
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r mod; do
    printf "Checking %s\n" "$mod"
    lean -R "$work" -o "$work/$mod.olean" "$work/$mod.lean" 2>&1 | tee "$work/$mod.log"
  done < "$work/modules"
' _ "$work"
python3 -I - "$work" <<'PY'
import sys
from pathlib import Path
p=Path(sys.argv[1])
log=(p/'Conclusion.log').read_text()+(p/'Efficient.log').read_text()
for name in ['formula','table','routing','sourceHard','member','clock','correct','npComplete','efficient_iff']:
    line=next(l for l in log.splitlines() if l.startswith("'SwapsCheck."+name+"' "))
    assert line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]'),line
assert "sorryAx" not in log
assert not any('warning:' in (p/(f+'.log')).read_text() for f in (p/'modules').read_text().splitlines() if not f.startswith('OMAStatements'))
print("The complete registered theorem checks with the three standard axioms.")
PY
python3 -I "$src/routing_cases.py" > "$work/routing-expected.log"
diff -u "$src/routing-expected.log" "$work/routing-expected.log"
cat "$work/routing-expected.log"
python3 -I "$src/routing_cases.py" --vectors > "$work/routing.csv"
lake env bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; lean --run "$2/RoutingCases.lean" "$1/routing.csv"' _ "$work" "$src" > "$work/routing-tested.log"
diff -u "$src/routing-tested.log" "$work/routing-tested.log"
cat "$work/routing-tested.log"
