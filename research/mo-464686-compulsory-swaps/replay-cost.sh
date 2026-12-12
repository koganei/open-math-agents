#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/statements"
cp "$src/statement.lean" "$tmp/statements/mo-464686.lean"
cp -a "$project/tools" "$project/data" "$src/reductions" "$tmp/"
python3 -I "$src/package_cost.py" "$tmp"
cd "$tmp"
leaf=proofs/mo-464686.R1.H3.lean
sha256sum --check - <<'HASHES'
347a1ef95d745745366cdd07194e64f0a7260f04f7d320aa0fe057f3ff114c30  statements/mo-464686.lean
1d24a0efe2b3bbc70f4df5ee70238647eadcce222fe1f059d8609acc6ce0a3cf  reductions/mo-464686.R1.lean
a0e8c78297dcfd22b6a60ef746dc30fac5d09887b10cd9296183d404ab1f1d9d  proofs/mo-464686.R1.H3.lean
HASHES
cmp "$leaf" "$src/$leaf"
if ! tools/check.sh "$leaf" verdict.json; then cat verdict.json; exit 1; fi
python3 -I -c 'import json; r=json.load(open("verdict.json")); assert r["verdict"]=="accepted" and "warning" not in r["log"],r; print(r["file"],r["reason"])'
cp "$leaf" CostProof.lean
names=(quotient binary bounded_reader layout_eq writeMachine write_exact writer_obligation)
for name in "${names[@]}"; do printf '\n#print axioms OrderedSwaps.Cost.%s\n' "$name" >> CostProof.lean; done
runlean() {
  (cd "$OMA_FC" && lake env bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"' _ "$tmp" "$@")
}
runlean -R "$tmp" -o "$tmp/CostProof.olean" "$tmp/CostProof.lean" > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
lines=Path("audit.log").read_text().splitlines()
assert len(lines)==len(sys.argv)-1, lines
for line,name in zip(lines,sys.argv[1:]):
    assert line.startswith("'OrderedSwaps.Cost."+name+"' "),line
    assert line.endswith("does not depend on any axioms") or set(line.split("[",1)[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line
    print(line)
PY
python3 -I "$src/writer_cases.py" --vectors > vectors.csv
python3 -I "$src/writer_cases.py" > census.log
diff -u "$src/cost-expected.log" census.log
sed '1s/^import EmitCost$/import CostProof/' "$src/CostCases.lean" > CostCases.lean
runlean --run "$tmp/CostCases.lean" "$tmp/vectors.csv" > cost.log
diff -u census.log cost.log
cat cost.log

