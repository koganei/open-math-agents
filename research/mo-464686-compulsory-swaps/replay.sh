#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$tmp/"
mkdir -p "$tmp/statements"
cp "$src/statement.lean" "$tmp/statements/mo-464686.lean"
python3 -I "$src/package.py" "$tmp"
cd "$tmp"
sha256sum --check - <<'HASHES'
347a1ef95d745745366cdd07194e64f0a7260f04f7d320aa0fe057f3ff114c30  statements/mo-464686.lean
1d24a0efe2b3bbc70f4df5ee70238647eadcce222fe1f059d8609acc6ce0a3cf  reductions/mo-464686.R1.lean
b35905f06da97d5705a80e8424c04c44660cb1f2039fcc4a4dc418aca195ef21  proofs/mo-464686.R1.H4.lean
HASHES
for f in reductions/*.lean proofs/*.lean; do
  cmp "$f" "$src/$f"
  if ! tools/check.sh "$f" verdict.json; then cat verdict.json; exit 1; fi
  python3 -I -c 'import json; r=json.load(open("verdict.json")); assert r["verdict"]=="accepted" and "warning" not in r["log"],r; print(r["file"],r["reason"])'
done
cp proofs/mo-464686.R1.H4.lean Submitted.lean
run_lean() {
  (cd "$OMA_FC" && lake env bash -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"' _ "$tmp" "$@")
}
run_lean -R "$tmp" -o "$tmp/Submitted.olean" "$tmp/Submitted.lean"
printf 'import Submitted\n' > Audit.lean
names=(OrderedSwaps.Network.extract_optional OrderedSwaps.Network.typed_reduction OrderedSwaps.Words.compile_exact OrderedSwaps.Words.arbitrary_word OrderedSwaps.Words.correct_writer OrderedSwaps.Words.written_size OMA.solution)
for name in "${names[@]}"; do printf '#print axioms %s\n' "$name" >> Audit.lean; done
run_lean "$tmp/Audit.lean" > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
lines=Path("audit.log").read_text().splitlines()
assert len(lines)==len(sys.argv)-1,lines
for name,line in zip(sys.argv[1:],lines):
    assert line.startswith("'"+name+"' "),line
    assert (line.endswith("does not depend on any axioms") or
            set(line.split("[",1)[1].rstrip("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"}),line
    print(line)
PY
python3 -I "$src/independent_cases.py" > census.log
diff -u "$src/sources-tested.log" census.log
cat census.log
python3 -I "$src/independent_cases.py" --vectors > vectors.csv
sed '1s/^import RawSource$/import Submitted/' "$src/Cases.lean" > Cases.lean
run_lean --run "$tmp/Cases.lean" "$tmp/vectors.csv" > cases.log
diff -u "$src/serializer-tested.log" cases.log
cat cases.log

