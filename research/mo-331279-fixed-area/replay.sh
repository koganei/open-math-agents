#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$source_dir/proofs" "$source_dir/statements" "$tmp/"
cd "$tmp"
sha256sum --check - <<'HASHES'
c6f7bd2e518f295c5e07aace5251fee511ef8f7cf73c27b63a634b3682feb981 statements/mo-331279.lean
d5a0f9a5b6942e0acc1c7fd0e2d9f4fb5b2417ce8ee6e9e8e9b5db71974d6e97 proofs/mo-331279.lean
HASHES
if ! tools/check.sh proofs/mo-331279.lean result.json; then cat result.json; exit 1; fi
python3 -I - <<'PY'
import json
r = json.load(open("result.json"))
assert r["verdict"] == "accepted" and "warning" not in r["log"], r
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in r["log"]
print(r["file"], r["reason"])
PY
cp proofs/mo-331279.lean Audit.lean
names=(midpoint hist_row exists_distinct support_ceiling two_large contains_optimum solver_correct score_formula conjugate_count conjugate_area two_row_minimum exact_search)
for theorem in "${names[@]}"; do
  printf '\n#print axioms OMA.S_mo_331279.%s\n' "$theorem" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
log = Path("audit.log").read_text()
assert "warning" not in log, log
for theorem in sys.argv[1:]:
    line = next(x for x in log.splitlines() if "'" + "OMA.S_mo_331279." + theorem + "'" in x)
    assert "sorryAx" not in line
    if "depends on axioms:" in line:
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        reported = set(line.split("[", 1)[1].split("]", 1)[0].split(", "))
        assert reported <= allowed, line
    else:
        assert "does not depend on any axioms" in line, line
print(log.strip())
PY
python3 -I "$source_dir/verify.py" > verify.log
diff -u "$source_dir/verify.log" verify.log
cat verify.log
