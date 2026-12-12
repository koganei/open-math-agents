#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -a "$project/tools" "$project/data" "$source_dir/proofs" "$source_dir/reductions" "$source_dir/statements" "$tmp/"
cd "$tmp"
sha256sum --check - <<'HASHES'
dfb23b9e9dbb24ba6b226145cf5fd8741249b7bf8640d7045e6890fa469c345d proofs/mo-295408.R1.H2.R1.H2.R1.H1.lean
3f11b7b20bb340c113a1f03cd95eb1bacda57c122d92e509244a65078e0bb615 reductions/mo-295408.R1.H2.R1.H2.R1.lean
c8355792a336272813011c2cb9b1330d7562f8c57da207607a29d9793a87315c reductions/mo-295408.R1.H2.R1.lean
c21c962f223108c9bb92163b6a10d787d44994a1668ce4eb3f603de28bd03d7f reductions/mo-295408.R1.lean
c08841171df105fa708267872cc1cec630cd068d161ac3ec8cc3bde66a3b4e99 statements/mo-295408.lean
HASHES
for checked in reductions/mo-295408.R1.H2.R1.H2.R1.lean proofs/mo-295408.R1.H2.R1.H2.R1.H1.lean; do
  if ! tools/check.sh "$checked" result.json; then cat result.json; exit 1; fi
  python3 -I - <<'PY'
import json
r = json.load(open("result.json"))
assert r["verdict"] == "accepted" and "warning" not in r["log"], r
assert "[propext, Classical.choice, Quot.sound]" in r["log"], r
print(r["file"], r["reason"])
PY
done
cp "$source_dir/MatrixTransfer.lean" Audit.lean
names=(Double.weighted_identity General.stabilizer_le General.profile_criterion General.bounded_far General.ordered_weight General.mass_bounds General.matrices_count General.matrix_baseline General.repeat_sample General.repeat_mass General.negligible_repeats General.matrix_band_suffices General.correction_abs General.moment_bounds General.expansion_to_band General.sparse_expansion_suffices)
for theorem in "${names[@]}"; do
  printf '\n#print axioms Minority.%s\n' "$theorem" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
log = Path("audit.log").read_text()
assert "warning" not in log, log
for theorem in sys.argv[1:]:
    line = next(x for x in log.splitlines() if "'" + "Minority." + theorem + "'" in x)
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
