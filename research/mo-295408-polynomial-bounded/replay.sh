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
d8891441daa2cd12e5b0c8686f3d90e2b6a24ba17c1eb651cb383cd3c434c90d proofs/mo-295408.R1.H2.R2.H1.lean
850b4021ef363434d7888fc5115bf768d8a89199f5cd9d2ee031491596b42d97 reductions/mo-295408.R1.H2.R2.lean
c21c962f223108c9bb92163b6a10d787d44994a1668ce4eb3f603de28bd03d7f reductions/mo-295408.R1.lean
c08841171df105fa708267872cc1cec630cd068d161ac3ec8cc3bde66a3b4e99 statements/mo-295408.lean
HASHES
for checked in reductions/mo-295408.R1.H2.R2.lean proofs/mo-295408.R1.H2.R2.H1.lean; do
  if ! tools/check.sh "$checked" result.json; then cat result.json; exit 1; fi
  python3 -I - <<'PY'
import json
r = json.load(open("result.json"))
assert r["verdict"] == "accepted" and "warning" not in r["log"], r
assert "[propext, Classical.choice, Quot.sound]" in r["log"], r
print(r["file"], r["reason"])
PY
done
cp proofs/mo-295408.R1.H2.R2.H1.lean Audit.lean
names=(General.bounded_far General.transpose_relative General.repeat_sample General.repeat_mass General.mean_collisions General.match_lower General.matrix_grouped Rank.rank_balance Rank.rank_options Rank.two_balance Rank.balanced_min Rank.energy_exchange Rank.balanced_min_pool Rank.pool_average Rank.matrix_upper Rank.energy_lower Rank.matrix_lower Rank.density_rem Rank.unordered_upper Rank.one_sided_density Rank.cubic_all)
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
