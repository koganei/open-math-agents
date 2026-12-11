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
c08841171df105fa708267872cc1cec630cd068d161ac3ec8cc3bde66a3b4e99 statements/mo-295408.lean
5e52b32f287bbbc636ccb21d8426eff37e3c9b9357a320cf554cc774a9e37c9e reductions/mo-295408.R2.lean
d0bb83b2510f5814adff8216fc321d235816dff6dcb87cf7f9f1b9d94ac5a470 proofs/mo-295408.R2.H1.lean
HASHES
for checked in reductions/mo-295408.R2.lean proofs/mo-295408.R2.H1.lean; do
  if ! tools/check.sh "$checked" result.json; then cat result.json; exit 1; fi
  python3 -I - <<'PY'
import json
r = json.load(open("result.json"))
assert r["verdict"] == "accepted" and "warning" not in r["log"], r
assert "[propext, Classical.choice, Quot.sound]" in r["log"], r
print(r["file"], r["reason"])
PY
done
cp proofs/mo-295408.R2.H1.lean Audit.lean
names=(inclusion_rank cascade_rank lower_perm colored_shape_comparison upgrade_inj shell_comparison window_comparison equal_iff padding_count dominant_comparison Stable.power_orbit Stable.top_term Stable.generation Stable.orbit_coeff Stable.stable_comparison Stable.one_extra Stable.extended_comparison Further.sufficient)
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
