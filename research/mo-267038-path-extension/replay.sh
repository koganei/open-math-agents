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
acec9dd9cbaf79eadd3269ed88eac4b79aa123765ff3e6e84ce58a9a98d0eec7  reductions/mo-267038.R2.lean
0b315c0c31f4dc6b05b84744c096f2e3ea45441110935399a986bd964a636e17  proofs/mo-267038.R2.H3.lean
18818c55898199a718bc99fcf1313529e2e7590d2975eb960946a1fc56d59612  proofs/mo-267038.R2.H4.lean
bba687cc8fe586a3ac418110498d2f036c9958aa00d3c7601c0c09b9ed708a1e  statements/mo-267038.lean
HASHES

for file in reductions/*.lean proofs/*.lean; do
  if ! tools/check.sh "$file" result.json; then cat result.json; exit 1; fi
  python3 -I -c 'import json; r=json.load(open("result.json")); assert r["verdict"]=="accepted" and "warning" not in r["log"],r; print(r["file"],r["reason"])'
done
audit() {
  local file=$1
  shift
  local names=("$@")
  cp "$file" Audit.lean
for theorem in "${names[@]}"; do
  printf '\n#print axioms PathExtension.%s\n' "$theorem" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
log = Path("audit.log").read_text()
assert "warning" not in log, log
for theorem in sys.argv[1:]:
    line = next(x for x in log.splitlines() if "'" + "PathExtension." + theorem + "'" in x)
    assert "sorryAx" not in line
    if "depends on axioms:" in line:
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        reported = set(line.split("[", 1)[1].split("]", 1)[0].split(", "))
        assert reported <= allowed, line
    else:
        assert "does not depend on any axioms" in line, line
print(log.strip())
PY
}
audit proofs/mo-267038.R2.H3.lean centers_bij color_of_tiling extend_iff classify_row two_port pin_unique pin_exists normalize_path original_tiling original_coloring port_rel slots_legal face_legal read_right graft_equivalence graft_cubic graft_extends recognition_encode cut_divisible no_bridges bit_reduction repaint tiling_forced coloring_forced canonical compiled_precolor ordered_bits binary_size
audit proofs/mo-267038.R2.H4.lean matrix_inj bitpath_inj same_code transcript_sound transcript_exists short_witness
python3 -I "$source_dir/verify.py" > verify.log
diff -u "$source_dir/verify.log" verify.log
cat verify.log
