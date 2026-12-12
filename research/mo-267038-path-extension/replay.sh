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
bdafbaea0d9007a04d8b18ec66013a86ed9c360048f0b36e68dbcb18cab9f4c9  proofs/mo-267038.R2.H3.lean
b811b395f3303764d7f73ca79513095494fd104f585f89ff8302425fa3445fee  proofs/mo-267038.R2.H4.lean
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
audit proofs/mo-267038.R2.H3.lean centers_bij color_of_tiling extend_iff classify_row two_port pin_unique pin_exists normalize_path original_tiling original_coloring port_rel slots_legal face_legal read_right graft_equivalence graft_cubic graft_extends recognition_encode cut_divisible no_bridges bit_reduction repaint tiling_forced coloring_forced canonical compiled_precolor ordered_bits binary_size cross_bit compiled_word compile_correct compile_size read_symbol source_payload table_correct conflict_impossible reduce_exact reduce_colored reduce_target lift_source
audit proofs/mo-267038.R2.H4.lean matrix_inj bitpath_inj same_code transcript_sound transcript_exists short_witness read_header blocks_flat find_label parse_path packet_complete packet_sound ball_exact ball_reachable bridge_correct parts_test verifier_exact recognition_verifier verifier_machine
python3 -I "$source_dir/verify.py" > verify.log
diff -u "$source_dir/verify.log" verify.log
cat verify.log

python3 -I "$source_dir/witness_cases.py" > witness.csv
cat proofs/mo-267038.R2.H4.lean "$source_dir/driver.lean.txt" > RunVerifier.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunVerifier.lean" "$tmp/witness.csv") > interpreter.log
diff -u "$source_dir/interpreter.log" interpreter.log
cat interpreter.log
python3 -I "$source_dir/reduction_cases.py" > reduction.csv
cat proofs/mo-267038.R2.H3.lean "$source_dir/compile_driver.lean.txt" > RunCompile.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunCompile.lean" "$tmp/reduction.csv") > compare.log
diff -u "$source_dir/compare.log" compare.log
cat compare.log
