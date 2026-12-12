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
cbb61bb606af3fba72ad9181b103b890ca648c3ca3f3ad4f69b4d75fd38c7017 statements/mo-187699.lean
59a77a6f5fc03313f90ca914565ebce0e221c97ddc4ca6d7c26f97f32ba85c58 proofs/mo-187699.lean
HASHES
if ! tools/check.sh statements/mo-187699.lean statement.json; then cat statement.json; exit 1; fi
python3 -I -c "import json; r=json.load(open('statement.json')); assert r['verdict']=='accepted'; print(r['file'],r['reason'])"
if ! tools/check.sh proofs/mo-187699.lean result.json; then cat result.json; exit 1; fi
python3 -I - <<'PY'
import json
r = json.load(open("result.json"))
assert r["verdict"] == "accepted" and "warning" not in r["log"], r
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in r["log"]
print(r["file"], r["reason"])
PY
cp proofs/mo-187699.lean Audit.lean
names=(no_ones count_eq exact_count simplex exp_bound inner_logs excess_nonneg excess_upper moment_small uniform_log split_ways Z_double point_volume point_lower sandwich few_large cutoff_limit factor_shrink large_model adjust_bounds parts_ratio_bounds normal_limits partition_asymptotic halve shape_error mixed_accuracy all_n_asymptotic stride_step line_degree extrapolate_eq layer_parts layer_ways layers_length scaled_extend level_compress prime_power_cofactor radix_polynomial divisor_partition_polynomial family_extrapolate two_prime_square layer_product exponent_balance cofactor_volume normalized_cofactor cofactor_leading_limit radix_degree_closed prime_cofactor_limit exact_family_degree)
for theorem in "${names[@]}"; do
  printf '\n#print axioms OMA.S_mo_187699.%s\n' "$theorem" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - "${names[@]}" <<'PY'
import sys
from pathlib import Path
log = Path("audit.log").read_text()
assert "warning" not in log, log
for theorem in sys.argv[1:]:
    line = next(x for x in log.splitlines() if "'" + "OMA.S_mo_187699." + theorem + "'" in x)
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

python3 -I "$source_dir/verify_tower.py" > verify_tower.log
diff -u "$source_dir/verify_tower.log" verify_tower.log
cat verify_tower.log
