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
eb3d99fca9c62dc5991cd53b1fc9718c538ba6729a73ca2cffb2bd16a3caa692 statements/mo-208020.lean
da02a52dbc2d4d3f9a50a12473e3664942dd314eec391f2b0708f3388eb6188f reductions/mo-208020.R1.lean
2df5b479044e571bb48a30df607163af144a3236f6dbe7ed995acbadd39fe5f5 proofs/mo-208020.R1.H1.lean
HASHES
if ! tools/check.sh proofs/mo-208020.R1.H1.lean result.json; then cat result.json; exit 1; fi
python3 -I - <<'PY'
import json
r=json.load(open('result.json'))
assert r['verdict']=='accepted' and 'warning' not in r['log'],r
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in r['log']
print(r['file'],r['reason'])
PY
cp proofs/mo-208020.R1.H1.lean Audit.lean
for n in growing_local_limit conditional_limit z_two z_zero joint_pos relative_bounds; do
  printf '\n#print axioms CyclicLocal.%s\n' "$n" >> Audit.lean
done
for n in joint_law hamming_entropy_bound binomial_mass integer_entropy joint_sharp original_lower exponent_obstruction; do
  printf "\n#print axioms CyclicCollision.%s\n" "$n" >> Audit.lean
done
for n in orbit_independent joint_upper full_upper diagonal_lower near_full_rate odd_prime_full prime_tail_bound prime_tail_mass prime_tail_conditional; do
  printf "\n#print axioms CyclicLong.%s\n" "$n" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - <<'PY'
from pathlib import Path
s=Path('audit.log').read_text()
assert 'warning' not in s,s
for n in ['growing_local_limit','conditional_limit','z_two','z_zero','joint_pos','relative_bounds']:
    assert "'CyclicLocal."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s,s
for n in ['joint_law','hamming_entropy_bound','binomial_mass','integer_entropy','joint_sharp','original_lower','exponent_obstruction']:
    assert "'CyclicCollision."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s,s
for n in ['orbit_independent', 'joint_upper', 'full_upper', 'diagonal_lower', 'near_full_rate', 'odd_prime_full', 'prime_tail_bound', 'prime_tail_mass', 'prime_tail_conditional']:
    assert "'CyclicLong."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s,s
print(s.strip())
PY
python3 -I "$source_dir/enumerate.py" > enumerate.log
diff -u "$source_dir/enumerate.log" enumerate.log
cat enumerate.log

python3 -I "$source_dir/collision_check.py" > collision-check.log
diff -u "$source_dir/collision-check.log" collision-check.log
cat collision-check.log

for pair in long:long_check prime-tail:prime_tail_check; do
  report=${pair%%:*}-check.log
  python3 -I "$source_dir/${pair#*:}.py" > "$report"
  diff -u "$source_dir/$report" "$report"
  cat "$report"
done
