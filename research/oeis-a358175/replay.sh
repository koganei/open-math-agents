#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
mkdir -p lean/OMAStatements
cp "$project/statements/oeis-a358175.lean" statement.lean
echo '155ebbd559897f022f33df104c94d852799d3f183f343706b41e9228805ea0f7  statement.lean' | sha256sum -c -
# Keep the definitions verbatim and omit the open theorem.
sed '/^theorem main /,$d' statement.lean > lean/OMAStatements/S_oeis_a358175.lean
echo 'end OMA.S_oeis_a358175' >> lean/OMAStatements/S_oeis_a358175.lean
for m in Basic Parity Runs Masks Verifier Chunks; do cp "$src/lean/$m.lean" lean/; done
python3 -I "$src/literal.py" >literal.txt
echo '9393a80a30d6fd5f2e00d20a84523078f1b2ad83ad2b7639d099ee01a22d5e5b  literal.txt' | sha256sum -c -
awk '$1==$2 && $1>=2051' literal.txt
python3 -I "$src/certificate.py"
echo '#print axioms AliquotWalk.even_by' >>lean/WalkCert.lean
echo '#print axioms AliquotWalk.all_even' >>lean/WalkCert.lean
cd "$OMA_FC"
lake env bash -euo pipefail -c '
  root=$1
  export LEAN_PATH="$root:${LEAN_PATH:-}"
  for m in OMAStatements/S_oeis_a358175 Basic Parity Runs Masks Verifier Chunks WalkCert; do
    echo "Checking $m"
    lean -j2 -R "$root" -o "$root/$m.olean" "$root/$m.lean" 2>&1 | tee "$root/$m.log"
    if grep -q "warning:" "$root/$m.log"; then exit 1; fi
  done
' _ "$work/lean"
python3 -I - "$work/lean/WalkCert.log" <<'PY'
from pathlib import Path
import sys
audit = Path(sys.argv[1]).read_text().splitlines()
for theorem in ("ExactWalk.next_fixed", "AliquotWalk.even_by", "AliquotWalk.all_even"):
    row = next(line for line in audit if line.startswith(f"'{theorem}' depends on axioms: ["))
    assert set(row.split("[", 1)[1][:-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
print("The next fixed point after 2051 is 13427. Every positive even number occurs.")
PY
