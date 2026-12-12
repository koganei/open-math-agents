#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$source_dir/FiniteComposition.lean" "$source_dir/Combined.lean" "$tmp/"
# Each submission conventionally ends in OMA.solution. Give those two declarations
# distinct names so both modules can be imported in the same Lean environment.
sed 's/theorem OMA.solution :/theorem PathExtension.checkedGraph :/' "$source_dir/proofs/mo-267038.R2.H3.lean" > "$tmp/QueryGraph.lean"
sed 's/theorem OMA.solution :/theorem PathExtension.checkedWitness :/' "$source_dir/proofs/mo-267038.R2.H4.lean" > "$tmp/QueryWitness.lean"
upstream='https://raw.githubusercontent.com/TankTechnology/CLRS-Lean/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_1_Polynomial_Time/Composition.lean'
curl --fail --silent --show-error --location --retry 2 "$upstream" > "$tmp/PriorComposition.lean"
python3 -I "$source_dir/adapt_composition.py" "$tmp/PriorComposition.lean"
(cd "$OMA_FC" && lake env bash -s -- "$tmp" <<'LEAN'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${LEAN_PATH:-}"
for module in QueryGraph QueryWitness PriorComposition FiniteComposition Combined; do
  if ! lean -R "$1" -o "$module.olean" "$module.lean" > "$module.log"; then cat "$module.log"; exit 1; fi
done
python3 -I - <<'AUDIT'
from pathlib import Path
for path in Path(".").glob("*.log"):
    log=path.read_text()
    assert "sorryAx" not in log and "declaration uses 'sorry'" not in log and "error:" not in log, log
    if path.stem!="PriorComposition": assert "warning" not in log,log
log=Path("Combined.log").read_text()
for name in ("finite_composition","finish_from_machines","one_hot_second","membership_from_verifier"):
    expected=f"'PathExtension.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert expected in log,log
print(log.strip())
AUDIT
LEAN
)
