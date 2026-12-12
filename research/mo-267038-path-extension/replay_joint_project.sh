#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
clrs=$(cd "${2:?pass the pinned CLRS-Lean checkout}" && pwd)
fc=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -I "$src/prepare_cook_levin.py" "$clrs" "$tmp/external"
python3 "$src/prepare_joint_bridge.py" "$tmp/joint"
mkdir -p "$tmp/joint/OMAStatements" "$tmp/joint/OMAReductions"
cp "$src/statements/mo-267038.lean" "$tmp/joint/OMAStatements/S_mo_267038.lean"
cp "$src/reductions/mo-267038.R2.lean" "$tmp/joint/OMAReductions/R_mo_267038_R2.lean"
cp "$src/proofs/mo-267038.R2.H1.lean" "$tmp/joint/H1Candidate.lean"
sed 's/^theorem OMA.solution :/theorem PathExtension.project_equivalence :/' "$src/proofs/mo-267038.R2.H3.lean" >"$tmp/joint/OfficialGraphFacts.lean"
python3 "$src/prepare_board433.py" "$tmp/joint/Board433.lean"
python3 "$src/prepare_canonical_grid.py" "$tmp/joint/CanonicalGrid.lean"
cp "$src"/{CanonicalData,CanonicalParser,CanonicalLanguage,CanonicalBits,CanonicalAccess,CanonicalReduction}.lean "$tmp/joint/"
cd "$fc"
lake env lean --version
(cd "$src"; sha256sum statements/mo-267038.lean reductions/mo-267038.R2.lean proofs/mo-267038.R2.H{1,3,4}.lean)
section=CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs
lake env python3 -I "$src/port_dependencies.py" "$tmp/external" "$section.ThreeCNFSourceHardness" "$section.PolyBuilder.StatefulFlatMap" "$section.PolyBuilder.FixedPairSameInputConcat" "$section.PolyBuilder.ExactPolynomialClock" "$section.PolyBuilder.ListPairEq"
lake env bash -s -- "$tmp" <<'BUILD'
set -euo pipefail
cd "$1/joint"
export LEAN_PATH="$1/joint:$1/external/lib:${LEAN_PATH:-}"
check() {
  local m=$1
  if ! lean -R "$PWD" -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then cat "$m.log"; return 1; fi
}
for m in OMAStatements/S_mo_267038 OMAReductions/R_mo_267038_R2 H1Candidate OfficialGraphFacts Board433 CanonicalData CanonicalParser CanonicalLanguage CanonicalBits CanonicalAccess CanonicalGrid CanonicalReduction; do
  check "$m"
done
while read -r m; do check "$m"; done <modules.txt
check JointGraph
python3 -I - <<'PY'
from pathlib import Path
for f in [*Path('.').glob('*.log'), *Path('CookBridge').glob('*.log'), *Path('OMAReductions').glob('*.log')]:
    text=f.read_text()
    assert not any(bad in text for bad in ['warning:', 'error:', 'sorryAx']), (f, text)
source=Path('JointGraph.lean').read_text()
names=[l.split()[-1] for l in source.splitlines() if l.startswith('#print axioms ')]
for name,line in zip(names,Path('JointGraph.log').read_text().splitlines(),strict=True):
    assert line=="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]", line
    print(line)
PY
BUILD
