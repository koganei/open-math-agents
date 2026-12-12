#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?pass an initialized open-math-agents checkout}" && pwd)
export OMA_FC=$(cd "${OMA_FC:-$project/.oma/formal-conjectures}" && pwd)
cd "$src"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
bash joint-check.sh "$project" "$work"
sha256sum -c three.sha256
cp Three*.lean "$work/"
python3 -I three_cases.py --vectors > "$work/three.csv"
python3 -I three_cases.py > "$work/expected"
diff -u three-expected.log "$work/expected"
cd "$OMA_FC"
lake env bash -euo pipefail -c '
  work=$1
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  for mod in ThreeStage ThreeAction ThreeRun ThreeEdges ThreeCycle ThreeIff ThreeLayout ThreeNumeric ThreeCost ThreePorts ThreeDegree ThreeBoard ThreeVerify ThreeConclusion; do
    printf "Checking %s\n" "$mod"
    lean -R "$work" -o "$work/$mod.olean" "$work/$mod.lean" 2>&1 | tee "$work/$mod.log"
    if grep -q "warning:" "$work/$mod.log"; then exit 1; fi
  done
  lean --run "$2/ThreeTests.lean" "$1/three.csv" 2>&1 | tee "$work/result"
' _ "$work" "$src"
diff -u "$work/expected" "$work/result"
python3 -I - "$work/ThreeConclusion.log" <<'PY'
from pathlib import Path
import sys
lines=Path(sys.argv[1]).read_text().splitlines()
for name in ('Network.compress','Network.typed3','Network.local_unique','Network.written_sparse',
             'Cost.Layout.sizes','Words.correct3','Subcubic.member','Subcubic.hard',
             'Subcubic.npComplete','Subcubic.efficient_iff'):
    line=next(l for l in lines if l.startswith("'OrderedSwaps."+name+"' depends on axioms: ["))
    assert set(line.split('[',1)[1][:-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
assert any(l.startswith('OrderedSwaps.Subcubic.npComplete : NPComplete simpleLanguage') for l in lines)
print("NP-completeness verified for distinct non-loop swaps with maximum degree three.")
PY
