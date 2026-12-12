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
sha256sum -c bi.sha256
cp Three*.lean Private*.lean TwoColors.lean BiVerify.lean BiConclusion.lean "$work/"
python3 -I bi_cases.py --vectors > "$work/bi.csv"
python3 -I bi_cases.py > "$work/expected"
diff -u bi-expected.log "$work/expected"
cd "$OMA_FC"
lake env bash -euo pipefail -c '
  work=$1
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  for mod in ThreeStage ThreeAction ThreeRun ThreeEdges ThreeCycle ThreeIff ThreeLayout ThreeNumeric ThreeCost ThreePorts ThreeDegree ThreeBoard ThreeVerify ThreeConclusion Private PrivateLift PrivateWords PrivateCost TwoColors BiVerify BiConclusion; do
    printf "Checking %s\n" "$mod"
    lean -R "$work" -o "$work/$mod.olean" "$work/$mod.lean" 2>&1 | tee "$work/$mod.log"
    if grep -q "warning:" "$work/$mod.log"; then exit 1; fi
  done
  lean --run "$2/BiTests.lean" "$1/bi.csv" 2>&1 | tee "$work/result"
' _ "$work" "$src"
tail -n +2 "$work/expected" > "$work/expected-lean"
diff -u "$work/expected-lean" "$work/result"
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
lines=Path(sys.argv[1]).with_name('BiConclusion.log').read_text().splitlines()
for name in ('Private.equivalence','Private.extend_correct','Private.bipartite_source','Private.output_bi','Private.hard',
             'Bipartite.check_complete','Bipartite.check_sound','Bipartite.member','Bipartite.npComplete','Bipartite.efficient_iff'):
    line=next(l for l in lines if l.startswith("'OrderedSwaps."+name+"' depends on axioms: ["))
    assert set(line.split('[',1)[1][:-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
assert any(l.startswith('OrderedSwaps.Bipartite.npComplete : NPComplete language') for l in lines)
print("NP-completeness verified for simple bipartite graphs of maximum degree three.")
PY
