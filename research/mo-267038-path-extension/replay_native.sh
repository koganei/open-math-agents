#!/usr/bin/env bash
# The first argument is a checkout of the pinned CLRS-Lean repository.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
clrs=$(cd "${1:?pass the pinned CLRS-Lean checkout}" && pwd)
want=9352a92ba9b1d44ad1349f9e57ac31c858ec81b8
test "$(git -C "$clrs" rev-parse HEAD)" = "$want"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -I "$src/prepare_models.py" "$src" "$tmp" native
cp "$src/NativeAnchor.lean" "$tmp/"
(
  cd "$clrs"
  if [ -z "${CLRS_OLEAN_DIR:-}" ]; then
    lake build +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.Completeness
  else
    test -s "$CLRS_OLEAN_DIR/CLRSLean/Chapter_34/Section_34_4_NP_Completeness_Proofs/GeneralClique/Completeness.olean"
  fi
  lake env bash -s -- "$tmp" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${CLRS_OLEAN_DIR:+$CLRS_OLEAN_DIR:}${LEAN_PATH:-}"
for m in OMAStatements/S_mo_267038 Machine Alphabet Frame Unframe Blocks CLRSDefs Interoperability BinarySource MachineAudit NativeAnchor; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
logs=list(Path('.').glob('*.log'))+list(Path('OMAStatements').glob('*.log'))
for l in logs:
    assert not any(w in l.read_text() for w in ('sorryAx','error:', 'warning:')),l.read_text()
lines=Path('NativeAnchor.log').read_text().splitlines()
for name in ['CLRS.Chapter34.threeCNFSat_npHard','PathExtension.ThreeCNF.decode_agrees','PathExtension.ThreeCNF.binary_three_cnf_hard']:
    line=next(l for l in lines if l.startswith("'"+name+"' "))
    assert 'depends on axioms:' in line,line
    assert set(line.split('[',1)[1].split(']',1)[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
print(Path('NativeAnchor.log').read_text().strip())
PY
BUILD
)

