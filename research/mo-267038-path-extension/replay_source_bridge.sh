#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
clrs=$(cd "${1:?pass the pinned CLRS-Lean checkout}" && pwd)
if [ -z "${SOURCE_STAGE:-}" ]; then
  stage=$(mktemp -d)
  trap 'rm -rf -- "$stage"' EXIT
else
  mkdir -p "$SOURCE_STAGE"
  stage=$(cd "$SOURCE_STAGE" && pwd)
fi
test "$(git -C "$clrs" rev-parse HEAD)" = 9352a92ba9b1d44ad1349f9e57ac31c858ec81b8
python3 "$src/prepare_native_graph.py" "$src" "$stage"
sed 's/^import OfficialGraphFacts$/import GraphFacts/' "$src/CanonicalData.lean" >"$stage/CanonicalData.lean"
cp "$src"/{CanonicalParser,CanonicalLanguage,CanonicalSourceHardness}.lean "$stage/"
cd "$clrs"
if [ -z "${CLRS_OLEAN_DIR:-}" ]; then
  lake build +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.Completeness +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.StatefulFlatMap +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.FixedPairSameInputConcat +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.ExactPolynomialClock
fi
lake env bash -s -- "$stage" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${CLRS_OLEAN_DIR:+$CLRS_OLEAN_DIR:}${LEAN_PATH:-}"
for m in OMAStatements/S_mo_267038 Machine Alphabet Frame Unframe Blocks CLRSDefs Interoperability BinarySource NativeAnchor GraphFacts ListCNF CNFSize NativeDecode DecodeMachine NativeGraph NormalizeCNF NamedTriples RecordMachine RecordCall RecordPhases RecordRuns RecordPoly RecordNative ClauseRecords ClauseWidth ClauseSelect StrictCNF SharedNAE TagMachine SplitMachine NamedGraph CanonicalData CanonicalParser CanonicalLanguage CanonicalSourceHardness; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" >"$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
for f in Path('.').rglob('*.log'):
    out = f.read_text()
    assert not any(s in out for s in ['warning:', 'error:', 'sorryAx']), (f, out)
expected = "'PathExtension.ThreeCNF.BinaryNAE.source_hard' depends on axioms: [propext, Classical.choice, Quot.sound]"
assert Path('CanonicalSourceHardness.log').read_text().strip() == expected
print(expected)
PY
BUILD
