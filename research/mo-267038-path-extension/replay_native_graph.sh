#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
clrs=$(cd "${1:?pass the pinned CLRS-Lean checkout}" && pwd)
test "$(git -C "$clrs" rev-parse HEAD)" = 9352a92ba9b1d44ad1349f9e57ac31c858ec81b8
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 "$src/prepare_native_graph.py" "$src" "$tmp"
python3 -I "$src/binary_cnf_cases.py" >"$tmp/cases.csv"
python3 -I "$src/reduction_cases.py" >"$tmp/boards.csv"
python3 -I "$src/named_nae_cases.py" >"$tmp/named.csv"
python3 -I "$src/completion_cases.py" --vectors >"$tmp/rect.csv"
python3 -I "$src/canonical_grid_cases.py" >"$tmp/grid.csv"
python3 -I "$src/witness_cases.py" >"$tmp/witness.csv"
cd "$clrs"
if [ -z "${CLRS_OLEAN_DIR:-}" ]; then
  lake build +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.Completeness +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.StatefulFlatMap +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.FixedPairSameInputConcat +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.ExactPolynomialClock +CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.PolyBuilder.ListPairEq
fi
lake env bash -s -- "$tmp" "$src" <<'BUILD'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:${CLRS_OLEAN_DIR:+$CLRS_OLEAN_DIR:}${LEAN_PATH:-}"
for m in OMAStatements/S_mo_267038 Machine Alphabet Frame Unframe Blocks CLRSDefs Interoperability BinarySource NativeAnchor GraphFacts GridModel RegisteredGoals ListCNF CNFSize NativeDecode DecodeMachine NativeGraph NativeBounds NormalizeCNF NamedTriples RecordMachine RecordCall RecordPhases RecordRuns RecordPoly RecordNative ClauseRecords ClauseWidth ClauseSelect StrictCNF SharedNAE TagMachine SplitMachine NamedGraph FocusMachine FocusPhases FocusRows FocusPoly FocusIndex WordOps WordChoice PointQuery BoundedRows BoundedLoop UnaryOps UnaryLogic UnaryArithmetic WordLookup ArrayLookup RankSelect GraphLayout LayoutWriter BoardAccess BoardIndex BoardAdj BoardBits BoardRequests BoardWriter RectGrid RectWriter RecordSelect LiteralAccess FormulaSize FialaRing FialaCoordinates FialaPlacement FiniteChoice FialaClause FialaGrid RegisteredHardness VerifierFacts CardOne ExecutableVerifier IterMachine IterPhases IterRuns IterPoly WordArrays ArrayProofs GraphView FiniteTests PathTests IndexedTranscript PathQueries Coverage GraphLayer DepthSearch BridgeSearch Membership CheckedOriginal VerifierExecution MembershipCases RectCases FialaCases NativeGraphAudit NativeCases NamedCases BoardCases; do
  if ! lean -R "$1" -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then cat "$m.log"; exit 1; fi
done
python3 -I - <<'PY'
from pathlib import Path
for f in Path('.').rglob('*.log'):
    assert not any(s in f.read_text() for s in ['warning:', 'error:', 'sorryAx']),f.read_text()
source = Path('NativeGraphAudit.lean').read_text()
out = Path('NativeGraphAudit.log').read_text().splitlines()
names = [l.split()[-1] for l in source.splitlines() if l.startswith('#print axioms ')]
assert len(names) == len(out) and len(names) >= 8
for name, line in zip(names,out,strict=True):
    assert line.startswith("'"+name+"' depends on axioms:"),line
    assert set(line.split('[',1)[1].split(']',1)[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
print('\n'.join(out))
PY
lean --run NativeCases.lean cases.csv >checked.log
diff -u "$2/binary-cnf-expected.log" checked.log
cat checked.log
lean --run NamedCases.lean named.csv >named.log
diff -u "$2/named-expected.log" named.log
cat named.log
lean --run BoardCases.lean boards.csv >board.log
diff -u "$2/board-writer-expected.log" board.log
cat board.log
lean --run RectCases.lean rect.csv >rect.log
diff -u "$2/rect-writer-expected.log" rect.log
cat rect.log
lean --run FialaCases.lean grid.csv >grid.log
diff -u "$2/fiala-grid-expected.log" grid.log
cat grid.log
lean --run MembershipCases.lean witness.csv >membership.log
diff -u "$2/membership-expected.log" membership.log
cat membership.log
BUILD
