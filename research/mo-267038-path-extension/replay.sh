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
acec9dd9cbaf79eadd3269ed88eac4b79aa123765ff3e6e84ce58a9a98d0eec7  reductions/mo-267038.R2.lean
8e0b00bb36d2ea28c8d6999c65ccb89129f2ed58be84ab66af505d432db1cbbc  proofs/mo-267038.R2.H3.lean
88605d7d830b75e9149f4c03297b20db573e6d9cf29274f9fd009975481d82d2  proofs/mo-267038.R2.H4.lean
bba687cc8fe586a3ac418110498d2f036c9958aa00d3c7601c0c09b9ed708a1e  statements/mo-267038.lean
43f9e3b7c1413bd73fff2901b2dff3c5fb959cd8c1ef19b7d09e1528f860520f  proofs/mo-267038.R2.H1.lean
8ce517f6f79b9fb5049ef1cd2bae62cc0b8e179e0e8bae75c812d4600350f556  reductions/mo-267038.R2.H2.R1.lean
b1f3ef3edefe4c5aa6d415b2c0b449df79120acf1542211f92743902a5e48fd9  proofs/mo-267038.R2.H2.R1.H1.lean
918461a391a16d1236d0becb0d5ffc9e2953adfc53988c1b9fd823516b549f68  proofs/mo-267038.R2.H2.R1.H2.lean
HASHES

for file in reductions/*.lean proofs/*.lean; do
  if ! tools/check.sh "$file" result.json; then cat result.json; exit 1; fi
  python3 -I -c 'import json; r=json.load(open("result.json")); assert r["verdict"]=="accepted" and "warning" not in r["log"],r; print(r["file"],r["reason"])'
done
audit() {
  local file=$1
  local namespace=$2
  shift 2
  local names=("$@")
  cp "$file" Audit.lean
for theorem in "${names[@]}"; do
  printf '\n#print axioms %s.%s\n' "$namespace" "$theorem" >> Audit.lean
done
(cd "$OMA_FC" && lake env lean "$tmp/Audit.lean") > audit.log
python3 -I - "$namespace" "${names[@]}" <<'PY'
import sys
from pathlib import Path
log = Path("audit.log").read_text()
assert "warning" not in log, log
for theorem in sys.argv[2:]:
    line = next(x for x in log.splitlines() if "'" + sys.argv[1] + "." + theorem + "'" in x)
    assert "sorryAx" not in line
    if "depends on axioms:" in line:
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        reported = set(line.split("[", 1)[1].split("]", 1)[0].split(", "))
        assert reported <= allowed, line
    else:
        assert "does not depend on any axioms" in line, line
print(log.strip())
PY
}
audit proofs/mo-267038.R2.H1.lean PathExtension StackGrowth.output_bound StackGrowth.size_bound Stream.fullRun Stream.compiler Subroutine.Frame.stepAux Pipeline.fullRun Pipeline.compose Fork.fullRun Fork.append CompareWords.fullRun CompareWords.compiler DepthSearch.search_reaches BridgeSearch.test_exact PathMembership.verifier_poly PathMembership.registered_membership
audit proofs/mo-267038.R2.H3.lean PathExtension centers_bij color_of_tiling extend_iff classify_row two_port pin_unique pin_exists normalize_path original_tiling original_coloring port_rel slots_legal face_legal read_right graft_equivalence graft_cubic graft_extends recognition_encode cut_divisible no_bridges bit_reduction repaint tiling_forced coloring_forced canonical compiled_precolor ordered_bits binary_size cross_bit compiled_word compile_correct compile_size read_symbol source_payload table_correct conflict_impossible reduce_exact reduce_colored reduce_target lift_source separate_blocks table_promised reduce_promised proper_iff incident_ends fiala_at standard_precolor represent_precolor Completion.grow_feasible Completion.completion_cubic Completion.completion_extends Completion.number_cubic Completion.compatible_iff Completion.source_iff Completion.target_iff Completion.target_promised Completion.cube_length PortSearch.search_iff Clause.clause_feasible Variable.signatures Variable.variable_feasible variable_subcubic clause_recognition ring_recognition Splice.join_signals Splice.Placement.cert_rows Splice.cert_blocks Splice.cert_paint Splice.leaves_iff Clause.core_signals Variable.raw_signals Formula.place_inj Formula.board_signals Formula.board_iff Formula.graph_recognition Formula.graph_promised Formula.graph_length Formula.split_equiv Formula.or_graph Formula.cnf_recognition Formula.cnf_promised Formula.cnf_length Formula.typed_nae Formula.nae_recognition Formula.nae_promised RectGrid.counted_degree RectGrid.grow_table RectGrid.completed_table
audit proofs/mo-267038.R2.H4.lean PathTranscript matrix_inj bitpath_inj same_code transcript_sound transcript_exists short_witness read_header blocks_flat find_label parse_path packet_complete packet_sound ball_exact ball_reachable bridge_correct parts_test verifier_exact recognition_verifier verifier_machine PairMachine.pairRun PairMachine.finite_snd FirstMachine.pairRun FirstMachine.finite_fst Automaton.scan_run Automaton.scan_poly Automaton.hot_correct Automaton.hot_poly Automaton.label_hot Sync.run Sync.scan_poly Sync.fold_eq Sync.eq_poly Sync.vertex_comparison Sync.graph_comparison chosen_transcript three_edges part_count sharp_transcript transcript_minimum minimum_witness linear_witness Records.call_aux Records.invoke Records.fullRun Records.packed_bound Records.mapMachine Records.machine_finite Records.comparisonMachine Records.label_batch Records.matrix_batch_exact Focus.rowsRun Focus.fullRun Focus.compiler Focus.finite_work Focus.rows_size Focus.point_get Focus.rows_positions IterMachine.inner_step IterMachine.positiveRun IterMachine.zeroRun IterMachine.boundCost IterMachine.compiler
python3 -I "$source_dir/verify.py" > verify.log
diff -u "$source_dir/verify.log" verify.log
cat verify.log

python3 -I "$source_dir/witness_cases.py" > witness.csv
cat proofs/mo-267038.R2.H4.lean "$source_dir/driver.lean.txt" > RunVerifier.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunVerifier.lean" "$tmp/witness.csv") > interpreter.log
diff -u "$source_dir/interpreter.log" interpreter.log
cat interpreter.log
python3 -I "$source_dir/reduction_cases.py" > reduction.csv
cat proofs/mo-267038.R2.H3.lean "$source_dir/compile_driver.lean.txt" > RunCompile.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunCompile.lean" "$tmp/reduction.csv") > compare.log
diff -u "$source_dir/compare.log" compare.log
cat compare.log
cat proofs/mo-267038.R2.H4.lean "$source_dir/sync_driver.lean.txt" > RunSync.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunSync.lean") > sync.log
diff -u "$source_dir/sync_expected.log" sync.log
cat sync.log
python3 -I "$source_dir/completion_cases.py" > completion-census.log
diff -u "$source_dir/completion-census.log" completion-census.log
cat completion-census.log
python3 -I "$source_dir/completion_cases.py" --vectors > completion.csv
cat proofs/mo-267038.R2.H3.lean "$source_dir/completion_driver.lean.txt" > RunCompletion.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunCompletion.lean" "$tmp/completion.csv") > completion-bits.log
diff -u "$source_dir/completion-bits.log" completion-bits.log
cat completion-bits.log

python3 -I "$source_dir/gadget_cases.py" > gadget-census.log
diff -u "$source_dir/gadget-census.log" gadget-census.log
cat gadget-census.log

python3 -I "$source_dir/formula_cases.py" > formula-census.log
diff -u "$source_dir/formula-census.log" formula-census.log
cat formula-census.log
python3 -I "$source_dir/formula_cases.py" --vectors > formula.csv
cat proofs/mo-267038.R2.H3.lean "$source_dir/formula_driver.lean.txt" > RunFormula.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunFormula.lean" "$tmp/formula.csv") > formula-bits.log
diff -u "$source_dir/formula-bits.log" formula-bits.log
cat formula-bits.log

cat proofs/mo-267038.R2.H4.lean "$source_dir/record_driver.lean.txt" > RunRecords.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunRecords.lean") > record-batches.log
diff -u "$source_dir/record-expected.log" record-batches.log
cat record-batches.log

cat proofs/mo-267038.R2.H4.lean "$source_dir/focus_driver.lean.txt" > RunFocus.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunFocus.lean") > focus.log
diff -u "$source_dir/focus-expected.log" focus.log
cat focus.log

cat proofs/mo-267038.R2.H4.lean "$source_dir/iter_driver.lean.txt" > RunIterations.lean
(cd "$OMA_FC" && lake env lean --run "$tmp/RunIterations.lean") > iter.log
diff -u "$source_dir/iter-expected.log" iter.log
cat iter.log

cp proofs/mo-267038.R2.H1.lean H1Basis.lean
(cd "$OMA_FC" && lake env bash -s -- "$tmp" "$source_dir" <<'CHECK_H1'
set -euo pipefail
cd "$1"
export LEAN_PATH="$1:$LEAN_PATH"
lean -R "$1" -o H1Basis.olean H1Basis.lean
{ echo 'import H1Basis'; cat "$2/library_driver.lean.txt"; } > LibraryRun.lean
lean --run LibraryRun.lean > library.log
diff -u "$2/library-expected.log" library.log
cat library.log
{ echo 'import H1Basis'; cat "$2/h1_execution.lean.txt"; } > MembershipRun.lean
lean --run MembershipRun.lean witness.csv > membership.log
diff -u "$2/membership-expected.log" membership.log
cat membership.log
CHECK_H1
)
