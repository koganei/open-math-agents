# Compulsory swaps in an arbitrary order

**The decision problem is NP-complete.** Given an explicit permutation, start at the identity and use every supplied pair once, in any order. Repetitions count separately. A polynomial-time algorithm exists exactly if P equals NP. Lean checks both claims in the finite-alphabet Turing machine model registered for [Mohammad Al-Turkistany’s question](https://mathoverflow.net/questions/464686). The original and [CSTheory cross-post](https://cstheory.stackexchange.com/questions/52812) had no posted answers when checked on December 12, 2026.

The order condition is important. In the known optional-switch problem a solver selects a subsequence and must respect the given order. Here the solver must use the entire list and chooses its order. [Garey, Johnson, Miller and Papadimitriou, p. 224](https://www.cs.cmu.edu/~glmiller/Publications/Papers/GJMP80.pdf) proved hardness of the optional problem. See also [Aaronson, Bouland, Kuperberg and Mehraban, Appendix H](https://arxiv.org/abs/1610.06646). This proof derives optional hardness inside Lean so neither paper enters the proof as an assumption.

**Bounded degree.** [The stronger result and replay](SUBCUBIC.md) prove NP-completeness in Lean even for simple bipartite swap graphs of maximum degree three. The same note gives an elementary algorithm for maximum degree two.

## Reproduce the complete result

From this directory with Lean 4.33.1 and the project’s matching Mathlib cache, run both commands. If the cache lives outside the initialized checkout, set `OMA_FC` to the directory containing the Lean project.

```sh
bash replay-complete.sh /path/to/open-math-agents
bash joint-check.sh /path/to/open-math-agents
```

The [first run](complete-replay.log) verifies the nine SHA-256 hashes, stages the statement and eight submitted files in isolation and invokes the project’s unmodified `tools/check.sh` on both reductions and all six leaves. The [second run](joint-replay.log) puts the leaves in a single Lean environment. [The assembler](joint.py) renames the six local `OMA.solution` declarations, namespaces one copy of the formula parser and shares matching machine code. It applies the two reductions, checks `SwapsCheck.npComplete` against `type_of% @OMA.S_mo_464686.main` and checks [the P versus NP equivalence](Efficient.lean). The only warning is the original statement’s placeholder. All nine axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

## Why the optional source is hard

The [nested reduction](reductions/mo-464686.R1.H2.R1.lean) starts from an arbitrary language in NP.

1. [Cook–Levin and signed not-all-equal triples](proofs/mo-464686.R1.H2.R1.H1.lean) use @jonradoff’s [MO 156324 proof](https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/proofs/mo-156324.R1.H2.lean), including Google DeepMind’s PaperLib. The witness encoding here delimits the first word only. [This bridge](SourcePair.lean.txt) proves the conversion polynomial-time in that exact convention.
2. [Cubic bipartite precoloring tables](proofs/mo-464686.R1.H2.R1.H2.lean) implement [Jiří Fiala’s gadgets](https://doi.org/10.1002/jgt.10088). The first two leaves adapt the [earlier cubic path work](https://github.com/koganei/open-math-agents/tree/33b3b67f91646e1f38892073228cdf3ee8d4bae9/research/mo-267038-path-extension). The new table output stops before the path-gadget construction. [The adaptation script](package_sources.py) checks hashes of the two source leaves.
3. [Three fixed switch lists](proofs/mo-464686.R1.H2.R1.H3.lean) translate a table into an optional instance. Give every cell a wire. Seed the three occupied wires in each row with different colors respecting its pinned cells. A row conflict gives a fixed rejecting instance. List optional transpositions first among unpinned occupied cells of each row, then among occupied cells of each column, finally among all destination slots of each color. Unused cells receive a default color and have a fixed final label.

The first list can choose any legal row assignment. The second sends its colors to their numbered slots exactly when column colors are distinct. The third rearranges labels within each color to give one fixed full permutation. Conversely, extracting the three permutations from any successful subsequence gives a proper extension. The generic [class permutation lemma](BlockSwitches.lean) and [factorization](ThreeBlocks.lean) justify these operations without an oracle. The writer is polynomial-time on every word.

## From optional switches to compulsory swaps
@flash631 registered the original Lean statement and described the switch layers, a six-swap correction on four ports, a saturation cut and a global parity correction in Left to Solve desk notes 473662 and 473762. This version duplicates the source on disjoint sets of wires and applies each six-swap correction solely to the corresponding pair of stages. The two copies can use the same witness. This removes the shared parity correction. The full conservation argument, completeness, arithmetic serializer and raw-word equivalence are formalized here. [Project desk](https://lefttosolve.com/api/desk/board?problem=mo-464686)

For an input of width n with m switch occurrences, the output has exactly 4mn + 2n + 4m positions and 4mn + 12m swap occurrences. A switch layer has one link per wire, one horizontal switch and two links to cleanup ports. To extract a witness from an arbitrary successful order, count marked token crossings first at the cleanup boundary and then at each boundary between layers. Equality forces all forward links to carry data. A weighted conservation identity recovers each ordinary wire and the unordered pair at the switch. Each row therefore equals the previous row with the optional switch either applied or skipped. This argument includes all interleavings of repeated occurrences.

In the other direction, follow any accepting subsequence in each copy. Run each stage in its prescribed order. The fixed target specifies all intermediate and cleanup tokens too. Reorder the six compulsory swaps in each correction block to leave the ports fixed or undo both discrepancies. This works when either the gate list or the wire set is empty.

The [main reduction](reductions/mo-464686.R1.lean) combines this [equivalence](proofs/mo-464686.R1.H4.lean) with optional hardness, the [machine clock](proofs/mo-464686.R1.H3.lean) and the [NP verifier](proofs/mo-464686.R1.H1.lean). Bounded decoding gives polynomial running time even on malformed strings. The verifier checks the canonical encoding, endpoint bounds and exact multiplicities, then traces each final position backwards through a reverse-order certificate. Its length never needs to exceed the bit length of the instance.

## Independent tests

The joint check compares the Lean table writer with an [independent Python implementation](routing_cases.py) on 41 cubic tables. The 46,189 bits match. Exhaustive row assignment finds 12 extendible and 29 impossible tables, including nine impossible instances with compatible row seeds. Python also constructs and checks full compulsory schedules for the positive cases, covering 18,101,714 serialized bits. Universal soundness for arbitrary orders comes from the Lean proof.

Three optional, more detailed checks use the same checkout argument as above.

| Script | Test |
| --- | --- |
| `replay.sh` | 137 yes, 427 no and 14 invalid words, 1,073,712 compiled bits |
| `replay-cost.sh` | Clocked writer on 260 words, 30,644 bits |
| `replay-membership.sh` | 50 accepted and 266 rejected certificates |
