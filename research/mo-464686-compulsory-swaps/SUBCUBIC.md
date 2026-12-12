# Compulsory swaps on graphs of bounded degree

Build a graph with one vertex per slot and one edge per prescribed transposition. Every edge must be used exactly once. The target specifies the token at **every** slot. For [MO 464686](https://mathoverflow.net/questions/464686) the graph may have repeated edges. Here we consider the smaller class of simple graphs.

| Allowed swap graph | Result | Verification |
| --- | --- | --- |
| Simple, maximum degree at most two | Linear-time construction or rejection on indexed lists | Argument and exhaustive tests below |
| Simple, maximum degree at most three | NP-complete | [Lean](ThreeConclusion.lean) |
| Simple, bipartite, maximum degree at most three | NP-complete | [Lean](BiConclusion.lean) |

The degree bound is inclusive. Neither connectivity nor regularity is required. Both NP-completeness theorems use the [registered binary encoding and machine model](statement.lean). The language rejects malformed words and graphs outside the specified class. The reductions produce valid graphs in the class on both yes and no instances. The two `efficient_iff` theorems give polynomial solvability exactly when P equals NP.

## Verification

From this directory, use the initialized project and Lean cache described in the [main replay instructions](README.md). Each shell script starts in a fresh directory and includes the joint proof of the original question.

```sh
bash bi-check.sh /path/to/open-math-agents
bash three-check.sh /path/to/open-math-agents
python3 -I degree_two.py
```

The [first replay](bi-replay.log) checks both restricted theorems and twenty axiom reports on top of the nine reports for the original result. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The original statement's placeholder generates a warning. The extra modules use Lean directly. The project's checker covers the eight registered files in the [main submission](https://github.com/lefttosolve2/open-math-agents/pull/274437).

[Python](bi_cases.py) enumerates the optional choices before and after adding private wires. On 564 instances, Lean matches all intermediate words and all 11,128,964 bits of final output. The two-color verifier agrees on 197 accepting and 1,162 rejecting certificates. The [second replay](three-replay.log) independently tests the intermediate construction without private wires, including 14 malformed inputs. The tests check implementation details. The Lean proofs handle unbounded sizes and arbitrary interleavings.

## A bipartite optional source

Start with the [proved NP-hard optional problem](README.md#why-the-optional-source-is-hard). For each occurrence of a switch between wires a and b, reserve a fresh wire h, set its target to itself and replace that occurrence by the optional list

```
(a,h)   (b,h)   (a,h)
```

Any successful subsequence fixes h after the triple because nothing else uses h. Among the eight choices the only possibilities fixing h are the empty choice, the two outer swaps and all three swaps. Their effects are identity, identity and (a,b). This gives an [exact equivalence](Private.lean) and a [polynomial-time translation](PrivateCost.lean). All switches now join an original wire to a private wire.

## From an optional list to a simple graph

Let n and m denote the width and list length **after** that translation. Double the wires and run two copies of the list on disjoint halves, one after the other. Each of the 2m stages has all 2n wires. Write Yᵢ for its input row, Xᵢ for a temporary row and Yᵢ₊₁ for the following row. For a stage on a,b, prescribe these compulsory edges.

* Join each Yᵢ slot to the corresponding Xᵢ slot and each Xᵢ slot to the corresponding Yᵢ₊₁ slot.
* Add one horizontal edge between Xᵢ slots a and b.
* Join Yᵢ slots a and b to their own new ports. For corresponding stages of the two copies, put the four ports in the order a,b,c,d around a four-cycle. Here c,d are the second copy's ports corresponding to a,b.

Every Y slot has at most two vertical neighbors and one port. Every X slot has at most two vertical neighbors and one horizontal neighbor. A port has two cycle neighbors and one Y neighbor. [The incidence proof](ThreePorts.lean) excludes loops and repeated edges in either orientation. Color each Y slot by the original/private distinction of its wire and give X slots and ports the opposite color of their wire. [Every edge crosses](TwoColors.lean), including the edges between copies. [The size](ThreeLayout.lean) is exactly 8nm + 2n + 4m slots and 8nm + 10m swaps.

### A full target independent of the witness

The last Y row receives the two copies of the requested permutation. In each stage X receives the initial tokens of the next Y row. The current Y row receives the initial X tokens except at a,b, where it receives the initial port tokens. Each port receives the initial X token at its corresponding wire in the other copy.

Use the same accepting subsequence for both copies. To select a switch do the first vertical links and then the horizontal edge. To skip it, do the horizontal edge first. In both cases finish with the second vertical links and then the two port links. The skipped switch interchanges the two tokens arriving at the ports. Once all stages are done, use the following [cycle schedules](ThreeCycle.lean) from left to right.

| Choice in both copies | Order | Action on the ports |
| --- | --- | --- |
| Selected | da, bc, cd, ab | Exchange the copies |
| Skipped | cd, da, bc, ab | Exchange the copies and reverse both pairs |

This gives exactly the stated target. The extra row separates the horizontal edge from the port links. The four-cycle replaces the denser correction gadget in the original construction.

### Extracting a witness under arbitrary interleaving

A successful order need not respect the schedule above. [Compression](ThreeEdges.lean) takes the weighted token-conservation identities for that order and maps temporary **positions** Xᵢ to Yᵢ but initial **token names** Xᵢ to Yᵢ₊₁. Under these maps the first vertical links contribute zero to every weighted flux. The extra starting and ending terms cancel because Xᵢ ends with the initial tokens from Yᵢ₊₁. The remaining identities are precisely the ones used to extract a subsequence in the [original proof](proofs/mo-464686.R1.H4.lean). Exchanging port pairs preserves the saturation argument at the port boundary. [The equivalence](ThreeIff.lean) therefore holds for every successful order, without rearranging any swaps in it.

[The verifier](BiVerify.lean) checks the order, simplicity, degree and a supplied coloring. A certificate of length at most three times the input length plus one suffices. See the [main notes](README.md) for the optional hardness proof, @flash631's original layer and cut argument, and other dependencies.

## Why maximum degree two is tractable

This last section is an elementary argument with [executable tests](degree_two.py). It makes no claim of priority. For context see [Tsujie and Uchiumi](https://arxiv.org/abs/2211.05422) on products of transpositions and the classical tree result of Dénes. Here the input prescribes the entire permutation.

Reject malformed data and invert the slot-to-token array to obtain each token's destination p. Components operate independently. Reject a target moving a token across components. An isolated vertex stays fixed.

**Path.** Number the vertices from left to right, starting at 0. Mark a vertex R when its token first moves right, otherwise L. The left endpoint is R and the right endpoint is L. At an interior vertex, R means that the right edge is earlier than the left one. A token starting right continues through every intervening L vertex, since its next edge there is later than the one just used. It stops at the next R, or at the right endpoint if there is no next R. The reverse description holds for L. Thus p is a single cycle listing the R vertices in increasing order followed by the L vertices in decreasing order. Conversely, the destinations determine R by p(i) > i. Check this cycle description. Every such pattern is realizable because the required comparisons orient a path on the edges, which is acyclic.

**Cycle.** Choose a clockwise direction. Mark a vertex R when the clockwise edge comes first. Both marks must occur, since a monochrome pattern would require a cyclic chain of strict inequalities. Now each R token stops at the next R clockwise and each L token at the next L counterclockwise. A singleton returns to itself. Thus p has exactly two cycles, counting fixed points. Try both assignments of these cycles to R and L and check their orders. Every matching assignment works, since a nonconstant pattern orients the cycle of edge comparisons without a directed cycle.

Topologically sort the comparisons and concatenate the component schedules. All traversals and checks take linear time on indexed lists. The [test log](degree-two.log) covers all targets and all edge orders of one path and one simple cycle of each feasible size through eight vertices, the empty graph and a relabeled disconnected example. Every schedule returned was replayed.
