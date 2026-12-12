# Finite-alphabet machines for the graph reduction

The two source files in the project PR prove the finite graph reduction, the output promise and the complete short-witness characterization. The input paths in the constructed graph are **pairwise vertex-disjoint**. Each is an actual four-vertex path in the cubic bridgeless graph, even when the source word is malformed and the construction emits its fixed no-instance. The stronger promise covers the original question's requirement that the paths already form a partial partition. [MathOverflow question](https://mathoverflow.net/questions/267038)

For any finite labeled cubic bipartite input graph, the source representation proof sums the degrees on both sides to show they have the same size. It constructs a square source table, recovers the original graph with its original labels, and proves equivalence with an ordinary proper three-edge-coloring extending the given partial assignment. It uses Mathlib vertex coloring on the graph’s line graph. This also covers disconnected graphs and the empty graph.

The shortest witness for an accepted graph with \(n\) vertices has exactly \(n+1+3n^2\) bits. Every partition has \(n/2\) parts, each using \(4n\) bits after the unary header and matrix. Duplicate descriptions can make a witness longer. The proof supplies a witness attaining the minimum and compares it with every accepting witness. In particular \(3|x|\) bits always suffice.

The witness file also supplies these finite-alphabet TM2 machines in the exact project model.

| Operation | Machine and verified bound |
| --- | --- |
| Extract the witness from the registered pair encoding | Two Boolean stacks and two labels. At most `2 × length(x) + 2` steps. |
| Extract the instance from the same encoding | Three Boolean stacks and four labels. At most `3 × length(x) + length(w) + 4` steps. |
| Run a deterministic finite-state scan | One Boolean stack, one label and finite control. At most `length(input) + 1` steps. |
| Validate a one-hot vertex label | The finite-state scan records zero, one or at least two true bits. Its answer is true exactly when one bit is set. Every vertex label emitted by the registered encoding passes. |

The two-word scanner works for any finite state set and any transition on a pair of optional Boolean symbols. When one field ends first, the scan supplies an absent symbol on that side until both fields are drained. Its bound is `3 × length(x) + max(length(x), length(w)) + 4` transitions. Specializing to equality gives a machine that accepts precisely equal words. On the actual encodings it recognizes equality of vertices and equality of whole adjacency matrices at fixed order. The replay also runs the machine under an asymmetric bit-inclusion rule to check which field appears on which track.

In these bounds a step is one application of Mathlib's TM2 transition function. Each machine returns the control to its initial state and clears every non-output stack. The projection machines handle empty instances and empty witnesses.

CLRS-Lean also contains a polynomial-time projection for a different pair representation, in which an extra alphabet symbol separates the two lists. The machines above operate on the original problem’s Boolean unary-length header. [CLRS-Lean projection](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_2_Polynomial_Time_Verification/PairProjection.lean)

## Composition and the remaining theorem

TankTechnology's CLRS-Lean development already proves polynomial-time TM2 composition. Its machine indexes stacks by the disjoint union of the two input machines' stack types. The alphabet on each index is the original alphabet, which proves the extra all-stacks-finite requirement in the registered definition. This companion replays their construction on the project's pinned Mathlib, adapting simplifications and dependent casts needed by Lean 4.33.1. The adaptation script checks the SHA-256 of the original source. [Pinned CLRS-Lean proof](https://github.com/TankTechnology/CLRS-Lean/blob/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/Section_34_1_Polynomial_Time/Composition.lean) · [Finite-alphabet specialization](FiniteComposition.lean)

The theorem `finish_from_machines` imports both project proofs together and derives the **entire original statement** from three remaining results.

1. Fiala's cubic bipartite edge-precoloring extension language is NP-hard in the project's precise machine model.
2. A finite-alphabet polynomial-time TM2 computes the concrete function `reduceWord`.
3. A finite-alphabet polynomial-time TM2 computes the concrete function `verifier` on the registered pair encoding.

All graph semantics, witness lengths, transformation output bounds and machine composition used in this implication are checked. The conditional theorem is separate from a proof of its three hypotheses. [Combined theorem](Combined.lean) · [Fiala](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.10088)

## A concrete next step

For the Fiala obligation, Corollary 3.5 in Fiala’s thesis gives the cubic conclusion by doubling a subcubic construction and joining corresponding leaves. The earlier reduction is in Theorem 3.4. The new theorem `represent_precolor` handles the conversion from a finite labeled cubic bipartite graph and an edge-color assignment to the board source. Its construction of side enumerations uses classical choice. A machine proof still needs an explicit polynomial relabeling algorithm. [Fiala’s proof, Corollary 3.5](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=52)

The two-word scanner discharges equality once the graph fields have been extracted. The full verifier also needs to extract the fields, check path validity and degree, count edge coverage and test reachability after deletion. The graph transformation and source hardness obligations are still open.


## Reproduction

~~~sh
bash replay.sh /path/to/open-math-agents
bash replay_machines.sh /path/to/open-math-agents
~~~

The first command runs the official checker, audits named results and executes both programs against independent reference implementations. The second fetches the pinned composition file, verifies its digest, compiles both proof files into a single environment using distinct names for their final declarations, and audits the combined theorem. It requires network access for that pinned file. The compiler reports style warnings in the external source. The axiom audit checks the combined theorem for the same three axioms permitted by the project.
