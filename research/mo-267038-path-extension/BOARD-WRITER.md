# From a precolored bipartite table to the path-partition word in polynomial time

For every square table, `BoardAccess.tableMachine` reads the registered binary precoloring representation and writes the exact graph word specified by `compileTable`. If the table describes a cubic graph, its prescribed colors extend to an edge coloring exactly when the output is accepted. The output is then cubic and bridgeless and the prescribed three-edge paths are pairwise vertex-disjoint. The machine also has a polynomial time bound on every typed table, including the empty table and tables that fail cubicity. [Machine, word equality and correctness](BoardWriter.lean) · [MathOverflow question](https://mathoverflow.net/questions/267038)

The construction numbers both bipartition classes and assigns six graph vertices per prescribed edge. For each matrix position, it determines which underlying edge, endpoint or gadget port contributes the adjacency bit. To write a prescribed path, it finds the corresponding colored cell in the registered order and computes the four vertex labels. The kernel equality covers the unary header, the full ordered adjacency matrix and every one-hot path label. [Numbering and cell access](BoardAccess.lean) · [Pin ranks](BoardIndex.lean) · [Adjacency](BoardBits.lean) · [Path labels](BoardRequests.lean)

The proof uses a finite-alphabet machine that marks each position in turn while preserving the whole input. A second construction enumerates every natural index below a computed unary bound, with the original data available to the loop body. Composing these operations gives polynomial-time bounded loops, counting, rank, selection and indexed word reads. A general graph writer accepts local queries for the adjacency matrix and the four prescribed vertices. The precoloring construction instantiates those queries. [Bounded loops](BoundedLoop.lean) · [Rank and selection](RankSelect.lean) · [General graph writer](LayoutWriter.lean)

Fiala supplied the hardness gadgets for bipartite edge precoloring. @grp06 gave the earlier precoloring-to-path construction. @theopavlove split hardness from membership and @leyanpan formalized the question. The new result implements the final table-to-graph transformation in the Turing model used by the source hardness theorem. The previous raw 3-CNF to signed NAE stage and semantic Fiala construction already compose at the level of answers. Connecting signed triples to the completed precoloring table in polynomial time remains the hardness obligation. NP membership still needs a polynomial-time verifier. [Fiala, Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) · [Signed NAE source](NAMED-NAE.md) · [Formal gadget construction](GADGETS.md)

## Reproduction

From this directory, with initialized checkouts on their pinned toolchains, run both commands.

```sh
bash replay.sh /path/to/open-math-agents
bash replay_native_graph.sh /path/to/CLRS-Lean
```

The first command runs the official project checker under Lean 4.33.1 and the reference tests, including 1,607 complete position-enumeration machine runs with exact step counts and clean final stacks. The second uses CLRS-Lean commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8` under Lean 4.32.0-rc1. It checks the original Cook–Levin dependency and audits 44 named declarations. The Lean implementation of the indexed queries reproduces all 562,311 independently generated output bits on 545 cubic tables with 1,453 prescribed paths. The two source-language suites additionally check 8,857 raw binary words and 4,741 raw symbol words. [Machine execution checks](focus_driver.lean.txt) · [Graph reference generator](reduction_cases.py) · [Indexed output comparison](BoardCases.lean) · [Native transcript](native-writer-full.log)

