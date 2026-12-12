# A binary NAE-3-SAT reduction on the project toolchain

The polynomial reduction from signed NAE-3-SAT to the registered path language now checks with Mathlib on Left to Solve’s Lean 4.33.1 toolchain. On every raw bitstring it constructs a cubic bipartite graph with vertex-disjoint prescribed three-edge paths. The graph admits a partition extending these paths exactly when the input encodes a satisfiable formula. The result isolates the general NP-hardness of signed NAE-3-SAT as the only external complexity theorem needed for the graph argument. [Reduction and output promises](CanonicalReduction.lean)

A literal is a polarity bit, followed by as many ones as its variable index and a terminating zero. Three consecutive literals form a clause. A formula is any number of complete clauses. The empty word denotes the empty conjunction. The parser recovers the exact formula on every canonical word, and a finite-state scan recognizes exactly the complete clause strings. A malformed word is replaced with a single clause containing three identical positive literals, so it produces a well-formed no instance. [Grammar and inverse proofs](CanonicalParser.lean) · [Language semantics](CanonicalLanguage.lean)

The construction numbers the rows and columns of Fiala’s variable and clause gadgets, completes the bipartite table to degree three, and serializes the graph and prescribed paths. Lean proves equality with the mathematical construction at each stage and checks the time bound on Mathlib’s stack Turing machine. The underlying precoloring hardness theorem is due to Jiří Fiala. The graph-to-path proof builds on @grp06’s earlier two-block gadget and uses one block per precolor. [Fiala’s Theorem 3.4 and Corollary 3.5](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) · [Graph proof](SOLUTION.md)

From this directory, run the following commands with initialized checkouts. The first builds the graph-side theorem using the project toolchain. The second builds the general source theorem with CLRS-Lean at commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8` using its pinned Lean 4.32.0-rc1.

```sh
bash replay_binary_graph.sh /path/to/open-math-agents
bash replay_source_bridge.sh /path/to/CLRS-Lean
```

The two checks share the source files defining the binary language. One proves `NPHard language → OMA.R_mo_267038_R2.H2`. The other proves `NPHard language` by compiling arbitrary inputs of the pinned Cook–Levin reduction to that encoding. Both axiom audits report only `propext`, `Classical.choice` and `Quot.sound`. The earlier joint native replay verifies the full registered conclusion in a single kernel invocation. [Graph-side transcript](binary-graph-replay.log) · [Source-side transcript](source-bridge-replay.log) · [Joint proof and commands](SOLUTION.md)

The graph-side replay compares Lean with an independent regular-expression grammar and truth tables on 65,835 binary words, including every word of length at most 15. Of these, 58,598 are malformed and 6,321 are satisfiable. It also compares every one of 488,912 entries across 115 Fiala tables with an independent constructor. [Independent binary tests](canonical_source_cases.py) · [Lean checks](CanonicalSourceCases.lean)


The official PR now supplies a second source proof based on @jonradoff’s PaperLib adaptation. It composes with this graph writer in the project’s own Lean 4.33.1 environment and proves the original statement. [Submitted hardness proof and reproduction](REGISTERED-HARDNESS.md) · [Independent CLRS proof](PROJECT-KERNEL.md)
