# From the binary NP-hard source to the registered graph word

`PathExtension.ThreeCNF.path_exact` proves that a bitstring lies in the verified binary 3-CNF hardness language exactly when `Recognition` accepts its graph word. The output is always a cubic bridgeless graph with pairwise vertex-disjoint prescribed paths. These statements quantify over every input bitstring. [Original graph question](https://mathoverflow.net/questions/267038/complexity-of-extending-p-4-partition-of-cubic-graphs) · [Binary source and upstream hardness theorem](MODELS.md)

The source language is the fixed-width binary image of CLRS-Lean's actual 3-CNF language. The constructor translates the result of its total decoder. A malformed symbol sequence can still encode a satisfiable formula according to that decoder. An invalid binary triple or truncated final triple instead produces the fixed 487-bit rejecting graph. A decoded empty clause or a clause wider than three also produces the rejecting graph. The empty conjunction is satisfiable.

A unit clause repeats its literal three times. A binary clause repeats the second literal. A triple of disjunctive literals becomes two NAE clauses with a fresh auxiliary and a shared reference bit. The reverse direction recovers a truth assignment relative to that reference bit, covering both reference values. The checked [Fiala gadget construction](GADGETS.md) then emits the target graph.

The source variable indices are unary. For an input of length `n`, both the maximum decoded index and the number of decoded clauses are bounded by `n`. Define `s = 8(2n+2)(6n+1)+30n`. Lean proves a bound of `487+214(4s+1+48s²)` bits for every output. [Source bounds and output-length proof](NativeBounds.lean)

Two transformation stages already have polynomial-time stack machines. One decodes fixed-width binary triples into source letters with a distinguished marker for invalid groups. The other computes `encCNF (decodeCNF xs)` on all lists of source symbols by delaying at most two markers and streaming unary variable indices. Both use CLRS-Lean's existing finite-state transducer compiler. The graph-output time bound and the graph-language verifier machine remain open. `hard_of_graph_machine` states precisely how a polynomial-time implementation of this graph map will yield NP-hardness in the registered model. [Binary parser](DecodeMachine.lean) · [Total source normalizer](NormalizeCNF.lean) · [Remaining machine implication](NativeGraph.lean)

## Reproduction

Use the initialized graph-project checkout for its normal Lean 4.33.1 check. Use CLRS-Lean at commit `9352a92ba9b1d44ad1349f9e57ac31c858ec81b8` with the pinned dependencies and Mathlib cache for the native joint check on Lean 4.32.0-rc1. From this directory run the following commands.

~~~sh
bash replay.sh /path/to/open-math-agents
bash replay_native_graph.sh /path/to/CLRS-Lean
~~~

The joint check stages the submitted graph declarations and the registered definitions without the admitted original theorem. It imports the original Cook–Levin hardness chain. Ten named audits cover the binary hardness source, exact reduction, graph promise, output length, conditional hardness and parser machines. An independent parser and exhaustive assignment search agree with Lean's decoded clauses and finite NAE reduction on 8,857 raw words. Of these, 2,802 are accepted and 6,055 are rejected, including 4,375 invalid binary encodings. [Source of the independent cases](binary_cnf_cases.py) · [Lean test driver](NativeCases.lean)

Fiala supplied the precoloring hardness gadgets. CLRS-Lean supplied the 3-CNF hardness theorem, decoder, composition and finite-state machine infrastructure. The graph project credits @grp06 for the prior precoloring reduction, @theopavlove for the original membership/hardness split and @leyanpan for the statement. The contribution here is the exact executable connection between the published source language and the registered graph encoding with its machine-model and size proofs. [Fiala, Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) · [CLRS-Lean](https://github.com/TankTechnology/CLRS-Lean/tree/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8)
