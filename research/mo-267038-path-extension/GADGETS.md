# From signed not-all-equal 3-SAT to the path language

Given any number of variables and clauses, each clause specifies three signed literals. The executable function `PathExtension.Formula.graphWord` produces a bitstring in the encoding from MO 267038. Lean proves that its graph is cubic and bridgeless, its prescribed four-vertex paths are pairwise vertex-disjoint, and it admits the required edge partition precisely when an assignment makes each clause's three literal values nonconstant. The proof covers empty formulas, unused variables, and repeated or opposite occurrences of the same variable. [Original question](https://mathoverflow.net/questions/267038/complexity-of-extending-p-4-partition-of-cubic-graphs)

The variable ring and clause graph come from Jiří Fiala's proof of hardness for bipartite edge precoloring extension. The new contribution here is the checked construction and its connection to the exact registered binary language. Fiala proved the hardness result, @grp06 gave the project's earlier reduction from precolored cubic graphs, @theopavlove split the two complexity obligations, and @leyanpan formalized the statement. [Fiala, Theorem 3.4, Figures 3.2 and 3.3](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50)

Each ring has a positive and a negative port at every position. Its red and green fixed spokes force all the positive ports to carry a single Boolean value and all the negative ports to carry its opposite. At a clause port the two internal edges must avoid the color supplied by its variable ring. With the three external colors in red or green, the clause graph extends exactly for the six nonconstant triples. One ring position per literal occurrence keeps repeated occurrences distinct, including repeated occurrences in a single clause. The rectangular subcubic board then goes through the [checked cubic completion](COMPLETION.md) and the single-block path construction.

The formula board has `4v(3m+1)+9m` rows and `4v(3m+1)+6m` columns for `v` variables and `m` clauses. Write `s = 8v(3m+1)+15m`. The output has at most `487+214(4s+1+48s²)` bits. The graph project's polynomial-time definition also asks for an explicit bounded stack machine. The output-size theorem and the semantic equivalence leave that obligation open. The verifier machine for the other half of the original NP-completeness statement also remains open. [Verified binary 3-CNF hardness source](MODELS.md)

With the project's Lean environment initialized, run the following command from this directory.

~~~sh
bash replay.sh /path/to/open-math-agents
~~~

The replay checks the registered files and audits the named theorems. `PathExtension.Formula.graph_recognition`, `graph_promised`, and `graph_length` are the whole-formula results. The independent checker counts the possible clause fillings on all eight Boolean triples and tests 1,209 ring signatures. On 115 entire formulas, direct truth tables and a separate graph-coloring search agree on 78 yes instances and 37 no instances. The Lean interpreter also compares its entire intermediate graph matrix against the independently generated matrix on the same formulas.
