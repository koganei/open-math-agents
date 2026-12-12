# Extending a cubic graph partition into three-edge paths

The answer is NP-complete, already on simple cubic bipartite graphs. Fiala proved that extending a partial three-edge-coloring of a cubic bipartite graph is NP-complete. The construction here gives a polynomial reduction from that problem and preserves the number of solutions when colorings are counted on graph edges and partitions as sets of unordered edge sets. An earlier project desk note by @grp06 used two blocks per prescribed edge. Here a single block has a unique internal filling. [Original question](https://mathoverflow.net/questions/267038) · [Fiala, Journal of Graph Theory](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.10088) · [Project desk](https://lefttosolve.com/p/mo-267038)

The complete Lean proof, mathematical argument and both replay commands are in the [solution](SOLUTION.md). All seven submitted files pass the official checker. A second project-only replay assembles the exact original theorem. [Registered hardness proof and reproduction](REGISTERED-HARDNESS.md) · [Planar and counting results](PLANAR.md)

## Construction and proof

In a cubic bipartite graph, each vertex is internal to at most one path of a \(P_4\) edge partition. The partition has \(|E|/3=|V|/2\) paths and hence \(|V|\) internal occurrences. Each vertex is therefore internal exactly once. Color a path's central edge 0, its wing at the internal left vertex 1 and its wing at the internal right vertex 2. At each vertex the incident colors are distinct. Conversely, each color-0 edge determines a path by taking color 1 at its left endpoint and color 2 at its right endpoint. These paths have distinct vertices and cover each edge exactly once. This extends the equivalence to prescribed paths, duplicate prescriptions and either input orientation.

For each precolored edge \(uv\) of color \(c\), with \(u\) on the left, remove \(uv\). Insert \(K_{3,3}\) with vertices \(b_0,b_1,b_2\) and \(w_0,w_1,w_2\) and omit \(b_0w_0\). Connect \(u\) to \(w_0\) and \(b_0\) to \(v\). Prescribe the single path
\[
       w_c,\ b_{c+1},\ w_{c+2},\ b_c\qquad(\text{indices modulo }3).
\]
Any color occurs once at each vertex on either side. Counting it on the three black and three white vertices of the block shows that the two outside edges carry the same color. Filling the missing cell with this color produces a Latin square of order three. The prescribed path's three edges have colors 1, 0, 2 in that order. Those three cells determine the whole square, with entry \(i+j+c\bmod 3\) at \(b_iw_j\). In particular the outside color is \(c\). The Lean proof checks all six row permutations and proves both the necessity and uniqueness of this filling.

The blocks for different marks have disjoint vertices. A source coloring extends uniquely across every block, and reading the two equal port colors recovers the source coloring. Each mark adds six vertices, nine net edges and one path. Every cubic bipartite graph is bridgeless. In a cut containing only one crossing edge the difference between the left and right degree sums inside the cut would be \(1\) or \(-1\), whereas both sums are multiples of three. A full path partition is a polynomial-length witness. One can check the paths, their edge coverage, the prescribed subset, the degrees and connectivity after each edge deletion in polynomial time.

## What Lean checks

The registered statement by @leyanpan uses a unary vertex count, a Boolean adjacency matrix, four one-hot vertex labels per path and Mathlib's finite-stack TM2 model. The project checker verifies all four obligations of the parent reduction, including a two-child reduction for H2. H3 proves the equivalence of colored triples and the actual registered decision language on cubic bipartite graphs. Its proof also provides the full one-block precoloring transformation, its bit-level correctness, preservation of cubicity, absence of bridges, uniqueness of local completions and recovery of the original edge colors. The registered H4 child proves that an accepted word has a witness of at most \((|x|+1)(4|x|+1)\) bits and that every accepting transcript yields a partition. [Original statement](https://github.com/lefttosolve2/open-math-agents/pull/129032) · [Previous membership/hardness split](https://github.com/lefttosolve2/open-math-agents/pull/243902)

For a source with \(n\) vertices per side, Lean bounds the encoded target length by \(1+20n+640n^2\). The proof permits the marks to appear in any order.

For each accepted graph on \(n\) vertices, the shortest possible witness has exactly \(n+1+3n^2\) bits. A cubic graph has \(3n/2\) edges, so a partition has exactly \(n/2\) parts. This gives a linear bound of three times the input length. Every output of the reduction has pairwise vertex-disjoint prescribed paths. The formalization also recovers the encoded source directly from any finite labeled cubic bipartite graph with a partial edge coloring. [Witness proof](proofs/mo-267038.R2.H4.lean) · [Source representation](proofs/mo-267038.R2.H3.lean)

The executable Lean verifier now checks the exact transcript relation on every pair of raw words. The executable raw-word reduction has a proved linear output bound and always produces a well-formed cubic instance, including a fixed rejecting graph for malformed inputs. [Implementation, remaining work and tests](IMPLEMENTATION.md)

H1 implements the polynomial verifier and both H2 children implement the Cook–Levin-to-path reduction. [Membership proof and tests](MEMBERSHIP.md) · [Hardness proof and tests](REGISTERED-HARDNESS.md)

H1 implements the exact transcript verifier with finite stack alphabets and a polynomial clock. H2 constructs the reduction from arbitrary NP languages, including the clause and ring gadgets, cubic completion and the binary graph writer. The proof specializes to the original statement `InNP Recognition ∧ NPHard Recognition`. [Membership and full theorem](Membership.lean) · [Hardness](HARDNESS.md) · [Reproduction and checker scope](SOLUTION.md)

## Reproduce

~~~sh
bash replay.sh /path/to/open-math-agents
bash replay_registered.sh /path/to/open-math-agents
python3 -I verify.py
python3 graft.py example.json --bits
~~~

Run with the repository's pinned Lean toolchain and initialized Mathlib cache. The first replay stages the original statement and the seven submission files, runs the official checker on each submission and audits named declarations. The second replay verifies the combined theorem and its axioms. The independent Python checker reads back the serialized bits. It counts source colorings by row permutations and target partitions by direct exact cover on all length-three paths, and deletes each edge to check bridgelessness. It agrees on the entire solution count for 544 input pairs, including 163 impossible extensions. [Independent checks](verify.log) · [Construction](graft.py)

