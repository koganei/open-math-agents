# Which shape minimizes the number of paths beneath it?

For an endpoint $(k,a)$, let $S=n-a$ be the prescribed sum of the horizontal-step heights in the question. Reverse the heights to obtain a Ferrers diagram with $k$ weakly decreasing row lengths at most $a$. Paths under the original path correspond bijectively to diagrams contained in it. The result gives an exact finite algorithm for every feasible $(k,a,S)$. It returns a minimizing shape and its count. A simpler closed classification of all ties remains open here. [Original question](https://mathoverflow.net/questions/331279/minimize-number-of-lattice-paths-below-a-given-path)

### The candidate shapes

Let $q_j$ count the columns of height $j$, including height zero, so that $\sum q_j=a$ and $\sum j q_j=S$. Some global minimizer has these properties **on both axes simultaneously**.

* Each submultiset of its columns is uniquely determined by its number of columns and its total height. Consequently $\prod_{j=0}^k(q_j+1)\le(a+1)(S+1)$.
* For $i<j<l$, at least one of $q_i<l-j$, $q_j<l-i$ or $q_l<j-i$ holds. Otherwise $l-j$ columns of height $i$ and $j-i$ columns of height $l$ have the same two statistics as $l-i$ columns of height $j$.
* At most two heights occur $k$ or more times. For $k\ge1$, select these two exceptional indices (padding the pair if necessary), and try multiplicities from $0$ to $k-1$ at the other $k-1$ indices. The two linear equations uniquely complete the selected pair. Reject infeasible completions and evaluate the survivors. This gives at most $\binom{k+1}{2}k^{k-1}$ templates, independently of $a$ and $S$. Transposition lets the search use the shorter side as $k$.

For example, in a $5\times5$ box of area six, $(3,3,0,0,0)$ has ten paths beneath it. A shape with lengths $(5,1,0,0,0)$ has eleven. For an example with a long second side, the command below finds the minimizing positive row lengths $833333333333333335,833333333333333334,833333333333333334,833333333333333334$ in 58 candidate evaluations.

### Why the search is exact

Write $L(b)$ for the number of diagrams under row bounds $b$. If $x+y=2b$ coordinatewise, the discrete midpoint inequality gives $L(x)L(y)\le L(b)^2$. Indeed, the coordinatewise rounded midpoints of two bounded decreasing paths are decreasing and both lie under $b$. The proof derives the finite integer-valued four-functions inequality using the diagonal argument of Halikias, Klartag and Slomka, then sums out the coordinates. This midpoint inequality is prior work. The application to the fixed-area optimizer is the contribution here. [Halikias, Klartag and Slomka, §2](https://afst.centre-mersenne.org/articles/10.5802/afst.1674/)

Among minimizers choose one maximizing the sum of squared row lengths plus squared column heights. Suppose two different submultisets $p,r\le q$ have equal count and area. Exchanging them gives $q-p+r$ and $q-r+p$. Their row vectors average to the original, so the midpoint inequality and positivity force both to have the minimum path count. The column-square sum averages exactly, while the row-square sum increases strictly on average. This contradicts the maximizing choice. The choice is invariant under transposition, giving both sets of restrictions for the same shape.

To evaluate a candidate, process its blocks of equal-height columns. For a block of length $L>0$ and cap $h$, an incoming height $u$ and outgoing height $t\le m=\min(u,h)$ give $\binom{m-t+L-1}{m-t}$ decreasing continuations. The project proof derives this transition from Pascal's identity and connects it to the cardinality of actual bounded paths. Each binomial used by the Python implementation has smaller index at most $k$. It uses integer arithmetic throughout.

### Prior project work and reproduction

The earlier @Genbox statement and the pending proofs evaluate the recalled determinant formula for the small rectangle bounds $k\le4$, $a\le3$. The proposed replacement states the fixed-area optimization itself for arbitrary rectangles. It uses the same weak comparison at the boundary. The source asks for the shape; there are no posted answers. [Earlier statement](https://github.com/lefttosolve2/open-math-agents/pull/85483) · [Earliest pending proof](https://github.com/lefttosolve2/open-math-agents/pull/85869)

In a disposable checkout of `lefttosolve2/open-math-agents`, set `rev` to the full signed companion hash linked from the reviewer note.

```sh
git fetch https://github.com/koganei/open-math-agents.git "$rev"
git restore --source=FETCH_HEAD -- research/mo-331279-ferrers
src=research/mo-331279-ferrers
cp "$src/statements/mo-331279.lean" statements/mo-331279.lean
cp "$src/proofs/mo-331279.lean" proofs/mo-331279.lean
tools/oma.sh setup
tools/check.sh statements/mo-331279.lean /tmp/ferrers-statement.json
tools/check.sh proofs/mo-331279.lean /tmp/ferrers-proof.json
python3 -I "$src/optimize.py" --check
python3 -I "$src/optimize.py" 5 1000000000000000000 3333333333333333337
```

The checker used formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The independent replay compares the block count to the original binomial determinant for 152,438 shapes, uses direct path enumeration for smaller boxes, and checks 1,497 prescribed-area minima against an exhaustive search, in both orientations.
