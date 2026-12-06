# When does a binary mask guarantee full column rank?

Daniel Soudry gives a binary matrix $B$ with $T$ rows and $M$ columns and a real $N$ by $T$ matrix $X$ whose every $N$ columns are independent. The stacked matrix has columns $b_t\otimes x_t$. The statement retains $\max(M,N)<T<MN$, the original stacking convention, and the upstream definition of general position. The source has no posted answer. [MathOverflow 227463](https://mathoverflow.net/questions/227463/when-does-this-matrix-have-full-rank)

Write $r(S)$ for the rank over the reals of the rows of $B$ in $S$. Two finite tests distinguish all possibilities.

| Quantifier over matrices $X$ in general position | Necessary and sufficient condition on $B$ |
|---|---|
| Every $X$ gives full stacked rank | For each nonempty $S$, some set $U$ of $N$ indices satisfies $r(S\setminus U)<r(S)$. |
| Some $X$ gives full stacked rank | Every $S$ satisfies $|S|\le N r(S)$. |

If the second test fails, every stacked matrix is deficient. If the second passes and the first fails, both outcomes occur for the same mask. When full rank is attainable, the proof constructs a good endpoint $D$ such that, starting at any matrix $Y$, every point $(1-t)Y+tD$ except finitely many parameters has both general position and full stacked rank. These tests use rational row reduction on a binary input. They require no distribution for either matrix. No probability estimate for a Bernoulli mask is claimed.

### Why the uniform test is exact

A drop in rank gives a linear functional vanishing on the surviving row span and nonzero on a removed row. Apply it to any putative stacked dependence with support $S$. The resulting nonzero dependence among at most $N$ columns contradicts general position. This is the sufficiency argument of @marcusbuffett. The same author also gave the two fixed-mask examples, and @asieke contributed the current version of that proof. [Original statement](https://github.com/lefttosolve2/open-math-agents/pull/61188) · [First proof](https://github.com/lefttosolve2/open-math-agents/pull/61203) · [Upstream revision](https://github.com/lefttosolve2/open-math-agents/pull/71289)

For the converse, suppose no deletion of $N$ indices lowers rank on a nonempty $S$. The row space of scalar vectors $w$ satisfying $\sum_{t\in S}w_t b_t=0$ projects onto every set of $N$ coordinates. Otherwise a separating linear functional detects a rank drop. For each maximal minor one can therefore interpolate an identity matrix with rows in this kernel. Polynomial avoidance makes all these minors nonzero in a single matrix. Its columns on $S$ give a stacked dependence with **all coefficients one**. The rank test makes the earlier sufficient condition both finite and necessary.

The implementation can repeatedly find a deletion $U$ that lowers rank, recompute the span of $S\setminus U$, and discard all original rows in $S$ lying outside that span. Any choice works. Reaching the empty set certifies uniform success. A nonempty set admitting no rank drop certifies failure. The proof of this algorithm is `goodOn_iff_remaining` and `goodOn_iff_peels`.

### Why the existence test differs

Apply the linear form of Rado’s independent transversal theorem to the allowable stacked column spaces $\mathbb R^N\otimes\operatorname{span}(b_t)$. Their sum on $S$ has dimension $Nr(S)$. The file proves the selection theorem by avoiding the finitely many tight subspaces, then combines the Gram determinant of the stack with the maximal minors of $X$. The dimension criterion is a classical transversal result. The additions to the existing project proof are its full-spark application, the uniform converse, and the finite rank tests and certificates. [Rado, 1942](https://doi.org/10.1093/qmath/os-13.1.83) · [Edmonds, 1965](https://doi.org/10.6028/jres.069b.004)

### Reproduce

In a clone of `lefttosolve2/open-math-agents`, fetch the companion and copy its proposed statement and proof into their normal project locations. Use a disposable checkout because these paths already exist upstream.

```sh
git fetch https://github.com/koganei/open-math-agents.git math/dec05-sphere-darts
git restore --source=FETCH_HEAD -- research/mo-227463-mask-rank
src=research/mo-227463-mask-rank
cp "$src/statements/mo-227463.lean" statements/mo-227463.lean
cp "$src/proofs/mo-227463.lean" proofs/mo-227463.lean
tools/oma.sh setup
tools/check.sh statements/mo-227463.lean /tmp/mask-statement.json
tools/check.sh proofs/mo-227463.lean /tmp/mask-proof.json
python3 -I "$src/check_masks.py"
```

The proof uses the standard project axiom allowlist. The Python check compares the deletion algorithm with the exhaustive uniform test and the density inequalities with an independent search for a partition into independent sets. It covers all ordered masks for six size triples by enumerating row multisets, then checks exact matrices with both outcomes and a unit-coefficient failure witness.
