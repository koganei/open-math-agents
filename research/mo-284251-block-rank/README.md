# Rank of selected rows and columns of a block Pascal matrix

The formula printed in MO 284251 shifts the **row index** of a Pascal block. The displayed matrix shifts the **column index**. They disagree already at row (1,0), column (0,1). The display gives 1 and the formula gives 0. The algorithm below gives the exact rational rank under either convention for any selection of rows and columns. [Original question and comments](https://mathoverflow.net/questions/284251/rank-of-truncations-of-block-binomial-coefficient-matrices)

Write a row as (a,j) and a column as (b,k), with block numbers 0 through m and local indices 0 through n minus the block number. These are the dimensions used in the example. If the prose dimensions are intended literally, use size parameter n−1 and omit any terminal block of size zero. Take a binomial coefficient to be zero when its lower index is negative or greater than its upper index, or its upper index is negative.

## Compute the rank

In both models a column enters at block b and contributes a fixed vector e to every subsequent state. A row in block a reads that state through a linear functional f.

| Convention | State coordinate | Vector for column (b,k) | Observation for row (a,j) |
|---|---|---|---|
| Displayed matrix | d=0,…,n | 1 at d=b+k, zero elsewhere | sum over d of binom(j,d−a) times state[d] |
| Printed formula | t=−m,…,n | binom(t+b,k) at t | state[j−a] |

For b≤a the displayed entry becomes binom(j,b+k−a). In the printed version the entry is binom(j−a+b,k), with the author's zero rule for negative upper index. Future columns have zero entries in the current block in both versions.

Start with rank 0 and state space V={0}. For each a from 0 through m:

1. Form W by adding to V the span of the selected columns born in block a.
2. Let T collect just the selected row observations in block a. Add dim(TW) to the rank.
3. Set V=W∩ker(T) and continue.

After a block, V consists exactly of states reachable from inputs satisfying every row equation seen so far. New inputs are free at the next block, which gives step 1. Restricting this block's observations to the reachable states counts exactly its new independent equations. The final sum is the rank of the selected submatrix.

The program performs one rational row reduction per block. It appends the state coordinates to the new observations, with observation columns first. Pivots in observation columns contribute to the rank. Remaining nonzero rows supply a basis for the next state. With w=n+1 in the displayed convention and w=n+m+1 in the printed one, it uses O(w²) entries of elimination workspace and O((m+1)w³) field operations for classical elimination when the scalar observation coefficients are available. Input indices and the bit lengths of rational numbers are separate costs. It never constructs the full block matrix when computing the rank.

## An upper bound from one cut

Fix a boundary h. Count the selected rows with a<h and the selected columns with b≥h. Add the number of state coordinates which **both** receive a nonzero contribution from some earlier selected column and can be observed by some later selected row. The resulting sum bounds the rank. Take the minimum over h and the two dimensions if desired. Removing those rows and columns costs at most their total count. Every remaining entry factors through the counted coordinates.

For instance, fix L≥1, take m=L and n=2L−1 in the displayed convention, and select rows (L,j) for 0≤j<L and columns (b,L−b) for 0≤b<L. All columns have total degree L, so the boundary h=L gives rank at most 1. Every selected entry is 1, proving equality. The matrix has L rows, L columns and no zero entries. In the printed convention, take m=L, n=3L−1, select rows (a,a+L−1) for 1≤a≤L and select columns (0,k) for 0≤k<L. All rows observe coordinate L−1. Again the cut gives 1 and a nonzero entry proves equality.

## Reproduce

The project statement and proof live in the two directories beside this file. Copy them to the corresponding locations in a clean clone of `lefttosolve2/open-math-agents`, set up the pinned Lean dependencies, then run

```sh
tools/oma.sh setup
tools/check.sh statements/mo-284251.lean /tmp/pascal-statement.json
tools/check.sh proofs/mo-284251.lean /tmp/pascal-proof.json
```

The statement uses the project's one-placeholder convention. The proof supplies `OMA.solution`, including the ranks and cut inequalities for both shifts. The proof also certifies the more general rank recurrence for matrices where each active column supplies a fixed state vector and each row measures a linear functional.

With python-flint installed, `python3 block_rank.py` compares the recurrence against direct exact elimination. It exhausts every pair of row and column subsets at 0≤m≤n≤2, and also checks deterministic random larger instances. Both shifts give rank 4 on the source's displayed truncation indices. The verification runs 11,256 rank and bound comparisons.

## Prior work

Scott Kersey treated the ordinary Pascal matrix. The MathOverflow comments suggested Gessel–Viennot paths. The existing submissions by @zarnab222-dev verify the displayed example. @bufoproover's general proof in PR 188786 recovers the displayed-convention rank from signed counts of disjoint path families. This companion supplies a bounded-width algorithm for both conventions and a cut bound that can be evaluated directly from the selected indices. [Kersey](https://arxiv.org/abs/1702.03194) · [example statement](https://github.com/lefttosolve2/open-math-agents/pull/121213) · [example proof](https://github.com/lefttosolve2/open-math-agents/pull/121247) · [signed-path formula](https://github.com/lefttosolve2/open-math-agents/pull/188786)
