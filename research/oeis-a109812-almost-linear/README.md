# Almost-linear growth of the bit-disjoint greedy permutation

**Theorem.** For [A109812](https://oeis.org/A109812), every $\varepsilon>0$ satisfies $a(n)\le n^{1+\varepsilon}$ for all sufficiently large $n$. Write $T_k$ for [the first index with value $2^k$](https://oeis.org/A305370). Then $a(n)=O(n)$ **if and only if** there is a constant $C$ with $T_{2k}\le C T_k^2$ for every $k$.

The bound and the reduction have both passed the project Lean checker. The existence of a uniform doubling constant remains open here. This result concerns the upper-growth question only. It does not prove the separate conjecture that $n/a(n)$ is unbounded.

The sequence starts at 1. At each step take the smallest positive unused integer with no common binary 1-bit with its predecessor. Leroy Quet and N. J. A. Sloane gave the permutation property, Rémy Sigrist recorded the submask order, and David Broadhurst posed the two growth questions. Dugongue supplied the registered statement. [Maticfu](https://github.com/lefttosolve2/open-math-agents/pull/163903) separated the questions, and [JohannesDav](https://github.com/lefttosolve2/open-math-agents/pull/166502) reduced the upper one to a density bound at dyadic records. The proof uses that reduction’s indexing and missing-power arguments. [The earlier one-bit proof](https://github.com/koganei/open-math-agents/tree/cfe7da55f886adba3c6e0c009470b78be695a76f/research/oeis-a109812-growth) gave $4n^{3/2}$ and the complementary-pair criterion. The new step is a localized estimate for **every** dyadic block, followed along both sides of a complementary pair. The doubling criterion uses the resulting bounds for arbitrarily large powers.

## The block inequality

Add the empty mask 0 to a prefix. Call the resulting set $V$, of size $N$. It is closed under deleting bits because a proper submask of the greedy choice would have been eligible and smaller. Write $D=2^h$ with $h\ge1$. In the interval $[2bD,(2b+2)D)$ let $L$ and $R$ be the numbers of visited masks in its left and right halves. Then

$$D R\le N L.$$

Indeed each right-half visit $x$ has a distinct predecessor $y$. Split $y=qD+z$, $0\le z<D$. The value $2bD+D-1-z$ is smaller than $x$ and disjoint from $y$. Its upper bits are obtained by clearing the bottom bit of the upper part of $x$, and its lower bits complement $z$. Hence it has already been visited, allowing zero.

For fixed $q$, the low words of visited masks in block $q$ form a down-set, as do the low words in the left half of the original interval. The first family must contain $z$ and the second its complement. Harris–Kleitman anticorrelation bounds the possible predecessors by the product of the two family sizes divided by $D$. Summing over $q$ proves the inequality. It is essential to allow *all* higher prefixes of the predecessor. The proof includes the two-family anticorrelation argument by induction on the bits.

## Multiplication along complementary paths

Take $V$ just before the first visit to $2^k$, so $N=T_k$. For $k\ge1$, the last mask $u$ and $v=2^k-1-u$ are both in $V$ by greed. For $h\le k$ let $P_h$ be the product of the occupancies of the two blocks of length $2^h$ containing $u,v$. Then

$$P_k=N^2,\qquad 2^h\le P_h,\qquad (2^h+N)P_h\le N P_{h+1}\quad(1\le h<k).$$

For the lower bound, partition any $h$-bit word between the supports of $u,v$ and retain their respective higher bits. This gives two visited submasks, and their low bits recover the original word. For the last inequality exactly one path selects a right half. There the block estimate gives $(D+N)R\le N(L+R)$. On the other path the child count is at most the parent count.

Consequently for every integer $s\ge0$,

$$
 (2^k)^{s+1}\le 2^{s+\binom{s+1}{2}} T_k^{s+2},\qquad
 a(n)^{s+1}\le 2^{2s+1+\binom{s+1}{2}} n^{s+2}.
$$

To see the exponent, at depth $t$ the step costs at most $2^tN$ after scaling to $2^k$. At depth $s$ the bottom product is at least $2^{k-s}$ for $s\le k$. Past the bottom, keep singleton blocks, since $2^k\le2^t$ then. The second inequality uses the largest power of two at most $a(n)$, which has already appeared by index $n$. For $s=2d-1$ this gives $a(n)^d\le n^{d+1}$ once $n\ge2^{4d-1+\binom{2d}{2}}$. Choosing $d>1/\varepsilon$ proves the theorem.

## Why doubling is enough

Suppose $T_{2k}\le C T_k^2$ with $C\ge1$. Put $b_k=2^k/(C T_k)$. Then $b_{2k}\ge b_k^2$. For each fixed $s$, iteration of the record bound gives

$$\left(\frac{(2^k)^{s+1}}{(C T_k)^{s+2}}\right)^{2^j}\le 2^{s+\binom{s+1}{2}}$$

for every $j$. The base is therefore at most one. Letting $s$ grow gives $b_k\le1$. Conversely $2^k\le B T_k$ implies $T_{2k}\le2^{2k}+1\le(B^2+1)T_k^2$ by the elementary pigeonhole deadline. This converts the original lower-bound problem into an upper-bound problem for hitting times in twice as many bits.

## Reproduction

Use an initialized open-math-agents checkout containing [the merged R2](https://github.com/lefttosolve2/open-math-agents/pull/166502). The statement and parent Git blobs checked here are `45a277c35161581c28d02719d0bde005f8aca23b` and `a1e0872bec0a7d3a60c6038c84f8ac6b62ba8edc`. Copy the two supplied Lean files to the same relative paths in a scratch checkout. Run

```sh
tools/oma.sh check oeis-a109812.R2.H1.R1
tools/oma.sh check oeis-a109812.R2.H1.R1.H1
```

The [reduction](reductions/oeis-a109812.R2.H1.R1.lean) proves the implication and its converse. The [step proof](proofs/oeis-a109812.R2.H1.R1.H1.lean) proves the first hypothesis unconditionally. See `right_bound`, `pair_floor`, `path_bound`, `record_growth`, `all_growth`, `eventual_power` and `almost_linear`. Only the standard axioms of propositional extensionality, classical choice and quotient soundness are used.

Run `python3 -I check_sequence.py` in this directory and compare with [replay.log](replay.log). The script uses a bitset to generate 25,000 terms, checks both OEIS files against recorded hashes, matches all 10,000 published terms and the first 17 record indices, and tests 149,666 right-block increments and 450,000 power inequalities. The maximum $T_{2k}/T_k^2$ among the 16 pairs available in the published table is $21163/6724$ at $k=9$. Ratios beyond the independently replayed indices use the published table directly. These finite data do not establish a uniform constant.
