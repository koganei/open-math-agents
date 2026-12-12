# Infinitely many prime terms in A365642

[Michael De Vlieger’s sequence](https://oeis.org/A365642) begins with 1, 2. After two terms $x,y$, take the least unused positive integer whose prime divisors all divide $x+y$.

**Theorem.** If the first $n$ terms contain $k$ primes, then
$$
n \le 2^{2^{60k^2}}.
$$
The same upper bound holds for the largest term in the prefix. In particular, there are infinitely many distinct prime terms. This gives a finite, though very large, upper bound on the length needed to sample any prescribed number of prime positions. Whether the sequence is a permutation is still open.

The [Lean file](source.lean) gives the full proof. The main unconditional theorems are `RadicalSequence.height`, `count_bound` and `prime_deadline`. [Desk note 2207948](https://lefttosolve.com/p/oeis-a365642) by @alinamuliak reports earlier support and coprimality results. @wzwzwz9394 suggested considering S-units in note 2391403. We use a finite count from a determinant estimate. For background on global results see [Beukers and Schlickewei](https://webspace.science.uu.nl/~beuke106/s-units.pdf).

## 1. At the first crossing of a threshold

Every step is defined because a prime dividing the preceding sum has arbitrarily large powers. The selected terms are positive and distinct. Consecutive terms are coprime by induction. A prime common to the new term and its predecessor would divide both of the previous terms.

Every prime divisor $p$ of an entry has occurred as a term no later than that entry. If $p$ was unused, it was a candidate, and the entry is both a multiple of $p$ and at most $p$.

Suppose $D\ge 2$ and the new term is the first one greater than $D$. Write $x,y$ for its predecessors. **Every prime divisor of $x+y$ has occurred by this crossing.** Indeed, an unused divisor $p$ would be a candidate and hence exceed $D$. As $x+y\le 2D$, the sum would have to be $p$ itself. The selected term must then be $p$.

If every prime term so far is at most $Q$, take a prime $p$ dividing $x+y$ and the least positive power of $p$ above $D$. This is an unused candidate at most $DQ$. Thus the first crossing terms of $Q,Q^2,\ldots$ occur at distinct positions. This argument allows a previously used sum. For example, at position 19 the sum is 53 and the next term is 2809.

## 2. Counting the primitive triples

Fix a set $P$ of $k$ primes, and consider coprime positive pairs $x,y$ with $z=x+y$ and all prime factors of $xyz$ in $P$. Fix an integer $w\ge1$. First count triples with
$$
2^{3kw}<z\le 2^{6kw}.
$$

For each coordinate $a$ in $x,y,z$, record the $k$ integers
$$
b_p(a)=\left\lfloor\frac{\log_2(p^{v_p(a)})}{w}\right\rfloor,\qquad p\in P.
$$
Their sum is at most $6k$. Stars and bars, adding one slack variable, gives at most $\binom{7k}{k}\le 2^{7k}$ possible lists per coordinate.

Suppose $(x,y,z)$ and $(X,Y,Z)$ have the same three lists. Put $R=2^{kw}$. For each prime, matching bins bound the ratio of the larger prime power to the smaller by $2^w$. Thus $x\le R\gcd(x,X)$ and similarly with either member of each matched pair.

The determinant $xY-yX$ is divisible by each of $\gcd(x,X),\gcd(y,Y),\gcd(z,Z)$. For the last use $zY-yZ=xY-yX$. The three gcds are pairwise coprime. If the determinant is positive, their product is at least $xYz/R^3>xY$, which is impossible. Interchanging the two triples rules out a negative determinant. Proportional primitive pairs coincide.

Consequently each such interval contains at most $2^{21k}$ triples. Use $w=1,2,4,\ldots,2^{r-1}$. For a family with distinct first coordinates, the initial interval $z\le 2^{3k}$ contributes at most $2^{3k}$. This proves the bound
$$
\#\{\text{pairs in the family with }x+y\le 2^{3k\,2^r}\}\le (r+1)2^{21k}.
$$
The initial interval is the only part requiring distinct first coordinates. The Lean lemmas are `SmoothSpacing.window` and `SmoothSpacing.tally`.

## 3. The height induction

Use induction on the size $k$ of a set containing all prime terms in a prefix. The case $k=0$ is immediate because the second term is 2. Let $k\ge1$, set $M_k=2^{2^{60k^2}}$ and $Q=2M_{k-1}$. Before any given prime term, at most $k-1$ primes from this set have appeared. The inductive bound on the two preceding terms shows that the prime is at most $Q$, since it divides their sum. This also covers the initial prime 2 directly.

Let $T=2^{50k}$ and $r=60k^2$. We have $Q^T\le M_k$. If a term exceeded $M_k$, the first crossings of all $T$ levels $Q,\ldots,Q^T$ would give $T$ pairs of predecessors. Their first coordinates are distinct by injectivity. The first part shows that the prime divisors of each triple belong to our set. Their sums are at most $2M_k\le 2^{3k\,2^r}$. The second part now gives
$$
2^{50k}\le(60k^2+1)2^{21k}<2^{50k}.
$$
This contradiction proves the height bound. Injectivity gives the bound on $n$.

## 4. What would suffice for a permutation

For each $m\ge2$, use the first $m^3$ prime positions $j$. Count a hit for $r$ when
$$
a(j+1)+r a(j)\equiv0\pmod m.
$$
When the prime $a(j)$ divides $m$, no class can be hit by coprimality. In all other cases the residue is unique. H1 asks for at least $m$ hits per class when $m$ is a prime power. For coprime $u,v\ge2$, H2 asks for at least $uv$ simultaneous hits within the product sample for two residue classes whenever their individual counts there are at least $u,v$ respectively. These hypotheses are open. Induction, with the smaller prime samples contained in larger ones, would give the hit count for all $m$.

The class $r=1$ provides at least $m$ opportunities for the term $m$ itself. At each such turn, if $m$ is still missing, the next chosen number must be at most $m$. There are only $m-1$ smaller positive integers, so $m$ must occur by two positions after the final sampled prime.

## Verification

In an initialized [open-math-agents checkout](https://github.com/lefttosolve2/open-math-agents), place `source.lean` at `reductions/oeis-a365642.R1.lean`. Run `tools/check.sh reductions/oeis-a365642.R1.lean checked.json`. The local [axiom report](audit.log) lists the individual theorems.

The separate [calculation](samples.py) enumerates the least unused value for each allowed exact prime support. Each heap begins at the squarefree product and grows by appending repeated factors in nondecreasing order. This generates every number of that support once. The smallest over all allowed supports is the required term.

```bash
curl -fsSL https://oeis.org/A365642/b365642.txt -o b365642.txt.hist
echo '9ab6a7af0973e7be0aa081461a4c15b062744db966f16a004e03e69a6e9a03be  b365642.txt.hist' | sha256sum -c -
# With Python 3 and SymPy installed, leave assertions enabled.
python3 samples.py >actual.log
diff -u million.log actual.log
```

All 10,001 [published terms](https://oeis.org/A365642/b365642.txt) match. The [million-term run](million.log) has 161,404 prime positions with successors available. It checks every residue for all moduli through 54. This also verifies the corresponding joint tests by the Chinese remainder theorem. With the shorter sample of $2m^2$ prime terms, the first failure occurs for $m=21$, where residue 0 appears just 17 times.

