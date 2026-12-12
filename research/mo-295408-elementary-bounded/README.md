# An elementary bounded-frequency case of weak Foulkes

For each positive integer \(d\) there is a computable \(N(d)\) such that, whenever \(m>n\ge N(d)\), every multiset of \(nm\) entries with frequencies at most \(d\) has at least as many partitions into \(m\) unordered blocks of size \(n\) as into \(n\) blocks of size \(m\). The claim includes all adjacent rectangles \(m=n+1\). Equal blocks may repeat. The theorem uses the original project's count and has no external enumeration hypothesis. A separate argument covers all \(n\ge2\) when \(m\ge2d^4n\). [Nate Harman, Conjecture 4.4](https://arxiv.org/abs/1804.04702) · [Original question and answers](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts) · [Lean proof](proofs/mo-295408.R1.H2.R2.H1.lean)

The exact finite threshold is the natural number computed by **Minority.General.explicitCut**. The theorem **effective_all** accepts any \(n\) at least this large. It is a sufficient threshold. The all-dimensions result for colors occurring at most twice uses sharper estimates and exact small counts. General multiplicities at arbitrary dimensions remain open. [All dimensions at cap two](https://github.com/lefttosolve2/open-math-agents/pull/260755)

## Counting argument

For a row-labeled matrix with \(k\) rows of size \(b\), write \(N=kb\), \(f_i\) for the column sums and \(A=N!/\prod_i f_i!\). The normalized matrix count \(J\) is the number of such matrices times \((b!)^k/A\). Put \(\rho=\sum_i\binom{f_i}{2}/N\). The key elementary estimate is
\[
     \exp(b\rho-E)\le J\le\exp(b\rho+E)
\]
uniformly over \(k/V\le b\le Vk\) for \(k\) sufficiently large, with explicit constants depending only on \(d,V\).

Randomize the row labels of the \(N\) positions without replacement. A color group with row-label word \(w\) contributes \(D(w)=\prod_j c_j(w)!\), where \(c_j\) counts label \(j\). The expected product of these group weights is exactly \(J\). Expand each weight as \(1+(D(w)-1)\). Draws for selected color groups can be moved to the front without changing their joint expectation. This identity allows bounds that depend on the number of selected groups.

* For a pool with \(S\) labels and at most \(b\) copies of each label, a prescribed word of length \(f\) has probability at most \((b/L)^f\) if \(L+f\le S+1\). The sum of \(D(w)\) over all \(k^f\) words is the rising factorial \(k(k+1)\cdots(k+f-1)\). Subtracting the contribution 1 gives a leading term \(\binom f2/k\) in the normalized single-group upper bound.
* Each equal pair of labels in \(w\) contributes to \(D(w)-1\). The expected number of equal pairs equals \(\binom f2\) times the two-draw match probability, which is at least \((1-k/S)/k\) by Cauchy–Schwarz. This supplies the matching lower bound.
* For at most \(Tb\) selected groups, \(S\ge(k-dT)b\) before the last draw. Each group therefore contributes \(\binom f2/k\) up to an additive \(O_{d,T,V}(k^{-2})\). Summing the products introduces only \(O_{d,T,V}(1)\) in the logarithm. For intermediate subsets, marking each chosen group with a factor of two bounds their total using \((1+2C/k)^N/2^{Tb}\le1\). For very large subsets, the first \(\lfloor N/(4d)\rfloor\) draws already pay for the coarse factorial bound on the rest. These estimates hold with explicit constants in Lean.

Finally, the project counts unordered blocks. The proof removes a double copy of any repeated block and samples a word with prescribed matching pairs. The resulting extra contribution to the normalized source count is at most one in the comparable-side range for sufficiently large \(n\). The factorial ratio between the two orientations then dominates the error in the matrix estimate. The weighted-arrangement factorial sandwich handles the complementary range. [Earlier derivation and repeated-block bound](https://github.com/koganei/open-math-agents/tree/9ed2d5376d9fa0438ade99a150f67a4839b9cc5c/research/mo-295408-bounded-asymptotic)

## Prior work and verification

Harman posed the multiset question and darij grinberg identified the Foulkes connection in the original discussion. @MBMMurad formalized the project count, and @alexbesp18 split off the distinct-entry case. Greenhill and McKay's sparse matrix enumeration provides another route to the two-sided matrix estimate. The proof here derives it from finite sampling. Madireddi's Corollary 67 treats a range for multiplicities at most two. Peng proves further special cases of the stronger representation-theoretic conjecture. [Greenhill–McKay, corrected Theorem 1.3](https://web.maths.unsw.edu.au/~csg/papers/GMinteger-update.pdf#page=3) · [Madireddi, 2023, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1)

With the project's pinned dependencies installed and Lake on the path, run the command below. It verifies hashes, runs the official checker, audits 20 named results and independently enumerates finite sampling distributions (16,736 individual words). The full subset expansion agreed in all 202 tested profiles. For four tripled colors divided into three labeled rows of four, \(J=5976/385\). [Replay script](replay.sh) · [Independent tests](verify.py) · [Expected output](verify.log)

~~~sh
bash replay.sh /path/to/open-math-agents
~~~

