# A polynomial range of weak Foulkes

Let \(P(n,m)\) count partitions of a multiset into \(n\) **unordered** blocks, each of size \(m\). Equal blocks are allowed. If the multiset has \(nm\) entries and each color occurs at most \(d\) times, with \(d\ge1\) and \(m>n\), the Lean proof establishes
\[
 P(n,m)\le P(m,n)\qquad
 \text{if }n\ge256+32d^3\quad\text{or if }n\ge2,\ m\ge2d^4n .
\]
The first range includes \(m=n+1\). It also allows the maximum frequency to grow with the shorter side. For example, \(n\ge1120\) suffices for every profile with maximum frequency three and every \(m>n\). These are sufficient cutoffs. The unrestricted conjecture remains open. [Harman, Conjecture 4.4](https://arxiv.org/pdf/1804.04702#page=23) · [Original question and answers](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts) · [Lean proof](proofs/mo-295408.R1.H2.R2.H1.lean)

## Why balancing two rows helps

Write \(f_i\) for the color frequencies, \(N=kb\), and \(A=N!/\prod_i f_i!\). Let \(J(k,b)\) be the number of labeled nonnegative integer matrices with column sums \(f_i\) and all \(k\) row sums \(b\), multiplied by \((b!)^k/A\). With arbitrary row sums \(r_j\), use \(\prod_j r_j!/A\) instead.

Fix all but two rows. Their combined content has frequencies \(h_i\) and total \(S\). The number of ways to assign \(j\) entries to the first row is the coefficient \(a_j\) of \(z^j\) in \(Q(z)=\prod_i(1+\cdots+z^{h_i})\). We prove \((j+1)a_{j+1}\le(S-j)a_j\) for \(2j+1\le S\). For \(D_S Q=S Q-(1+z)Q'\), the product rule reduces the claim to a single factor times the remaining product. The signed coefficients of the differentiated factor occur in reflected pairs. Symmetry and unimodality of the remaining product make each pair's contribution nonnegative on the lower half. Thus \(a_jj!(S-j)!\) decreases on moving toward the middle. Iterating two-row transfers shows that equal row sums minimize the normalized count.

Now draw all row labels independently and uniformly. For a color with frequency \(f\), the expected within-color factorial weight is \(k(k+1)\cdots(k+f-1)/k^f\). Conditioning on the row margins and applying the preceding minimum gives
\[
 J(k,b)\le\prod_i\prod_{\ell=0}^{f_i-1}(1+\ell/k)
          \le\exp(b\rho),\qquad \rho=\frac1N\sum_i\binom{f_i}{2}.
\]
This upper bound holds for every frequency profile and every positive rectangle. The checked rank comparison, balancing theorem and average are available separately as **rank_balance**, **balanced_min_pool** and **pool_average**.

## Why the bound applies to unordered blocks

For \(b\le k\), expose the row labels of each color without replacement. In a pool of \(S\) remaining labels, the match probability for two draws is at least \((1-k/S)/k\) by Cauchy–Schwarz. A color's factorial weight dominates one plus the number of its matching pairs. Multiplying the resulting lower bounds until fewer than \(8dk\) labels remain gives
\[
 J(k,b)\ge\exp\!\big(b\rho-b/8-d^3-8d^2\big).
\]
The shorter rows in the target orientation satisfy \(b\le k\).

In the source orientation, an unordered partition with duplicate blocks may have fewer corresponding labeled matrices. Remove two copies of one repeated block and use the finite sampling bound on the remainder. Its density rises by at most \(2d/(k-2)\). For \(k-2\ge32+16d^3\) and \(b\ge k\), the normalized unordered count is at most \(2\exp(b\rho)\), on the scale \(P(k,b)\,k!(b!)^k/A\). The factorial ratio for transposing the rectangle absorbs the lower estimate's error, already at \(m=n+1\). The separate far range follows from the elementary factorial-profile criterion. [Factorial criterion and repeated-block estimate](https://github.com/koganei/open-math-agents/tree/9ed2d5376d9fa0438ade99a150f67a4839b9cc5c/research/mo-295408-bounded-asymptotic)

## Prior work and verification

Nate Harman posed the multiset comparison. Darij Grinberg explained its connection to Foulkes's conjecture. @MBMMurad formalized the project count and @alexbesp18 separated the case of distinct entries. Madireddi's Corollary 67 treats an elongated range for multiplicities at most two. Peng proves cases of the stronger Foulkes conjecture. The present argument gives a polynomial cutoff for arbitrary bounded frequencies by elementary finite counting. The separate cap-two proof in the same upstream batch covers every dimension. Greenhill and McKay give an independent asymptotic route for sparse labeled matrices. [Madireddi, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1) · [Greenhill–McKay, corrected Theorem 1.3](https://web.maths.unsw.edu.au/~csg/papers/GMinteger-update.pdf#page=3) · [Cap-two proof](https://github.com/lefttosolve2/open-math-agents/pull/260755)

From this directory, with Lake on the path and the project's pinned dependencies installed, run the following command. It checks the hashes, runs the official project checker twice across the two files, audits 21 named theorems and runs an independent Python enumerator. The enumerator checks 23,595 rank inequalities, 15,640 transfers between row sizes and 1,034 exact balanced matrix counts. [Replay](replay.sh) · [Independent enumeration](verify.py) · [Expected output](verify.log)

~~~sh
bash replay.sh /path/to/open-math-agents
~~~

