# Weak Foulkes for sparse frequency profiles

Let \(P(n,m)\) count partitions of a multiset of \(N=nm\) entries into \(n\) unordered blocks of size \(m\). Equal blocks are allowed. Write \(f_i\) for the positive color frequencies. The theorem **square_all** proves
\[
 \sum_i f_i^2\le Dnm,\quad D\ge1,\quad m>n\ge512+2048D
 \quad\Longrightarrow\quad P(n,m)\le P(m,n).
\]
Here \(D\) is an integer. The ratio \(\sum_i f_i^2/N\) is the expected frequency of the color of one uniformly sampled entry. A few colors can individually occur many more than \(D\) times. The general comparison remains open. [MathOverflow question](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts) · [Harman, Conjecture 4.4](https://arxiv.org/pdf/1804.04702#page=23)

For example, take \(n=16384\), \(m=n+1\), one color with \(2n=32768\) copies and all remaining colors occurring once. The sum of squares is \(N+2n(2n-1)<5N\), so \(D=5\) suffices. At these same dimensions the maximum-frequency, elongated, factorial and dominant-color criteria all fail. The independent verifier evaluates each of these tests. [Independent checks](verify.py) · [Previously checked maximum-frequency range](https://github.com/koganei/open-math-agents/tree/5a5c5eca66cc05600a952a3faec84049b4e75a4b/research/mo-295408-linear-bounded)

## Two estimates in the proof

Write \(I_k(\mu)=\prod_i\prod_{0\le j<f_i}(1+j/k)\), \(A(\mu)=N!/\prod_i f_i!\), and let \(J_k\) be the number of labeled matrices with row sums \(b=N/k\) and these column sums, multiplied by \((b!)^k/A(\mu)\). Earlier row-balancing and cycle expansions give \(J_k\le I_k\) and an exact formula for the expected number of pairs belonging to one permutation cycle. Its value is \(\sum_i\binom{f_i}{2}/(k+1)\). At least half of the weighted cycle lists have pair count at most \(2bD\). That bound also controls the longest individual cycle, so the previous sampling-without-replacement lower estimate applies even when one input color is frequent. It gives \(I_k\le 2e^{16D}J_k\) once \(b\ge128D+16,\ k\ge8D\).

For the unordered upper estimate, remove two copies of a possible block \(B\) and write \(\nu=\mu-2B\). In the normalized count \(A(\mu)I_k(\mu)\), removing one occurrence with current frequency \(f\) contributes the color factor \(f/(k+f-1)\) and the common factor \(k/|\mu|\). For \(k\ge2\) the color factor is increasing in \(f\) and lies below both \(1\) and \(f/k\). A geometric sum over all blocks bounds the removal weights in terms of \(\sum_i f_i^2/k^2\). In particular, if \(N=(k+2)b,\ b\ge8\) and \(256\sum_i f_i^2\le k^2b\), then
\[
  \sum_{B:\,2B\le\mu,\ |B|=b} A(\nu)I_k(\nu)(b!)^2
     \ \le\ A(\mu) I_{k+2}(\mu)(2/3)^b.
\]
Iterating removes the contribution of repeated unordered blocks. Comparing \(I_n\) and \(I_m\) by the same sum of squares and applying an elementary factorial inequality gives the stated result. The registered reduction also retains the previous linear maximum-frequency, elongated, and finite factorial criteria. Its sibling handles all dimensions at cap two. [Registered reduction](reductions/mo-295408.R1.H2.R2.lean) · [Lean proof](proofs/mo-295408.R1.H2.R2.H1.lean) · [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/260755)

## Credit and replay

Nate Harman posed the comparison, and Darij Grinberg identified its connection to Foulkes's conjecture. @MBMMurad formalized the partition count and @alexbesp18 separated the distinct-entry case. Madireddi treated an elongated range at cap two. Peng's results for the stronger representation-theoretic conjecture also imply other ranges. The proof here extends the earlier finite-counting argument with the cycle pair bound and the weighted two-block removal estimate. [Madireddi, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1)

Run the following command from this directory with Lake and the project's pinned dependencies installed. It checks the submitted reduction and proof using the project checker, audits 36 named Lean results and runs the exact Python comparisons against the saved reference output. [Replay script](replay.sh) · [Expected output](verify.log)

~~~sh
bash replay.sh /path/to/open-math-agents
~~~
