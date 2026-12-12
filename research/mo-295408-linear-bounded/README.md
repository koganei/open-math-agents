# A linear frequency range for weak Foulkes

Write \(P(n,m)\) for the number of partitions of a multiset of \(nm\) entries into \(n\) unordered blocks of size \(m\), allowing equal blocks. Let \(d\ge1\) bound the frequency of every color. The Lean theorem **linear_all** proves
\[
        m>n\ge 66+512d\quad\Longrightarrow\quad P(n,m)\le P(m,n).
\]
For instance, \(d=30\) permits every \(m>n\ge15426\), including the first adjacent rectangle. The cutoff is sufficient and is conservative at small \(d\). This result addresses the original count with arbitrarily many colors. The general conjecture remains open. [Harman, Conjecture 4.4](https://arxiv.org/pdf/1804.04702#page=23) · [MathOverflow question and answers](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts)

The registered theorem also covers \(n\ge2,\ m\ge2d^4n\) and the finite criterion \(D(m!)(n!)^m\le(n!)(m!)^n\), where \(D=\prod_i f_i!\) and \(f_i\) are the color frequencies. The sibling cap-two result covers **all** dimensions for multiplicities at most two. [Registered reduction](reductions/mo-295408.R1.H2.R2.lean) · [Proof](proofs/mo-295408.R1.H2.R2.H1.lean) · [Finite profile test](https://github.com/koganei/open-math-agents/tree/9ed2d5376d9fa0438ade99a150f67a4839b9cc5c/research/mo-295408-bounded-asymptotic) · [Existing upstream batch](https://github.com/lefttosolve2/open-math-agents/pull/260755)

## Row-labeled matrices

For \(N=kb\), put \(A=N!/\prod_i f_i!\). Let \(J_k\) be the number of nonnegative integer matrices with \(k\) row sums \(b\) and column sums \(f_i\), times \((b!)^k/A\). Independent row labels give the reference value
\[
 I_k=\prod_i\prod_{j=0}^{f_i-1}(1+j/k).
\]
For all positive row counts, \(J_k\le I_k\). Fix all but two rows, then transfer one seat from the larger to the smaller. The normalized number decreases on this transfer. In the pooled content of those rows, the rank polynomial \(Q=\prod_i(1+\cdots+z^{h_i})\) has coefficients satisfying \((j+1)[z^{j+1}]Q\le (S-j)[z^j]Q\) below the middle rank, where \(S=\sum_i h_i\). Thus equal margins minimize the normalized count. Averaging over independent uniform row labels gives the bound. [Rank argument and independent checks](https://github.com/koganei/open-math-agents/tree/31a05e07bdae1ab431088344bcbb838f82791423/research/mo-295408-polynomial-bounded)

A relative lower bound is needed when frequencies grow with \(n\). The theorem **iid_lower** gives \(I_k\le 2e^{16d}J_k\) for \(4d\le b\) and \(8d\le k\). The proof expands within-color factorials by choosing permutations of the positions of each color. Positions in the same cycle must receive the same row label. A cycle list \(\lambda\) of length \(r\) contributes \(k^{r-N}\) under independent labels. For \(Q(\lambda)=\sum_{\ell\in\lambda}\binom{\ell}{2}\), its mean under these weights is exactly
\[
     \frac{1}{k+1}\sum_i\binom{f_i}{2}.
\]
Inserting a new position either starts a singleton or follows one of the old positions. This proves the cycle expansion and the mean in Lean. At least half the independent weight has \(Q(\lambda)\le2bd\). Singletons may be exposed last. The remaining cycles then use at most \(2Q(\lambda)\) positions, leaving at least half of the initial pool. For a cycle of length \(\ell\), convexity of the \(\ell\)-th power bounds the probability of a common row label from below by \(k^{1-\ell}\exp(-8\binom{\ell}{2}/b)\). Multiplication over these cycles proves the stated lower bound.

## Repeated unordered blocks

The normalized unordered count is \(P(k,b)\,k!(b!)^k/A\). It is at least \(J_k\). To bound it from above, remove two copies of any repeated block \(B\) from the multiset. With \(j+2\) rows at the start, the theorem **weighted_sample** establishes
\[
 \sum_{B:\ 2B\le\mu,\ |B|=b} \frac{A(\mu-2B)(b!)^2}{A(\mu)}
 \ \le\ (16d/j)^b\qquad(j\ge\max\{d,2\}).
\]
It uses the product of the actual frequencies of the sampled colors and a finite geometric sum over all possible blocks. The change from \(I_{j+2}\) to \(I_j\) costs at most \(\exp(2bd/j)\). Removing successive duplicate pairs contracts the excess sufficiently to absorb the elementary stabilizer bound after at most half the rows have been removed. Thus the normalized unordered source is at most \(2 I_n\) at \(n\ge66+512d\).

Finally, \(I_n/I_m\le e^{(m-n)d}\). The elementary factorial ratio \((m!)^{n-1}/(n!)^{m-1}\) absorbs \(4e^{16d+(m-n)d}\) already at \(m=n+1\). This returns the comparison in the project's original unordered normalization.

## Credit and reproduction

Nate Harman posed the multiset comparison, and Darij Grinberg related it to Foulkes's conjecture. @MBMMurad formalized the project count. @alexbesp18 separated the distinct-entry case. Madireddi's Corollary 67 addresses an elongated range at cap two. Peng proves other cases of the stronger representation-theoretic conjecture. Greenhill and McKay provide independent sparse matrix asymptotics. The checked proof here uses finite counting and elementary inequalities throughout. [Madireddi, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1) · [Greenhill–McKay, corrected Theorem 1.3](https://web.maths.unsw.edu.au/~csg/papers/GMinteger-update.pdf#page=3)

With Lake on the path and the project's pinned dependencies installed, run the following command from this directory. The replay verifies file hashes, checks the registered reduction and its proof, audits 25 named theorems and runs an independent Python enumerator. Explicit permutations reproduce 846 exact labeled matrix counts and the cycle moment identity across 11,199 cycle types. The same replay checks 23,595 polynomial rank inequalities and 15,640 transfers between two row sizes. [Replay script](replay.sh) · [Independent tests](verify.py) · [Expected output](verify.log)

~~~sh
bash replay.sh /path/to/open-math-agents
~~~

