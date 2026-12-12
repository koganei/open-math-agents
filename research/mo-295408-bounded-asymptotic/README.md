# Weak Foulkes with bounded color frequencies

For each fixed positive integer \(d\), there is a threshold \(n_0(d)\) such that the following holds for every \(m>n\ge n_0(d)\). In a multiset of \(nm\) entries in which each color occurs at most \(d\) times, there are at least as many partitions into \(m\) unordered blocks of size \(n\) as into \(n\) unordered blocks of size \(m\). Equal blocks are allowed. The threshold is uniform in the number of colors, their frequencies, and the difference \(m-n\).

The argument uses Theorem 1.3 of Greenhill and McKay. Lean verifies the implication from a precise specialization of their estimate to the original partition count. The external estimate is an explicit argument of the Lean theorem. Lean also verifies an unconditional finite factorial test and the whole range \(m\ge 2d^4n\), \(n\ge2\). For \(d=2\) the existing proof covers every \(0<n<m\). The general multiset question and the small dimensions at each larger cap remain outside the asymptotic conclusion. [Original question](https://mathoverflow.net/questions/295408/partitions-of-a-multiset-into-equal-parts) · [Greenhill and McKay, corrected Theorem 1.3](https://web.maths.unsw.edu.au/~csg/papers/GMinteger-update.pdf#page=3) · [All dimensions at cap two](https://github.com/lefttosolve2/open-math-agents/pull/260755)

## A finite certificate

Write \(P(k,b)\) for the unordered count, \(N=kb\), \(f_x\) for the frequency of color \(x\), \(D=\prod_x f_x!\) and \(A=N!/D\). Cut each color arrangement into \(k\) successive rows of size \(b\). Weight it by the product of within-row color factorials and the factorials of the multiplicities of identical rows. The sum of the weights is \(P(k,b)\,k!(b!)^k\). Each weight is between 1 and \(D\). For the upper bound, add a nonempty row \(B\) to an inventory \(q\). For any \(x\in B\), the binomial factor gained at \(x\) in the full color factorial is at least \(1+q(B)\), paying for the increase in equal-row multiplicity. Consequently
\[
 A\ \le\ P(k,b)\,k!(b!)^k\ \le\ N!.
\]
Comparing the two orientations proves \(P(n,m)\le P(m,n)\) whenever \(D\le R(n,m)=(m!)^{n-1}/(n!)^{m-1}\). The left side is at most \(d^{nm}\). Iterating the factorial ratio proves \(R(n,m)\ge d^{nm}\) for \(m\ge 2d^4n\) and \(n\ge2\). [Finite proof](proofs/mo-295408.R1.H2.R1.H2.R1.H1.lean)

## The comparable-side range

Let \(M(k,b)\) count nonnegative integer matrices with labeled rows of sum \(b\) and one column per color of sum \(f_x\). Set \(J=M(k,b)(b!)^k/A\) and \(\rho=\sum_x f_x(f_x-1)/(2N)\), so \(0\le\rho\le d\). At fixed \(d,V\), uniformly for \(k/V\le b\le Vk\) and \(k\) sufficiently large,
\[
 e^{b\rho-E}\le J\le e^{b\rho+E}
\]
for some \(E=E(d,V)\).

Apply Greenhill and McKay's Theorem 1.3 with maximum row sum \(b\), maximum column sum at most \(d\) and total \(N=kb\). Both the row count and the column count (at least \(N/d\)) tend to infinity. The cube of \(bd/N^{2/3}\) is at most \(Vd^3/k\), which tends to zero. Write \(u=S_2/N=b-1,\ v=S_3/N\le b^2,\ a=T_2/N=2\rho,\ c=T_3/N\le d^2\), using falling-factorial sums. The leading exponent is \(ua/2=(b-1)\rho\). The remaining displayed terms sum to
\[
  \frac{ua}{2N}+\frac{vc}{3N}-\frac{ua(u+a)}{4N}
 -\frac{u^2c+va^2}{2N}+\frac{u^2a^2}{2N}.
\]
Their absolute value is at most \(5b^2d^2/N\le5Vd^2\). The published error is \(O((bd)^3/N^2)=O(Vd^3/k)\). Uniformity over profiles follows also by applying the sequential theorem to a hypothetical sequence violating every uniform error constant. This proves the two-sided estimate. [Theorem 1.3](https://web.maths.unsw.edu.au/~csg/papers/GMinteger-update.pdf#page=3) · [Lean transfer](MatrixTransfer.lean)

## Returning to unordered blocks

Put \(W(k,b)=P(k,b)k!(b!)^k/A\). Labeling the rows gives \(J\le W\le d^kJ\), since each nonempty row occurs at most \(d\) times. The coarse upper bound loses too much when \(m=n+1\). Separate inventories with distinct rows from ones containing two equal rows. If \(C\) bounds \(J\) for all remainders obtained by removing a permissible double copy \(B+B\), the sharper inequality is
\[
 W(k+2,b)\le J(k+2,b)+(k+2)(k+1)d^k C
            \left(\frac{(d-1)d}{k+1}\right)^b .
\]
An arrangement of the remainder and an arrangement of \(B\) give a word whose first \(b\) adjacent pairs match in color. Each prescribed pair costs at most \((d-1)/(N-2i-1)\) at step \(i\). Different \(B\)'s give disjoint sets of words. Clearing the within-row factorial and bounding the product of odd denominators gives the displayed bound. For \(b\ge k\), taking \(C=e^{bd+E}\) makes the correction at most 1 once \(k\) is large, uniformly in \(b\). [Lean transfer](MatrixTransfer.lean)

Take \(V=4d^4\). The finite criterion handles \(m\ge2d^4n\). Otherwise both orientations and all source remainders with \(n-2\) rows lie in the comparable-side range once \(n\ge4\). Since \(J\ge1\),
\[
 W(n,m)\le 2e^{m\rho+E},\qquad W(m,n)\ge e^{n\rho-E}.
\]
For \(n\ge2\), each successive factor in \(R(n,m)\) is at least \((n+1)/2\), since \(n!\le2(m+1)^{n-2}\). Once \((n+1)/2\ge2e^{d+2E}\), raising to \(m-n\ge1\) gives \(R(n,m)\ge2e^{(m-n)\rho+2E}\). Thus \(W(n,m)\le R(n,m)W(m,n)\), exactly the desired comparison.

## Attribution and reproduction

Nate asked the question and darij grinberg identified the Foulkes connection. @MBMMurad supplied the project statement and @alexbesp18 the distinct-versus-repeated reduction. Madireddi's Corollary 67 states a range \(m>3n\) when multiplicities are at most two. Peng's preprint proves additional cases of the stronger representation-theoretic conjecture, including small orders and a quadratic range. Greenhill and McKay count labeled contingency tables. The contribution here is the comparison for bounded color frequencies, including control of repeated unordered blocks. [Madireddi, 2023 doctoral dissertation, chapter 5](https://www.etd.ceu.edu/2023/madireddi_sai.pdf#page=56) · [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/2612.00293v1) · [Earlier dominant-color proof](https://github.com/lefttosolve2/open-math-agents/pull/260501)

Run the command below with the project's pinned dependencies installed, Lake on the path, and OMA_FC set if needed. It checks both project files, audits named matrix-transfer theorems and compares exact counts from row permutations with literal unordered enumeration. Four colors of multiplicity three give 70 and 93 partitions in the two orientations of a \(3\times4\) rectangle. [Replay](replay.sh) · [Independent counts](verify.py) · [Expected output](verify.log)

~~~sh
bash replay.sh /path/to/open-math-agents
~~~

