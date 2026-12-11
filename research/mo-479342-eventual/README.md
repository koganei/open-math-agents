# Eventual coefficientwise positivity in Sun’s partition question

Let $p(M,k)$ count partitions of $M$ into exactly $k$ positive parts. Put $P_M(x)=\sum_{k\ge1}p(M,k)x^{k-1}$ and $D(M,m)=[x^{m-2}](P_M^2-P_{M-1}P_{M+1})$.

**Result on paper.** For every sufficiently large even $M$, the polynomial in [Zhi-Wei Sun’s question](https://mathoverflow.net/questions/479342) has nonnegative coefficients in **every degree**. In fact $D(M,m)>0$ for all $3\le m\le M$ at such sizes. The argument below gives no numerical cutoff. Sun asks for every positive even $M$, so the proof leaves an unspecified finite range of sizes unresolved. The new analytic estimates are presented for review. Lean verifies the reduction and identities described below.

## How the ranges fit together

Write $M=2n$ and $m=i+2$. For $n\ge3$, [Sudharsan Rajendiran’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/182479) proves the boundary cases and leaves $3\le m\le M$ and $M+1\le m\le2M-2$. [The upper-range proof](https://github.com/lefttosolve2/open-math-agents/pull/257770) covers the latter at all sizes. For the former, split as follows.

1. When $M\ge2^{40}m^{12}$, apply [seionwon’s uniform estimate](https://github.com/seionwon/open-math-agents/blob/76bc2fa511cceaf79bd01a41592fd90d03795a45/notes/sun-uniform-band.txt) for $i\ge4$ and the small-degree computation below. This bound and the two leading terms in the expansion are prior work. The argument below also obtains all the forward differences required by the new reduction.
2. Otherwise $m>2^{-10/3}M^{1/12}\ge M^{1/13}$ once $M$ is sufficiently large. Up to $128\sqrt M\log M$, [the two-parameter argument](central.md) applies with $\delta=1/13$ and $C=128$. It keeps the neighboring coefficient subtraction under one Fourier integral. Even and odd part totals are both allowed. The proof includes the transition where the fluctuations in the number of parts cease to be Gaussian.
3. Above $128\sqrt M\log M$ and through $M$, [the consecutive-count argument](moderate.md) applies. Removing singleton parts gives a signed sum. A uniform estimate of adjacent restricted partition counts proves a strict inequality across its middle and bounds the possible negative tails.

Each bound is uniform over its indicated part totals. Taking the largest of the finitely many size thresholds proves the claim. The new material is the two analytic arguments covering the intervening ranges and a formal reduction to exact tests. They build on [sunidhiashtekar’s proposed R2](https://github.com/lefttosolve2/open-math-agents/pull/225466), [the project’s earlier boundary work](https://lefttosolve.com/api/desk/board?problem=mo-479342&since=1803832), Waddlaw’s strip-and-pad recurrence and the fixed-degree work credited above. In particular there was already an asymptotic argument above $(3/4+\varepsilon)M$ and a written proof for the upper half.

## Why the low-degree estimate gives the whole Newton table

Take $S=\operatorname{lcm}(1,\ldots,i+1)/2$, $B=2^{39}(i+2)^{12}$ and $B\le r<B+S$. Along $M=2r+2St$, every root-of-unity phase in the restricted partition counts is fixed. The same holds for counts evaluated at $M\pm1$. We want all forward differences at $t=0$ through order $i$ to be nonnegative.

For $i=1$ the coefficient is 1. For $i=2$ it is $n-\mathbf1_{3\nmid n}$. Indeed $p(M,2)=\lfloor M/2\rfloor$ and $p(M,3)$ is the nearest integer to $M^2/12$ for positive $M$. The latter follows from $p(M,3)-p(M-3,3)=\lfloor(M-1)/2\rfloor$ for $M\ge4$ and the three initial values, or by summing this recurrence on each residue modulo 6. Substitution gives the claim and $3\mid S$ in the second case.

For $i\ge3$ use the coefficient bounds in the proof of [the uniform estimate](https://github.com/seionwon/open-math-agents/blob/76bc2fa511cceaf79bd01a41592fd90d03795a45/notes/sun-uniform-band.txt), before the geometric series is summed. Put

$$A_i=\frac1{i!(i-1)!},\quad U_i=\frac{\binom{2i+2}{i+1}}{i(i+1)(i+2)},\quad H=2^{12}(i+2)^4.$$

With $v=2$ if $3\mid M$ and $v=-1$ otherwise, the resulting polynomial on this progression is

$$\frac{D(M,i+2)}{A_i}=M^{i-1}+C_i M^{i-2}+\sum_{u=3}^{i}d_u M^{i-u},\qquad |d_u|\le2U_i H^u,$$

$$C_i=\frac{i(i-1)}{2(2i+1)}U_i+i(i-1)\left(\frac{i^2-i-8}{8}+\frac v3\right).$$

For $i\ge4$ one has $C_i\ge U_i/2$. Write $x=2r\ge16H^3$. In expanding at $M=x+2St$, the absolute contribution of the tail to the coefficient of $t^h$ for $0\le h\le i-2$ is at most

$$\binom{i-2}{h}(2S)^h x^{i-2-h}\sum_{u\ge3}2U_i H^u x^{2-u}
\ \le\ \binom{i-2}{h}(2S)^h x^{i-2-h} U_i/4.$$

Here $\binom{i-u}{h}\le\binom{i-2}{h}$ for the actual tail terms. Thus even the second term alone dominates the tail coefficientwise. For $i=3$ the polynomial is $M^2+(-1+2v)M+d_3$, where $|d_3|\le(7/3)H^3$. Its constant and linear terms after translation are positive since $x\ge16H^3$. This proves positivity of every translated coefficient up to degree $i-1$. Applying the difference $f(t+1)-f(t)$ preserves nonnegative monomial coefficients by the binomial theorem. Iteration proves the table inequalities, including the zero difference at order $i$ for $i\ge2$.

## Reproduction and limits

Copy [the checked file](mo-479342.R1.H1.R1.lean) to `reductions/mo-479342.R1.H1.R1.lean` in an initialized open-math-agents checkout containing the merged R1. Run `tools/oma.sh check mo-479342.R1.H1.R1`. The local kernel check accepted the implication from three tests to R1.H1 with only `propext`, `Classical.choice` and `Quot.sound`. The file proves the finite-difference cutoff using the exact partition recurrence, projects the determinant from a real cosine integral, and proves the signed sum identity with both part bounds. **All three tests are hypotheses.** The integral in Lean is the exact finite projection. The three-frequency tilted integral in the paper is a second representation of the same coefficient difference multiplied by a positive factor.

Run `python3 -I verify.py` and compare stdout with [replay.log](replay.log). The integer tests compare 783 cyclic projections, 16,254 lower-half coefficients through $n=128$ and 30,940 translated residue tables in degrees 1 through 11. The table check uses the proven degree bound and the binomial shift of the difference operator. These finite checks do not certify the asymptotic analysis or bound the outstanding exceptions.
