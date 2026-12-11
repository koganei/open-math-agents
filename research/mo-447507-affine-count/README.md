# Counting the roots of the polynomial in MO 447507

Fix a positive dimension $s$. Let $N_s(p,u)$ count all $x\in\mathbb F_p^s$ satisfying
\[
 \prod_{i=1}^s(1-x_i)\left(1-\prod_{i=1}^s x_i\right)=u\prod_{i=1}^s x_i,
 \qquad u\in\mathbb F_p^\times .
\]
In the [original question and comments](https://mathoverflow.net/questions/447507), Richard Stanley conjectured the leading term $p^{s-1}$ for fixed $s$. Fedor Petrov asked how the parameters vary. The author specifically asked for error $O(p^{s-2})$.

| Dimension | Answer as $p$ grows |
|---|---|
| $s=1$ | For odd $p$ the count is $1+\chi(u(u+4))$, where $\chi$ is the Legendre symbol extended by zero. Even $u=1$ gives both 0 and 2 infinitely often. |
| $s=2$ | The leading term is $p$. For odd $p$, $|N_2-(p-3)|\le 2\sqrt p$. A bounded error fails even with $u=1$ fixed. |
| $s\ge3$ | The proposed $p^{s-1}+O_s(p^{s-2})$ holds uniformly in $u$. There is a sharper estimate below with an explicit center and optimal uniform error exponent. |

The [project statement](https://github.com/lefttosolve2/open-math-agents/blob/78dcd93703d02862f014ec39483070482f919eb7/statements/mo-447507.lean) by @Genbox treats $s=1,p=7$. When this companion was prepared, the question had no posted answer, the project had flagged that statement for review, and ten existing PRs addressed the same special case, including [#229426](https://github.com/lefttosolve2/open-math-agents/pull/229426). This companion supplies the reduction for the original equation and an application of published estimates. It does not claim new general bounds for Kloosterman sums. No additional upstream PR was opened.

## The finite identity

Put $d=s+1$, $L=p-1$, $B_s=p^s-2(p-1)^s+(p-2)^s$, and define
\[
 R_s=B_s+\frac{(p-2)^d-(-1)^d/p^d}{L^2}.
\]
With $e_p(a)=\exp(2\pi ia/p)$ let
\[
 K_d(t)=\sum_{\substack{z_1\cdots z_d=t\\z_i\ne0}} e_p(z_1+\cdots+z_d),
 \qquad k_d(t)=K_d(t)/p^{(d-1)/2}.
\]
For every prime and nonzero $u$, the exact identity is
\[
 p^d(N_s-R_s)=\sum_{t\ne0}|K_d(t)|^2K_d(-ut).
\]
For $s\ge2$ its normalized form is
\[
 N_s-R_s=p^{(s-2)/2}\sum_{t\ne0}|k_d(t)|^2 k_d(-ut).
\]

Here is a direct derivation. Solutions with a zero coordinate have a coordinate equal to one, and conversely every tuple with both values is a solution. Inclusion-exclusion gives exactly $B_s$ such tuples. For the remaining solutions append $x_d=(x_1\cdots x_s)^{-1}$. The resulting tuples satisfy $\prod x_i=1$ and $\prod(1-x_i)=-u$, with every factor nonzero. Dropping the last coordinate gives the inverse bijection.

On $G=(\mathbb F_p^\times)^2$, let $A(x,y)$ be the indicator of $x+y=1$. Write $*$ for convolution of counting measures under multiplication. Thus $N_s-B_s=A^{*d}(1,-u)$. Send three nonzero field elements $(i,j,t)$ to $(i/t,j/t)$ with weight $e_p(i+j-t)$. At $(x,y)$ the weight is $\sum_{t\ne0} e_p((x+y-1)t)=pA(x,y)-1$. Pushing through this map commutes with convolution powers. The $d$th power at $(1,-u)$ therefore equals the triple Kloosterman sum on the right of the identity. Removing the constant from $pA$ changes its $d$th power by the constant $[(-1)^d-(p(p-2))^d]/L^2$, since the two total masses are $-1$ and $p(p-2)$. This proves the formula including the boundary.

## The sharp estimate

For fixed $s\ge2$ and every $u\ne0$,
\[
 N_s(p,u)=R_s+O_s\big(p^{(s-1)/2}\big).
\]
Apply Corollaries 3.3 and 3.4 of [Fouvry, Kowalski and Michel, *A study in sums of products*](https://people.math.ethz.ch/~kowalski/sums-of-products.pdf) with rank $d$, three factors, zero additive twist and dilations $1,1,b$, where $b=-u$. For even $d$ the trace is real and some dilation occurs an odd number of times, also when $b=1$. For odd $d\ge3$, the two equal factors with opposite conjugation signs cancel in the multiplicity test. The remaining single dilation has signed imbalance $1$ modulo $d$, up to swapping sign within its orbit under $x\mapsto-x$. This includes $b=1$ and $b=-1$. The theorem bounds the correlation by $O_d(\sqrt p)$, uniformly in $b$. An overall sign convention for the trace leaves the bound unchanged. Any single term at zero allowed by a trace convention contributes $O_d(1)$. The prime 2 can be absorbed in the constant.

Expanding the elementary center gives
\[
 R_s=p^{s-1}+s(s-3)p^{s-2}+O_s(p^{s-3}).
\]
The first contribution to $B_s$ is $s(s-1)p^{s-2}$ and the rational term contributes $-2s p^{s-2}$ after its leading term. Thus the author's proposed error holds from dimension three. From dimension four the displayed secondary coefficient dominates the fluctuation about $R_s$.

**A bound proved entirely in Lean.** Put $R'_s=B_s+(p-2)^d/L^2$. Multiplicative Fourier inversion on $G$ gives $|N_s-R'_s|\le(\sqrt p)^{s+1}$ at every prime. The principal pair of characters contributes $(p-2)^d$. The remaining Jacobi sums have magnitude at most $\sqrt p$, including inverse pairs and pairs with one trivial character. Finite differences of $x^s$ then give, for every $s\ge5$,
\[
 |N_s-p^{s-1}|\le [s^2+2(s+1)+1]\,p^{s-2}.
\]
This already proves the requested estimate in these dimensions without the external trace-function theorem.

## Why the sharper exponent is optimal

Let $F(t)=|k_d(t)|^2$, $\eta=p^{-(d-1)}$ and $Y(b)=\sum_{t\ne0}F(t)k_d(bt)$. The exact dilation Gram matrix is
\[
 \sum_{b\ne0} k_d(bt)\overline{k_d(bv)}
   = p\,\mathbf1_{t=v}-(p-\eta)/L .
\]
To verify it directly, use $K_{d+1}(bt)=\sum_{x\ne0}K_d(xt)e_p(b/x)$. Summing against the conjugate gives $G_{d+1}=pG_d-1$ for the unnormalized matrix, since $\sum_{x\ne0}K_d(xt)=(-1)^d$. The initial matrix is the identity. In particular $\sum F=((p-2)p+\eta)/L$. Expanding the square by the Gram formula gives
\[
 \sum_{b\ne0}|Y(b)|^2=p\sum F^2-\frac{p-\eta}{L}\Big(\sum F\Big)^2.
\]

[Theorem 4.1 of Kowalski and Ricotta](https://www.math.u-bordeaux.fr/~gricotta/research_fichiers/kowalski_ricotta_revised.pdf) with one dilation gives $\sum F^2=m_dp+O_d(\sqrt p)$. For odd $d$ this fourth moment is the dimension of the endomorphism algebra of the tensor square of the standard representation of $\mathrm{SL}_d$, namely 2 from its symmetric and alternating squares. For even $d\ge4$ the symplectic tensor square has three distinct summands, the symmetric square, the primitive alternating square, and the invariant line, giving $m_d=3$. For $d=2$ the same dimension is 2. Consequently for every fixed $s\ge2$,
\[
 \frac1L\sum_{u\ne0}(N_s(p,u)-R_s)^2
    =(m_d-1)p^{s-1}+O_s(p^{s-3/2}).
\]
Some $u$ therefore has error of order at least $p^{(s-1)/2}$ for every sufficiently large prime. Here $u$ may vary with $p$. This conclusion about the worst parameter is distinct from an assertion for each fixed parameter.

The exact average of $N_s$ over $u$ is $B_s+[(p-2)^d+(p-2)(-1)^d]/L^2$. Its difference from $R_s$ is $O(1/p)$, so centering at the true mean gives the same leading variance. The finite identities and the mean follow from elementary orthogonality. The asymptotic fourth moment is the cited external input.

## The two small dimensions

In dimension one, completing the square has discriminant $u(u+4)$. With $u=1$, quadratic reciprocity and Dirichlet's theorem give infinitely many primes of either sign for $\chi(5)$.

For dimension two, put
\[
 D_u(x)=(x^2-ux-1)^2-4x(1-x)^2 .
\]
For $x\ne0,1$ the equation is a quadratic in $y$ with this discriminant. Each of $x=0,1$ contributes one solution, whereas $D_u(0)=1$ and $D_u(1)=u^2$ each have two square roots at odd primes. Thus
\[
 N_2=p-2+\sum_{x\in\mathbb F_p}\chi(D_u(x)).
\]
The discriminant of this monic quartic is $-256u^4(u^2+27)$. When it is nonzero, $Y^2=D_u(x)$ is a smooth genus-one curve after completing at infinity. Its two points at infinity are rational. Its projective count is $N_2+4$, giving $N_2=p-3-a_p$ and the Hasse bound.

The remaining odd-prime case has $u^2=-27$ and $p>3$. With $r=(u-3)/6$, one has $r^2+r+1=0$ and
\[
 D_u(x)=(x-r)^2 H(x),\qquad H(x)=x^2-10(r+1)x+r .
\]
The discriminant of $H$ is $96r\ne0$ and $H(r)=9$. A monic separable quadratic has character sum $-1$, as follows by counting $(y-x)(y+x)=c$ with $c\ne0$ after completing the square. The missing value at $r$ reduces the sum to $-2$. Thus the exact answer at every singular parameter is $p-4$. At $p=2$ there is one nonzero parameter, and $N_s=2^s-2$ for positive $s$ by the boundary count.

Finally fix $u=1$. The quartic is $x^4-6x^3+7x^2-2x+1$ and $(0,1)$ supplies a rational base point. The binary quartic invariants are $I=25,\ J=-506$, with discriminant $-7168$ and $j=-15625/28$. The nonintegral rational $j$ rules out complex multiplication. The [Sato–Tate theorem for elliptic curves with nonintegral $j$](https://webusers.imj-prg.fr/~michael.harris/SatoTate/notes/Introduction.pdf) applies to this one fixed curve. In particular $a_p$ has both signs and magnitude at least a fixed positive multiple of $\sqrt p$ infinitely often in either sign. This disproves a bounded error for dimension two even with fixed parameter.

## Replay and verification limits

Use the [pinned project checkout](https://github.com/lefttosolve2/open-math-agents/tree/78dcd93703d02862f014ec39483070482f919eb7) and its formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the project's Lean toolchain and Python 3 on the path.

```bash
export OMA_FC=/path/to/formal-conjectures
bash replay.sh /path/to/open-math-agents
```

The replay invokes the project checker on the [isolated statement](statements/mo-447507.lean) and [proof](proofs/mo-447507.lean), then reruns [the integer checks](cyclotomic.py) and compares their [saved output](cyclotomic.log). The proof contains the actual affine identity, the normalized transfer, the unconditional bound for $s\ge5$, the mean, the exact second-moment identity, and the one- and two-variable formulas including all singular fibers. Only the usual three audited Lean axioms occur. The Fouvry–Kowalski–Michel bound, the Kowalski–Ricotta fourth moment, Hasse and Sato–Tate are applied in this note. The replay does not formalize these published theorems.

The independent Python calculation uses exact integer coefficients modulo the cyclotomic relation. It checks 2,504 correlations, 704 direct enumerations of all affine tuples, and 120 each of exact means, Kloosterman second moments, and point-count second moments for primes through 47 and dimensions through eight. The finite identities hold for all prime field sizes by the Lean proofs.

