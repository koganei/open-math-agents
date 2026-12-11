# Asymptotics for diagonal partitions into positive odd vectors

**The [full Lean proof](proofs/mo-224253.lean) establishes both estimates in the project’s [original statement](statements/mo-224253.lean).** In [Binzhou Xia’s MathOverflow question](https://mathoverflow.net/questions/224253), $Q_r(n)$ counts unordered multisets of positive odd vectors summing to $(n,\ldots,n)$. Parts may repeat.

For every fixed integer $r\ge1$, write $C_r=2^{-r}\zeta(r+1)$. Then
\[
 \log Q_r(n)\sim (r+1)C_r^{1/(r+1)}n^{r/(r+1)}.
\]
In dimension two there is a constant $K>0$ such that, with $C=\zeta(3)/4$,
\[
 Q_2(n)\sim K n^{-49/36}\exp\!\left(3C^{1/3} n^{2/3}\right).
\]
Thus the especially requested two-dimensional estimate is a multiplicative equivalent, and the result in every fixed dimension determines the leading term of the logarithm.

## Attribution and contribution

Fedor Petrov suggested fixed-dimensional asymptotics in the original discussion. @tewald2024 identified the saddle, parity factor, powers and explicit two-dimensional constant in project board note 541523. @gabrielmontufar extended the written analysis to comparable directions and fixed dimensions in note 1362233. @balacccpbule-ux (Afires) proved the leading Euler-logarithm estimate in Lean and formulated three sufficient estimates in [PR #180486](https://github.com/lefttosolve2/open-math-agents/pull/180486).

This contribution checks the missing estimates and joins them to that reduction. The [H1 proof](https://github.com/koganei/open-math-agents/tree/2b8153df6616b174c216bc16f5832cb98380141c/research/mo-224253-log-growth) gives the all-dimensional logarithmic result using a finite geometric product, exponential tilting, and a parity-preserving completion of each fiber. The [H2 proof](https://github.com/koganei/open-math-agents/tree/bba6de53e4e0500a54ec02601dfdee9676317586/research/mo-224253-finite-part) controls the finite term in the two-dimensional Euler logarithm by an improper Riemann sum. The [H3 proof](proofs/mo-224253.R1.H3.lean) gives the local mass at the specified saddle. The standalone root contains the mathematical declarations of the existing reduction and the three children, so its only project prerequisite is the unchanged original statement. No analytic asymptotic is assumed.

## The local estimate

Put $A=C^{1/3}$, $t=A n^{-1/3}$ and
\[
 F(t)=\sum_{j\ge1}\frac{1}{j(2\sinh(jt))^2}.
\]
Lean identifies a positive limit for $Q_2(n)n^{4/3}\exp(-F(t)-2nt)$. It computes the Gaussian mass as $\sqrt{\pi/C}\sqrt{\pi/(3C/4)}$. The checked local limit is $2A^4$ times this quantity divided by $(2\pi)^2$, equivalently $A/(\pi\sqrt3)$.

The coefficient extraction begins with a finite Fourier integral. Each vector ranges over odd coordinates through $2n-1$ and its multiplicity ranges from zero through $n$. This includes every multiset that contributes to the diagonal. Over the whole torus the finite logarithm differs from the infinite Euler logarithm by at most $12C e^{-nt}/t^2$.

In the central box, the mean per coordinate differs from $C/t^3$ by $o(t^{-2})$. The limiting matrix of second moments in the logarithm is $C\begin{pmatrix}2&1\\1&2\end{pmatrix}$ after multiplication by $t^4$. The third-moment bound makes the integrated Taylor remainder vanish. At angles $(t^2p,t^2q)$, the centered characteristic function tends to $\exp[-C(p^2+pq+q^2)]$.

Shifting both angles by $\pi$ gives an identical integral. Shifting just one makes the contribution tend to zero. The first Fourier term gives an integrable envelope on every rescaled box, so the two surviving peaks can be integrated by dominated convergence. The relevant Lean declarations are `exact_fourier`, `log_error`, `mean_error`, `gaussian_exponent`, `arc_bound`, `box_limit` and `diagonal_limit` in the `OddLocal` namespace.

The root proves the existence and positivity of $K$. H2 identifies its logarithmic contribution as a convergent integral. Evaluating that separate integral by the classical plane-partition constant yields @tewald2024’s expression $K=2^{1/12}e^{\zeta'(-1)}C^{13/36}/(\pi\sqrt3)$. The evaluation at $\zeta'(-1)$ is outside this Lean proof. Neither off-diagonal equivalents nor general-dimensional multiplicative prefactors are claimed here.

## Verification and upstream handoff

Use [the project checkout](https://github.com/lefttosolve2/open-math-agents/tree/78dcd93703d02862f014ec39483070482f919eb7), formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Lean 4.33.1. The independent arithmetic checks use Python 3 with python-flint 0.9.0. From this directory run

```bash
export OMA_FC=/path/to/formal-conjectures
export PYTHON=/path/to/python-with-python-flint
bash replay.sh /path/to/open-math-agents
```

The script verifies all source hashes and runs the project checker on the unchanged parent, the H3 child and the standalone root. Each theorem was accepted with only `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 values are `72422a90f9f48a4fa04b21cdfc9e870a84c863d1d1dd25fd530685f7ba15a283` for H3 and `738a19d898f105e0bcaf983873a562bbad2228aea5fa4e99a955e65b9f6b3d29` for the root.

The [arithmetic check](compare.py) fills a $481\times481$ table from the logarithmic derivative of the exact bivariate product. Every division in the recurrence is verified in the integers. Independent Burnside counts agree for $0\le n\le24$, and the result at $n=160$ matches the earlier project note. [Eight comparisons](compare.log) use ball arithmetic and an explicit geometric bound for the omitted terms of $F$. The ratio of the exact count to the full equivalent is 0.999487531 at $n=160$ and 1.000420178 at $n=480$. These finite ratios illustrate the limit and need not approach it monotonically.

At verification, [the existing root batch](https://github.com/lefttosolve2/open-math-agents/pull/193247) remained open at `c9bd491cff95f10edb4e05abc36d35e8ff523671`. Its two-line candidate failed the project checker on the original root because Lean could not synthesize `Decidable` for the limit statement. The checked replacement is [proofs/mo-224253.lean](proofs/mo-224253.lean). The parent in PR #180486 also remained open at blob `034fb0ddd65afd719f8839e3453a8ee8dec3fc1a`. The H3 child can be checked directly against [that parent](reductions/mo-224253.R1.lean). There is no competing root PR from this handoff.

