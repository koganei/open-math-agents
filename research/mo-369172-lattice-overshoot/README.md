# Where does the heavy-tailed lattice walk first leave the interval?

Let the walk start at zero with jump probabilities $p(j)=c_\alpha |j|^{-1-\alpha}$ for nonzero integers $j$, where $c_\alpha=1/(2\zeta(1+\alpha))$ and $0<\alpha<2$. Stop at the first time $|S_t|\ge n$, including the two boundary sites. For $n\ge1$, $|x|\ge n$, write $r=|x|-n+1$. There are positive constants depending only on $\alpha$ that bound the exit mass above and below by constant multiples of

$$
\begin{cases}
 n^{\alpha/2-1}r^{-\alpha/2}, & 1\le r\le n,\\
 n^\alpha r^{-1-\alpha}, & r\ge n.
\end{cases}
$$

The two expressions agree at $r=n$. This answers Kernel’s request for matching bounds and gives the overshoot exponent $\alpha/2$ all the way down to a single lattice spacing. For $|x|\ge 2n$ one may replace $r$ by $|x|$ up to constants. At a fixed multiple of the radius the point mass has order $1/n$. The theorem gives comparison constants. It leaves exact leading constants and finer asymptotic expansions undetermined. [Original question and comments](https://mathoverflow.net/questions/369172)

## The proof

Set $N=n-1$, and label the live site $S$ by $j=N-S$. Write $G_N(j)$ for its expected number of visits before exit. The right landing site $n+d$ is at distance $j+d+1$ from $j$. Summing over the last live site gives $H_N(d)=\sum_{j=0}^{2N}G_N(j)p(j+d+1)$. Reflection gives the left exit mass. The Lean definition constructs $G_N$ by summing the exact finite-time path probabilities. The proof establishes their summability and shows that the entire right exit mass is $1/2$.

1. **Lifetime.** Each live site has probability at least a constant times $n^{-\alpha}$ of exiting on the next step. This gives a geometric upper bound on the mean lifetime. For the lower bound use the quadratic test function $v(j)=(j+1)(2N+1-j)$, with value zero outside the live interval. Pair opposite jumps of size at most $n$. The loss in one step is bounded above by $n^2 P(|X|>n)+E[X^2;|X|\le n]$, which is at most $C_\alpha n^{2-\alpha}$. Summing against $G_N$ gives $v(N)=n^2$ on the left. Hence $\sum_jG_N(j)\asymp n^\alpha$.
2. **Half-line.** Write $g(s,j)$ for the Green function killed on entering the negative integers and $u(j)=g(0,j)/\sqrt{g(0,0)}$. First entrance at zero from above and translation by one give $g(s,j)=\sum_{k=0}^{\min(s,j)}u(s-k)u(j-k)$. This is Spitzer’s half-line factorization in symmetric normalization. The proof derives the identity from an identity for countable nonnegative kernels. [Uchiyama, equation (2.6)](https://arxiv.org/abs/1908.00303)
3. **Monotonicity.** The first descending ladder step of size $k+1$ has mass $f_k=\sum_jg(0,j)p(j+k+1)$. The single-jump masses form a log-convex sequence. Nonnegative sums preserve log-convexity, first for $f$, then for its survival sequence $T_m=1-\sum_{k<m}f_k$, including any defect at infinity. First entrance below the starting height gives the renewal equation for $u$. Since $T_{m+1}/T_m$ is increasing, induction on the convolution inverse gives $u(m+1)\le u(m)$. This is the renewal form of Kaluza’s criterion. [Baricz, Vesti and Vuorinen, Theorem 1.3](https://arxiv.org/abs/1010.5337)
4. **The other wall.** For $j\le N$, any walk that exits through the far wall restarts in the half-line at $s\ge2N+1$. Monotonicity and the half-line formula give $g(s,j)\le g(N,j)$. Far-wall exit has total mass $1/2$. Subtraction in the first-exit identity thus gives $g(N,j)/2\le G_N(j)\le g(N,j)$. The upper inequality holds on the entire interval.
5. **Recovering the exponent.** Put $U(N)=\sum_{i=0}^Nu(i)$. Summing the half-line formula over $j\le N$ gives $\sum_{i\le N}u(i)U(i)\ge U(N)^2/2$. The sum over the full interval is at most $U(N)U(2N)\le2U(N)^2$. The lifetime estimate now gives $U(N)\asymp n^{\alpha/2}$. For decreasing $u$, comparison of $U(N)$ and $U(Kn-1)$ at a sufficiently large fixed $K$ yields $u(N)\asymp n^{\alpha/2-1}$. In particular, near the landing wall $G_N(j)\asymp n^{\alpha/2-1}(j+1)^{\alpha/2}$ for $2j\le N$. Summing against $p(j+r)$ gives the displayed result. The finite estimates include $N=0$, $d=0$, and arbitrarily large landing sites.

The source had no posted answer when checked. Kernel and Anthony Quas both identified the per-step conditioning error in the edited estimate. Mateusz Kwaśnicki suggested comparison with the continuous stable process and credited Blumenthal, Getoor and Ray. Here the finite-lattice estimates follow directly from the jump law. The half-line and renewal identities are classical. The contribution is the checked application to the two-wall exit mass, including the uniform boundary estimate and the recovery of the ladder growth from the lifetime.

## Reproduce

Use a checkout of `lefttosolve2/open-math-agents` with its pinned dependencies. Copy the statement and the full proof in this directory to the matching repository paths.

```sh
tools/oma.sh setup
tools/check.sh statements/mo-369172.lean /tmp/overshoot-statement.json
tools/check.sh proofs/mo-369172.lean /tmp/overshoot-proof.json
```

The statement follows the project’s single-placeholder convention. The standalone proof constructs `OMA.solution` directly from the walk definition. The reduction and three step files expose the fluctuation identity, the lifetime bound, and the deterministic transfer as separately checkable results. After copying those files as well, run

```sh
tools/check.sh reductions/mo-369172.R1.lean /tmp/overshoot-reduction.json
for i in 1 2 3; do
  tools/check.sh "proofs/mo-369172.R1.H$i.lean" "/tmp/overshoot-step-$i.json"
done
```

The independent numerical check solves the finite Toeplitz system and compares the resulting exit masses with the formula. It also checks reflection, the linear solve’s residual, and the total probability of leaving on the right. Run `uv run --with numpy --with scipy python numerical.py` to reproduce all 2,160 comparisons at radii from 1 to 2,048 and eight values of the exponent. The numerical check is separate from the proof.
