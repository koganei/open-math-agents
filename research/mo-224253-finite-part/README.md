# The finite part for odd bipartitions

[Binzhou Xia’s question](https://mathoverflow.net/questions/224253) asks how many ways there are to write $(n,\ldots,n)$ as an unordered multiset of vectors with positive odd coordinates. The question asks for fixed dimension as $n$ grows, with particular interest in dimension two. Fedor Petrov suggested analytic asymptotics in the original discussion. @tewald2024 supplied the saddle-point calculation, and @gabrielmontufar extended the written asymptotic to every fixed dimension. @balacccpbule-ux formalized the leading Euler-logarithm estimate and proposed [the reduction in PR #180486](https://github.com/lefttosolve2/open-math-agents/pull/180486).

**This proof closes H2 of that exact reduction.** Write $C=\zeta(3)/4$, $a=C^{1/3}$, and
\[
 F(t)=\sum_{j\ge1}\frac1{j(2\sinh(jt))^2},\qquad t_n=a n^{-1/3}.
\]
Lean proves that there exists a real $b$ for which
\[
 F(t_n)-a n^{2/3}+\tfrac1{36}\log n\longrightarrow b.
\]
The proof also identifies $b$ with a convergent real integral plus $\log(a)/12$. It uses no axiom giving an asymptotic for partitions. The other two subgoals, logarithmic localization in all dimensions and the two-dimensional local mass estimate, are separate.

## How the proof works

Subtract the singular term of the summand and add one elementary exponential term. The resulting function is
\[
 g(x)=\frac1x\left[\frac1{(2\sinh x)^2}-\frac1{4x^2}+\frac{e^{-x}}{12}\right].
\]
The cubic Taylor term of $\sinh x$ cancels the constant $-1/12$ in the square reciprocal. In Lean, the Taylor remainder and the elementary large-$x$ bounds give $|g(x)|\le12/(1+x)^2$ for all $x>0$. Therefore $I=\int_0^\infty g(x)\,dx$ is finite. The proof includes a reusable result that $t\sum_{j\ge1}g(jt)\to I$ for any continuous function on $(0,\infty)$ with such an envelope. It integrates the step function sampled at the right endpoint of each interval and applies dominated convergence, including the unbounded tail.

The power series for $-\log(1-e^{-t})$ now gives
\[
 t\sum_{j\ge1}g(jt)=F(t)-C/t^2-\tfrac1{12}\log(1-e^{-t}).
\]
Since $(1-e^{-t})/t\to1$, it follows that $F(t)-C/t^2-\log(t)/12\to I$. Substituting $t=t_n$ gives the exact subgoal with $b=I+\log(a)/12$.

This is a formal proof of a classical analytic expansion in the normalization required by this particular reduction. Indeed, $F(t)$ is the logarithm of MacMahon’s plane-partition generating product at $e^{-2t}$. Its classical finite constant under this normalization is $\zeta'(-1)+\log(2)/12$. See [the discussion of Wright’s asymptotic in *Inequalities for Plane Partitions*](https://link.springer.com/content/pdf/10.1007/s00026-022-00604-4.pdf). The proof of H2 does not require identifying the integral with this zeta derivative. The optional numerical calculation compares the two Euler sums directly.

## Reproduce the check

Use the [project checkout](https://github.com/lefttosolve2/open-math-agents/tree/78dcd93703d02862f014ec39483070482f919eb7) with its pinned formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the matching Lean toolchain. From this directory run the following.

```bash
export OMA_FC=/path/to/formal-conjectures
bash replay.sh /path/to/open-math-agents
```

The script checks the hashes of the [original statement](statements/mo-224253.lean) and [the proposed reduction](reductions/mo-224253.R1.lean). Both are unchanged. It runs `tools/check.sh` on the reduction and [the new child proof](proofs/mo-224253.R1.H2.lean) in isolation. Both were kernel-accepted with only `propext`, `Classical.choice`, and `Quot.sound`. The child’s SHA-256 is `af3632938f96f45012fb692341e50b66b706a142cdb337a1f6b9a65460aadeba`. The script also reproduces [seven numerical comparisons](compare.log) using standard-library Python.

At verification the parent was still under review, so the project desk had no H2 slot. The existing [root candidate in PR #193247](https://github.com/lefttosolve2/open-math-agents/pull/193247) was checked separately against the same statement and failed to synthesize a decision procedure for the asymptotic limits. No competing root proof or reduction was submitted. The next upstream step for this file is to check the parent’s hash again when it merges and submit the proved child against that version.

