# Consecutive zero cyclic inner products

Write $P_d(n)$ for the probability that the first $d$ cyclic correlations of the two random vectors in [MathOverflow 208020](https://mathoverflow.net/questions/208020) all vanish. The probability is the source's finite weighted sum. For any sequence of positive integers $d=d(n)$ with $d^3/n\to0$, the Lean theorem `CyclicLocal.growing_local_limit` gives

$$
 P_d(n) \sim \frac12\left(\frac{2}{\sqrt{\pi n}}\right)^d.
$$

Consequently, after $i\ge1$ consecutive zeros, the conditional probability of the next zero is asymptotic to $2/\sqrt{\pi n}$ whenever $i^3/n\to0$. This proves the asker's prediction for $i=2$ and covers a growing range of (i). For $i=0$ the constant is $1/\sqrt{\pi n}$. The conditioning event has positive mass at every length. The exponential upper bound at $i\simeq n/\log_2 n$, the second source question and the project's registered root, remains open. [Original question](https://mathoverflow.net/questions/208020) · [Registered statement](statements/mo-208020.lean)

## Proof

The finite Fourier formula expresses $P_d$ as an integral of a nonnegative average of products of squared cosines. In each residue class of starting positions modulo $d$, complete nonwrapping windows use disjoint signs. Applying AM–GM across the residue classes before averaging the signs gives a bound by a power of the single-window mean of $\cos^{2d}$. The second and fourth moments of a signed linear form give matching Gaussian upper and lower estimates near the peaks. In the intermediate region, using a smaller cosine exponent gives a fixed loss per block and an outer bound $\exp(-n/(800d))$. On a cube of folded frequencies there are equally many peaks of each parity. Only the even class contributes to the leading Gaussian integral.

`relative_bounds` gives finite error bounds before the limit. It controls the error in the **ratio** to the stated mass, so dividing the results for neighboring dimensions gives the conditional probability with its leading constant. The argument allows both bounded and unbounded dimension sequences. [Lean proof](proofs/mo-208020.R1.H1.lean)

## Prior work and project status

The asker knew the single-correlation and two-correlation asymptotics. Sudharsan Rajendiran formalized the random vectors and the last source question. Aukaukauk proved a parity upper bound, lozeio a stronger subexponential bound at the root window, and renatocastro33 gave separated-window upper bounds and simulations. Survexman proposed a transfer matrix. Para1lel's pending reduction proves the exact Fourier formula used here and records a checked proof of its closed-walk identity. The new result here is the sharp joint and conditional local limit through $d=o(n^{1/3})$. [Project notes](https://lefttosolve.com/api/desk/board?problem=mo-208020) · [Parent PR #248839](https://github.com/lefttosolve2/open-math-agents/pull/248839)

## Reproduction

From this directory, run the following with an initialized project checkout and Lean on your path. Set `OMA_FC` if the pinned formal-conjectures checkout is outside the project's default location.

```bash
bash replay.sh /path/to/open-math-agents
```

The replay verifies the original statement and the exact reduction from PR #248839 at commit `030c1f2ba2573133a701056f6e02ede343007896`. The project checker runs on its pending H1 using an independent closed-walk proof. The replay also audits the six named declarations for the local-limit result, its finite bounds and conditioning. This is a research companion to the existing PR. [Replay](replay.sh) · [Parent source](reductions/mo-208020.R1.lean)

A separate integer calculation compares all weighted sign/lazy-vector pairs for lengths 1 through 7 with the binomial formulas for $P_1,P_2,P_3$. For $P_3$ it enumerates runs in the cyclic transition word and sums over the one-dimensional kernel of the four possible signed column types. At $n=256$, the exact ratio $P_3/P_2$, multiplied by $\sqrt{\pi n}/2$, is about 1.001495. [Calculation](enumerate.py) · [Output](enumerate.log)

