# Logarithmic growth of diagonal partitions into odd vectors

For fixed positive integer $r$, let $Q_r(n)$ be the number of multisets of vectors with positive odd coordinates that sum to $(n,\ldots,n)$. This is exactly the count in [Binzhou Xia’s MathOverflow question](https://mathoverflow.net/questions/224253). The [Lean proof](proofs/mo-224253.R1.H1.lean) establishes
\[
 \frac{\log Q_r(n)}{n^{r/(r+1)}}\longrightarrow
 (r+1)\left(\frac{\zeta(r+1)}{2^r}\right)^{1/(r+1)}.
\]
This answers the request for an estimate in every fixed dimension. It includes $r=2$, where the quotient tends to $3(\zeta(3)/4)^{1/3}$. It establishes the exponential growth rate. The multiplicative prefactor in dimension two requires a finer local estimate.

Fedor Petrov suggested analytic asymptotics in the question’s comments. On the project board, @tewald2024 described the two-dimensional saddle argument and @gabrielmontufar gave the fixed-dimensional extension. @balacccpbule-ux’s [PR #180486](https://github.com/lefttosolve2/open-math-agents/pull/180486) proved the leading Euler-logarithm estimate and split the work into three precise subgoals. This contribution supplies the kernel-checked combinatorial and analytic proof of H1. The [companion proof of H2](https://github.com/koganei/open-math-agents/tree/bba6de53e4e0500a54ec02601dfdee9676317586/research/mo-224253-finite-part) deals with the constant term in the two-dimensional Euler logarithm. H3 is the remaining local estimate under this reduction.

## Why the coefficient has this rate

Set $C=\zeta(r+1)/2^r$, $A=C^{1/(r+1)}$, $t=n^{-1/(r+1)}$ and $v=nt$. Give each odd vector with coordinates $1,3,\ldots,2n-1$ multiplicity between $0$ and $n$. For positive prices $a_i$, weight each configuration of coordinate totals $X_i$ by $\exp(-t\sum_i a_iX_i)$. The sum $Z_n(a)$ includes every partition counted by $Q_r(n)$.

* Expanding the finite geometric product and its logarithm gives $\log Z_n(a)/v\to C/\prod_i a_i$. The proof controls both finite cutoffs. The summable majorant is $m^{-(r+1)}/(2^r\prod_i a_i)$.
* On the exact diagonal at price $A$ in every coordinate, each term has weight $\exp(-rAv)$. This gives the upper bound.
* For a matching lower bound, fix $0<q<1$ and use the common price $a=A/q$. Penalizing one coordinate at a time shows that eventually at least half the weight lies in a window $\alpha n\le X_i\le\beta n$ for every $i$, where $\alpha=q^{r+2}$ and $\beta=(1+q^r)/2<1$. The strict inequalities needed for this step follow from the explicit limits of the sums with one price changed by $\pm a(1-q)$.
* Each such vector of totals has a fixed completion to $(n,\ldots,n)$ using one or two odd vectors. The deficits have the same parity because each existing part contributes an odd number to every coordinate. When the deficits are even, first append the all-ones vector. For large $n$ every deficit is at least two. For fixed totals, removing the completion recovers the configuration. At most $(n+1)^r$ distinct totals occur. The logarithm of this factor divided by $v$ tends to zero.
* Counting the window this way gives every strict lower bound below $Aq^r+Arq^{r+1}$. Sending $q$ to one gives $(r+1)A$.

The proof converts this growth limit to the exact statement of H1 using the parent’s saddle estimate. No local central limit theorem is assumed.

## Reproduction

Use the [pinned project checkout](https://github.com/lefttosolve2/open-math-agents/tree/78dcd93703d02862f014ec39483070482f919eb7), its formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From this directory run

```bash
export OMA_FC=/path/to/formal-conjectures
bash replay.sh /path/to/open-math-agents
```

The script checks the hashes of the unchanged [root](statements/mo-224253.lean) and [parent](reductions/mo-224253.R1.lean), then runs the project checker on the parent and the child in a fresh directory. Each accepted theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The child’s SHA-256 is `1e0fafe0ba56cfdaa5e5ad1cc6a4fac4b48f2be38eed45666107e771de57f8b8`.

The [independent Python check](compare.py) compares 71 exact counts from a multivariate Euler product with Burnside’s lemma on permutations of the ordered parts. For each cycle type of length $L$, one coordinate gives a restricted integer partition of $(n-L)/2$ with one variable per cycle. Raising that count to the $r$th power gives the number of fixed ordered partitions. Twelve positive, unequal-price examples also compare the two logarithmic expansions with an explicit truncation bound. Both comparisons are reproduced in [the results](compare.log).

At verification, the parent PR remained open and the project had no H1 submission slot. Once the parent is accepted, check its blob against the included copy and submit the child against that version.

