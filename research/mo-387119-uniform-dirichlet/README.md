# When a Dirichlet asymptotic expansion is its sum

The interpretation of “as Re(s) tends to infinity” matters. For estimates at each fixed imaginary part, the existing counterexample is the nonzero entire function exp(−s²), whose ordinary Dirichlet expansion has every coefficient zero. [Original question](https://mathoverflow.net/questions/387119) · [marcusbuffett's statement](https://github.com/lefttosolve2/open-math-agents/pull/147166) · [Companion proof of that counterexample](https://github.com/lefttosolve2/open-math-agents/pull/147177)

For **uniform estimates in the imaginary part**, the ordinary expansion determines the function on a right half-plane. For each truncation order n, the error must be bounded by a constant times exp(−λₙ Re(s)) throughout some right half-plane. Both the constant and that half-plane may depend on n. For strictly increasing frequencies, the usual uniform little-o remainder after each included term gives this next-term big-O estimate by retaining one additional term. The ordinary frequencies are λₙ = log(n+1), indexed from zero.

1. Let F be holomorphic on Re(s)>b₀ and bounded by M on Re(s)≥b>b₀. Under the uniform asymptotics its coefficients satisfy |aⱼ|≤M exp(bλⱼ). Such a bounded half-plane follows from the order-zero estimate for nonnegative frequencies.
2. Suppose λⱼ is nonnegative, strictly increasing and tends to infinity. If the sum of exp(−δλⱼ) is finite for some δ≥0, the Dirichlet series converges absolutely to F for Re(s)>b+δ. There is a constant E, independent of the truncation order and the imaginary part, such that the error after n terms is at most E exp(−λₙ(Re(s)−b−δ)) for Re(s)≥b+δ. Every δ>1 works for ordinary frequencies.
3. Without a condition on the frequencies there is a bounded holomorphic F on the right half-plane with a uniform asymptotic expansion whose **ordered partial sums diverge at every positive real argument**. The frequencies remain strictly increasing and tend to infinity. This distinguishes divergence of the series in its specified order from mere failure of absolute convergence.

## Proof and prior work

The positive result uses the rectangular contour suggested by reuns. Multiply F by exp(λⱼs) and average on a vertical segment. Moving that segment horizontally changes its integral by a bounded amount independent of its height. Earlier frequency terms have bounded integrals, the matched term contributes its coefficient times the height, and the next remainder is uniformly small sufficiently far to the right. This proves the coefficient bound. Apply the half-plane Phragmén–Lindelöf principle to the exponentially weighted remainder to obtain the error estimate. [Original contour-shift comment](https://mathoverflow.net/questions/387119#comment987296_387119)

The negative result adapts the clustered, opposite-sign blocks of Neder and Schoolmann. Schoolmann's Theorem 5.2 uses a prescribed positive real point in proving incompleteness. Here the block widths grow fast enough for one example to diverge at **all** nonnegative real points, and the ordered asymptotic remainders are checked uniformly. A triangular weight lets us bound the whole block through positivity of the Fejér kernel. The normalized block has modulus at most 2π throughout the right half-plane, while the sum of its positive first half can be arbitrarily large. Weight block k by 2⁻ᵏ and put its frequencies in [k,k+1). Whole blocks then give a bounded holomorphic sum. Choosing the positive half mass after weighting at least exp((k+1)²) forces arbitrarily late jumps of size at least one. [Ingo Schoolmann, Theorem 5.2 and its proof](https://arxiv.org/abs/1812.04925)

## Reproduce

From a disposable Left to Solve checkout with its pinned Lean project configured, copy the enclosed statement and proof to their matching paths. Run these commands from the checkout root.

```sh
cp "$COMPANION/statements/mo-387119.lean" statements/
cp "$COMPANION/proofs/mo-387119.lean" proofs/
tools/check.sh statements/mo-387119.lean
tools/check.sh proofs/mo-387119.lean
```

The pinned formal-conjectures revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The toolchain is Lean 4.33.1. The statement uses the project's placeholder convention. The proof must receive an `accepted` verdict with only `propext`, `Classical.choice` and `Quot.sound` in the audit.

