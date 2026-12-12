# Screening the two residual prime conditions for MO 304251

[The Lean reduction](https://github.com/koganei/open-math-agents/blob/f24452f446c918b0676cc8adce860b77d2ae0850/reductions/mo-304251.R2.H2.R1.lean) concerns the [Racah sum in Abdesselam’s question](https://mathoverflow.net/questions/304251). It proves nonvanishing in the stated domain for rows 3 through 130 and gives a finite sufficient test for each larger row. It credits Paseman, @bigdegenenergy, @ygurski-hash and [the preceding single-packet congruence](https://github.com/lefttosolve2/open-math-agents/pull/272607).

For row k, try primes p at most k in descending order. Write s = k−p. Require p ≥ 5 and p ≥ 2s+1. The residual asks that the polynomial in the lowest digit b be nonzero at all b modulo p. After multiplying by the invertible s! and setting x=b+s+1, this is

$$
\sum_{j=0}^s(-1)^j \binom{s}{j}^3
\prod_{i=0}^{j-1}(x+s+i+1)\prod_{i=0}^{s-j-1}(x-s-i-1).
$$

The program constructs this polynomial over the integers and checks its odd coefficients vanish. Write the result as g(x²). Reject if g(0)=0 modulo p. For nonzero arguments use the fact that the nonzero squares are exactly the roots of t^((p−1)/2)−1. A constant gcd between g and this polynomial rules out every remaining root in one calculation. Modular powering avoids expanding the large polynomial.

Use Python with python-flint 0.9.0. The stdout includes machine-dependent timings. The file of accepted pairs is deterministic.

```bash
python3 independent.py 1000000
echo 'a76d3447ce4810b7d17add605d9daa0b58ef9e70c63b4af17bb0ef937153e646  1000000.pairs' | sha256sum -c -
```

Two invocations gave the identical table. The only rows without a certificate from this test were 3, 4, 9, 15, 25, 27, 34, 39, 58, and 130. These are covered by the separate small-row Lean proof. The computation supplies evidence for every k from 131 through 1,000,000. The two uniform prime conditions remain open.
