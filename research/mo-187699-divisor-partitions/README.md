# Counting partitions into divisors

Let \(a(n)\) be the number of ordinary integer partitions of \(n\) in which every part divides \(n\). The Lean proof counts the elements of Mathlib's `Nat.Partition.restricted n (· ∣ n)`. It gives an exact recurrence for every positive integer, a product asymptotic when the number of divisors grows, and an explicit estimate with relative error tending to zero through **all** positive integers. [Original question](https://mathoverflow.net/questions/187699/partitions-with-each-part-dividing-the-original-number) · [OEIS A018818](https://oeis.org/A018818)

Write \(T=\tau(n)\), \(r=T-2\), and \(S=\{d:d\mid n,\ 1<d<n\}\) for \(n>1\). Whenever \(T\to\infty\),
\[
  a(n)\sim P(n),\qquad
  P(n)=\frac{r^r}{r!}\prod_{d\in S}\frac{1}{1-\exp(-rd/n)} .
\]
The ratio limit is uniform over the factorizations. For each \(\epsilon>0\) there is also a constant \(K_\epsilon\) such that, at every \(n>1\),
\[
  0\le \log(a(n)-1)-\left(\tfrac r2\log n-\log(r!)\right)
      \le K_\epsilon T^\epsilon.
\]
The estimates can converge slowly. At \(n=60\) the exact count is 73,155, about 32% of the product. For \(n=55{,}440\), the logarithm of the exact-to-product ratio is about \(-8.34\). The finite recurrence remains applicable at those sizes. [Exact values and ratio checks](verify.log)

## A relative estimate for every positive integer

Use \(W=\lfloor\log_2 n\rfloor+1\). Split \(S\) into large parts \(H=\{d\in S:n<Wd\}\) and the remaining parts \(L\). Let \(l=|L|\). For each feasible choice of multiplicities \(b_d\) of the large parts, put \(u=\sum_{d\in H}d b_d\). Define
\[
 V(n)=1+\frac{\displaystyle\sum_{b_d\ge0,\ u\le n}(n-u)^l}
                    {\displaystyle l!\prod_{d\in L}d}.
\]
An empty product and \(0^0\) both equal one. If \(B=2^T(T+1)^2\), use \(V(n)\) when \(B^2\le W\) and \(P(n)\) otherwise. The ratio of the true count to this estimate tends to one as \(n\to\infty\). In the \(V(n)\) branch one has the explicit finite bound \(1\le a(n)/V(n)\le1+2/\sqrt W\) for \(n>1,\ W\ge4\). At fixed divisor count there are at most \(W^r\) combinations of the large multiplicities. The product uses one factor per interior divisor. [Proposed Lean statement](statements/mo-187699.lean) · [Full proof](proofs/mo-187699.lean)

## Exact calculation and proof

The singleton partition \([n]\) contributes one. For every other partition, removing the ones leaves nonnegative multiplicities with weighted total at most \(n\) and weights in \(S\). Conversely, ones fill every unused unit. For a list of weights, the exact recurrence is \(C(\varnothing,m)=1\) and
\[
 C((d,L),m)=\sum_{i=0}^{\lfloor m/d\rfloor} C(L,m-id),\qquad
 a(n)=1+C(S,n)\quad(n>1).
\]
For any list of \(k\) positive weights of product \(D\) and sum \(E\), the proof gives \(m^k\le k!D\,C(L,m)\le(m+E)^k\).

For the many-divisor result, temporarily put the weights exceeding \(n/T^3\) in a separate set. For all \(s,e>0\), the sum of \(q^{-s}\) over divisors \(q\) of \(n\) is \(O_{s,e}(T^e)\). This follows prime power by prime power. For all sufficiently large primes each geometric factor costs at most the corresponding factor of \(T^e\), and the remaining primes contribute a fixed constant. This bounds the number of separated weights by \(O(T^{1/8})\). The small weights have total at most \(n/T^2\).

Condition on the multiplicities of the separated weights and apply the simplex bound to the residual. Its normalized volume is \((1-u/n)^l\). On a short interval this is close to \(\exp(-lu/n)\). The contribution of the tail is bounded by comparing geometric sums at rates \(l/n\) and \(l/(2n)\). Each separated weight costs a factor at most two in that comparison. Finally replace \(l\) by \(r\) in the product. The logarithmic cost of this replacement is bounded by \(O((r-l)^2/l)\), which tends to zero.

For the all-integer estimate, halve the large-part multiplicities coordinatewise. Each resulting vector has at most \(2^{|H|}\) preimages. This bounds the total feasible mass by the mass with half the budget left, where the small-weight simplex has appreciable volume. It gives the finite estimate
\[
  1\le \frac{a(n)}{V(n)}\le
  1+2^r\left[\left(1+\frac{\sum_{d\in L}d}{n}\right)^l-1\right].
\]
The condition \(B^2\le W\) makes the right side tend to one. On the complementary subsequences \(T\) tends to infinity and the product estimate applies.

## Prior work and reproduction

The original asker wanted enumeration or asymptotics for general \(n\). Qiaochu Yuan identified A018818 and noted the dependence on factorization. The divisor generating function and coin recurrence are classical. Erdős and Odlyzko contributed a box lower bound. Bateman gave an upper bound from the truncated generating function. Bowman summarized the published 1992 logarithmic bounds in a related MathOverflow answer. The comparison here identifies the factorial correction uniformly, gives an asymptotic equivalent at growing divisor count and completes the bounded-count regime by a finite sum. The upstream Lean statement by @Genbox addresses primes. [Bowman's summary of the earlier inequalities](https://mathoverflow.net/questions/115339/partitions-comprised-only-of-divisors/115350) · [West Coast Number Theory problem 89:21 and solution](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1989.pdf#page=12) · [Original statement PR](https://github.com/lefttosolve2/open-math-agents/pull/103642)

Run the following commands in this directory with the project's pinned Lean toolchain and Mathlib cache installed.

~~~sh
bash replay.sh /path/to/open-math-agents
python3 count.py 60
python3 count.py 60 --method mixed
python3 count.py 60 --method estimate
~~~

The replay stages the proposed statement and proof together, checks both with the project's checker, audits 48 named theorems and runs the independent integer and finite-bound tests. The proof audit allows only `propext`, `Classical.choice`, and `Quot.sound`. The proposed statement follows the project convention of leaving its target for the separate proof file. The tests compare two exact recurrences on 400 inputs, exhaust ordinary partitions through 27, verify 10,989 inequalities across different weight splits, and reproduce binary partition values by a Newton-basis recurrence. Bakoev studied polynomial methods for these prime-power counts. [Checker replay](replay.sh) · [Calculator](count.py) · [Independent verification](verify.py) · [Bakoev, *Discrete Mathematics* 275](https://www.sciencedirect.com/science/article/pii/S0012365X03000967)

## Exact counts for large prime powers with a cofactor

For a supplied coprime factorization \(ap^e\), the exact calculator has table lengths independent of the prime \(p\). On each residue modulo the cofactor, the count is a polynomial in the prime with an explicit degree and leading coefficient. Two independent integer algorithms give the same 1,370-digit answer at \(6(2^{127}-1)^4\). [Formula, implementation and examples](COFACTORS.md) · [Verification results](verify_tower.log)
