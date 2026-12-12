# Exact counts at a prime-power times a fixed cofactor

Let \(A(n)\) count the partitions of \(n\) into divisors of \(n\). For every \(a\ge1\), prime \(p\nmid a\), and exponent \(e\ge0\), the counter computes \(A(ap^e)\) exactly. All table lengths are independent of \(p\). At fixed \(a\), the number of arithmetic operations and the bit lengths of the operands are polynomial in \(e\) and \(\log p\), given the factorization \(ap^e\). The dependence on \(a\) includes enumerating its residue classes. [Original question](https://mathoverflow.net/questions/187699/partitions-with-each-part-dividing-the-original-number) · [Counter](tower.py)

For a fixed residue \(p=b+ak\), a polynomial in \(k\) gives the exact answer even at the smallest eligible primes. Let \(t=\tau(a)\). Its degree is
\[
D=t\,e(e+1)/2-e.
\]
The procedure recovers the polynomial from \(D+1\) explicitly computable values. The sampled bases may be composite. They are evaluated with the formal recurrence below. This avoids any assumption about gaps between primes. For \(a=2\), \(e=2\), and any odd prime \(p=1+2k\), Lean verifies
\[
A(2p^2)=9+72k+254\binom{k}{2}+333\binom{k}{3}+144\binom{k}{4}.
\]
At \(p=3\), this gives \(A(18)=81\). [Lean statements and proofs](proofs/mo-187699.lean)

## Computing one value

Write \(F(z)=\prod_{d\mid a}(1-z^d)^{-1}\), \(f(u)=[z^u]F(z)\). Let \(G_j(m)\) count ways to make \(p^j m\) from all the layers \(p^i d\), with \(0\le i\le j\) and \(d\mid a\). At a prime \(p\nmid a\) these are precisely the divisors of \(ap^j\), each occurring in a unique layer. Conditioning on the final layer gives
\[
G_0(m)=f(m),\qquad G_{j+1}(m)=\sum_{u=0}^m f(u)G_j(p(m-u)),\qquad A(ap^e)=G_e(a).
\]
To fill a row, initialize it with the values \(G_j(pm)\), then add each denomination \(d\mid a\) by the ordinary coin recurrence. At level \(j\), a fixed residue of \(m\bmod a\) needs only \((j+1)t\) values. Advancing the original budget by \(ap^j\) adds a multiple of every denomination. For a fixed list of interior denominations of length \(s\), the \((s+1)\)-st forward difference in any such stride vanishes. The proof peels a denomination and telescopes. Newton interpolation then evaluates the row at arbitrarily large \(pm\).

An intermediate table at level \(j\) holds \(a(j+1)t\) integers. The last row needs only \(a+1\). Forward differencing and evaluation take \(O(a t^2 (e+1)^3)\) integer arithmetic operations across all rows. One can bound each table entry by assigning independently at most \(1+p^j a(j+1)t\) copies to each of \((j+1)t\) denominations. This gives a polynomial bound on its bit length and on the forward differences. The size of the supplied cofactor matters when choosing between this algorithm and the ordinary coin recurrence.

## Leading term and finite error

For \(e\ge1\), put \(r=et-1\), \(C=r!(\prod_{d\mid a}d)^e\), \(B=e\sum_{d\mid a}d-1\), and
\[
M(x)=\sum_{u=0}^a f(u)(a-u+x)^r.
\]
Use \(0^0=1\). At every eligible prime,
\[
  \frac{M(0)}{C}\ \le\ \frac{A(ap^e)}{p^D}\ \le\ \frac{M(B/p)}{C}.
\]
The leading multiplier \(M(0)/C\) is positive and independent of the prime residue. In the variable \(k=(p-b)/a\), every formal residue polynomial has leading coefficient \(a^D M(0)/C\). The bounds follow by applying the lattice-simplex inequalities to the lower layers after fixing the top layer. The proof also covers the synthetic colored-layer model at every positive integral base, which identifies the degree even on a residue without any eligible primes.

## Reproduction and references

~~~sh
python3 tower.py 6 7 3
python3 tower.py 2 3 2 --coefficients
python3 tower.py 6 170141183460469231731687303715884105727 4
python3 -I verify_tower.py
bash replay.sh /path/to/open-math-agents
~~~

The first count is 656355525129498. The third has 1,370 decimal digits. Its decimal expansion has SHA-256 b985ed90db7097b3bd438bdbc046af21d3c91adc54fc3f36ebc4d31579b81ad8. Independent coefficient extraction stores the numerator over \((1-z^a)^h\), selects every \(p\)-th coefficient and convolves rational functions. It agrees with the Newton algorithm at all five large examples in the verification log. The script also compares 2,317 factorizations to direct enumeration, covering every input through 1,800. The main Lean declarations are `prime_power_cofactor`, `family_extrapolate`, `two_prime_square`, `prime_cofactor_limit` and `exact_family_degree`. [Verification code](verify_tower.py) · [Results](verify_tower.log)

Bell's quasipolynomial theorem for fixed denominations and the lattice interpretation of restricted partitions underlie the row interpolation. Bakoev gave a polynomial algorithm for partitions of a power into powers of the same base, which covers \(a=1\). The application here handles arbitrary coprime cofactors and exponents, computes the exact residue polynomial in the base and identifies its leading coefficient. The CLI checks primes below \(2^{64}\) using Sinclair's seven bases and checks larger Mersenne candidates with Lucas–Lehmer. For other larger primes it accepts an externally checked factorization with `--assume-prime`. [Restricted partitions and lattice points](https://matthbeck.github.io/papers/crt.pdf#page=132) · [Bakoev's algorithm](https://www.sciencedirect.com/science/article/pii/S0012365X03000967) · [Deterministic primality bases](https://ceur-ws.org/Vol-1326/020-Forisek.pdf#page=3)

