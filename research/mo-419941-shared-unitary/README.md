# Computing the shared-unitary integral in MO 419941

For four arbitrary complex $N\times N$ matrices put
$$
S(U)=\operatorname{tr}(AUBU^*)+\operatorname{tr}(CUDU^*).
$$
The measure is probability Haar measure on one copy of $U(N)$. The finite-dimensional answer below includes singular matrices, non-Hermitian matrices, repeated eigenvalues, and moment orders exceeding the dimension. [Original question](https://mathoverflow.net/questions/419941) · [Project statement PR](https://github.com/lefttosolve2/open-math-agents/pull/214239)

## Formula

Let $Z$ be a matrix of independent variables. For each nonnegative integer $m$ form
$$
D_m=(\det Z)^m,\qquad
H_m=\left(\operatorname{tr}(AZB\,\operatorname{adj}Z)+
              \operatorname{tr}(CZD\,\operatorname{adj}Z)\right)^m.
$$
For each multi-index $a$ in the support of $D_m$, put $d_a=[Z^a]D_m$, $h_a=[Z^a]H_m$, and $a!=\prod_{ij}a_{ij}!$. Then
$$
c_m=\mathbb E S(U)^m=
  \frac{\sum_a a!\,d_a h_a}{\sum_a a!\,d_a^2},
\qquad I=\sum_{m=0}^\infty\frac{c_m}{m!}.
$$
The coefficients $d_a$ are integers. The denominator is nonzero. Lean uses reciprocal multinomials as weights. The common factor $1/(Nm)!$ cancels. If $K$ is the sum of the absolute values of the coefficients of $H_1$, retaining orders $0,\ldots,L-1$ gives absolute error at most
$$
e^K-\sum_{m=0}^{L-1} K^m/m!.
$$
For $K<L+1$, the command-line calculator also gives the rational majorant $K^L/(L! (1-K/(L+1)))$. On Gaussian-rational inputs it bounds the magnitude of a coefficient by the sum of the magnitudes of its real and imaginary parts, so its $K$ can be larger.

The proof clears $U^*$ using the adjugate. For a polynomial $p$ it computes the linear functional $p\mapsto\mathbb E[\overline{\det U}^m p(U)]$. Averaging a power of $\operatorname{tr}(Y^\mathsf{T}U)$ gives a polynomial in $Y$ proportional to $\det(Y)^m$ on unitary matrices. Uniqueness extends this identity to all complex matrices. Comparing multinomial coefficients gives the formula, with the constant fixed by $p=D_m$. The proof of polynomial uniqueness uses the spectral theorem followed by one-variable polynomial continuation.

## Relation to prior work

The source has no posted answer. Collins and Śniady's finite-dimensional Weingarten formula already computes the polynomial moments, including the small-dimension case. The source comment points to the tensor HCIZ integral, which integrates a tensor product of independent local unitaries. Both traces here use the same unitary. The determinant pairing is the classical Cayley Omega projection written in coefficient form. This contribution specializes that projection to the original integrand, gives a proof in Lean from Haar invariance, and supplies an explicit error bound and exact arithmetic replay. [Collins and Śniady](https://arxiv.org/abs/math-ph/0402073) · [Collins, Gurau and Lionni](https://arxiv.org/abs/2010.13661) · [Bürgisser et al., §7.2](https://www.math.ias.edu/~avi/PUBLICATIONS/BurgisserGaOlWaWi_Nov2017.pdf#page=29)

## Large dimension

The proof file includes two separately proved consequences. For matrices given by two-sided unitary factorizations, denote the nuclear norm by $t_X$ and take $b,d$ to bound the largest singular values of $B,D$. The lemma `sparse_bound` gives, for $N\ge1$,
$$
 |I-1|\le e^{t_A b+t_C d}\frac{t_A t_B+t_C t_D}{N}.
$$
The unitary bases for the four matrices may all differ. The companion takes the factorizations as input. For a sequence with bounded $t_A b+t_C d$ and $t_A t_B+t_C t_D=o(N)$, the lemma `sparse_limit` proves $I\to1$. The proof bounds each cross term by the arithmetic mean of two squared entries of unitary matrices. Each squared entry has Haar mean $1/N$.

The unrestricted limit in the question can fail even with bounded operators. In dimension $N=n+1$, use $B=I$, $C=D=0$, and $A=0$ for even $n$ or $A=I/N$ for odd $n$. Then the exact integrals alternate between $1$ and $e$, although $A\to0$ in operator norm. The lemma `scalar_no_limit` verifies nonconvergence. A limit under other scalings or assumptions on the matrices is a separate question.

## Reproducing the checks

Use a checkout of the [project](https://github.com/lefttosolve2/open-math-agents) with elan and the project setup complete. Copy the companion’s `statements/mo-419941.lean` and `proofs/mo-419941.lean` to the matching paths in that checkout. The formal-conjectures revision was `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1.

```sh
tools/oma.sh setup
tools/check.sh statements/mo-419941.lean /tmp/shared-statement.json
tools/check.sh proofs/mo-419941.lean /tmp/shared-proof.json
```

The statement has the project's required placeholder. The proof is independent of that placeholder and uses only `propext`, `Classical.choice`, and `Quot.sound`. The supplementary large-dimension lemmas are in the same proof file.

Run `python3 moments.py` to replay 98 exact comparisons in dimensions one through four. The independent calculations use rank-one beta integrals, normalized Haar rows, the two phases in a Haar $SU(2)$ matrix, and trace contractions from the first two Weingarten formulas. Cases include complex nonsymmetric matrices. For two identical coordinate projectors in each trace on $U(2)$, the moments are $2^m/(m+1)$ and the integral is $(e^2-1)/2$. Replacing the second right projector by its orthogonal complement gives $S(U)=1$ and integral $e$, while each individual projector has the same eigenvalues.

For custom inputs, pass a JSON array of four square matrices followed by the number of Taylor terms. For example, the following computes the first eight terms and gives a rigorous error bound for the second projector example.

```sh
echo '[[[1,0],[0,0]],[[1,0],[0,0]],[[1,0],[0,0]],[[0,0],[0,1]]]' > /tmp/projectors.json
python3 moments.py /tmp/projectors.json 8
```
