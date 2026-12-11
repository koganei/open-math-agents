# A uniform positive band for Sun’s partition determinant

Let \(p_k(M)\) count partitions of \(M\) into exactly \(k\) positive parts and set \(P_M(x)=\sum_{k=1}^{M}p_k(M)x^{k-1}\). For every positive degree \(i\) and every even \(M\) satisfying \(M\ge 2+256(i+2)^4\), Lean proves
\[
[x^i]\bigl(P_M^2-P_{M-1}P_{M+1}\bigr)>0 .
\]
The theorem is `SunBand.quartic_even`. The submission also proves the finite-difference hypothesis H1 in the pending lower-range reduction. Sun asks for coefficientwise nonnegativity at **every** positive even middle index. The middle and high-degree hypotheses H2 and H3 remain open here. [Original question](https://mathoverflow.net/questions/479342) · [Parent PR #257925](https://github.com/lefttosolve2/open-math-agents/pull/257925)

**Prior work.** Koganei’s fixed-degree argument identified the leading parity sign and gave an explicit eventual bound. Seionwon subsequently proved uniform twelfth-power and cubic cutoffs on paper, and supplied fixed-degree certificates. Sudharsan Rajendiran formalized the question and its first reduction. The pending parent proves the partition recurrence and a degree bound, building on Waddlaw’s and sunidhiashtekar’s work. The contribution here is an elementary quartic estimate verified in Lean, the exact signed leading difference, and a general theorem turning pointwise positivity into a complete Newton table. The quartic estimate uses a smaller constant than the previously written cubic bound. The cubic bound has the better exponent. [Fixed-degree work](https://github.com/koganei/open-math-agents/tree/3f5148b728bd59c09f374d1952b2489683ffa119/research/mo-479342-fixed-degree) · [Twelfth-power estimate](https://github.com/seionwon/open-math-agents/blob/76bc2fa511cceaf79bd01a41592fd90d03795a45/notes/sun-uniform-band.txt) · [Cubic estimate](https://github.com/seionwon/open-math-agents/blob/af8aee32dc/notes/sun-cubic-band.txt) · [First reduction](https://github.com/lefttosolve2/open-math-agents/pull/182479)

## Why five small partition rows suffice

Write \(B_{k,h}(N)=\nabla^h p_k(N+k)\) for the \(h\)-th backward difference in the excess \(N\). Extend the counts by zero at negative excess. For \(k\ge2\), every difference obeys the same recurrence
\[
B_{k,h}(N)=B_{k,h}(N-k)+B_{k-1,h}(N).
\]
A table through excess 179, checked against this recurrence in the kernel, proves five initial inequalities for every nonnegative excess by exact Newton interpolation on periods dividing 60. They include \(6B_{3,1}(N)\ge N-6\) and \(240B_{5,2}(N)\le (N+64)^2\). The recurrence propagates bounds by shifted powers to every higher part count. Increasing \(k\) to \(k+1\) increases the upper shift by at most \(k+1\). Bernoulli’s inequality gives both comparisons after multiplication by the factorials.

At middle index \(M\), put \(A=P_{M-1}\), \(B=P_M\), \(C=P_{M+1}\). In the identity
\[
B^2-AC=(B-A)(C-B)-\bigl((C-B)-(B-A)\bigr)B
\]
the first term involves first differences and the second term involves curvature and raw counts. With \(w_a=1/(a!(a+1)!)\), the corresponding smooth masses are
\[
F_i=\sum_{a+b=i}ab\,w_aw_b,\qquad
G_i=\sum_{a+b=i}a(a-1)w_aw_b .
\]
Vandermonde gives \((i+1)G_i=iF_i\) for \(i\ge2\). The surplus covers the errors from replacing \(M-2\) by \(M-2\pm(80+(i+2)^2)\) in the two powers. The two-part curvature supplies exactly \(+p_i(M)\) at even \(M\). This pays for the exceptional terms with two, three or four parts. Degree one is exactly 1.

For an even stride \(P>0\) divisible by \(1,\ldots,i+1\), the \((i-1)\)-st forward difference in \(t\) of the determinant coefficient at \(M+Pt\) is **exactly** \((-1)^M P^{i-1}/i!\) for every \(M\ge2\). This is `SunBand.signed_top`. The proof singles out the curvature of the two-part row. Every other term vanishes at that difference order.

For H1, `NewtonStride.large_strides` proves that a nonnegative integer-valued polynomial sequence has nonnegative forward differences of all orders up to its degree at every origin for every sufficiently large integral stride. A nonzero derivative of such a sequence eventually takes positive integer values. Summing increments over a sufficiently long block absorbs the finitely many early negative values, uniformly in the origin. Applying this observation on the finitely many partition residue classes preserves the exact cutoff in H1.

## Reproduce

Use an initialized `open-math-agents` checkout with the Lean toolchain on `PATH`. The project runner used upstream commit `78dcd93703d02862f014ec39483070482f919eb7` and the formal-conjectures revision pinned in its catalog. The companion contains the byte-identical parent from PR #257925 at `50892e04bd265fec47b478d973701ae3a6414d5e`. Run the following from this directory.

```bash
bash replay.sh /path/to/open-math-agents
```

Set `OMA_FC` to the prepared formal-conjectures checkout if it lives elsewhere. The script stages the original statement, the two reductions and the proof in a temporary directory. It checks their hashes, runs the project’s `tools/check.sh`, audits the three named theorems and compares an independent exact calculation with the recorded output. All four audited declarations, including `OMA.solution`, use only `propext`, `Classical.choice` and `Quot.sound`.

The independent Python check tests 40,005 small-row inequalities and 380 leading-difference identities, including both parities. A second implementation extracts coefficients from the rational generating function by repeated even/odd splitting. It agrees with the coin recurrence on 1,353 values and verifies 52 large-index determinant coefficients through degree 13, including the quartic threshold itself and the parent’s larger threshold. The Lean proof establishes the all-degree assertion. [Proof](proofs/mo-479342.R1.H1.R1.H1.lean) · [Replay](replay.sh) · [Independent calculation](verify.py) · [Expected output](compare.log)
