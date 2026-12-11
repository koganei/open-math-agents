# A minimizing lattice-path boundary at fixed area

Given an endpoint \((k,a)\) and area \(s=n-a\), the solver returns increasing heights \(0\le h_1\le\cdots\le h_k\le a\) with \(\sum_i h_i=s\) that minimize the number of north-east paths weakly below the boundary. It works for every \(0\le s\le ka\). For example, in a \(3\)-by-\(8\) rectangle at area \(12\), the minimum is \(28\), attained at \((0,6,6)\). Filling full rows gives \((0,4,8)\), and making all heights equal gives \((4,4,4)\). Each of those two shapes has \(35\) paths below it. [Original question and comments](https://mathoverflow.net/questions/331279/minimize-number-of-lattice-paths-below-a-given-path)

Run `python3 optimizer.py 3 8 12` to reproduce this example. The arguments are the number of east steps, the number of north steps, and the sum of the east-step heights. The method returns one minimizer when the answer is tied. [Solver](optimizer.py)

## Computing the candidates

Let \(b_j\) count columns of height \(j\), including empty columns at \(j=0\). Then \(\sum b_j=a\), \(\sum j b_j=s\), and the boundary heights are the suffix sums of \(b\) in decreasing order of \(j\). Some minimizing profile satisfies all three properties below.

* Distinct submultisets of its columns have distinct pairs (number of columns, total height).
* If it uses \(r\) distinct column heights, then \(2^r\le(r+1)(kr+1)\le(k+2)^3\).
* At most two heights have multiplicity at least \(k\).

To find a minimizer, choose the two exceptional heights \(i<j\) and enumerate the other positive multiplicities from \(1\) to \(k-1\), skipping support sizes that exceed the second bound and skipping submultiset collisions. If the residual width and area are \(N,M\), the two missing multiplicities are \(N-y,y\) with \(y=(M-iN)/(j-i)\). Keep the choices for which both are nonnegative integers. The number of base profiles depends only on \(k\). Transposing the rectangle first allows \(k\) to be the shorter side.

For every remaining boundary, start with the coefficient vector \((1)\). Read its heights from largest to smallest. At height \(h\), replace \((c_0,\ldots,c_e)\) by

$$
\left(\sum_{j=0}^e c_j\binom{h+1}{j+1},-c_0,\ldots,-c_e\right).
$$

The first entry of the final vector is the exact number of paths below that shape. This takes \(O(k^2)\) binomial evaluations per candidate. Enumerating supports and bounded multiplicities uses \(k^{O(\log(k+2))}\) candidate templates, with polynomial bit complexity in the size of the longer side for fixed \(k\). Declaring the finite candidate set and proving that the least score is a global minimum are separate steps in Lean. [Proposed statement](statements/mo-331279.lean) · [Proof](proofs/mo-331279.lean)

## Why the search is sufficient

Write \(L(h)\) for the number of paths below \(h\). Apply Daykin's cardinality inequality to the family below \(u\) and the family below \(v\) shifted vertically by one. The pointwise meet has boundary \(\min(u,v+1)\). Subtracting one from the pointwise join gives boundary \(\max(u-1,v)\). Repeating this operation shows \(L(u)L(v)\le L(h)^2\) whenever \(u+v=2h\) coordinatewise. [Ahlswede–Daykin theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/FourFunctions.html)

Choose a minimizer maximizing \(\sum b_j^2\). If two distinct submultisets had the same width and area, exchanging them in either direction would produce feasible profiles with the original as their midpoint. Midpoint log-concavity and minimality force both endpoints to minimize too. At least one has strictly larger sum of squares. This gives the first property. Applying it to the subsets of the occupied heights gives the support bound. Three large heights \(i<j<l\) are impossible because \(l-i\) copies of \(j\) match \(l-j\) copies of \(i\) together with \(j-i\) copies of \(l\). The use of distinct subset sums is related to classical sparsity arguments in integer programming. Here midpoint log-concavity supplies the exchange argument for the path-count objective. [Aliev, De Loera, Eisenbrand, Oertel and Weismantel](https://arxiv.org/abs/1712.08923)

## Two rows

For \(k=2\), put \(l=\max(0,s-a)\) and \(u=\lfloor s/2\rfloor\). Choose \(x=l\) if \(3(l+u)+1\le2s\), and \(x=u\) otherwise. Then \((x,s-x)\) minimizes the path count. The rule follows from \(2L(x,s-x)=(x+1)(2s+2-3x)\) and comparison at the endpoints. Transposition gives the corresponding result for two columns. [Lean theorem `two_row_minimum`](proofs/mo-331279.lean)

## Verification and upstream status

The registered statement from @Genbox covers the recalled determinant formula only for \(1\le k\le4,\ a\le3\). The desk currently flags it for statement review. The active finite-check PRs do not answer the optimization question. This directory supplies a **proposed replacement statement** and its proof. Local acceptance refers to that statement. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/4c156e6efe53f2db15e4015c1c88be660421a17b/statements/mo-331279.lean) · [Existing finite-case submission](https://github.com/lefttosolve2/open-math-agents/pull/85869)

With an initialized project checkout and its pinned Lean cache, run `bash replay.sh /path/to/open-math-agents`. The script stages the supplied replacement in a temporary project, runs the official checker, and audits the named declarations. The independent numerical tests compare all 48,619 possible boundaries in rectangles through \(8\)-by-\(8\), including every feasible area, and test the two-row rule for every height through 100. [Replay](replay.sh) · [Independent test](verify.py) · [Expected output](verify.log)
