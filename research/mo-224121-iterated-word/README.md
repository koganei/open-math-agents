# A counterexample to the iterated determinantal inequality

Let \(C=AB^2A\) and \(D=BA^2B\). The second displayed conjecture after the definition of \(C,D\) in the question asks whether
\[
 \det(A^{16}+CDDC+DCCD+B^{16})\ \geq\ \det(A^8+B^8)^2 .
\]
The two symmetric positive-definite integer matrices of order five in `witness.json` give strict inequality in the opposite direction. This settles the separately displayed case and disproves the proposed universal extension to positive integers \(k\) by taking \(k=1\). The relative shortfall is approximately \(1.42638670465\,10^{-31}\). Which other word orderings always work, and the smallest dimension admitting this failure, remain open here. [Original question](https://mathoverflow.net/questions/224121)

Aiden Sidny's proof on PR #199737 supplies a counterexample at \(k=15\) for the *first* family, with middle terms \(C^k+D^k\). The \(k=1\) case of that first family is Tao's inequality. This companion treats the other conjunct of Sudharsan Rajendiran's Lean statement. It adapts the integer determinant comparison and weighted Gram certificate used on #199737. [Prior submission](https://github.com/lefttosolve2/open-math-agents/pull/199737)

### Finding and checking the sign

Use a diagonal \(A\) and scale \(B\) by \(r>0\). Write \(x=r^8\), \(P=B^8\), \(E=CDDC+DCCD\), and \(Q=B^{16}\), with \(B,C,D\) evaluated before rescaling. The amount by which the conjecture fails is
\[
 G(x)=\det(A^8+xP)^2-\det(A^{16}+xE+x^2Q).
\]
At \(x=0\) both determinants agree. For any diagonal \(A^8=\mathrm{diag}(a)\), write \(L(a,P)=\sum_iP_{ii}\prod_{j\ne i}a_j\). The linear coefficient is \(2(\prod_i a_i)L(a,P)-L(a^2,E)\), with \(a^2\) taken entrywise. It can be tested before evaluating the whole determinant. The example uses one small diagonal entry of \(A\) and a nearly rank-one lower block of \(B\) to make that coefficient positive.

Lean checks both positive-definiteness certificates over the complex numbers and the strict determinant comparison at \(r=1\). It also proves the diagonal first-variation formula and applies it to this witness to obtain failure at every sufficiently small positive parameter. The Python replay checks positive leading principal minors and computes both determinants independently by fraction-free elimination. In dimension five \(G\) has degree at most ten. Exact interpolation gives coefficient signs \(0,+,-,-,-,-,-,-,-,-,0\) in increasing degree. Thus \(G(x)/x\geq G(1)>0\) throughout \(0<x\leq1\). This independently certifies failure for every real scale \(0<r\leq1\).

### Reproduce

In a disposable checkout of `lefttosolve2/open-math-agents`, fetch the signed companion commit linked from PR #199737 and set `rev` to its full hash. The statement is the unchanged upstream original. The project check used formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1.

```sh
git fetch https://github.com/koganei/open-math-agents.git "$rev"
git restore --source=FETCH_HEAD -- research/mo-224121-iterated-word
src=research/mo-224121-iterated-word
cp "$src/proofs/mo-224121.lean" proofs/mo-224121.lean
tools/oma.sh setup
tools/check.sh statements/mo-224121.lean /tmp/word-statement.json
tools/check.sh proofs/mo-224121.lean /tmp/word-proof.json
python3 -I "$src/replay.py"
```
