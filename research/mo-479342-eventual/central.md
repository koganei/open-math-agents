# The central range in Sun’s partition-polynomial question

**Status.** This is a mathematical proof for sufficiently large sizes. There is no effective threshold here and no claim of a complete Lean proof. Write $p(M,k)$ for the number of partitions into exactly $k$ positive parts, $P_M(x)=\sum_k p(M,k)x^{k-1}$, and

$$D(M,m)=[x^{m-2}](P_M^2-P_{M-1}P_{M+1}).$$

**Theorem.** Fix $0<\delta<1/2$ and a constant $C>0$. For all sufficiently large integers $M$, uniformly for integers $M^\delta\le m\le C\sqrt M\log M$, one has $D(M,m)>0$. This theorem does not require even $M$.

The proof uses the independent geometric multiplicities familiar from [Fristedt’s conditioning method](https://doi.org/10.1090/S0002-9947-1993-1094553-1). We tilt for both area and number of parts. The key point is to take the difference **inside** a common Fourier integral. Separate estimates of the two coefficients to relative error $o(1)$ would lose the sign.

## 1. Tilting the exact counts

Write $H=m/2$. Index the part sizes by $j+1$, with $j=0,1,\ldots$. Let $X_j$ be independent geometric random variables on the nonnegative integers with parameters

$$r_j=z e^{-j/R},\qquad z=e^{-a}\in(0,1),\quad R>0,\qquad
\Pr(X_j=l)=(1-r_j)r_j^l.$$

Set $K=\sum_j X_j$, $T=\sum_j j X_j$, $Y=T+K$. Choose $z,R$ so that $\mathbb E T=M-H$ and $\mathbb E K=H$. To justify this choice, for fixed $z$ the first mean increases continuously from zero to infinity with $R$. Its solution $R(z)$ is continuous. At $z\uparrow1$ the $j=0$ contribution to $\mathbb E K$ diverges. At $z\downarrow0$, $R$ tends to infinity and $zR^2\asymp M-H$, while $\mathbb E K=O(zR)\to0$ for fixed $M,H$. Continuity gives the required parameters. The sums are finite in mean, and convergent locally uniformly in the interior of the parameter range.

For two independent copies, write
$$ B(d)=\Pr(Y_1=M-d,\ Y_2=M+d,\ K_1+K_2=m). $$
Every pair in either event $d=0,1$ has the same probability
$z^m e^{-(2M-m)/R}\prod_{j\ge0}(1-r_j)^2$. Thus $B(0)-B(1)$ is that positive factor times $D(M,m)$.

Use the centered characteristic function
$\phi(\theta,\psi)=\mathbb E\exp(i\theta(Y-M)+i\psi(K-H))$. Even when $H$ is a half integer, the two centering factors in the common length variable combine to an integer shift. By symmetry between the copies, Fourier inversion gives

$$
(2\pi)^3(B(0)-B(1))=
\int_{[-\pi,\pi]^3}(1-\cos(\theta_1-\theta_2))
  \phi(\theta_1,\psi)\phi(\theta_2,\psi)\,d\theta_1\,d\theta_2\,d\psi.
\tag{1}
$$

## 2. Scales and subsequences

Take any sequence of the allowed $(M,m)$ with $M\to\infty$. It suffices to extract a subsequence along which (1) is eventually positive. Pass to a limit of $z$ in $[0,1]$. Put $P=zR$ and $S=R\sqrt P$.

Uniformly, $R\to\infty$ and $M\asymp zR^2$. Indeed the terms $R\le j\le2R$ give the lower bound on $\mathbb E T$, and the upper bound follows from
$r_j/(1-r_j)\le z/(e^{j/R}-1)$ for $j\ge1$. If $R$ were bounded the mean of $T$ would be bounded. When $z$ stays away from 1, $H\asymp P$ by the geometric sum. When $z\to1$, $P\asymp R\asymp\sqrt M$. In both cases $P\gg M^\delta$, $R=O(M)$, and all the scales used below are at most polynomial in $M$. In particular $1/a\le 1+H$ by the mean of $X_0$.

Use $S$ for the area and $L$ for the length. The following choices and limits are proved in Section 4.

* If $z$ stays away from 1, put $L=\sqrt P$. The scaled pair $((Y-M)/S,(K-H)/L)$ has, after extraction, a centered nonsingular bivariate Gaussian limit.
* If $z\to1$ and $aR\to\infty$, put $L=\sqrt{R/a}$. The limit after extraction consists of independent nondegenerate centered Gaussians.
* If $z\to1$ and $aR\to\lambda\in[0,\infty)$, put $L=1/a$. The area has a nondegenerate centered Gaussian limit independent of the length limit. With independent unit exponentials $E_j$, the latter is
$$
W_\lambda=(E_0-1)+\sum_{j\ge1}\frac{\lambda}{\lambda+j}(E_j-1).
$$
This series converges in mean square, and at $\lambda=0$ only the first term remains.

## 3. Uniform control of the Fourier integrals

For $w_j=r_j/(1-r_j)^2$ the modulus of the $j$th factor in $\phi$ is
$[1+2w_j(1-\cos((j+1)\theta+\psi))]^{-1/2}$. On a consecutive block $R\le j\le2R$, $w_j\asymp z$. For some absolute $b>0$ this block gives

$$
|\phi(\theta,\psi)|\le\exp\{-bP\min(1,R^2\theta^2+\psi^2)\},
\qquad |\theta|,|\psi|\le\pi.
\tag{2}
$$

Here are details for the lower bound on the sum of $1-\cos$ used in (2). If $|\theta|\ge 8\pi/R$, the geometric sum has modulus at most $\pi/|\theta|$ and cannot cancel half the number of terms. On the compact rectangle $|R\theta|\le8\pi$, $|\psi|\le\pi$, the sum divided by $R$ converges uniformly, as a function of $u=R\theta,\psi$, to $\int_1^2(1-\cos(tu+\psi))\,dt$. This vanishes only at $(0,0)$. Near the origin use $1-\cos v\gg v^2$, and the positive definite quadratic form $\int_1^2(tu+\psi)^2\,dt$, whose discrete analogues have the same uniform lower bound up to a constant.

Scale $\theta_i=x_i/S$, $\psi=y/L$. Multiply (1) by $S^4 L$, absorbing the Jacobian. The new multiplier $S^2(1-\cos((x_1-x_2)/S))$ tends to $(x_1-x_2)^2/2$ and is bounded by that quantity. The part with either $|\theta_i|\ge1/(4R)$ or $|\psi|\ge1/4$ is negligible by (2), since $P\gg M^\delta$. On the rest (2) supplies $\exp[-b'(x_1^2+x_2^2)]$. When $L=\sqrt P$ it also supplies a Gaussian in $y$.

For $z\to1$ use a second block, disjoint from the first. When $aR\to\infty$ take $0\le j\le\lfloor aR\rfloor$, so $w_j\gg a^{-2}$. When $aR$ stays bounded take $j=0$ alone, again with $w_0\gg a^{-2}$. Write $J$ for the number of indices in this second block. In each case $J/(a^2 L^2)\asymp1$ and $JL/S=O(1)$. For the bounded case the last estimate uses $1/a\le1+H=O(R\log R)$. For $|y|>C_1\max_i |x_i|$ with $C_1$ sufficiently large, $|(j+1)\theta_i|\le|\psi|/2$ on this block. Its factors for both copies together then give at most
$$(1+b''y^2/J)^{-J}\le (1+b''y^2)^{-1}.$$
On the complementary strip the $y$ interval has length $O(|x_1|+|x_2|)$. These estimates supply an integrable majorant even with the quadratic multiplier. This also explains why using only a joint central limit theorem would be insufficient.

## 4. Pointwise limits

We give the estimates for the limits claimed in Section 2. For a geometric variable of parameter $r$, the variance is $r/(1-r)^2$ and the third absolute centered moment is $O(r/(1-r)^3)$, by summing the geometric series. Standard triangular-array normal convergence here can also be seen by multiplying centered characteristic functions. For each fixed linear combination, the sum of normalized third moments tends to zero, and the sum of variances tends to its indicated limit. Taylor expansion of each factor then gives the Gaussian characteristic function. Infinite rows are legitimate by truncation and convergence of the variance sums.

If $z$ stays away from 1, normalized covariance matrices are uniformly bounded above, and bounded below by a positive multiple of the identity by the block $R\le j\le2R$. Indeed the quadratic form there is comparable to the average of $((j+1)x/R+y)^2$. The normalized third moments sum to $O(P^{-1/2})$ since $\sum_{j\ge0}(j+1)^d z e^{-j/R}=O_d(PR^d)$. Pass to a convergent subsequence of covariance matrices.

If $z\to1$, for $1\le j\le R$ the variance is comparable to $(a+j/R)^{-2}$ and the third moment is $O((a+j/R)^{-3})$. For $j>R$ both are $O(e^{-j/R})$. Hence the variance of the part of $Y$ with $j\ge1$ is comparable to $R^3$, and its third moments sum to $O(R^4)$. The $j=0$ area contribution divided by $S$ vanishes in mean square, since $1/a=O(R\log R)$. After extraction the area is asymptotically Gaussian.

When $aR\to\infty$, summing the same bounds starting at zero gives $\operatorname{Var}K\asymp R/a$ and total third moments $O(R/a^2)$, hence normalized third moments $O((aR)^{-1/2})$. The covariance of area and length is $O(R^2(1+\log(1/a))+a^{-2})$ by summing $(j+1)w_j$. Dividing by $SL$ gives $o(1)$. The two coordinates therefore have independent Gaussian limits along a further subsequence.

When $aR\to\lambda<\infty$, for each fixed $j$ the centered variable $a(X_j-\mathbb E X_j)$ converges to the corresponding summand in $W_\lambda$ by the geometric tail formula. For $j\ge1$, $a^2 w_j\le (aR)^2/j^2$ since $e^s+e^{-s}-2\ge s^2$. Thus the length tail beyond any fixed index has uniformly small variance as the index tends to infinity. Removing any fixed initial segment from the normalized area does not change its limit, and the remaining area is independent of that initial segment. This proves joint convergence with independence.

## 5. The sign

For a Gaussian pair the limiting integrand is a nonzero nonnegative quadratic multiplier times the exponential of a negative definite quadratic form. Its integral is positive. In the final regime the integral factors. The area factor is again strictly positive. The length factor is
$$\int_{\mathbb R}(\mathbb E e^{iyW_\lambda})^2\,dy.$$
The square is intentional, as the two copies have the same length frequency. It is absolutely integrable by the first exponential factor. By Fourier inversion it equals $2\pi$ times the density at zero of two independent copies added together. To see strict positivity, the sum of the two initial centered exponentials has bounded continuous density $(u+2)e^{-(u+2)}\mathbf1_{u>-2}$. The independent remainder has mean zero and therefore has positive probability of being below 2. Convolution gives positive density at zero.

Every sequence in the claimed range thus has a subsequence along which the normalized integral converges to a positive number. A sequence of nonpositive determinants would contradict this. This proves the theorem.
