# How often can the birthday formula fail?

Let $a(n)$ be the least number of people at which a shared birthday, with $n$ independent uniform choices of day per person, has probability at least $1/2$. Write $L=\log 2$, $s=\sqrt{2nL}$, $h=1/s$ and
$$ B=s+\tfrac12-L/3+(1/8-L^2/18)h-(4L^3/135)h^2. $$
Brink [Ramanujan J. 28 (2012), 223–238](https://doi.org/10.1007/s11139-011-9343-9) conjectured $a(n)=\lceil B\rceil$.

**Claim.** At most $O(N^{1/6})$ positive integers $n\le N$ can be exceptions. The proof below gives an unconditional bound using elementary rational spacing. It does not exclude isolated exceptions.

## A curve containing every possible exception

By the Lean theorem `true_threshold` in the accompanying reduction, for $n\ge 1000$ the true threshold is strictly larger than $B$ and no larger than $\lceil B+0.019h^3\rceil$. Thus, if the formula fails and $k=\lceil B\rceil$, then $k=B+\delta$ with $0\le\delta<0.019h^3$. Write $b=1/2-L/3$, $c=1/8-L^2/18$, $d=4L^3/135$, $t=k-b-s=ch-dh^2+\delta$. Then $s\ge37$, $0<t<h/10$, and $s<k<s+1$. Define
$$ X=k(k-1),\quad M=6n-2k+1,\quad \alpha=3/L,\quad \beta=2L/3,\quad \gamma=8L^2/45. $$
An exact expansion gives
$$ M-\alpha X-\beta=\gamma h-\alpha(2s\delta+t^2). $$
Because $0<h-1/k<h^2$, $\alpha<5$, $0.08<\gamma<0.09$ and $(k/s)^2\le(38/37)^2$, this implies
$$ M=\alpha X+\beta+\gamma/k+e_k,\qquad |e_k|\le1/k^2. \tag{1} $$
For each $k$ at most one integer $M$ can satisfy (1), so counting headcounts suffices. The quadratic plus reciprocal center in (1) was already identified in jiyongparkphysics’s note 949944. Note 950214 used two exceptional points to control fixed gaps. Earlier project notes obtained a conditional $O(N^{13/32})$ via mixed differences and an irrationality measure. Here we use the shape of (1) twice, together with $\alpha\beta=2$.

## Counting slopes and intercepts

Fix $K$ sufficiently large and consider $K\le k\le2K$. Split the points into residue classes of $k$ modulo $10^4$, so all pairs in a class have gap at least $10^4$. All estimates below are for one class. For $10^4\le D\le K^{2/3}$ join each pair $x<y$ with gap $d=y-x\le D$. The line through the points $(X_x,M_x),(X_y,M_y)$ has slope $S$ and intercept $R$. With $A=\alpha-S$,
$$ A=\frac{\gamma}{xy(x+y-1)}+\frac{e_x-e_y}{d(x+y-1)}. $$
Hence $0.004/K^3\le A\le 1/K^3$. Every $S$ is rational with denominator at most $4KD$. Distinct slopes are separated by at least $(4KD)^{-2}$, so there are $O(1+D^2/K)$ possible slopes.

For each slope fix a pair of minimum gap $d_0$. Then $S$ has denominator at most $4Kd_0$, and **all** intercepts at that slope lie on the grid with that common denominator. Define
$$ F(u)=A u(u-1)+\gamma/u. $$
Every endpoint $x$ of such a pair satisfies $|F(x)-(R-\beta)|\le K^{-2}$. For $K\le u\le2K$, $0.01/K^3\le F''(u)\le3/K^3$. The secant slope between paired endpoints has absolute value at most $2/(K^2d_0)$. The mean value theorem therefore gives
$$ |F'(x)|\le T:=2/(K^2 d_0)+3D/K^3. $$
By convexity with the displayed lower bound on $F''$, any two of these endpoints are at most $200K^3T$ apart, and $|F'|\le T$ between them. All intercepts at this slope lie in an interval of length at most $2/K^2+200K^3T^2$. Multiplying by $4Kd_0$ gives $O(1)$ since $d_0\le D$ and $D^3\le K^2$. Thus the number of lines is also $O(1+D^2/K)$.

## Counting points on one line

For three headcounts $x<y<z$ on the line, all three values of $F$ differ from $R-\beta$ by at most $K^{-2}$. Strong convexity bounds the difference at $y$ from the chord through $x,z$ below by $0.005(y-x)(z-y)/K^3$. The error bound gives $(y-x)(z-y)\le400K$. Taking $x,z$ to be the first and last points shows all points lie in two intervals of length at most $20\sqrt K$.

The extra arithmetic information is
$$ 0<SR-2<30/K. $$
Indeed $R-\beta=AX_x+\gamma/x+e_x$ lies between $0.03/K$ and $5/K$ for sufficiently large $K$, and $SR-2=S(R-\beta)-A\beta$. For any three distinct points on the line put $T_0=(y-x)(z-x)(z-y)$. Since $M_j=Sj(j-1)+R$, the combination $(y-x)(M_z-M_x)-(z-x)(M_y-M_x)$ equals $T_0 S$. Thus $T_0 S$ and $T_0R$ are integers. Consequently $T_0^2(SR-2)$ is a positive integer, forcing $(z-x)^6\ge T_0^2>K/30$. Each of the two intervals of length $20\sqrt K$ contains $O(K^{1/3})$ points, by dividing it into subintervals shorter than $(K/30)^{1/6}$.

## Two scales

With $D=\sqrt K$, there are $O(1)$ lines and hence $O(K^{1/3})$ points incident to any pair. Remove those points. The remaining headcounts are more than $\sqrt K$ apart. Now take $D=K^{2/3}$ on the remaining set. There are $O(K^{1/3})$ lines, and each has only $O(1)$ points because both of its length-$20\sqrt K$ intervals are sparsely occupied. After removing the points of these lines, what is left has spacing greater than $K^{2/3}$, giving $O(K^{1/3})$ further points. Summing over the fixed number of residue classes and dyadic $K\ll\sqrt N$ proves the claim.
