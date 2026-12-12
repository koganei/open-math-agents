# Fourth moments of pair scores on sparse slices

This is a reading guide to the [checked Lean proof](reductions/mo-506044.R2.H1.R1.H1.R1.lean) of two results on [Brendan McKay’s question](https://mathoverflow.net/questions/506044). McKay asks for the optimal constant for all parameters and proposes an optimizer with two vertex classes. The proof below determines the constant and all optimizers in the sparse range. The full conjecture remains open.

Let $\Omega$ be the family of all $k$-subsets of a $v$-element set. For real weights $w_{ij}$ on unordered pairs write

$$
F(T)=\sum_{\{i,j\}\subset T}w_{ij},\qquad Z=\binom{v-2}{k-2}.
$$

All sums over blocks use counting measure.

**Theorem 1.** For $3\le k$ and $v\ge32k$,
$$
Z\sum_{\Omega} F^4\le \left(\sum_{\Omega} F^2\right)^2.
$$
Equality holds precisely when at most one pair has nonzero weight. In particular the least constant in McKay’s formulation is $1/Z$.

**Theorem 2.** Suppose $k\ge3$, $v\ge9k$ and $\sum F^2=1$. Let $M=\sum F^4$, with $ZM>1$. Assume stationarity in the form
$$
\sum_{\Omega} F^3 W=M\sum_{\Omega} F W
\quad\text{for every pair score }W.
$$
Then $F(T)$ depends only on $T\cap B$ for some vertex set $B$. The following bounds hold.

| Range | Maximum size of $B$ |
| --- | ---: |
| $9k\le v<10k$ | 45,000 |
| $10k\le v<11k$ | 2,600 |
| $11k\le v<16k$ | 1,000 |
| $16k\le v<24k$ | 201 |
| $24k\le v$ | 94 |

Theorem 1 makes the hypotheses of Theorem 2 impossible for $v\ge32k$.

## 1. What one transposition measures

Fix distinct $i,j$, and let $G$ be the result of swapping $i,j$ in $F$. Put $D=F-G$ and $Q=F^2+FG+G^2$. Let $I$ consist of the blocks containing $i$ and omitting $j$. The difference vanishes when the two membership bits agree. On $I$, write $T=U\cup\{i\}$ and
$$
D(T)=\sum_{r\in U}a_r,\qquad a_r=w_{ir}-w_{jr}.
$$
Thus $D$ on $I$ is linear on the $(k-1)$-slice of the $v-2$ remaining vertices. Define $s=\sum_I D^2$, $q=\sum_I D^4$. Stationarity with test score $G$, followed by swapping $i,j$ in that identity and subtracting, gives
$$
M s=\sum_I D^2 Q. \tag{1}
$$
Here the sum over $\Omega$ is twice the displayed sum, since the two orientations contribute equally.

For $r\ne i,j$, let $C_{ir}$ denote the event that both $i,r$ occur. Put $H_r=\sum_{C_{ir}} D$. Applying stationarity to the indicators of $C_{ir}$ and $C_{jr}$ gives $M H_r=\sum_{C_{ir}} DQ$. Cauchy with the nonnegative weights $Q$, and (1), yield
$$
M H_r^2\le s\sum_{C_{ir}}Q. \tag{2}
$$
These two tests provide opposing constraints on $q$.

## 2. A fourth-moment bound in terms of the marked sums

Write $R,L,P,J$ for the numbers of $(k-1)$-sets containing a fixed set of respectively $1,2,3,4$ of the $v-2$ vertices. Counts are zero for impossible events. Put $A=\sum a_r$, $B=\sum a_r^2$, $C=\sum a_r^3$, $E=\sum a_r^4$. Counting intersections gives
$$
H_r=LA+(R-L)a_r,\qquad s=(R-L)B+LA^2.
$$
Grouping the quartic expansion by the number of distinct indices gives
$$
q=dE+4wAC+3(L-2P+J)B^2+6(P-J)A^2 B+JA^4,
$$
where $d=R-7L+12P-6J$ and $w=L-3P+2J$. This is the lemma **raw_fourth**.

For $v\ge mk$ with $m\in\{9,32\}$, the ratios of consecutive counts give $mL\le R$, $mP\le L$, $mJ\le P$, $RP\le L^2$, and $R/Z\ge(m-1)/m$. For either range the following completed square is useful.
$$
R(d a_r^2+4wAa_r)\le H_r^2+(RL/4-L^2)A^2. \tag{3}
$$
Indeed put $X=R-L$ and $c=4Rw-2XL$. The inequalities on the counts give $0\le9c\le20RL$ and $Rd\le X^2-(20/9)c$. Now $a_r A\le(20/9)a_r^2+(9/80)A^2$.

Suppose $H_r^2\le R s W$ for all $r$, where $W\ge0$. Multiply (3) by $a_r^2$ and sum. In the range $v\ge32k$, this gives
$$
Rq\le W R s B+(RL/4+5L^2)A^2B+3RL B^2+RJ A^4 .
$$
With $x=(R-L)B$, $y=LA^2$, we have $s=x+y$, $RB\le32x/31$, $LB\le x/31$. Consequently
$$
Rq\le \frac{32}{31}W s x+\frac{13}{31}xy+
\frac{96}{961}x^2+\frac{y^2}{32}.
$$
For $W=97/500+(11/5)p$, $p\ge0$, the right side is at most
$$
(303/1000+(23/10)p)s^2. \tag{4}
$$
Expanding and using $(x-20y)^2\ge0$ suffices.

In the range $v\ge9k$ first use
$$
6RP A^2 B\le4L^2 A^2B+5RP B^2+L^2 A^4/5.
$$
This follows from $(5B-A^2)^2\ge0$ and $RP\le L^2$. Absorb $5RPB^2$ in the negative part of the coefficient of $B^2$. With $RB\le9x/8$, $LB\le x/8$ one obtains
$$
Rq\le (9/8) W s x+(21/32)xy+(27/64)x^2+(14/45)y^2
\le ((9/8)W+27/64)s^2. \tag{5}
$$

## 3. Centered projection on an edge event

Here $v\ge32k$. For a fixed edge $\{i,j\}$ let $\mathcal C=C_{ij}$. We show that any pair score $Y$ with $\sum_{\mathcal C}Y=0$ satisfies
$$
107\sum_{\mathcal C}Y^2\le 7\sum_\Omega Y^2. \tag{6}
$$
Write $T_{ia}$ for the result of replacing $i$ by $a$. For distinct $a,b$ outside $T\in\mathcal C$ put
$$
U(T,a,b)=Y(T_{ia})+Y(T_{jb})-Y((T_{ia})_{jb}).
$$
The mixed difference $Y(T)-U(T,a,b)$ depends only on $i,j,a,b$. In fact it is the signed sum of the four weights on $\{i,j\},\{a,j\},\{i,b\},\{a,b\}$ with signs $+,-,-,+$.

Two blocks $T,T'\in\mathcal C$ have at least $(v-2k)^2$ ordered pairs $a,b$ of distinct vertices outside their union. For each such pair the differences of $Y$ and $U$ agree. Sum their squares over all ordered pairs of blocks and replacements. On the left use centering. On each replacement domain on the right use
$\sum_{t,t'}(u_t-u_{t'})^2\le2Z\sum_t u_t^2$ since the domain has size at most $Z$. Cancelling $2Z$ gives
$$
(v-2k)^2\sum_{\mathcal C}Y^2\le\sum_{T,a,b}U(T,a,b)^2.
$$
Use $31(x+y-z)^2\le63x^2+63y^2+1953z^2$. The two singly displaced blocks each have multiplicity at most $(v-k)k$ on their respective disjoint events. The doubly displaced blocks have multiplicity at most $k^2$ on the remaining event outside $\mathcal C$. As $v-k\ge31k$,
$$
31(v-2k)^2\sum_{\mathcal C}Y^2\le63(v-k)k\sum_{\Omega\setminus\mathcal C}Y^2.
$$
Finally $31(v-2k)^2-900(v-k)k=(v-32k)(31v-32k)\ge0$. This proves (6).

## 4. A global extremizer must be one edge

Maximize $M=\sum F^4$ on the unit sphere in the finite-dimensional space of pair scores. A single edge gives $ZM\ge1$, and a maximizer satisfies stationarity by differentiation. Suppose its score is not proportional to an edge indicator.

Fix an edge event $\mathcal C$, put $b=Z^{-1}\sum_{\mathcal C}F$ and $Y=F-b\,1_{\mathcal C}$. Write $u=\sum_\Omega Y^2=1-Zb^2>0$ and $V=\sum_{\mathcal C}Y^2$. By (6), $107V\le7u$. Stationarity in the direction of the edge indicator and the global maximum give
$$
(ZM-Zb^2-3V)b=\sum_{\mathcal C}Y^3,\qquad
\left(\sum_{\mathcal C}Y^3\right)^2\le V M u^2.
$$
Since $ZM-Zb^2-3V\ge(86/107) ZM u$, it follows that $Zb^2\le(749/7396)u$. Thus every edge event satisfies
$$
\sum_{\mathcal C} F^2=V+Zb^2\le19/125. \tag{7}
$$

Write $p_j=\sum_{T\ni j}F(T)^2$ and $\tau_j=M^{-1}\sum_{T\ni j}F(T)^4$. Both sum to $k$ over the vertices. Choose $j$ with
$$
(161/10)p_j+(81/4)\tau_j\le57/50
$$
by averaging. For any $i\ne j$, equations (2) and (7) and the inequality $Q\le(49/40)F^2+(19/9)G^2$ give
$$
H_r^2\le R s(97/500+(11/5)p_j),
$$
using $RM\ge31/32$. Hence (4) gives $Rq\le Xs^2$ for $X=303/1000+(23/10)p_j$.

In the other direction, (1) and $Q\le(6/5)F^2+(9/4)G^2$ give
$$
Ms\le (6/5)\sqrt{q M}+(9/4)\sqrt{q M\tau_j}.
$$
Squaring using $(u+v)^2\le(4/3)u^2+4v^2$ yields $M s^2\le Y_0 q$ with $Y_0=48/25+(81/4)\tau_j$. But $7X+Y_0\le5.19$, so $XY_0\le5.19^2/28<31/32\le RM$. This forces $s=0$.

All transpositions through $j$ therefore fix $F$, so $F$ is constant. A unit constant score has fourth moment $1/|\Omega|<1/Z$, a contradiction. Thus the maximum is attained only by scores proportional to a single edge indicator.

To recover the weights, observe that if the score is identically zero then each swap has $s=0$. The formula $s=(R-L)B+LA^2$ with $R>L$ forces all differences $w_{ir}-w_{jr}$ to vanish. Every pair weight is then equal and must be zero. Applying this to the difference from the single edge gives the equality characterization in Theorem 1.

## 5. Effective support at a stationary point

Here $v\ge9k$ and $ZM>1$. Put $p=p_i+p_j$ and $\tau=\tau_i+\tau_j$. From (2) and $Q\le(3/2)(F^2+G^2)$, one may take $W=(27/16)p$ in (5). From (1) and Cauchy, $M s^2\le(9/2)\tau q$. If $p+2\tau\le86/125$ then
$$
((243/128)p+27/64)(9/2)\tau\le887/1000<8/9\le RM .
$$
Indeed use $8(p+2/9)\tau\le(p+2\tau+2/9)^2$. Again $s=0$.

Set $b_i=p_i+2\tau_i$, choose $j$ with $v b_j\le3k$, and let $B$ consist of vertices with $b_i+b_j>86/125$. All swaps outside $B$ preserve the score, by composing swaps through $j$. Hence the score depends only on $T\cap B$.

For the size estimate put $E_{ir}=\sum_\Omega(F-F\circ(ir))^2$. We use
$$
\sum_{i,r} E_{ir}\le8v. \tag{8}
$$
To see this, put $d_i=\sum_{r\ne i}w_{ir}$ and $b(T)=\sum_{i\in T}d_i$. Summing the swap differences directly gives
$$
\sum_{i,r}(F(T)-F((ir)T))=4(v-1)F(T)-2(k-1)b(T).
$$
With $Z_3=\binom{v-3}{k-3}$, counting pairs and a marked vertex gives
$$
2\sum_{\Omega} F b= Z_3\Big(\sum_i d_i\Big)^2+2(Z-Z_3)\sum_i d_i^2\ge0 .
$$
Multiply the swap sum by $2F(T)$ and sum, using involutivity to obtain (8).

For $G=F\circ(ir)$ use $3(F^2-G^2)^2\le4(F^3-G^3)(F-G)$ and the stationary identity. The sum of each squared difference on the event containing $i$ is half its total, since the common event contributes zero. Apply $(h-1)x^2\le h y^2+h(h-1)(x-y)^2$ first to $F,G$, then to $F^2,G^2$. For every $h\ge1$ this gives
$$
6(h-1)b_i\le6h b_r+11h(h-1)E_{ir}.
$$
Summing over $i\in B$ and all $r$, then using (8), yields
$$
3\big((h-1)(86/125)v-(6h-3)k\big)|B|\le44h(h-1)v.
$$
The choices $h=32,8,5,3,2$ give the five rows of the table.

## Sources and scope

The original question is [Inequality involving powers of sums over 2-subsets](https://mathoverflow.net/questions/506044). The proof uses the [parent variational lemma](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-506044.R2.H1.R1.lean) and the [single-edge count](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-506044.R2.lean). The project’s parent board note #2405012 by @DoyeonKim3604 suggested a linear threshold and a projection strategy, citing #914229 by @bobjones523. Notes #2453837, #2453871 and #2453950 by @yuka30240 raised bounded support via compactness. The argument above uses direct transposition estimates. Neither the optimal threshold nor the two-class claim on all remaining slices follows from these two theorems.


## Lean check

From the root of an initialized open-math-agents checkout containing the linked reduction at the same relative path, run `tools/check.sh reductions/mo-506044.R2.H1.R1.H1.R1.lean scores.json`.
