# A uniform explicit bound for Erdős #1082(i)

**Claim.** If $P$ consists of $n\ge 2$ points in the Euclidean plane with no three on a line, then the number $D(P)$ of distinct positive distances satisfies

$$
D(P)>Cn-J,\qquad C=0.35032,\qquad J=0.326.
$$

In particular $D(P)>0.35n$ when $n\ge1001$. For $n\ge1019$ this follows directly. For $1001\le n\le1018$ the fractional part of $7n/20$ is at least $0.05$, whereas $J-0.00032n<0.006$. Since $D(P)$ is integral this suffices. The bound also implies $D(P)>0.3501n$ from $n=1482$. The claim is a partial result. It does not give the conjectured half bound for all orders.

## Method and prior work

The starting point is [Yuxuan Zhou (Puniru), *Explicit linear bounds for distinct distances without collinear triples*, 16 December 2026](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex), also described in [Zhou, §4.1](https://aixiv.online/pdf/2612.07813). We use Zhou's definitions, moment inequalities, long-distance estimate and the 39 rows of numerical coefficients from Appendix A. The changes are two symmetric estimates for missing witnesses, a minimal counterexample to an affine bound, a capped deletion inequality incorporating conditional moments, and a new exact check of modified inequalities. The checking program is **check_tail.py**. A finite certificate is part of the argument. No novelty or external peer review is asserted.

## 1. A counterexample and its moments

Assume the claim fails, taking $P$ with the smallest possible $n$. Write $u=1/n$, $k=D(P)$, $\alpha=k/n\le C-Ju$. Deleting $j$ points loses at most $Cj$ lengths when at least two points survive, by minimality.

Translate and rescale so $\mathbb E x=0$ and $\mathbb E|x|^2=1$. Expectations over points are uniform, and $x,y$ are independent even when labels exclude zero. Put

$$
 f_x=|x|^2,\qquad r_x=f_x-1,\qquad t=\mathbb E r_x^2,\qquad
 L^2=2\operatorname{tr}\big((\mathbb E xx^\top)^2\big)\in[1,2].
$$

The interval follows since the covariance matrix is positive semidefinite of trace one. For positive distances use $\langle b\rangle=n^{-1}\sum_d b_d$. At each $x,d$ let $a_{xd}$ be the number of points at distance $d$ from $x$ and $Y_{xd}$ their vector sum. Define

$$
 m_d=\mathbb E_x a_{xd},\qquad
 p_d=\mathbb E[r_x\mid |x-y|=d],\qquad
 q_d=\mathbb E[x\cdot y\mid |x-y|=d].
$$

Write $z_d=d^2/4,\ \lambda_d=4z_d-2,\ \ell_d=\mathbb E[|(x+y)/2|^2\mid |x-y|=d]\ge0$. Thus $p=z+\ell-1$, $q=\ell-z$. The conditional distribution is over ordered realizations.

For distinct $y,y'$ let $c_{yy'}$ be two minus the number of points of $P$ equidistant from $y,y'$, and set $c_{yy}=0$. All witnesses lie on the perpendicular bisector, so $0\le c\le2$. Set

$$
 \Delta=\mathbb E_{y,y'}c_{yy'},\quad
 U=\langle(m-3)^2\rangle,\quad H=\langle\mathbb E_x(a_{xd}-m_d)^2\rangle .
$$

Counting ordered pairs of distinct targets in each layer gives $\langle\mathbb E a_{xd}(a_{xd}-1)\rangle=2(1-u)-\Delta$. Therefore

$$
 H+U+\Delta=9\alpha-3+3u\le 9C-3+(3-9J)u. \tag{1}
$$

The witness count gives $k\ge(n-1)/3$ by (1). Equality for $n\ge4$ would force $a_{xd}=3$ at every point and length. Then $\mathbb E_y|x-y|^2=f_x+1$ is constant in $x$. The points all lie on the unit circle about the centroid, which meets each positive-radius circle about a point $x$ in at most two points. This contradicts $a_{xd}=3$. Hence $k\ge n/3$ for $n\ge4$. The cases $n=2,3$ are immediate, so $n\ge J/(C-1/3)>19$, giving $u\le1/20$ and $H+U+\Delta\le0.15618$.

For $b_+=\max(b,0)$ the necessary moment constraints are

$$
\begin{aligned}
 \langle1\rangle&=\alpha,&\langle m\rangle&=1-u,& \langle m\lambda\rangle&=2u,\\
 \langle m\lambda^2\rangle&=2L^2+2t-4u,&
 \langle mp\rangle&=0,& \langle mp\lambda\rangle&=t,\\
 \langle m^2p^2\rangle&\le Ht,&
 \langle(\lambda-2)_+^2\rangle&\le16Ct,&
 \langle m(q^2-1-2p)_+^2\rangle&\le t^2 .
\end{aligned} \tag{2}
$$

For the first two lines average $\lambda_{|x-y|}=r_x+r_y-2x\cdot y$ and its square and product with $r_x$, subtracting the diagonal terms using $\lambda_0=-2$. Independence gives $\mathbb E(x\cdot y)^2=L^2/2$. Next $m_dp_d=\mathbb E_x (a_{xd}-m_d)r_x$ gives the first inequality by Cauchy–Schwarz. For $s\ge0$, deleting all points with $r_x>s$ loses each label with $z_d>1+s$. For every $s\ge0$ we have

$$
 \#\{d:z_d>1+s\}\le C\#\{x:|r_x|>s\}.
$$

If at least two points survive the deletion this follows from minimality. If only one survives, it has $r_x<-(n-1)s$ by centering, so the right side is $Cn$ and the assertion holds by the bound for $k$. There is always at least one survivor. Integrating against $2s\,ds$ gives $\langle(z-1)_+^2\rangle\le Ct$. Finally $(x\cdot y)^2\le f_x f_y$ and Jensen's inequality imply $q_d^2-1-2p_d\le\mathbb E[r_xr_y\mid d]$. Squaring the positive part, averaging and applying independence gives the last bound.

## 2. A symmetric energy estimate

Write $E_d=\mathbb E_x |Y_{xd}|^2$, $F_d=\mathbb E_x x\cdot Y_{xd}=m_d q_d$, and $\mathcal E=\langle E\rangle$. Cauchy–Schwarz gives $E_d\ge F_d^2$. Expanding the squares, the diagonal targets contribute $1-u$. If each ordered pair of distinct targets had two witnesses, those pairs would together contribute $-2u$ since $\mathbb E y=0$. Thus

$$
 \mathcal E=1-3u-\mathbb E_{y,y'} c_{yy'} y\cdot y'
 \le 1-3u+\Delta+\mathbb E_{y,y'} c_{yy'}(r_y+r_{y'})/2.
$$

Here the two independent endpoint radii can be averaged *before* Cauchy–Schwarz. Their centered average has second moment $t/2$, while $\mathbb E c^2\le2\Delta$. This yields

$$
 \boxed{\mathcal E\le1-3u+\Delta+\sqrt{t\Delta}} .\tag{3}
$$

We will also use

$$
 \mathcal E\le1-3u+\frac{65}{16}\Delta+\frac{\sqrt{2(2t+t^2)\Delta}}{16}. \tag{3a}
$$

Indeed $-y\cdot y'\le\sqrt{f_y f_{y'}}\le 4+f_y f_{y'}/16$ by the arithmetic-geometric mean inequality. The product $f_y f_{y'}$ has mean one and variance $(1+t)^2-1$. Apply Cauchy–Schwarz to $\mathbb E c_{yy'}(f_y f_{y'}-1)$.

### The range of $t$

The row identity $r_x=\langle(a_{x\cdot}-m)\lambda\rangle$ follows by averaging the squared distance from $x$ and centering. Hence

$$
 \sqrt t\le\sqrt{H\langle\lambda^2\rangle}
 \le \sqrt{0.15618\, C}(2+4\sqrt t)<0.468+0.936\sqrt t.
$$

This proves $t<60$. To bound $t$ below observe that conditional on $d$, the variables $x\cdot y$ and $(r_x+r_y)/2$ differ by a constant. Their conditional variances agree, so

$$
 \langle m q^2\rangle=L^2/2-u-t/2+\langle m p^2\rangle .
$$

Indeed their unconditioned second moments differ by $L^2/2-t/2$, and the diagonal contributes $u$ to this difference. Since $|q|\le1+p$, writing $g_d=(3-m_d)_+$ gives

$$
 \mathcal E\ge\langle m^2 q^2\rangle
 \ge 3L^2/2-3u-3t/2-3\langle g\rangle-2\sqrt{UHt}.
$$

To see this, subtract $\langle gm(1+p)^2\rangle$ from $3\langle m q^2\rangle$ and use $g\le3$, $gm\le3g$, $\langle g^2\rangle\le U$, and (2). Now $2\langle g\rangle\le3C-1+(1-3J)u+\sqrt{CU}\le0.05206+\sqrt{CU}$ follows by writing $2g=(3-m)+|3-m|$. Combining with (3) would force

$$
 \tfrac12\le\Delta+\tfrac32(0.05206+\sqrt{CU})+\tfrac32t+
 \sqrt t(\sqrt\Delta+2\sqrt{UH}).
$$

If $t\le0.005$, then (1) and $\tfrac32\sqrt{CU}-U\le9C/16$ give an upper bound of $0.15618+1.5(0.05206)+9C/16+0.0075+0.071(0.396+0.15618)<0.5$, a contradiction.

## 3. Weight for long distances

When $t\le0.48$ choose $\rho=0.0216$ and set $W(z)=1$ for $z<6$, $W(z)=25(z-1)^2/(64z)$ for $z\ge6$. When $t\ge0.48$ we can instead use $W=1,\rho=0$ everywhere. In either case

$$
 \langle W(z)m^2 q^2\rangle\le\mathcal E+\rho t^2.\tag{4}
$$

Here is the argument for the nontrivial choice. For $z_d\ge6$, put $S_d=\{x:f_x\ge z_d\}$ and $M_d=\mathbb E_x f_x\mathbf1_{S_d}$. Every edge of length $d$ meets $S_d$ by the triangle inequality. Also $0<M_d\le t z_d/(z_d-1)^2$ because $f/(f-1)^2$ decreases for $f>1$. Let $T_d$ be $1/n$ times the sum of $x\cdot y$ over ordered pairs of length $d$ with both endpoints in $S_d$. Then $F_d+T_d=2\mathbb E_x \mathbf1_{S_d}x\cdot Y_{xd}$. It follows that

$$
 E_d\ge (F_d+T_d)^2/(4M_d)\ge 3F_d^2/(16M_d)-3T_d^2/(4M_d)
 \ge W(z_d)F_d^2-3T_d^2/(4M_d).
$$

For $S_*=\{x:f_x\ge6\}$ let $p_*=|S_*|/n\le t/25$ and $M_*=\mathbb E f_x\mathbf1_{S_*}\le6t/25$. Cauchy–Schwarz on the first endpoint and $S_d\subseteq S_*$ give

$$
 \frac1n\sum_{z_d\ge6}\frac{T_d^2}{M_d}
 \le\frac1{n^2}\sum_{x\in S_*,d}
 \left(\sum_{y\in S_*:\,|x-y|=d}|y|\right)^2
 \le 3p_*M_* .
$$

The diagonal contribution is at most $p_*M_*$ and each ordered pair of distinct targets contributes at most twice, yielding at most $2(\mathbb E |y|\mathbf1_{S_*})^2\le2p_*M_*$. Multiplying by $3/4$ gives (4).

## 4. A capped deletion inequality

For $R>0$ let $v=(z-1)_+$. We claim

$$
 \left\langle\min(v^2,R^2)+C m(2p^2-R^2-20)_+\right\rangle\le C(t+t^2/80). \tag{4a}
$$

To prove this, integrate the deletion inequality only up to $s=R$ to bound the first term by $C\mathbb E\min(r_x^2,R^2)$. For a fixed positive distance $d$, symmetry of the endpoints and Jensen's inequality give

$$
 \mathbb E[r_x^2\mid d]=\tfrac12\mathbb E[(r_x+r_y)^2\mid d]-\mathbb E[r_xr_y\mid d]
 \ge 2p_d^2-\mathbb E[r_xr_y\mid d].
$$

Use $w\le20+w^2/80$ with $w=r_xr_y$. It follows that

$$
 (2p_d^2-R^2-20)_+\le
 \mathbb E[(r_x^2-R^2)_+\mid d]+\tfrac1{80}\mathbb E[r_x^2 r_y^2\mid d].
$$

Multiply by $m_d$, average over the labels and restore the nonnegative diagonal terms on the right. Independence yields (4a).

## 5. Exact certificate

Take a row $(t_0,t_1,h,a,b,c,e,f,\gamma,\kappa,\eta)$ in the program, dividing its integers by $10^8$. The last interval is extended to $60$, so the intervals cover $[0.005,60]$. Use the first weight choice when $t_0<0.48$ and the second otherwise. Each row has $\gamma t_0>1$, $h<9\gamma t_0$, and $\kappa,\eta\ge0$. Choose the following additional parameters.

| Lower endpoint $t_0$ | $R$ | $\xi$ | $\beta$ |
|---|---:|---:|---:|
| $t_0<0.40845$ | unused | 0 | 0 |
| $0.40845\le t_0<0.48$ | 12 | 0.014 | 0.002 |
| $0.48\le t_0<0.57999$ | 16 | 0.021 | 0.0036 |
| $t_0\ge0.57999$ | 33 | 0.021 | 0.0083 |

We have $0\le\xi\le\kappa-\beta$. Define

$$
 T=16(\kappa-\beta)v^2-16\xi(v^2-R^2)_++16\xi C m(2p^2-R^2-20)_+.
$$

By (2) and (4a), $\langle T\rangle\le16(\kappa-\beta)Ct+\xi Ct^2/5$, since $v^2-(v^2-R^2)_+=\min(v^2,R^2)$. Terms multiplied by zero are omitted.

The program verifies that for $t_0\le t\le t_1$ and every $m,z,\ell\ge0$ with $\lambda=4z-2$, $p=z+\ell-1$, $q=\ell-z$,

$$
\begin{aligned}
 W(z)m^2q^2\ &\ge h+am+bm\lambda+cm\lambda^2+emp+fmp\lambda\\
 &\quad-\gamma\{m^2p^2+t(m-3)^2\}
 -T-\eta m(q^2-1-2p)_+^2 .\tag{5}
\end{aligned}
$$

Average (5), then apply (1), (2), (3) or (3a), (4) and the bound on $\langle T\rangle$. Put $\chi=2$ if $c\ge0$ and $4$ otherwise, so $2cL^2\ge c\chi$. Use $\alpha\le A_0=C-Ju$ since the coefficient $h-9\gamma t$ is negative. For $t_0<0.35962$ use (3), which costs
$\Pi=t/[4(\gamma t-1)]$ since $(\gamma t-1)\Delta-\sqrt{t\Delta}\ge-\Pi$ by completing the square. For $t_0\ge0.35962$ use (3a), which analogously costs $\Pi=(2t+t^2)/[512(\gamma t-65/16)]$. In those rows $\gamma t_0>65/16$. Therefore a counterexample requires

$$
\begin{aligned}
0\ &\ge h A_0+a(1-u)+2bu+c(\chi+2t-4u)+ft\\
 &\quad-\gamma t(9A_0-3+3u)-16(\kappa-\beta)Ct-(\eta+\rho+\xi C/5)t^2
 -1+3u-\Pi.\tag{6}
\end{aligned}
$$

The right side is affine in $u$ and concave in $t$ separately. The checker verifies strict positivity exactly at the four corners $u\in\{0,1/20\}$ and $t\in\{t_0,t_1\}$ of every rectangle. This contradicts (6).

### Why the finite test proves (5)

The right side decreases as $t$ increases, so set $t=t_0$. Move everything to the left. The result is $A m^2-Bm+D$ with

$$
\begin{aligned}
 A&=W q^2+\gamma(p^2+t_0),\\
 B&=a+b\lambda+c\lambda^2+ep+fp\lambda+6\gamma t_0-\eta(q^2-1-2p)_+^2-16\xi C(2p^2-R^2-20)_+,\\
 D&=9\gamma t_0-h+16(\kappa-\beta)v^2-16\xi(v^2-R^2)_+ .
\end{aligned}
$$

Both $A,D$ are positive. We need only show $4AD\ge(B_+)^2$. Split at $z=1,6$ and also $z=1+R$ when $\xi>0$, and homogenize using $(x,y,r)$ with $(z,\ell)=(x/r,y/r)$. Intersect each cone with $x+y+r=14$ or $14(R+2)$ as appropriate. The resulting triangles have one common vertex on the positive $y$-axis. The other vertices are on $y=0$ with $x/r$ the successive endpoints of the prescribed regions, including infinity. Checking the boundary at $r=0$ is harmless. The code subdivides by edge midpoints in homogeneous coordinates.

On a subtriangle replace $W$ with a constant lower bound. In the weighted region its minimum is at the smallest finite vertex ratio $x/r$, by monotonicity, and is rounded downward to a multiple of $10^{-8}$. In $B$ replace $b_+^2$ by $2jb-j^2$ for a nonnegative rational $j$. This always increases or preserves $B$. For the additional negative term involving $\xi$, replace the positive part by either its argument or zero, both valid lower bounds. The program tries several choices of $j$ until one proves the bound. The resulting three homogeneous quadratics have symmetric bilinear forms; evaluate them on vertex pairs to obtain $A_{ij},B_{ij},D_{ij}$. The code scales these by the same positive factor $2(10^8)^2$. Replace each $B_{ij}$ by its nonnegative part $R_{ij}$ so the resulting quadratic dominates the positive part for nonnegative barycentric coordinates. For each multiset of four indices, the test adds

$$
 2A_{ij}D_{kl}+2D_{ij}A_{kl}-R_{ij}R_{kl}
$$

over the three pairings and checks nonnegativity. These are precisely the quartic coefficients up to positive combinatorial factors, by expansion. If every $R_{ij}=0$ the test can immediately accept. A failed test requires subdivision. The checker raises an error if it cannot establish a bound. The only floating-point operation in its output formats a diagnostic after the exact margin checks.

To reproduce the certificate, run `python3 check_tail.py` with Python 3.10 or newer and assertions enabled. This checks the numerical inequalities. The geometric reasoning above still requires mathematical review.

