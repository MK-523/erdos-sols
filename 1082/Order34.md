# The case of 34 points

**Proposed computer-assisted result.** Every set of 34 points in the Euclidean plane with no three collinear determines at least 13 positive distances.

We use the analytic estimates and local certificate of [Order54.md](Order54.md), with an improved bound on the number of convex hull vertices. This proof does not use the numerical records for 54 points.

## 1. The hypothetical configuration

By [Through100.md](Through100.md), $D(P)>7n/20$ at orders $4\le n\le100$. If the proposed result fails, then $n=34$ and $k=D(P)=12$. Use the notation of [Coupled.md](Coupled.md), with $u=1/34$ and $\alpha=C=6/17$.

For $4\le m<34$, $\lfloor 7m/20\rfloor+1\ge6m/17$. Every subset of such an order has at least $Cm$ labels, so deleting $j$ points loses at most $\lfloor Cj\rfloor$ labels if at least four survive. In particular, two deletions preserve every label.

There are at least two positive labels with $d^2\le4$. Indeed, $\mathbb E|x-y|^2=2$ and any one positive label together with the diagonal has mass at most $(1+\sqrt{99})/34<1/2$ since $m_d^2\le34[a^2]\le99$. Removing the points with $f_x>b$ gives

$$
 \frac1{34}\#\{d:d^2>4b\}
 \le C\,\mathbb P(f_x>b)+\frac C{34}\mathbf1_{b<1}.
$$

For $b\ge1$ with at most three survivors there are at most $10=\lfloor31C\rfloor$ labels exceeding the threshold. For $b<1$ with two or three survivors at least one label remains, and with fewer survivors $k=12$ suffices.

Let $j(s)=\#\{x:r_x>s\}$. The integral estimate from Section 1 of [Order37.md](Order37.md) is

$$
 34t\ge\int_0^\infty 2s\,\frac{34j(s)}{34-j(s)}\,ds .
$$

The maximum of $\lfloor6j/17\rfloor(34-j)/(34j)$ for $1\le j<34$ is $31/102$, attained at $j=3$. Apply the integer tail estimate at $b=1+s$ and integrate to get

$$
 \langle(\lambda-2)_+^2\rangle\le16\cdot\frac{31}{102}t. \tag{1}
$$

## 2. Bounding the hull and the variance

We claim that at most 23 points lie on the convex hull. As in [Small.md](Small.md), Altman's theorem gives at most $2k+1=25$. If the hull has 24 or 25 vertices, then it determines exactly 12 lengths. By the equality classifications of Altman and Fishburn in [*Convex polygons with few intervertex distances*](https://www.sciencedirect.com/science/article/pii/092577219400020V), the vertices in either case lie on one circle. There are at least nine interior points. Choose one different from the center of the hull circle. It sees at most 11 positive distances, since only hull vertices can realize the diameter. Its distance circles intersect the hull circle at most twice each, accounting for at most 22 of the hull vertices. This proves the claim.

The support argument in Section 1 of [Order37.md](Order37.md) now gives

$$
 m_{D_\ast}\le46/34,\qquad\mathbb P_x(a_{x,D_\ast}=0)\ge11/34 . \tag{2}
$$

The witness count therefore gives $H=[(a-m)^2]\le9/34-(3-46/34)^2/34<0.186$. Applying the symmetric estimate of [Paired.md](Paired.md) with the tail error above,

$$
 (t-9/8)_+^2\le H\left(8C(1+(9/16)^4)(1+t)^2+\frac{16C}{34}(1+t)\right).
$$

If $t\ge9$, dividing by $(1+t)^2$ gives a left side above $0.62$ and a right side below $0.59$. Thus $0\le t<9$. As in [Order37.md](Order37.md), using the first estimate of [Radius.md](Radius.md), we have

$$
 X^2\le1+\sqrt{33t},\qquad 3+t\le D_\ast^2\le4+4\sqrt{28t/6}. \tag{3}
$$

## 3. The local test

Use (4) of [Order37.md](Order37.md), including the alternative angular estimate in its Section 3. Change the final two lines on the right to

$$
\begin{aligned}
 &\quad+H_0(X)(a-33/12)+H_1(X)(a\lambda-(34r+2)/12)+H_2(X)(ay+r/12)\\
 &\quad+\mathbf1_{d=D_\ast}\big(h_D+p_D(46/34-a)+q_D(\mathbf1_{a=0}-11/34)\big).
\end{aligned}
$$

The row sums of $a,a\lambda,R$ are $33,34r+2,-r$. The last line contributes at least $h_D/34$ by (2).

For distinct targets $v,v'$, Cauchy–Schwarz on the pair and its complement gives $-2\le r_v+r_{v'}\le\sqrt{64t}$. We use the sign estimate of Section 2 of [Order54.md](Order54.md). At each record, with upper variance endpoint $T$, the verifier requires $w>0$ and

$$
 G-w-\frac1{4w}+(j-w)z'\ge0,\qquad z'\in\{-2,\sqrt{64T}\}.
$$

This makes the missing-witness contribution to the energy nonpositive, so we can take $\Pi=0$.

After averaging with (1) and multiplying by 34 as in [Order54.md](Order54.md), the necessary inequality is

$$
\begin{aligned}
 0\ge {}&12h-9G+h_D+33b_0+2b_3+64b_5-31\\
 &+t(33b_2+34b_4+68b_5-B-2s-31w-33\sigma)\\
 &-34\tau t^2-\frac{496}{3}\kappa t . \tag{4}
\end{aligned}
$$

We verify strict positivity at both endpoints of each variance interval. This suffices by concavity, and $U\le0$ allows the local test to be checked at $T$.

## 4. Verification

The records [order34.txt](order34.txt) and the verifier [check_34.cjs](check_34.cjs) are part of this proposed proof. Run `node check_34.cjs` with a version of Node.js supporting BigInt. The record format, interpolation and Bernstein arithmetic are those of Section 4 of [Order37.md](Order37.md), with the constants given above. The common scale of the local polynomial is $1024\cdot12\cdot34\cdot K_d K_X S^2$ where $S=10^8$. For the kernel check define $Q=4w(G-w)-1$ and $Z=4w(w-j)$. The checker tests $Q+2Z\ge0$ and, if $Z>0$, also $Q\ge0$ and $Q^2\ge64TZ^2$.

The full arithmetic ran in V8 with the same record text supplied in memory. It covered $[0,9]$ with 14 records and inspected 137,840 boxes to depth 21. The minimum right side of (4) over record endpoints, divided by 34, multiplied by $10^8$ and rounded down, was 68,731. This contradicts (4), proving the proposed result subject to review.
