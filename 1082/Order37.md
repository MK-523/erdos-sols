# The case of 37 points

**Proposed computer-assisted result.** Every set of 37 points in the Euclidean plane with no three collinear determines at least 14 distinct positive distances.

The argument uses the order bound in [Through100.md](Through100.md), the first estimate in [Radius.md](Radius.md), and the analytic identities of [Coupled.md](Coupled.md). The numerical records of the coupled bound are unnecessary here. We add three constraints from summing cells at each fixed point, distinguish the diameter column and use a projection estimate for circles whose neighbors occupy a short arc.

## 1. Deletion and the range of the variables

Suppose the conclusion fails. By the bound $D(P)>7n/20$ through order 100 we must have $n=37$ and $k=13$. Write $C=13/37$. Use the normalization and notation of [Coupled.md](Coupled.md), so $u=1/37$, $\alpha=C$, $X=|x|$, $f_x=X^2$, $r_x=f_x-1$ and $t=\mathbb E r_x^2$. Our diameter is denoted by $D_\ast$.

For $4\le m<37$ we have $\lfloor 7m/20\rfloor=\lfloor 13m/37\rfloor$. Thus deleting $j$ vertices loses at most $\lfloor Cj\rfloor$ labels whenever at least four survive. In particular deleting any two preserves every distance.

There are at least two positive labels with $d^2\le4$. Indeed $\mathbb E|x-y|^2=2$, so at least half of the independent ordered pairs have squared distance at most four. Each one label satisfies $m_d^2\le\mathbb E_x a_{xd}^2\le 37[a^2]\le108$ by the witness count. The diagonal and any one positive label have total mass at most $(1+\sqrt{108})/37<1/2$.

For $b\ge0$ delete the points with $f_x>b$. Every label with $d^2>4b$ must then vanish. When $b\ge1$ and at most three survive, at most eleven labels exceed the threshold, and $\lfloor 34C\rfloor=11$. When $b<1$ and at most three survive, the loss is at most $Cj+C$ by counting one remaining label with two or three survivors and using $k=13$ otherwise. Hence

$$
 \frac1{37}\#\{d:d^2>4b\}\le C\,\mathbb P(f_x>b)+\frac C{37}\mathbf1_{b<1}.
$$

We sharpen the integral above $b=1$. Let $j(s)=\#\{x:r_x>s\}$ for $s\ge0$, and put $j_0=j(0)$. The positive and negative parts of the centered radii have equal sums. Furthermore

$$
 \left(\sum_x (r_x)_+\right)^2
 \ge\sum_{x,y}\min((r_x)_+,(r_y)_+)^2
 =\int_0^\infty 2s\,j(s)^2\,ds.
$$

Cauchy–Schwarz on the $37-j_0$ nonpositive terms gives

$$
 37t\ge \int_0^\infty 2s\left(j(s)+\frac{j(s)^2}{37-j_0}\right)ds
 \ge\int_0^\infty 2s\,\frac{37j(s)}{37-j(s)}\,ds.
$$

For $1\le j<37$ the maximum of $\lfloor 13j/37\rfloor(37-j)/(37j)$ is $34/111$ at $j=3$. Using the integer tail estimate at $b=1+s$ yields

$$
 \langle(\lambda-2)_+^2\rangle\le16\beta t,\qquad \beta=34/111. \tag{1}
$$

Write $h_{\rm hull}$ for the number of convex hull vertices. By Altman's convex polygon bound, $h_{\rm hull}\le 27$. A diameter pair gives opposite unique supporting extrema along its direction, hence both endpoints are hull vertices. As this direction rotates the pair is constant between the hull edge normals and their negatives, so there are at most $2h_{\rm hull}$ ordered diameter pairs. See also [Finite.md](Finite.md), Section 1. Consequently

$$
 m_{D_\ast}\le54/37,\qquad
 \mathbb P_x(a_{x,D_\ast}=0)\ge10/37 . \tag{2}
$$

From the witness identity and (2),

$$
 H=[(a-m)^2]\le \frac9{37}-\frac1{37}(3-54/37)^2<0.18.
$$

The symmetric truncation in Section 2 of [Coupled.md](Coupled.md) now uses the tail error $C/37$ above instead of $(C-1/3)u$. It gives

$$
 (t-9/5)_+^2\le H\left(8C(1+(9/16)^4)(1+t)^2+\frac{16C}{37}(1+t)\right).
$$

If $t\ge11$, division by $(1+t)^2$ gives a left side above $0.58$ and a right side below $0.56$. Thus $0\le t<11$.

For the spatial bounds we use

$$
 X^2\le 1+\sqrt{36t},\qquad 3+t\le D_\ast^2\le 4+4\sqrt{31t/6}. \tag{3}
$$

The first follows by centering and Cauchy–Schwarz on the other 36 points. The upper bound on the diameter is exactly the first estimate of [Radius.md](Radius.md). For the lower bound, $\mathbb E |x-y|^4=4+2L^2+2t$ and $\mathbb E|x-y|^2=2$, so $D_\ast^2\ge 2+L^2+t\ge3+t$.

## 2. Row identities and the diameter column

We use the coupled local test (7) in [Coupled.md](Coupled.md). To make the modifications explicit, let $\lambda=d^2-2$, $r=X^2-1$, $0\le z\le1$, $b=X-d+2dz$ and $y=(X-d)^2-1+4Xdz$. Thus $R=ay$ and $|Y|^2\ge N$ with $N=a^2 b^2$ for $a\ne1$ and $N=1+y$ for $a=1$. Set $P=b_0+b_1r+b_2r^2+b_3\lambda+b_4 r\lambda+b_5\lambda^2$. The required inequality is

$$
\begin{aligned}
 &N+(wa^2+\sigma a+\tau ar^2)y^2+2j(a-3)ay+G(a-3)^2+\kappa(\lambda-2)_+^2\\
 &\quad\ge h+V(d)r+U(d)(r^2-t)+aP+Bray-sr\lambda ay+\xi(d)a(y-r)\\
 &\qquad + H_0(X)(a-36/13)+H_1(X)(a\lambda-(37r+2)/13)+H_2(X)(ay+r/13)\\
 &\qquad +\mathbf1_{d=D_\ast}
    \left(h_D+p_D(54/37-a)+q_D(\mathbf1_{a=0}-10/37)\right). \tag{4}
\end{aligned}
$$

The three functions $V,U,\xi$ have independent choices on the diameter column and on the other columns. This is legitimate since their multipliers have zero mean at each fixed label. Here $U\le0$, $G>1$ and $w,\kappa,b_5,s,\sigma,\tau,p_D,q_D\ge0$.

The three terms with $H_0,H_1,H_2$ have zero sum in each row. In fact

$$
 \sum_d a=36,\qquad \sum_d a\lambda=37r+2,\qquad \sum_d R=-r .
$$

These follow by omitting the diagonal from the sum over all targets. The last line of (4) contributes at least $h_D/37$ on average by (2).

Use (1) and apply the same energy identities as in [Coupled.md](Coupled.md), Sections 3–4, with the known values $k=13,n=37$. In particular the penalty is $\Pi=(t(1/2-j)^2+w^2t^2/2)/(G-1)$. We obtain the following necessary inequality after multiplying by 37,

$$
\begin{aligned}
 0\ge {}&13h-9G+h_D+36b_0+2b_3+70b_5-34\\
 &+t(36b_2+37b_4+74b_5-B-2s-34w-36\sigma)\\
 &-37\tau t^2-\frac{544}{3}\kappa t-37\Pi . \tag{5}
\end{aligned}
$$

For fixed coefficients the right side is concave in $t$, and (4) is most demanding at the upper variance endpoint because $U\le0$.

## 3. An additional local lower bound

Suppose all pairwise distances among the neighbors of a given cell are at most $K$ and $K^2<3d^2$. Their directions from the center then lie in an arc of width at most $\phi=2\arcsin(K/(2d))<2\pi/3$. Indeed all pairwise smaller angles are at most $\phi$. Taking one direction as zero, the other directions have representatives in $[-\phi,\phi]$. The span is at most $2\phi$, and if this span exceeded $\phi$ then its complement would also exceed $\phi$ because $2\pi-2\phi>\phi$. This contradicts the pairwise bound.

Projecting onto the bisecting direction of the arc gives $|Y-a x|^2\ge a^2(d^2-K^2/4)$. Also $|Y|^2=|Y-a x|^2+a^2(1+y-d^2)$ by the definition of $y$. Consequently for $a\ge2$ we may use

$$
 |Y|^2\ge a^2(1+y-K^2/4)
$$

in place of $a^2 b^2$ in (4). In the diameter column take $K=d$. In an ordinary column take $K$ equal to the upper bound for $D_\ast$ supplied by the record, and use this alternative only on a box where $3d^2-K^2>0$ throughout.

## 4. Checking the certificate

The 15 records in [order37.txt](order37.txt) and the verifier [check_37.cjs](check_37.cjs) are part of the proof. Use `node check_37.cjs` with a version of Node.js supporting BigInt. The program requires no packages.

Each record is one JSON line. The fields `t`, `T` are the interval endpoints $t_0,T$. They, all coefficient entries and all function values have scale $S=10^8$. The coefficient array `p` lists

$$
 G,w,\kappa,j,b_0,b_1,b_2,b_3,b_4,b_5,B,s,h,\sigma,\tau,h_D,p_D,q_D .
$$

The coordinate arrays and length cap have scale 16. The first `nd` entries of `dk` are the knots for ordinary distances, and the remainder are for the diameter. Both end at the same upper length bound, `cap`. The arrays `vx`, `ux`, `zi` give piecewise linear values on these two lists, multiplied respectively by $p^2,p^2,p$ with $p=\max(2,\lambda)$ to obtain $V,U,\xi$. The radius knots `xk` and arrays `H0`, `H1`, `H2` give the three row multipliers by linear interpolation in $X$. The checker verifies that (3) places all required coordinates in the covered intervals. It also checks the signs and strict positivity of the right side of (5) at both variance endpoints.

For (4), on each box of $(X,d,z)$ the verifier uses the ordinary Bernstein arithmetic of [Coupled.md](Coupled.md), Section 5. The additional piecewise polynomials are handled on the indicated knot intervals. The common scale factor is $1024\cdot13\cdot37\cdot K_d K_X S^2$, where $K_d$ and $K_X$ are the two knot widths in sixteenths. After moving the right side to the left, check the coefficients for $a=0$ and $a=1$ separately, including the empty-cell correction $-q_D$ on the diameter column. For $a\ge2$ the program proves a quadratic nonnegative at every integer by testing the minimum as in the ordinary coupled test. It may use the projection of Section 3 above, in which case the guard on $3d^2-K^2$ and the alternative quadratic must pass at **every** coefficient of the same box. Otherwise subdivide and test both children.

The full arithmetic ran in V8 with the record text supplied in memory. It inspected 210,632 boxes to depth 18, covering $[0,11]$. The smallest endpoint value in (5), divided by 37, multiplied by $10^8$ and rounded down, was 477,094. Thus (5) contradicts the certified local bound, proving the stated result subject to review of the argument and computations.
