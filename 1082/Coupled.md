# Coupling a degree column to its endpoint radii

**Proposed computer-assisted bound.** For a set $P$ of $n\ge 2$ points in the Euclidean plane with no three collinear, let $D(P)$ count positive distances. Then

$$
\boxed{\displaystyle D(P)>\frac{141}{400}n-\frac13.}
$$

This gives a partial result on [Erdős problem 1082(i)](https://www.erdosproblems.com/1082). The target $\lfloor n/2\rfloor$ remains unresolved by this method. The proof and its exact numerical certificate are presented for review.

The starting points are the witness count and vector energy in [Yuxuan Zhou's explicit bounds note](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex). See also [Tail.md](Tail.md) for related estimates. Here a circle about $x$ supplies three quantities together, its degree $a$, vector sum $Y$ and sum of centered squared radii $R$ over the neighbors. The relation between them can be used separately in every cell $(x,d)$. An important feature is that three label-dependent multipliers can vary without affecting the averaged bound. Another ingredient is a symmetric cap on squared distances to control the total radial variance. The proof below is independent of the earlier numerical tables.

## 1. Set-up and first moments

Write $C=141/400$. Suppose there is a counterexample and take one of least order $n$. Set $k=D(P)$, $u=1/n$, $\alpha=k/n\le C-u/3$. Translate and rescale to make $\mathbb E x=0$ and $\mathbb E |x|^2=1$. Points are uniformly sampled, independently unless specified. Put

$$
 f_x=|x|^2,\quad r_x=f_x-1,\quad t=\mathbb E r_x^2,\quad
 L^2=2\operatorname{tr}((\mathbb E xx^\top)^2)\in[1,2].
$$

Indeed the two eigenvalues of the covariance matrix are nonnegative and sum to one. For each positive distance label $d$ let $\lambda=d^2-2$ and use the averages

$$
 \langle b\rangle=\frac1n\sum_d b_d,\qquad [b]=\mathbb E_x\langle b_{x\cdot}\rangle .
$$

In a cell $(x,d)$, with $r=r_x$, define

$$
 a=\#\{y:|x-y|=d\},\qquad Y=\sum_{|x-y|=d}y,\qquad
 R=\sum_{|x-y|=d} r_y,\qquad m_d=\mathbb E_x a .
$$

For distinct $y,y'$ write $c_{yy'}$ for two minus the number of points equidistant from $y,y'$. All such witnesses lie on one perpendicular bisector, so $0\le c\le2$. Set $c_{yy}=0$ and $\Delta=\mathbb E c_{yy'}$. Counting ordered pairs of distinct neighbors in each cell gives $[a(a-1)]=2(1-u)-\Delta$. Since $[a]=1-u$ and $[1]=\alpha$,

$$
 [(a-3)^2]+\Delta=9\alpha-3+3u,\qquad
 H=[(a-m)^2]\le9C-3=\frac{69}{400}. \tag{1}
$$

In particular $3k\ge n-1$. Equality would give $a=3$ everywhere. Then $\mathbb E_y |x-y|^2=\langle ad^2\rangle=f_x+1$ is independent of $x$, putting all points on the unit circle about the origin. A positive-radius circle centered at a point of this unit circle meets it at most twice, contradicting $a=3$. Thus $k\ge n/3$ by integrality, and $(3C-1)n\ge1$ gives $n\ge18$.

We will use the identities

$$
\begin{aligned}
 [ar]&=0,& [ar^2]&=(1-u)t,& [a\lambda]&=2u,\\
 [ar\lambda]&=t,& [a\lambda^2]&=2L^2+2t-4u,& [rR]&=-ut,\\
 [r\lambda R]&=2ut-2|\mathbb E r_x x|^2\le 2ut .
\end{aligned} \tag{2}
$$

They follow by expanding the ordered independent endpoint average using $\lambda=r_x+r_y-2x\cdot y$ and removing the diagonal where $\lambda=-2$. For example $\mathbb E (x\cdot y)^2=L^2/2$ and $\mathbb E r_x r_y(x\cdot y)=|\mathbb E(r_x x)|^2$. At each fixed label we also have

$$
 \mathbb E_x r=0,\qquad \mathbb E_x(r^2-t)=0,\qquad \mathbb E_x(R-ar)=0 . \tag{3}
$$

The last identity exchanges the two endpoints of each ordered realization.

## 2. A symmetric truncation of the row identity

Deleting $j$ points loses at most $Cj$ labels when at least two points survive, by minimality. For $b\ge0$, delete the points with $f_x>b$. Every label with $d^2>4b$ vanishes. If one point survives and $b\ge1$, at least one label has $d^2\le4b$, since the mean squared distance over distinct ordered endpoints is $2/(1-u)\le4$. Thus at most $k-1\le C(n-1)$ labels exceed $4b$ in this case. When $b<1$ and only one survives, use $k\le C(n-1)+(C-1/3)$. With no survivors $k\le Cn$ suffices. Consequently

$$
 n^{-1}\#\{d:d^2>4b\}\le C\,\mathbb P(f_x>b)+(C-1/3)u\mathbf 1_{b<1}.
$$

Integrating this inequality first above $b=1$ gives

$$
 \langle(\lambda-2)_+^2\rangle\le16C\,\mathbb E(r_x)_+^2\le16Ct . \tag{4}
$$

For a fixed point $x$ take $w_{xd}=\min(d^2,9f_x/4)$. The inequality $|x-y|^2\le9 f_x/4+9 f_y/5$ follows by weighted Cauchy–Schwarz. Hence

$$
 \langle a w\rangle=1+f_x-\mathbb E_y(|x-y|^2-9f_x/4)_+\ge 1+f_x-9/5,\qquad
 \langle m w\rangle\le\langle m d^2\rangle=2.
$$

Integrating the tail estimate with weight $32b$ on $[0,9f_x/16]$ gives

$$
 \langle w^2\rangle\le16C\,\mathbb E_y\min(f_y,9 f_x/16)^2+16(C-1/3)u.
$$

Put $a_0=9/16$. For $f,g\ge0$,

$$
 f^2\min(g,a_0 f)^2+g^2\min(f,a_0 g)^2\le(1+a_0^4) f^2g^2 .
$$

For $fg>0$ divide by $f^2g^2$ and split $\min(1,a_0^2 q)+\min(1,a_0^2/q)$ at $q=a_0^2,a_0^{-2}$ where $q=f^2/g^2$. The maximum on the middle interval is at an endpoint by convexity. If $fg=0$ the estimate holds directly. Use this symmetry with $f=f_x,g=f_y$, noting $\mathbb E f_x^2=1+t$. Since $[f_x(a-m)w]\ge t-9/5$, Cauchy–Schwarz now yields

$$
 (t-9/5)_+^2\le H[f_x^2 w^2]\le H\big(8C(1+a_0^4)(1+t)^2+16(C-1/3)u(1+t)\big).
$$

If $t\ge19/2$, divide by $(1+t)^2$ and use (1) and $u\le1/18$. This would imply

$$
 \frac{121}{225}\le\frac{69}{400}\left(8C(1+(9/16)^4)+\frac{16(C-1/3)}{18(21/2)}\right)<0.536,
$$

which is impossible. We have proved $0\le t<19/2$.

## 3. Coupled scalar and vector energy

Choose real $j$, $G>1$ and $w\ge0$. Here $w$ is a scalar coefficient. Define

$$
 E=|Y|^2+wR^2+2j(a-3)R+G(a-3)^2,\qquad
 \Pi=\frac{t(1/2-j)^2+w^2t^2/2}{G-1}.
$$

We claim

$$
 [E]\le (1-3u)(1+wt)+G(9\alpha-3+3u)+\Pi . \tag{5}
$$

For any centered vector or scalar $h_y$, expansion by ordered target pairs gives

$$
 \left[\left|\sum_{|y-x|=d}h_y\right|^2\right]
 =(1-3u)\mathbb E |h_y|^2-\mathbb E c_{yy'} h_y\cdot h_{y'}.
$$

The equal-target terms contribute $(1-u)\mathbb E |h_y|^2$. Assigning two witnesses to every ordered distinct pair would add $-2u\mathbb E|h_y|^2$ by centering. The last term removes the missing witnesses. Apply the identity with $h_y=y$ and $h_y=r_y$. The same pair count gives $[aR]=-\mathbb E c_{yy'}(r_y+r_{y'})/2$ because the first two contributions vanish by centering. Since $[R]=0$, equation (1) shows that the excess above the first two terms on the right of (5) equals

$$
 -\mathbb E c_{yy'}\big(G+y\cdot y'+w r_y r_{y'}+j(r_y+r_{y'})\big).
$$

Use $-y\cdot y'\le 1+(r_y+r_{y'})/2$ and $c^2\le 2c$. Independence and centering make $r_y+r_{y'}$ orthogonal to $r_y r_{y'}$ in the mean square inner product. Hence the excess is at most

$$
 -(G-1)\Delta+\sqrt{2\Delta}\sqrt{2t(1/2-j)^2+w^2t^2}\le\Pi,
$$

where the last step completes the square in $\sqrt\Delta$. This proves (5). For $\sigma,\tau\ge0$ we also have

$$
 [(\sigma+\tau r^2)R^2/a]\le \sigma(1-u)t+\tau t^2 \tag{6}
$$

with $0/0=0$. Apply $R^2/a\le\sum_{|y-x|=d}r_y^2$ in each nonempty cell, then restore the nonnegative diagonal in the term with $\tau$.

## 4. Reduction to a polynomial on a single cell

In addition to the coefficients in (5) and (6), take $b_0,\ldots,b_5,B,h$ real, with $b_5\ge0$ and $h\le9G$. Take $s,\kappa\ge0$. Write

$$
 P(r,\lambda)=b_0+b_1r+b_2r^2+b_3\lambda+b_4 r\lambda+b_5\lambda^2.
$$

Let $V(d),U(d),\xi(d)$ be arbitrary functions of the label, with $U\le0$. Consider the following inequality for all $X,d\ge0$, $0\le z\le1$ and integers $a\ge0$. Set

$$
 r=X^2-1,\quad \lambda=d^2-2,\quad
 b=X-d+2dz,\quad y=2Xb-r+\lambda=(X-d)^2-1+4Xd z.
$$

Here $y$ denotes a scalar. Put $N=a^2 b^2$ for $a\ne1$ and $N=1+y$ for $a=1$. The test is

$$
\begin{aligned}
 &N+(wa^2+\sigma a+\tau ar^2)y^2+2j(a-3)ay+G(a-3)^2+\kappa(\lambda-2)_+^2\\
 &\qquad\ge h+V(d)r+U(d)(r^2-t)+aP(r,\lambda)
      +Bray-sr\lambda ay+\xi(d)a(y-r). \tag{7}
\end{aligned}
$$

To apply this to a nonempty cell, take $X=|x|$. Choose a unit vector in the direction of $x$ or any unit vector at the origin. Let $2z-1$ be the mean projection of the unit vectors $(y'-x)/d$ on that direction, over the neighbors $y'$. The corresponding component of $Y$ is $ab$. Expanding the squared length $|x-y'|^2$ gives $2x\cdot Y=a(r-\lambda)+R$, hence $R=ay$. We have $|Y|^2\ge N$, with equality for one neighbor. For $a=0$ the two sums vanish and any $z$ works.

Average (7). The three terms with label-dependent multipliers disappear by (3). Apply (2), (4), (5), (6) and $L^2\ge1$. The coefficient of $\alpha$ after rearranging is $h-9G\le0$. Replacing $\alpha$ by its upper bound gives the necessary condition

$$
\begin{aligned}
0\ge{}&
(h-9G)(C-u/3)+b_0(1-u)+b_2(1-u)t+2b_3u+b_4t+b_5(2+2t-4u)\\
&-But-2sut-(1-3u)(1+wt)+3G(1-u)-\Pi\\
&-\sigma(1-u)t-\tau t^2-16\kappa Ct. \tag{8}
\end{aligned}
$$

For fixed coefficients the right side is concave in $t$ and affine in $u$ separately. On a variance interval $[t_0,T]$ it is enough to verify strict positivity at the four corners with $u\in\{0,1/18\}$ and $t\in\{t_0,T\}$. Since $U\le0$, checking (7) at $T$ suffices throughout the interval.

## 5. Exact certification

The data in [coupled.txt](coupled.txt) and the verifier [check_coupled.cjs](check_coupled.cjs) are part of this proposed proof. Run `node check_coupled.cjs` in this directory with Node.js supporting BigInt. No packages are needed. The script checks interval coverage, all coefficient restrictions, the strict corner conditions for (8) and the continuous domain of (7). It uses exact integers for all sign decisions. The search for numerical coefficients plays no role in the verification.

The full JavaScript arithmetic was run in V8, supplying the same record text in memory. It covered the interval $[0,19/2]$ with **26 records** and inspected **185,976 boxes** to maximum depth **21**. The minimum right side of (8) at record corners, multiplied by $10^8$ and rounded down, was **471,214**. Thus (8) is impossible. Subject to the certificate verification and the deductions above, this contradicts the existence of a counterexample.

### Reading the coefficients

Divide the 79 integers of a record by $S=10^8$. The first 19 values in order are

$$
 t_0,T,G,w,\kappa,j,*,b_0,b_1,b_2,b_3,b_4,b_5,B,s,h,\sigma,\tau,*.
$$

The stars are unused positions. The next three blocks of 20 entries specify the values of three piecewise linear functions at the knots

$$
 \frac1{16}(0,10,16,20,22,24,26,28,30,31,32,33,34,36,40,48,64,96,160,320).
$$

Interpolate in $d$ and extend the final value as a constant for $d\ge20$. Put $p=\max(2,\lambda)$. Multiply the three functions respectively by $p^2,p^2,p$ to obtain $V,U,\xi$. The knots include $d=2$ where $(\lambda-2)_+$ changes form. In the polynomial arithmetic $K$ is the width between consecutive knots in sixteenths, or one in the last unbounded interval. The common scale of the coefficients of (7) is $K S^2$.

### Ordinary boxes

Move the terms in (7) to the left and write the result as

$$
 A a^2+F(y)a+D+\mathbf1_{a=1}4d^2z(1-z),
$$

where

$$
\begin{aligned}
 A&=G+b^2+wy^2+2jy,\\
 F(y)&=-6G-P(r,\lambda)+\xi r-(\xi+Br-sr\lambda+6j)y+(\sigma+\tau r^2)y^2,\\
 D&=9G-h+\kappa(\lambda-2)_+^2-Vr-U(r^2-T).
\end{aligned}
$$

The correction follows from $1+y-b^2=4d^2z(1-z)$. Expand the four coefficients over $(X,d,z)$ in a tensor Bernstein basis. The resulting polynomial at each coefficient has the form $A'a^2+B'a+D'+E'\mathbf1_{a=1}$. Require $A'\ge0$ and check $a=0,1$ directly. For integers $a\ge2$, test the quadratic at the nearest eligible integer to its vertex. The checker also uses direct monotonicity and discriminant shortcuts. A decreasing linear polynomial cannot pass.

### Large radii and labels

When $X,d$ are both large we use a second sufficient test to control the simultaneous growth of $a$, $X$ and $d$. Drop the nonnegative correction for $a=1$. Set

$$
 H_0=X^2 d^2,\qquad a=H_0 x,\qquad y=y_0+\rho,\qquad y_0=(X-d)^2-1.
$$

Relax $x$ and $\rho$ to arbitrary nonnegative reals, so this covers every required integer $a$ and every $z$. Since $2X b=r-\lambda+y$, multiplying by $Q=4X^2>0$ makes the full expression a polynomial in the two coordinate variables, $x$ and $\rho$. Expand in the Bernstein basis of the coordinate variables alone. Each coefficient has the form

$$
 A'x^2+B'x+D'+x(Lx+E)\rho+x(Q'x+F')\rho^2.
$$

First require $Q',F'\ge0$ and $A'x^2+B'x+D'\ge0$ on $x\ge0$. If $Lx+E\ge0$, this suffices. Otherwise the checker ensures $Q'x+F'>0$ for $x>0$ and checks

$$
 4(Q'x+F')(A'x^2+B'x+D')-x(Lx+E)^2\ge0.
$$

This is exactly the condition from minimizing in $\rho$ for $x>0$. The cubic can be checked on the whole nonnegative ray or just where $Lx+E\le0$. For $L>0,E<0$ substitute $x=(-E)v/(L(1+v))$. For $L<0,E>0$ substitute $x=(E+v)/(-L)$. In either case clear the positive denominator and test on $v\ge0$, using continuity at finite endpoints.

For a cubic $av^3+bv^2+cv+d$ with $a>0$ and $d\ge0$, nonnegative middle coefficients suffice. Otherwise put $u_0=b^2-3ac$. If $u_0\le0$ the cubic is nondecreasing. If $u_0>0$, the minimum at the larger critical point is nonnegative precisely when

$$
 2b^3-9abc+27a^2d\ge2u_0^{3/2}.
$$

This follows by evaluating at $(-b+\sqrt{u_0})/(3a)$. The test checks the sign and squares. Lower degrees use the quadratic test directly.

### Coverage and Bernstein arithmetic

The radius splits are $0,2,5,10,20$ and the label splits are the interpolation knots. Rectangles with one unbounded coordinate are included. The checker uses the large-coordinate test for boxes beginning at $X\ge5,d\ge4$ when $wG>j^2$. It also uses that test on the quadrant $X,d\ge20$, splitting along $X=d$ by the substitutions $(X,d)=(l+q-1,l)$ and $(l,l+q-1)$ for $l\ge20,q\ge1$.

For a coordinate on $[L,H]$ of polynomial degree at most $N$, the degree-$N$ Bernstein coefficients of the monomial of degree $j$ are the coefficients of

$$
 (L+Hv)^j(1+v)^{N-j}
$$

divided termwise by $\binom Ni$ in degree $i$. This follows by substitution of $(L+Hv)/(1+v)$ with $v\ge0$. On $[L,\infty)$ with $L>0$ substitute $L(1+v)$ instead and take $L^j\binom ji/\binom Ni$, clearing a common positive denominator in the Bernstein representation. The code computes both transformations with the extra positive factor $N!\,16^N$ so the entries are integers. Tensor products handle multiple coordinates.

These bases are nonnegative on the boxes. A coefficientwise proof therefore suffices. When it fails, bisect a coordinate by the de Casteljau midpoint recurrence with powers of two cleared, then test both children. The depth and count limits cause an error if a box is still unproved. No limiting or floating-point tolerance is used.
