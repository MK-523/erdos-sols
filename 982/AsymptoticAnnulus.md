# An asymptotic annulus bound from convexity

Let $P$ be the vertices of a strictly convex planar $n$-gon. Write $s$ for the minimum separation of its vertices, and $a,b$ for the smallest and largest radii about a common center $O$.

**Theorem.** Fix $0\le\lambda<5$. For all sufficiently large $n$ depending only on $\lambda$, if

$$
 b^2-a^2\le\lambda s^2,
$$

then at least $\lceil n/62\rceil$ vertices each determine at least $\lfloor n/2\rfloor$ distinct distances.

The count of pins uses the computer-assisted [eight-position theorem](Windows.md). The geometric part below improves the asymptotic range of [the earlier argument](WiderAnnulus.md) by using convexity at three consecutive targets. It gives a bound for other interval lengths as well.

## Geometric statement

Fix an integer $w\ge7$ and $0\le\lambda<w-4$. For all sufficiently large $n$ under the annulus hypothesis, the following holds if $O$ is interior to the polygon. Whenever three or more targets are at the same distance $t$ from a pin $p$, **all** targets at distances at least $t$ from $p$ lie in at most $w-1$ consecutive positions of the boundary list starting after $p$. The interval counts every intervening vertex, including any at distances below $t$.

We may enlarge $\lambda$ to at least $2$ for this proof. Translate $O$ to the origin and divide lengths by $b$. Write $\sigma=s/b$ for the scaled separation, and use $p,z,t$ for points and distances after scaling. Then

$$
 1-\lambda\sigma^2\le |z|^2\le 1,\qquad
 c_z=\frac{1-|z|^2}{\sigma^2}\in[0,\lambda].
$$

The disk packing bound $\sigma\le2/(\sqrt n-1)$ gives $\sigma\to0$ uniformly as $n\to\infty$. All error estimates below are uniform for fixed $\lambda$.

### Localization near the antipodal direction

We first show that every target at distance at least $t$ has direction within $O(\sigma)$ of the antipodal direction of $p$. This step does not require that the origin be interior.

Put $r=|p|$. Among three rays from $p$ to tied targets, two lie in one closed half-plane bounded by the line through $p$ and the origin. Write their angles from the inward ray on this side as $\alpha$ and $\alpha+\delta$ in $[0,\pi]$. Their cosines differ by at least $1-\cos\delta$, since

$$
 2\sin(\delta/2)\sin(\alpha+\delta/2)\ge 2\sin^2(\delta/2).
$$

The two targets are separated by at least $\sigma$, so comparing their squared radii gives

$$
 \lambda\sigma^2\ge 2rt(1-\cos\delta)\ge r\sigma^2/t.
$$

In particular $t\ge r/\lambda$. Hence $r^2+t^2>1$ for sufficiently large $n$, and all three rays are within $90^\circ$ of the inward ray.

Take the middle target $q$ in their signed angular order and write $\theta$ for the absolute value of its angle. One extreme ray has absolute angle at least $\theta+\sigma/t$, since a chord of length at least $\sigma$ on a circle of radius $t$ subtends at least $\sigma/t$ radians. Sine is increasing on $[0,\pi/2]$, so comparing those squared radii gives

$$
 \lambda\sigma^2\ge 2rt\big(\cos\theta-\cos(\theta+\sigma/t)\big)
 \ge 2r\sigma\sin\theta.
$$

The components of $p+q$ perpendicular and parallel to $q-p$ have magnitudes $2r\sin\theta$ and $\big||q|^2-|p|^2\big|/t$, respectively. Thus $|p+q|=O(\sigma)$. For any $z$ at distance at least $t$ the parallelogram identity gives

$$
 |p+z|^2\le |p+q|^2+2\lambda\sigma^2.
$$

This proves the localization since the radii tend uniformly to $1$.

Any two directions have smaller angular separation at least $(1-o(1))\sigma$. Indeed the difference of the radii is $O(\sigma^2)$, and for angular separation $\phi$ the squared distance is at most the squared radial difference plus $\phi^2$.

### Limiting coordinates

Suppose there were counterexamples to the geometric statement with $n\to\infty$. The origin is interior, so angular order agrees with counterclockwise boundary order. The short angular interval just obtained avoids $p$. Take the whole block from the first to the last target at distance at least $t$ in this interval. Its size $m$ is at least $w$ but uniformly bounded by the angular separation estimate. Pass to a subsequence with $m$ fixed, and choose three tied targets whose positions in the block are fixed.

Rotate to put $p=(r,0)$. Write each direction of the block as $\pi+\sigma x_j$ in increasing order for $0\le j<m$. After passing to a subsequence, all $x_j$, all $c_j=c_{z_j}$ and $c_p$ converge. We use the same letters for their limits. In particular $x_{j+1}-x_j\ge1$. The distance expansion before taking limits is

$$
 |p-z_j|^2=4-\sigma^2\big(2c_p+2c_j+x_j^2\big)+O(\sigma^4).
$$

Consequently $(4-t^2)/\sigma^2-2c_p$ converges to a number $R^2\ge0$. In the limit we have

$$
 x_j^2+2c_j=R^2\quad\text{for the three tied positions},\qquad
 x_j^2+2c_j\le R^2\quad\text{for both block endpoints}.
$$

In particular $-R\le x_0<\cdots<x_{m-1}\le R$, and $R\ge(w-1)/2$. No distance comparison has been assumed for any intervening position other than the three tied ones.

The divided differences of the data $x_j^2+c_j$ with respect to $x_j$ are nondecreasing on consecutive intervals. To see the sign and the factor, for $z=(z^{(1)},z^{(2)})$ apply the affine change of coordinates

$$
 X=-z^{(2)}/\sigma,\qquad Y=2(1+z^{(1)})/\sigma^2.
$$

Its linear part has determinant $2/\sigma^3>0$, hence preserves the positive orientation of each ordered triple of vertices in the block. At position $j$ we have $z_j=-\sqrt{1-c_j\sigma^2}\,(\cos(\sigma x_j),\sin(\sigma x_j))$, so

$$
 X_j\longrightarrow x_j,\qquad Y_j\longrightarrow x_j^2+c_j.
$$

The limiting determinants are nonnegative. The strict order of the $x_j$ now gives the stated divided difference inequality. In particular the coefficient of $c_j$ here is $1$, whereas the distance expansion uses $2$.

### The last three positions

Two of the three tied coordinates have the same weak sign. Reversing and negating the $x_j$ if necessary, write them as $0\le u<u+h$ with $h\ge1$. Denote the radial deficit at $u$ by $c_u$. Then

$$
 u\le R-1,\qquad \lambda\ge c_u=(R^2-u^2)/2\ge R-1/2.
$$

It follows that $R\le\lambda+1/2<w-7/2$. Also $u>R-2$, since otherwise $c_u\ge2R-2\ge w-3>\lambda$. Thus $u,u+h$ are the last two positions. Write $x$ for the position just before them. We have

$$
 w-3-R\le x\le R-2.
$$

At each tied coordinate $v$ the limiting ordinate $v^2+c_v$ is $(R^2+v^2)/2$. Hence the slope from $u$ to $u+h$ equals $u+h/2$. The preceding slope is no larger, giving

$$
 \begin{aligned}
 c_x&\ge (R^2-u^2)/2+(u-x)(x-h/2)\\
    &\ge (R-x)(R+2x-u)/2\\
    &\ge (R-x)(2x+1)/2 .
 \end{aligned}
$$

The second line uses $h\le R-u$ and the last uses $u\le R-1$.

The final expression is concave in $x$. At $x=R-2$ it is $2R-3\ge w-4$. At $x=w-3-R$ it is

$$
 (2R-w+3)(w-5/2-R).
$$

This is concave in $R$ and equals $w-4$ at both endpoints of $[(w-1)/2,w-7/2]$. We conclude that $c_x\ge w-4>\lambda$, a contradiction. This proves the geometric statement.

## Counting good pins

Take $w=9$. For an interior origin the geometric statement applies in each row at its nearest distance occurring at least three times, whenever there is one. By the [eight-position theorem](Windows.md), at least $\lceil n/62\rceil$ pins determine at least $\lfloor n/2\rfloor$ distances each.

If the origin is outside or on the hull, the directions fit in a closed semicircle. By localization, a pin with a triple must be within $O(\sigma)$ of one of its ends. By angular separation this accounts for only $O(1)$ pins. Every other pin has multiplicities at most two, giving at least $\lceil(n-1)/2\rceil=\lfloor n/2\rfloor$ distances. This suffices for all sufficiently large $n$ and proves the theorem.

## A restriction at width nine

The geometric statement with $w=10$ gives width at most nine for fixed $\lambda<6$ and sufficiently large $n$. More precisely, consider **any** block whose two endpoints are at distance at least $t$ and which contains three targets tied at $t$. For a block of length nine in this range the middle five positions are strictly farther than $t$.

Indeed otherwise take a sequence as above, fixing the offending position. In the limit $R\ge4$. Each of the middle five coordinates has $|x_j|\le R-2$, giving

$$
 x_j^2+2c_j\le (R-2)^2+2\lambda<R^2.
$$

This contradicts its distance being at most $t$. For a block of length eight the same argument shows that the middle two positions are strictly farther, using $R\ge7/2$ and $(R-3)^2+2\lambda<R^2$.

In the encoding of [the eight-position theorem](Windows.md), an excess word of length nine at $\lambda<6$ must therefore contain the middle five positions and at least three other positions tied at the cutoff. Since its occupied count is odd it has nine occupied positions, hence four ranks. All its entries are positive, the middle five exceed $1$, and at least three of the outer four equal $1$. This restriction alone does not extend the count to every $\lambda<6$.

This is an asymptotic argument. It gives no explicit threshold for $n$ and leaves the unrestricted polygon problem open.
