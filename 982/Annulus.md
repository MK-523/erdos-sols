# An annulus criterion for Erdős problem 982

**Theorem.** Let $P$ consist of $n\ge 22$ distinct points in the Euclidean plane. Write $s$ for the minimum pairwise distance. Suppose that, about some center, the minimum and maximum radii $a,b$ satisfy

$$
b^2-a^2\le \frac65s^2.
$$

Then at least $\lceil n/2\rceil$ points of $P$ each determine at least $\lfloor n/2\rfloor$ distinct positive distances to other points of $P$. For odd $n$, at least $\lceil 2n/3\rceil$ points meet the target. No convexity assumption is needed.

The proof has two parts. First, at a point with too few distinct distances, the farthest distance must occur at least three times. All farthest targets then lie among four consecutive points in angular order. Second, the farthest targets occur in angular order as the exceptional pins traverse the annulus. Each exceptional pin uses at least two gaps between consecutive directions.

## 1. Spacing in polar coordinates

Translate the center to the origin. Put $w=b^2-a^2$, $\lambda=6/5$ and $\sigma=s/b$. All terminating decimals below denote exact rationals.

Disjoint open disks of radius $s/2$ about the points fit in the disk of radius $b+s/2$. Hence $\sigma\le 2/(\sqrt{22}-1)<0.55$, giving $a>0.79b$ by $w\le\lambda s^2$. Some two polar directions differ by at most $\pi/11<2/7$. The cosine rule gives

$$
s^2\le (b-a)^2+4b^2/49,
\qquad
\sigma^2\left(1-\left(\frac{\lambda\sigma}{1+a/b}\right)^2\right)\le 4/49.
$$

In the parenthesis first use $\sigma<0.55$ and $a/b>0.79$. This gives $\sigma<0.31$, hence $a/b>0.94$. Substituting these two bounds once more gives

$$
\sigma<0.30,\qquad a>0.94b.
$$

For any two points with smaller angular separation $\theta\in[0,\pi]$, we have $s^2\le(b-a)^2+b^2\theta^2$. Since $(b-a)/s\le\lambda\sigma/(1+a/b)<0.19$, every such separation is at least $0.98\sigma$.

## 2. A triple forces a short arc

Fix $p\in P$ and suppose at least three targets lie at the same distance $t>0$ from $p$. Put $r=|p|$. We show that **all targets at distance at least $t$ lie in an angular interval containing at most four points of $P$**. Angles of that interval are measured at the origin.

Two of the three rays from $p$ lie in the same closed half-plane cut out by the line through $p$ and the origin. Let their angles from the inward ray be $\alpha,\alpha+\delta\in[0,\pi]$. The identity for a difference of cosines gives

$$
\cos\alpha-\cos(\alpha+\delta)
=2\sin(\alpha+\delta/2)\sin(\delta/2)
\ge 1-\cos\delta.
$$

Thus the difference in their squared radii about the origin yields

$$
w\ge 2rt(1-\cos\delta)\ge rs^2/t.
$$

In particular $t\ge r/\lambda$, so $u=s/t<0.39$ and $r^2+t^2>b^2$. The latter inequality places all three directions strictly inside the inward semicircle at $p$.

Choose the middle of these three rays and let $q$ be its target. Define

$$
A=p+q,\quad e=(q-p)/t,\quad
g=\frac{r^2-|q|^2}{s^2},\quad
H=|A-(A\cdot e)e|,\quad
\beta=\frac{1+gu^2}{2}.
$$

Here $|g|\le\lambda$ and $A\cdot e=-gs^2/t$. The two other targets lie on opposite sides of the line $pq$. Choose one of them, $x$, so that the components of $A$ and $x-q$ perpendicular to $e$ have nonnegative inner product. Writing $d=|x-q|$, the equality $|x-p|=|q-p|$ gives $e\cdot(x-q)=-d^2/(2t)$. Consequently

$$
\begin{aligned}
|x|^2-|q|^2
&= A\cdot(x-q)+d^2/2\\
&=\beta d^2+H d\sqrt{1-d^2/(4t^2)}.
\end{aligned}
$$

Since $\beta>0.40$, this implies $s\le d\le\sqrt3\,s<\sqrt2\,t$. The function $v\mapsto v\sqrt{1-v^2/(4t^2)}$ is increasing up to $\sqrt2\,t$. Replacing $d$ by $s$ on the right gives

$$
\lambda\ge\beta+(H/s)\sqrt{1-u^2/4},
\qquad
\frac{|A|^2}{s^2}\le \lambda^2u^2+
\frac{(\lambda-\beta)^2}{1-u^2/4}.
\tag{1}
$$

First use $u<0.39$ and $\beta>0.40$ in (1) to obtain $|A|^2<0.90s^2$. Now

$$
t^2=2r^2+2|q|^2-|A|^2>4a^2-0.90s^2
$$

gives $u<0.17$, hence $\beta>0.48$. Using (1) a second time gives $|A|^2<0.57s^2$.

Every $z\in P$ satisfying $|p-z|\ge t$ therefore satisfies

$$
|p+z|^2\le |p+q|^2+2w<(0.57+2\lambda)s^2<(1.73s)^2.
$$

These points lie in the disk centered at $-p$ of radius $1.73s<r$. Their directions at the origin lie inside an open semicircle. Consider the interval between the extreme such directions in that semicircle. If it contained five points of $P$, including its endpoints, the angular width would be at least $3.92\sigma$. The endpoint distance would be at least

$$
2a\sin(1.96\sigma)
> 2(0.94)(1.96)(1-0.60^2/6)s
> 3.46s,
$$

by $\sin v\ge v-v^3/6$ for $v\ge0$. This exceeds the disk diameter, a contradiction.

## 3. Farthest distances at exceptional pins

Call a point $p$ exceptional if its number $D_p$ of distinct positive distances is less than $\lfloor n/2\rfloor$. Such a point has a distance class of size at least three, since $n-1$ targets in classes of size at most two require $\lceil(n-1)/2\rceil=\lfloor n/2\rfloor$ distances.

There can be only one class of size at least three, by applying Section 2 to the smaller of any two such distances. If any target were farther than the large class, that class would have size exactly three and there would be just one farther target. These two classes account for four targets. All others have size at most two, forcing $n-1\le 2D_p$, a contradiction. Thus the large class is the farthest class. Its targets are contained in an interval of at most four consecutive polar directions.

## 4. Ordering the farthest targets

We now count using only angular order. For an exceptional pin $p$ choose a real lift $\theta$ of its polar angle. For each farthest target $z$, lift the angle of $-z$ to $\alpha$ with $|\alpha-\theta|<0.60$. This is possible by $|p+z|<1.73s$ and

$$
 1.73s/r < 1.73\cdot 0.30/0.94 < \sin(0.60).
$$

For two exceptional pins with lifts $\theta<\theta'$ and any corresponding farthest targets $z,z'$, we claim $\alpha\le\alpha'$. If $\alpha>\alpha'$, then

$$
 0<(\theta'-\theta)+(\alpha-\alpha')<1.20.
$$

The vectors $p'-p$ and $z'-z=(-z)-(-z')$ are each chords traversed in the direction of increasing angle over an interval of width less than $\pi$. The direction of each chord differs from the positive tangent at its angular midpoint by less than $0.20$ radians. Indeed the tangent component is positive and the absolute radial component is at most $b-a<0.19s$, whereas the chord length is at least $s$ and $\sin(0.20)>0.19$. The angular midpoints differ by less than $0.60$. Thus the angle between these two vectors is less than $1.00<\pi/2$, so their dot product is positive.

But adding $|p-z|^2\ge |p-z'|^2$ and $|p'-z'|^2\ge |p'-z|^2$ gives $(p'-p)\cdot(z'-z)\le0$. This contradiction proves the claim.

Place the angles of $-P$ in increasing order on the real line, repeated with period $2\pi$. Each exceptional pin occupies an interval from its first to its last farthest angle in this list. These intervals have disjoint interiors even across the cut, by applying the claim to consecutive pins including the first one lifted by $2\pi$. Each uses at least two gaps. There are $n$ gaps per period, so at most $\lfloor n/2\rfloor$ pins are exceptional.

For odd $n$ an exceptional pin needs at least four farthest targets. A single triple and all remaining multiplicities at most two would give $2D_p\ge n-2$ and hence $D_p\ge\lfloor n/2\rfloor$. Thus in odd order each interval uses at least three gaps and at most $\lfloor n/3\rfloor$ pins are exceptional. $\square$

## Scope and references

This is a partial result for [Erdős problem 982](https://www.erdosproblems.com/982). It leaves configurations violating the annulus condition untreated. The argument is a written proof, with no claim of formal verification or priority.

The [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean) includes a previously verified near-circle result for every pin. For annular radii $a=R(1-\varepsilon)$ and $b=R(1+\varepsilon)$ its sufficient condition is $2(b/a)(b^2-a^2)<s^2$. The present theorem allows greater squared radial width and guarantees a positive fraction of pins for $n\ge22$.
