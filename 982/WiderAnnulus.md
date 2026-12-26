# A wider annulus using eight consecutive positions

Let $P$ be a set of $n$ points in strictly convex position in the plane, with minimum separation $s>0$. Let $a,b$ be the minimum and maximum radii around any one center $O$. All terminating decimals are exact.

**Theorem.** At least $\lceil n/62\rceil$ pins determine at least $\lfloor n/2\rfloor$ distinct positive distances if $b^2-a^2\le\lambda s^2$ in any of the following ranges.

| Order | Allowed $\lambda$ |
| --- | --- |
| $n\ge22$ | $2$ |
| $n\ge50$ | $3$ |
| $n\ge120$ | $3.4$ |
| $n$ sufficiently large depending on $\lambda$ | Any fixed $\lambda<7/2$ |

The geometric argument here uses the computer-assisted [eight-position bound](Windows.md). For smaller width the [earlier annulus theorem](Annulus.md) gives more pins without convexity.

## Spacing and notation

Translate $O$ to the origin, scale $b$ to 1, and write $\sigma=s/b$ for the new minimum separation. We still use $a$ for the scaled inner radius. Then $a^2\ge1-\lambda\sigma^2$. By packing open disks of radius $\sigma/2$ into a disk of radius $1+\sigma/2$, we get $\sigma\le2/(\sqrt n-1)$. In all three numerical ranges this implies $a>0$.

Any two points separated by a smaller polar angle $\phi$ satisfy

$$
 \sigma^2\le(1-a)^2+\phi^2,\qquad
 1-a\le\lambda\sigma^2/(1+a).
$$

Thus, given an upper bound $S$ on $\sigma$ and a lower bound $a_0$ on $a$, put

$$
 d_*=\sqrt{1-(\lambda S/(1+a_0))^2}.
$$

Then $\phi\ge d_*\sigma$, and some angular gap is at most $2\pi/n$, so $\sigma\le2\pi/(nd_*)$. Starting with the packing bound and iterating gives the following constants. In each intermediate step one can use $a_0=\sqrt{1-\lambda S^2}$ and $\pi<22/7$. The final $d$ is rounded down from $d_*$ using the tabulated $a_0$.

| $\lambda$ | Successive upper bounds $S$ | Final $a_0$ | $d$ |
| --- | --- | --- | --- |
| $2$ | $.55,\ .39,\ .32,\ .305$ | $.90$ | $.94$ |
| $3$ | $.33,\ .151,\ .131$ | $.973$ | $.979$ |
| $3.4$ | $.201,\ .057,\ .054$ | $.995$ | $.995$ |

## Localization of each tie of size at least three

Take $p$ with three targets at a distance $t$ from it, and put $r=|p|$ and $u=\sigma/t$. Of three rays from $p$, two lie in the same closed half-plane bounded by $Op$. If their angle separation is $\delta$, their cosines relative to the inward ray differ by at least $1-\cos\delta$ since both angles may be taken in $[0,\pi]$. Subtracting the squared radii of those targets gives

$$
 \lambda\sigma^2\ge 2rt(1-\cos\delta)\ge r\sigma^2/t.
$$

In particular $t\ge r/\lambda$. In every row of the table $a_0^2(1+\lambda^{-2})>1$, so $r^2+t^2>1$ and all three rays make signed angles strictly between $-\pi/2$ and $\pi/2$ with the inward ray.

Let $q$ be the middle target in this signed order and $\theta$ the absolute value of its signed angle. One of the other two rays has absolute angle at least $\theta+\delta_0$, where $\delta_0=2\arcsin(u/2)$ by separation. Comparing squared radii with $q$ gives

$$
 \lambda\sigma^2\ge 2rt\{\cos\theta-\cos(\theta+\delta_0)\}.
$$

Write $g=(r^2-|q|^2)/\sigma^2$, so $|g|\le\lambda$ and $2rt\cos\theta=t^2+g\sigma^2$. Substitution gives

$$
 \lambda\ge (1+gu^2)/2+
 \frac{2r\sin\theta}{\sigma}\sqrt{1-u^2/4}.
$$

The components of $p+q$ parallel and perpendicular to $q-p$ have magnitudes $|g|\sigma^2/t$ and $2r\sin\theta$. Hence

$$
 \frac{|p+q|^2}{\sigma^2}\le
 B(u)=\lambda^2u^2+\frac{(\lambda-1/2+\lambda u^2/2)^2}{1-u^2/4}.
$$

We can take $\lambda\ge2$ throughout by enlarging smaller values. Then $B$ is increasing on $[0,2)$. Start with $u\le\lambda S/a_0\le u_1$. From $t^2=2r^2+2|q|^2-|p+q|^2$ we can improve the bound to $u\le S/\sqrt{4a_0^2-B_1 S^2}\le u_2$ when $B(u_1)\le B_1$. The last column bounds $B(u_2)$.

| $\lambda$ | $u_1$ | $B_1$ | $u_2$ | $B_2$ |
| --- | --- | --- | --- | --- |
| $2$ | $.68$ | $6.5$ | $.19$ | $2.55$ |
| $3$ | $.405$ | $9.5$ | $.07$ | $6.4$ |
| $3.4$ | $.185$ | $9.5$ | $.028$ | $8.45$ |

Every target $z$ at distance at least $t$ from $p$ now satisfies

$$
 |p+z|^2\le |p+q|^2+2(1-a^2)\le (B_2+2\lambda)\sigma^2 .
$$

In all three rows $4dS<\pi/2$ and direct substitution gives

$$
 \sqrt{B_2+2\lambda}<4d a_0(1-(4dS)^2/6).
$$

Since $\sin x\ge x-x^3/6$ for $x\ge0$, the disk about $-p$ just obtained has radius less than $r\sin(4d\sigma)$. The directions of all those targets are within $4d\sigma$ of the antipodal ray of $p$. The resulting open angular interval has length $8d\sigma$ and contains at most eight points by the separation bound.

## Applying the count

If $O$ is interior to the hull, the angular and boundary orders coincide. The short interval just found avoids the pin itself. Apply [the eight-position theorem](Windows.md) at the nearest distance of multiplicity at least three in each row that has one.

If $O$ is outside or on the boundary, all directions fit in a closed semicircle. For a pin to have a triple at all it needs a target at angular separation greater than $\pi-4d\sigma$. Thus it lies within $4d\sigma$ of one end of the semicircle. Each end can contain at most four such pins. Every other pin has all multiplicities at most two, which is enough since $n-8\ge\lceil n/62\rceil$ for $n\ge22$.

Finally fix $2\le\lambda<7/2$ and let $n$ grow. Packing gives $\sigma\to0$ uniformly. Use $S=2/(\sqrt n-1)$ and $a_0=\sqrt{1-\lambda S^2}$. Then $d=d_*\to1$, $u_1=\lambda S/a_0\to0$, and we may simply take $B_2=B(u_1)$. The left side of the last strict comparison tends to $\sqrt{(\lambda-1/2)^2+2\lambda}=\lambda+1/2<4$, and the right side tends to 4. All the other strict comparisons used to localize the triple also hold eventually. This proves the last row of the theorem.
