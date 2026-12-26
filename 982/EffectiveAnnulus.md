# An explicit constant for the growing annulus argument

This note makes the estimates in [GrowingAnnulus.md](GrowingAnnulus.md) effective. Use its notation and numbered equations. All powers of ten below are deliberately conservative. The proof is a proposed written argument.

**Proposition.** Suppose a strictly convex $n$-gon has minimum separation $s$ and all its vertices have radii in $[a,b]$ about some center, with $0\le a\le b$. Put

$$
 L=\max(1,(b^2-a^2)/s^2).
$$

If $n\ge10^{100}L$, at least $\lceil n/128\rceil$ vertices each determine at least $\lfloor n/2\rfloor$ distinct positive distances.

## 1. Bounds for individual reflections

Assume instead $g<n/128$. Put $B$ equal to the set of bad vertices. As in the main argument, rescale the outer radius to one. Then $\sigma=s/b\le 2\pi/n$ by perimeter, every radius is in $[1-L\sigma^2,1]$, and the angular separation is at least $.99\sigma$ by projection onto the unit circle. The minimum angular separation $\tau$ in $B$ is at most $2\pi/|B|<7/n$. In particular

$$
 L\sigma,\ L\tau\le 7\cdot10^{-100}.
$$

If $z,u$ tie in distance at $p$, let $\Delta$ be their angular separation and $\Sigma$ the distance of $\theta_z+\theta_u-2\theta_p$ to $2\pi\mathbb Z$. Projection of both endpoints changes any squared distance by at most $8L\sigma^2$. The two projected squared distances differ by $4\sin(\Delta/2)\sin(\Sigma/2)$ in absolute value. Consequently

$$
 \Delta\Sigma\le 4\pi^2L\sigma^2<40L\sigma^2,\qquad \Sigma<41L\sigma .
$$

In a triple choose two targets on the same side of the pin. Their absolute angles from the pin sum to within $41L\sigma$ of zero or $2\pi$. The former is impossible. At these small angles the unit chord length has derivative at least $.99$, and the two projection errors together are at most $4L\sigma^2$ in length. Hence both are within $41L\sigma$ of the antipode.

Their squared distance to the pin is at least $4-1700L^2\sigma^2$. At any target at least that far, projection gives $4\sin^2(w/2)\le1708L^2\sigma^2$, where $w$ is absolute offset from the antipode. Thus $w\le100L\sigma$. This proves localization with $K=100$. As there are fewer than $300L$ targets in this arc, each bad pin has $s_p\le E_p\le300L$. The origin is interior, since otherwise at most $300L$ pins could be bad by the semicircle argument.

At any bad pin the involution $J_p$ of the main proof misses fewer than $1000L$ vertices. Exclude also the two arcs of radius $10^{24}L\sigma$ about the pin direction and its antipode. They contain at most $5\cdot10^{24}L$ vertices. On the remaining domain $\Delta+\Sigma\ge2\cdot10^{24}L\sigma$, so $\Sigma<10^{-21}\sigma$. Hence (2) has displacement error at most $10^{-20}\sigma$ outside at most $10^{26}L$ vertices, including vertices where the composition is undefined. The inverse has the same bounds.

## 2. Selection of pairs

Every arc of length at most $10^{-6}$ contains fewer than $2\cdot10^{-5}n$ bad vertices. Otherwise let $p,q$ be the extreme bad vertices in such an arc, with angular spread $r$. We have

$$
 (2\cdot10^{-5}n-1)\tau\le r\le10^{-6}.
$$

Iterate the restricted composition in (2) for $10^5$ steps. By injectivity at most $10^{31}L$ starting points fail. The images of the surviving starts at steps zero through $10^5$ occupy disjoint arcs of length at most $r+2\cdot10^{-15}\sigma$ with centers displaced by multiples of $2r$. The total advance is at most $.2$ radians before errors. This requires more than $n$ vertices.

Apply (2) with the pair realizing $\tau$. At least $n-2g-10^{26}L$ bad starts have a valid image in $B$. Their next gap in $B$ is within $10^{-20}\sigma$ of $\tau$ or $2\tau$, by separation. Choose $D=1$ if at least $10^{-3}n$ starts have the first type, and $D=2$ otherwise. Either way at least $10^{-3}n$ consecutive pairs in $B$ have gap within $10^{-20}\sigma$ of $D\tau$.

Keep pairs with both singleton counts at most $10^4S/n$. This loses at most $2\cdot10^{-4}n$ pairs. Choose five remaining pairs with initial directions separated modulo $\pi$ by at least $10^{-7}$. Indeed the first four choices exclude at most eight arcs each containing fewer than $2\cdot10^{-5}n$ bad starts.

## 3. Effective comparison of three displacements

Take $\epsilon=10^{-8}$. A pair is eligible at a target if its initial direction is at distance at least $2\epsilon$ modulo $\pi$ from the target. At least three pairs are eligible at every vertex. For any eligible pair the second reflection, when reached, is at least $\epsilon$ away from both poles by the $41L\sigma$ angular error and the pair spacing. Thus at most $10^5 S/n$ vertices fail to have every eligible composition defined, by the singleton count on these ten pins. Each eligible individual reflection has angular error at most $10^{10}L\tau^2$ and also at most $10^{10}L\sigma^2$, by the product bound since $\Delta+\Sigma\ge2\epsilon$. Consequently each defined eligible displacement differs from $2D\tau$ by less than $10^{-18}\sigma$. This makes the common image unique and the resulting map injective.

Here are error bounds for the radial estimate. In (1) the remainder is at most $10L^2\tau^4$ using $c_z\le2L$ and the square root expansion, or the identity $2r_p r_z=r_p^2+r_z^2-(r_p-r_z)^2$. On an eligible reflection the angle $\delta$ has $|\sin\delta|\ge10^{-9}$. Its error $e$ satisfies

$$
 |2e\sin\delta-\tau^2(c_z-c_u)(1-\cos\delta)|
 \le e^2+4L\tau^2|e|+20L^2\tau^4
 \le10^{21}L^2\tau^4.
$$

Thus the leading tangent term for $e$ has error at most $10^{31}L^2\tau^4$. The input angle of the second reflection is within $4\tau$ of $-\delta$. Over this change the derivative of $\tan(t/2)$ has magnitude at most $10^{18}$, since the first angle is at least $2\epsilon$ from both poles modulo $\pi$. Using $|c_u-c_{z'}|\le2L$, the error in (4) is at most

$$
 2\cdot10^{31}L^2\tau^4+10^{19} L\tau^3 .
$$

After subtraction and multiplication by $2/\tau^2$ the error in each coordinate of (5) is at most $10^{-78}$, by $L\tau\le7\cdot10^{-100}$.

Choose two bad targets with all pairs eligible and defined, with angular separation at least $10^{-7}$. This is possible by the arc count in Section 2 and $S/n\le300L$. For any three of the five pairs use their actual pin angles $\alpha_1,\alpha_2,\alpha_3$ and denote the two target angles by $\phi,\psi$. The determinant of the two vectors $v$ in (5) has absolute value at least

$$
 \left|\sin\frac{\phi-\psi}{2}\right|
 \prod_{1\le i<j\le3}\left|\sin\frac{\alpha_i-\alpha_j}{2}\right|
 \ge10^{-32}.
$$

Indeed subtracting the tangent functions gives the displayed product divided in absolute value by six cosine factors of magnitude at most one. All entries have magnitude at most $10^{10}$. Subtract (5) at the two targets and use the inverse matrix. At both targets the radial differences have magnitude at most $4\cdot10^{-36}$. It follows that $|V|_\infty<10^{-25}$. Since $|t_2-t_1|\ge10^{-8}$ for every eligible target, the general bound is

$$
 |c_{z'}-c_z|<10^{-16}.
$$

The same argument applies to all triples of observer pairs. Taking into account both the domain and the range, at most $2\cdot10^5 S/n$ vertices lack one of the neighbors (3), with angular error at most $10^{-18}\sigma$ and radial coefficient error at most $10^{-16}$.

## 4. From irregular vertices to the bounded block

For an adjacent regular pair, the slope estimate in Section 4 of the main proof now satisfies $|m|<2.1\tau$. In fact $|r_{x^+}-r_x|\le10^{-16}\tau^2$, and $1.99\tau\le\delta\le4.01\tau$, so the two terms bounding $|m|$ are $\tan(\delta/2)$ and $10^{-16}\tau^2/(r_{x^+}\sin\delta)$. This proves (6). The factor 4.1 in (7) follows from $\cos u-\cos v\ge.499(v^2-u^2)$ on $0\le u<v\le100L\sigma$ and all radii exceeding $.999$.

Use the charging method of Section 4 there. Regular pairs account for at most $19n$ charges, as each is charged to a target within $9\tau$ of a bad pin's antipodal direction. A pair spanning an irregular vertex has angular separation at most $\sqrt{4.1L}\,\sigma<3\sqrt L\,\sigma$ by (7). At most $8\sqrt L$ vertices lie within this angular distance of any fixed irregular vertex. There are at most $64L$ candidate pairs there, each charged by at most one pin. Consequently

$$
 S\le19n+64L\cdot2\cdot10^5 S/n,\qquad S\le20n.
$$

There are at most $4\cdot10^6$ irregular vertices. Localized arcs containing them cost at most $300L\cdot4\cdot10^6$ bad pins. At all remaining bad pins the proof of Section 5 there confines every triple and all farther targets to offsets at most $18\tau$.

Discard at most $49g$ pins with a good vertex within $24\tau$ of the antipodal direction. For the minimum-gap translation discard pins whose arcs of radius $18\tau$ contain an exception for either direction in (2), or a type 1 start if $D=2$. This costs at most

$$
 37(2\cdot10^{26}L+10^{-3}n)
$$

pins. More than $n/2$ bad pins remain because

$$
 n-50g-300L\cdot4\cdot10^6-37(2\cdot10^{26}L+10^{-3}n)>n/2.
$$

## 5. Stability of the last comparison

If a remaining bad pin has fewer than three farthest targets, take the block associated with one of its triples as in the main argument. It has at least four and at most 37 positions. Write $x_j$ for the signed offsets divided by $\tau$, so $|x_j|\le18$. All positions are bad and each scaled gap is within $10^{-18}$ of 1 or 2.

A change from the smaller to the larger gap is impossible. The minimum-gap translation from the first of the three positions would land more than $.99\tau$ inside the second gap. The inverse excludes the other change. Hence all gaps have one nominal size $e\in\{1,2\}$ and $e=2$ if $D=2$. The neighbor (3) agrees with the position two steps ahead when $e=D$, or one step ahead if $e=2,D=1$, whenever that position belongs to the block. Their angular difference is less than $10^{-16}\tau$ and both vertices are bad by the margin to $24\tau$. Thus

$$
 |c_{j+2}-c_j|\le 2\cdot10^{-16}.
$$

Replace the scaled angles by the exact grid $\bar x_j=x_0+je$ and the deficits relative to $c_0$ by $\bar b_j=0$ at even indices and $\bar b_j=c_1-c_0$ at odd ones. The angle errors are below $10^{-15}$ and the deficit errors below $10^{-14}$. Also $|\bar b_j|\le10$ by (6), since $2\cdot2.1\cdot2.01<10$.

In the orientation-preserving coordinates of Section 5 of the main proof the transformed points differ from $(\bar x_j,\bar x_j^2+\bar b_j)$ by at most $10^{-12}$ in each coordinate. In detail, before the grid replacement the two coordinates are

$$
 r_j\sin(\tau x_j)/\tau,\qquad
 \frac{2c_j}{1+r_j}+\frac{2r_j(1-\cos(\tau x_j))}{\tau^2}-c_0 .
$$

Their errors from $x_j,x_j^2+c_j-c_0$ are below $10^{-50}$ using $1-r_j\le2L\tau^2$, $c_j\le2L$, and the cubic and quartic Taylor bounds for sine and cosine. For any consecutive triple the two-by-two orientation determinant changes by less than $10^{-8}$ upon grid replacement, by expansion since grid coordinates have magnitude at most 400.

The grid determinant at an interior position $j$ is $2e(e^2+\bar b_{j-1}-\bar b_j)$. Both parities occur in the interior, so $|\bar b_1|\le e^2+10^{-8}$. By (1) and the same Taylor bounds,

$$
 \left|\frac{4-2\tau^2(c_p+c_0)-|p-z_j|^2}{\tau^2}
          -(\bar x_j^2+2\bar b_j)\right|<10^{-10}.
$$

All three ties have grid costs agreeing to within $2\cdot10^{-10}$. Two of the same parity are $2k$ steps apart with $k\ge1$. Factoring their difference of squares, their midpoint differs from zero by less than $10^{-9}$. Translate the whole grid to put that midpoint at zero, changing each cost by less than $10^{-7}$. The chosen points now have coordinates $\pm ke$. A third same-parity point cannot tie, since its squared coordinate would differ by at least 1. The remaining tied point has coordinate $le$ with $l$ of opposite parity and

$$
 |k^2-l^2|e^2\le 2e^2+10^{-5}.
$$

Thus $k=1,l=0$. Every other point has cost at least 4 higher than one of the three ties of its own parity, even before allowing for errors of less than $10^{-6}$. This excludes the strictly farther target.

Hence more than half the pins have three or more farthest targets, contradicting the last count in [GrowingAnnulus.md](GrowingAnnulus.md). This proves the proposition. The numerical constant is far too large to cover the small orders of the unrestricted problem.
