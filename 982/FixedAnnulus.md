# Annuli of every fixed squared width

**Theorem.** Fix $\lambda\ge0$ and set $L=\max(2,\lambda)+1$. For all sufficiently large $n$ depending only on $\lambda$, the following holds. Let $P$ be the vertices of a strictly convex planar $n$-gon, with minimum pairwise distance $s$. Suppose that around some center the minimum and maximum radii are $a,b$ and

$$
 b^2-a^2\le\lambda s^2.
$$

Then at least $\lceil n/(20L)\rceil$ vertices each determine at least $\lfloor n/2\rfloor$ distinct positive distances to the other vertices.

Thus in any sequence of counterexamples to [Erdős problem 982](https://www.erdosproblems.com/982) with $n\to\infty$, the ratio $(b^2-a^2)/s^2$ must tend to infinity, even when the center is chosen separately for each polygon.

The argument uses no computer-assisted count. Its main step compares three approximate rotations obtained by composing pairs of equal-distance correspondences. The comparisons determine how the radii can vary among consecutive vertices near the direction opposite a pin.

## 1. Spacing and localization

Increase $\lambda$ to $2$ if necessary, so $L=\lambda+1$. Suppose the theorem fails along a sequence with $n\to\infty$. Call a pin **good** if it determines at least $\lfloor n/2\rfloor$ distances, and **bad** otherwise. The number $g$ of good pins satisfies $g<n/(20L)$. Constants in $O(\cdot)$ may depend on $\lambda$. Subsequences in this proof always have $n\to\infty$.

Translate the center to the origin and divide lengths by $b$. Write $\sigma=s/b$ for the scaled separation, and continue to use $p,z,t$ for points and lengths after scaling. For a vertex $z$ put

$$
 \theta_z=\arg z,\qquad
 c_z=\frac{1-|z|^2}{\sigma^2}\in[0,\lambda].
$$

Angles are taken modulo $2\pi$, with local real representatives for small differences. Disjoint open disks of radius $\sigma/2$ fit in the disk of radius $1+\sigma/2$, so $\sigma\le2/(\sqrt n-1)\to0$. All radii are $1+O(\sigma^2)$ and positive for large $n$. For smaller angular separation $\phi$ the squared distance is at most $\phi^2+O(\sigma^4)$. Thus the angular separation is at least $(1-o(1))\sigma$. In particular an arc of length $A\sigma$ contains at most $A+2$ vertices for any fixed $A$ and sufficiently large $n$.

For angular difference $\delta=\theta_z-\theta_p$ we will use

$$
 |p-z|^2=2-2\cos\delta
      -\sigma^2(c_p+c_z)(1-\cos\delta)+O(\sigma^4). \tag{1}
$$

This follows by expanding the two radii in the cosine rule. The error is uniform in $\delta$.

**Localization.** If at least three targets are at distance $t$ from $p$, every target at distance at least $t$ has direction within $L\sigma$ of $\theta_p+\pi$, for all sufficiently large $n$.

Here are details to include the uniformity in the pin and the triple. Among the three targets two have angles on the same side of $p$ in polar order. Write the absolute angular separations from $p$ as $0<\alpha<\beta\le\pi$ on that side. By (1),

$$
 \cos\alpha-\cos\beta
 =2\sin((\alpha+\beta)/2)\sin((\beta-\alpha)/2)=O(\sigma^2).
$$

Since $\beta-\alpha\ge(1-o(1))\sigma$, either $\alpha+\beta=O(\sigma)$ or $2\pi-\alpha-\beta=O(\sigma)$. In the first case (1) gives squared distances $\alpha^2+O(\sigma^4)$ and $\beta^2+O(\sigma^4)$, which cannot agree. Thus both targets are within $O(\sigma)$ of the antipodal direction. Their squared distance from $p$ is $4-O(\sigma^2)$, so by (1) all targets at distance at least $t$ are within $O(\sigma)$ of that direction as well.

Write $\theta_z=\theta_p+\pi+\sigma x_z$ locally. For such targets,

$$
 |p-z|^2=4-\sigma^2(2c_p+2c_z+x_z^2)+O(\sigma^4). \tag{2}
$$

If the stated bound failed, choose a violating target along a subsequence and take limits of the bounded $x_z,c_z$ for it and the triple, and of $c_p$. Write $R^2$ for the limiting value of $(4-t^2)/\sigma^2-2c_p$. The three limiting tie coordinates have $x_z^2+2c_z=R^2$, and the violating one has $L\le |x_z|\le R$. Two of the tied coordinates have the same weak sign. Their separation is at least $1$, so the smaller absolute value is at most $R-1$. At that position $2\lambda\ge R^2-(R-1)^2=2R-1$. This contradicts $R\ge L=\lambda+1$ and proves localization.

Every bad pin has a triple, as $n-1>2D_p$ when its number $D_p$ of distinct distances is below $\lfloor n/2\rfloor$. We can assume the origin is interior to the polygon. Otherwise the directions fit in a closed semicircle, and localization puts all bad pins within $L\sigma$ of its ends. There would be only $O(1)$ bad pins. In the interior case increasing polar order agrees with counterclockwise boundary order.

## 2. Equal distances give almost complete reflections

For each bad pin $p$ there is a partial involution $J_p$ on the vertices, defined on all but $O(1)$ of them, with the following properties.
* Each pair $z,J_p(z)$ has equal distances from $p$ and opposite signs of angular displacement from $p$ in $(-\pi,\pi)$.
* On its domain,

$$
 \theta_{J_p(z)}=2\theta_p-\theta_z+O(\sigma). \tag{3}
$$

For any fixed $\epsilon>0$ the error is at most $\epsilon\sigma$ outside a further $O_\epsilon(1)$ exceptions.

To construct it, on each side retain the vertices at absolute angular separations between $A\sigma$ and $\pi-A\sigma$, with $A$ a sufficiently large constant. This loses $O(1)$ vertices. Along either retained list the distance from $p$ increases strictly with separation. Indeed the derivative of $2-2\cos u$ on this interval is at least $2\sin(A\sigma)$, so the increase across a gap of at least $(1-o(1))\sigma$ dominates the error $O(\sigma^2)$ in (1) by choosing $A$ large. The two lists together have $n-O(1)$ entries and use at most $D_p<n/2$ values. The number of values appearing only once in them is at most $2D_p-(n-O(1))=O(1)$. Pair equal values and leave the others undefined.

For matched absolute angles $\alpha,\beta$ we have $|\cos\alpha-\cos\beta|=O(\sigma^2)$. The sine product in Section 1 gives $|\alpha-\beta|=O(\sigma)$ since $|\sin((\alpha-\beta)/2)|\le\sin((\alpha+\beta)/2)$. When $\alpha$ is at least $B\sigma$ away from $0,\pi$, the latter sine is bounded below by a constant times $B\sigma$ for any fixed large $B$ and sufficiently large $n$. This gives $|\alpha-\beta|\le C\sigma/B$ with $C$ independent of $B$. Only $O(B)$ vertices fail this angle condition. This proves (3) and its refinement.

For any two bad pins $p,q$ set $T_{p,q}=J_q\circ J_p$ on its natural domain. It is injective, misses only $O(1)$ vertices of its domain and range, and

$$
 \theta_{T_{p,q}(z)}=\theta_z+2(\theta_q-\theta_p)+O(\sigma). \tag{4}
$$

Again for each fixed $\epsilon>0$ the error is at most $\epsilon\sigma$ except on $O_\epsilon(1)$ vertices, by injectivity of $J_p$. In particular along any chosen sequence of pin pairs we can take the error to be $o(\sigma)$ uniformly except on $o(n)$ vertices. This follows by using $\epsilon=1/k$ for successively larger fixed $k$ and increasing $k$ slowly enough that the exceptional bound is at most $n/k$.

## 3. There are separated groups of short pin pairs

Call a bad pin **clean** if the arc of radius $4L\sigma$ about its antipodal direction contains no good vertex. Each good vertex excludes at most $8L+2$ pins by angular separation. There are therefore at least

$$
 n-(8L+3)g\ \ge\ 0.55n \tag{5}
$$

clean pins, since $L\ge3$. At any such pin a triple gives three bad targets in an arc of length $2L\sigma$. It follows that the minimum angular separation between bad vertices, written $d_n\sigma$, satisfies

$$
 1-o(1)\le d_n\le L.
$$

Choose bad pins $p_0,q_0$ realizing this separation in the positive direction, and pass to a subsequence with $d_n\to d\in[1,L]$. Put $T_0=T_{p_0,q_0}$.

### The angular scale cannot collapse

We claim $\liminf n\sigma>0$. Suppose along a further subsequence $n\sigma\to0$. By (4) with error at most $\sigma/4$, every vertex except $O(1)$ has another one ahead at angular distance at most $K\sigma$, where $K=2L+1$. Hence all but $O(1)$ consecutive gaps are at most $K\sigma$. Cutting at the larger gaps covers the vertices by at most $C$ arcs of length at most $Kn\sigma$ for some fixed $C$. At least one cut exists since $Kn\sigma\to0$.

One such arc contains at least $n/(2C)$ bad vertices. The first and last of these give bad pins $p,q$ with positive displacement $\Delta$ satisfying

$$
 n\sigma/(3C)\le\Delta\le Kn\sigma
$$

for large $n$. Apply (4) to $T_{p,q}$. For any fixed integer $N$ one can start at a vertex and take $N$ successive steps of this map, since the excluded starts number only $O(N)$ by injectivity. Each step advances the angle by at least $n\sigma/(3C)$ and at most $3Kn\sigma$. The entire orbit segment has angular length $o(1)$. In an unwrapped copy of this segment each covering arc meets it in at most two intervals, each of length at most $Kn\sigma$, hence each containing at most $1+3CK$ orbit points. Choosing $N>2C(1+3CK)$ is a contradiction.

Consequently for any fixed $\eta>0$ a collection of at least $\eta n$ vertices admits three choices whose limiting directions are pairwise distinct after passing to a subsequence. Indeed any sufficiently short fixed arc contains fewer than $\eta n/3$ vertices by separation and the lower bound on $n\sigma$. We can choose the directions at fixed positive circular distances from each other and then take limits.

### One gap or two

Index vertices in increasing angular order by $j$ modulo $n$. Let $U$ consist of the starting indices $j$ for which the forward arc of length $3L\sigma$, including its starting vertex, contains no good point. We have $|U|\ge n-(3L+2)g$. By (4), except on $o(n)$ indices, the map $T_0$ sends vertex $j$ forward by

$$
 (2d+o(1))\sigma. \tag{6}
$$

The inverse map gives the negative of the same displacement off another $o(n)$ indices. Here and below the small errors are uniform off the indicated exceptional sets.

For $j\in U$ satisfying (6), all vertices between $j$ and its image, endpoints included, are bad. Each intervening gap is at least $d_n\sigma$. Thus the image is $j+1$ or $j+2$. In the first case the gap is $(2d+o(1))\sigma$. In the second both gaps are $(d+o(1))\sigma$.

After passing to a subsequence, either the second case holds for a positive fraction of all indices or it holds for $o(n)$ indices in $U$. Define $D=d$ in the first alternative and $D=2d$ in the second. In either alternative there is a positive fraction of consecutive pairs of bad pins with forward gap $(D+o(1))\sigma$. Choose three of them, denoted $p_r,q_r$ for $r=1,2,3$, for which $\theta_{p_r}$ tend to three distinct directions $\tau_r$. Write

$$
 \Delta_r=\theta_{q_r}-\theta_{p_r}=(D+o(1))\sigma,\qquad T_r=T_{p_r,q_r}.
$$

## 4. Three rotations control the radial errors

The following is the main comparison. For all but $o(n)$ targets $z$, the three maps $T_r$ agree at $z$ and their common image $z'$ satisfies

$$
 \theta_{z'}-\theta_z=(2D+o(1))\sigma,\qquad c_{z'}-c_z=o(1). \tag{7}
$$

Agreement and the angle assertion follow directly from (4) and angular separation. We prove the radial assertion.

First work with targets whose directions stay at a fixed positive distance $\epsilon$ from the three limiting directions $\tau_r$ and their antipodes. We omit vertices where some map is undefined. If $u=J_p(z)$ for one of the three starting pins, write $\delta=\theta_z-\theta_p$ and

$$
 \theta_u-\theta_p=-\delta+e.
$$

The cosine comparison with angles away from $0,\pi$ gives $e=O_\epsilon(\sigma^2)$. Substituting the two angles in (1) and using equality of the distances gives

$$
 2e\sin\delta=\sigma^2(c_z-c_u)(1-\cos\delta)+O_\epsilon(\sigma^4).
$$

Here $\cos(-\delta+e)=\cos\delta+e\sin\delta+O(e^2)$. Hence

$$
 e=\frac{\sigma^2}{2}\tan(\delta/2)(c_z-c_u)+O_\epsilon(\sigma^4). \tag{8}
$$

Apply (8) again to $J_q(u)=z'$ for the other pin of the pair. The new angular difference from $q$ is $-\delta+O(\sigma)$, so the new tangent is $-\tan(\delta/2)+O_\epsilon(\sigma)$. The second reflection negates the first angular error before adding its own, and $c_u$ cancels. We obtain for all three pairs

$$
 \theta_{z'}-\theta_z=2\Delta_r+
 \frac{\sigma^2}{2}t_r(z)(c_{z'}-c_z)+O_\epsilon(\sigma^3),
 \qquad
 t_r(z)=\tan\big((\theta_z-\theta_{p_r})/2\big). \tag{9}
$$

The angle difference on the left is the small positive representative. The same $z'$ works for all three by the agreement already proved.

Subtract the equations in (9) for $r=2,3$ from the equation for $r=1$. With

$$
 V_n=\frac{4}{\sigma^2}(\Delta_1-\Delta_2,\ \Delta_1-\Delta_3),
 \qquad
 v_n(z)=(t_2(z)-t_1(z),\ t_3(z)-t_1(z)),
$$

we have

$$
 V_n=(c_{z'}-c_z)v_n(z)+O_\epsilon(\sigma). \tag{10}
$$

Choose two target sequences $z,w$ with distinct limiting angles $\phi,\psi$ away from the six excluded directions, and with (9) valid. This is possible, after taking a subsequence, because small fixed neighborhoods of finitely many directions together exclude fewer than half the vertices by the lower bound on $n\sigma$ and angular separation.

The two limiting vectors $v_n(z),v_n(w)$ are linearly independent. In fact at angle $\phi$ the ratio of the first component to the second is

$$
 \frac{\sin((\tau_1-\tau_2)/2)}{\sin((\tau_1-\tau_3)/2)}
 \frac{\cos((\phi-\tau_3)/2)}{\cos((\phi-\tau_2)/2)}.
$$

The same ratio at $\psi$ would give, on cross multiplication,
$\sin((\phi-\psi)/2)\sin((\tau_3-\tau_2)/2)=0$, impossible for distinct directions modulo $2\pi$.

Comparing (10) at $z,w$ therefore gives both radial differences $O(\sigma)$ by invertibility of a two-by-two matrix with determinant bounded away from zero. Hence $V_n=O(\sigma)$. Returning to (10) at every other eligible target gives $c_{z'}-c_z=O_\epsilon(\sigma)$, since for instance $|t_2-t_1|$ is bounded below by $|\sin((\theta_{p_1}-\theta_{p_2})/2)|$.

The excluded angular neighborhoods contain $O(\epsilon n+1)$ vertices. Letting $\epsilon$ decrease sufficiently slowly to zero, as in Section 2, proves (7) with a uniform $o(1)$ error after $o(n)$ exclusions.

## 5. The possible limiting patterns around a bad pin

Gather the $o(n)$ exceptional vertices of (6), its inverse, and (7) into a set $E$. In the alternative $D=2d$, include also the $o(n)$ starting vertices in $U$ where $T_0$ advances two indices. Discard any clean pin with an element of $E$ within $L\sigma$ of its antipodal direction. Each excluded vertex removes at most $2L+2$ pins, so at least $0.55n-o(n)$ clean pins remain.

We claim that for all sufficiently large members of the sequence, **each remaining pin has at least three farthest targets**. Suppose otherwise, and choose an offending pin $p$ on a subsequence. Since it is bad it has a distance $t$ of multiplicity at least three. Take the whole consecutive block from the first to the last target at distance at least $t$, in the arc about its antipodal direction. This block lies within $L\sigma$ of that direction by localization. It has bounded size and includes no elements of $E$. Every position in it belongs to $U$ since the pin is clean. Pass to a subsequence fixing the length, the three tied positions, and a strictly farther position, which exists by the choice of the offending pin. Also take limits of the scaled angular coordinates $x_j$ in (2) and of the $c_j$ in this block.

**The angular gaps in this limiting block are constant.** Each is $d$ or $2d$, by Section 3. A gap $d$ immediately followed by $2d$ is impossible. The image under $T_0$ of the initial vertex of this pair would have to be strictly inside the second gap, by (6). A gap $2d$ followed by $d$ is likewise impossible by applying the inverse to the last vertex of this pair. These contradictions concern positive limiting distances from both endpoints of a gap, so also hold for the approximating finite configurations. Denote the common limiting gap by $e>0$.

**The radial coefficients in the limiting block have period two.** If $D=d$, then (7) advances $2d$ in the scaled limit. When $e=d$ it gives $c_{j+2}=c_j$ throughout the block, and when $e=2d$ it gives $c_{j+1}=c_j$. In either use the image is the stated vertex for sufficiently large $n$ by angular separation. If $D=2d$, only gaps $e=2d$ occur by our exclusion of all two-index advances of $T_0$ in $U$. Then (7) advances $4d$ and again gives $c_{j+2}=c_j$. Each comparison is made only when the corresponding positions lie in the block.

**Convexity bounds the larger of the alternating values if it occurs at an interior position.** Rotate so $\theta_p=0$ and apply the orientation-preserving affine map

$$
 (z^{(1)},z^{(2)})\longmapsto
 \left(-z^{(2)}/\sigma,\ 2(1+z^{(1)})/\sigma^2\right).
$$

The positions of the block tend to $(x_j,x_j^2+c_j)$ because
$z_j=-\sqrt{1-c_j\sigma^2}(\cos(\sigma x_j),\sin(\sigma x_j))$.
Consecutive triples had positive orientation and therefore have nonnegative orientation in the limit. Since the $x_j$ increase by $e$ and $c_{j-1}=c_{j+1}$, this says

$$
 c_j-c_{j-1}\le e^2 \tag{11}
$$

at every interior position. There are at least four positions in the block, because it contains a triple and a strictly farther target. Thus both parities occur in the interior and the two alternating values differ in absolute value by at most $e^2$.

By (2), the three tied positions have equal limiting costs $x_j^2+2c_j$, and every strictly farther position has limiting cost at most this common value. Two tied positions of the same parity must have opposite coordinates $-ke,ke$ for an integer $k\ge1$, since their indices differ by an even number. A third tied position must have the other parity, as there are only two roots of a quadratic with a given value. Its coordinate is $le$ for an integer $l$ of parity opposite to $k$. By (11),

$$
 |k^2-l^2|\le2.
$$

The difference is odd, so it has absolute value $1$. Factoring the difference of squares gives $k=1$, $l=0$. At these positions $-e,0,e$ the three costs are equal. At every other lattice position the cost is strictly larger, by period two and the larger squared coordinate in its parity class. This contradicts the existence of the strictly farther position, proving the claim.

## 6. Counting farthest targets

Let $h_i$ be the number of farthest targets at vertex $i$. In a strictly convex polygon

$$
 \sum_i(h_i-1)\le n.
$$

Indeed, use integer lifts of the indices with targets following $i$ numbered $i+1,\ldots,i+n-1$. Write $f_i$ and $l_i$ for the first and last farthest indices. Then $l_i\le f_{i+1}$. Otherwise the four indices $i,i+1,f_{i+1},l_i$ are in cyclic order, while their two diagonals would have sum at most the sum of the two sides joining the pins to their chosen farthest targets. This contradicts the strict triangle inequalities at the intersection of the diagonals. Now $h_i-1\le l_i-f_i\le f_{i+1}-f_i$ and $f_{i+n}=f_i+n$, proving the bound.

At most $n/2$ pins can therefore have three or more farthest targets. Section 5 produced at least $0.55n-o(n)$ such pins, the final contradiction.

The result is asymptotic in $n$ for each fixed $\lambda$. It gives no effective threshold here and leaves open the case of polygons whose squared radial width relative to $s^2$ grows without bound. This is a proposed written proof, with no claim of formal verification or priority.
