# A growing range of annuli for pinned distances

Let $P$ consist of the vertices of a strictly convex polygon, $|P|=n\ge3$. A vertex is **good** if at least $\lfloor n/2\rfloor$ distinct positive distances occur from it. Write $g$ for the number of good vertices. For any choice of center let $a,b$ be the minimum and maximum radii, let $s$ be the minimum pairwise distance, and set

$$
 L=\max\left(1,\frac{b^2-a^2}{s^2}\right).
$$

**Proposed theorem.** There are absolute constants $c,C>0$ such that

$$
 n\ge C L \quad\Longrightarrow\quad g\ge c\,n/L .
$$

In particular the sharp target holds for all sufficiently large polygons in any sequence with $b^2-a^2=o(ns^2)$. This proof gives no numerical value of $C$. It is a partial result on [Erdős 982](https://www.erdosproblems.com/982), subject to independent review.

The argument develops the [comparison of three approximate rotations](FixedAnnulus.md). When $L$ grows, even a set of $O(L)$ exceptions can meet every arc of length comparable to $Ls/b$. We address this by counting singletons over the entire polygon and charging each interruption of the approximate rotations for only $O(L)$ equalities **in total**, across all pins.

## 1. Setup

If no such constants exist, take a sequence with $n/L\to\infty$ and $gL/n\to0$. For example, take failures with $C=k$ and $c=1/k$. All limits below refer to this sequence or a subsequence. Write $B$ for the bad vertices, so $|B|=n-o(n)$.

Translate the center to zero and divide lengths by $b$. Put $\sigma=s/b$. All radii satisfy

$$
 1-L\sigma^2\le |z|^2\le1.
$$

A convex polygon in the unit disk has perimeter at most $2\pi$. Indeed the sum of the absolute projected edge lengths in any direction is twice the projected width, hence at most 4. Integrate over directions in $[0,\pi]$, with each edge of length $d$ contributing $2d$. Consequently $n\sigma\le2\pi$ and $L\sigma=o(1)$. All radii are $1+O(L\sigma^2)$, and angular separation of any two vertices is at least $(1-o(1))\sigma$ since their radial difference is $o(\sigma)$.

Let $\tau$ be the **minimum angular separation within $B$**, using the shorter circular arc. Thus $\tau\ge(1-o(1))\sigma$ and $\tau=O(1/n)$. Use the angular coordinate $\theta_z$ and write

$$
 c_z=(1-|z|^2)/\tau^2,\qquad 0\le c_z\le 2L,\qquad L\tau=o(1).
$$

In particular for $\delta=\theta_z-\theta_p$,

$$
 |p-z|^2=2-2\cos\delta-\tau^2(c_p+c_z)(1-\cos\delta)
          +O(L^2\tau^4). \tag{1}
$$

The estimate follows by expanding the product of the radii and is uniform in the two vertices.

### Localization

If a distance $t$ from a pin $p$ occurs three or more times, every target at distance at least $t$ lies within $K L\sigma$ of the antipodal direction $\theta_p+\pi$, for an absolute $K$. Take two of the three tied directions on the same side of the pin, with absolute angular differences $0<\alpha<\beta\le\pi$. Comparison with the unit circle gives

$$
 \cos\alpha-\cos\beta=2\sin((\alpha+\beta)/2)\sin((\beta-\alpha)/2)
                    =O(L\sigma^2).
$$

Since $\beta-\alpha\ge(1-o(1))\sigma$, the two angles are either both $O(L\sigma)$ or both within $O(L\sigma)$ of $\pi$. The former is impossible. Near zero the left side is bounded below by a constant times $\sigma\beta$, and the exact formula

$$
 |p-z|^2=(|p|-|z|)^2+2|p||z|(1-\cos\delta)
$$

improves the upper bound to $O(L^2\sigma^4+L\sigma^2\beta^2)=o(\sigma\beta)$. In the remaining case $t^2\ge4-O(L^2\sigma^2)$, which gives the assertion by comparison with unit-circle distances.

Every bad pin has such a triple, since $n-1>2D_p$ for its distinct count $D_p$. The center must be interior for large $n$. Otherwise all angles fit in a closed semicircle and every bad pin is within $KL\sigma$ of an end, accounting for only $O(L)=o(n)$ pins. We may henceforth use angular and boundary order interchangeably.

### Singletons

For $p\in B$ let $s_p$ be the number of singleton distance classes among **all** targets, and put

$$
 E_p=\sum_{\text{classes }A}(|A|-2)_+,\qquad
 S=\sum_{p\in B}s_p,\qquad M=1+g+S/n .
$$

Then $E_p-s_p=n-1-2D_p>0$. By localization $s_p\le E_p=O(L)$, so $M=o(n)$. A later count improves this initial estimate.

## 2. Partial reflections and separated pairs

For $p\in B$, define $J_p$ on bad targets in distance classes of size exactly two whose other member is also bad. It exchanges the two members. It misses at most $O(1+s_p+g+L)=o(n)$ bad vertices, counting the pin, singletons, pairs with a good member, and triples or larger classes. For any target a fixed positive angle away from both $\theta_p$ and its antipode, the triple exclusion is automatic. In that region at most $1+s_p+g$ bad vertices can be missing.

For $u=J_p(z)$, cosine subtraction gives

$$
 \|\theta_z-\theta_u\|\cdot\|\theta_z+\theta_u-2\theta_p\|=O(L\tau^2),
$$

where $\|x\|$ is distance to $2\pi\mathbb Z$. The first factor is at least $\tau$, so the second is $O(L\tau)$. Except at $o(n)$ targets it is even $o(\tau)$ uniformly. Indeed remove angular neighborhoods of radius $\sqrt{Ln}\,\tau$ of $\theta_p$ and its antipode. They contain $O(\sqrt{Ln})=o(n)$ bad targets, and the sum of the two factors is at least $2\sqrt{Ln}\,\tau$ elsewhere.

It follows by injectivity that for any two bad pins $p,q$, the composition $T_{p,q}=J_q\circ J_p$ is defined on all but $o(n)$ bad targets, and apart from another $o(n)$ of them satisfies

$$
 \theta_{T_{p,q}(z)}-\theta_z=2(\theta_q-\theta_p)+o(\tau)\pmod{2\pi}. \tag{2}
$$

The inverse has the corresponding negative displacement. These statements apply also to varying choices of the pair.

**No concentration.** An arc of length tending to zero contains $o(n)$ bad vertices. Otherwise along a subsequence there are such arcs with at least $\eta n$ bad vertices for some fixed $\eta>0$. Take the first and last in such an arc as $p,q$ and let their positive angular difference be $r=o(1)$. Then $r\ge(\eta n-1)\tau$. Restrict $T_{p,q}$ to the set where (2) holds. For every fixed integer $k$, at least $\eta n-o(n)$ of the bad vertices in the arc from $p$ to $q$ can take $k$ successive steps, by injectivity. Their images at steps $0,\ldots,k$ occupy disjoint arcs of length $r+o(\tau)$, displaced by multiples of $2r$. Indeed the accumulated error is $o(\tau)$ and the total displacement tends to zero. Taking $k>2/\eta$ contradicts the number of vertices.

**Choosing pairs.** Apply (2) at a pair realizing $\tau$ in the positive direction. For all but $o(n)$ bad vertices the image is a bad vertex ahead at displacement $(2+o(1))\tau$. Indexing only $B$, the next gap is therefore $(1+o(1))\tau$ or $(2+o(1))\tau$. In the first case there are two gaps to the image, both asymptotic to $\tau$, since neither can be shorter than $\tau$.

Pass to a subsequence on which the first type has either positive limiting frequency or frequency tending to zero. Put $D=1$ in the first case and $D=2$ in the second. A positive fraction of adjacent pairs in $B$ have gap $(D+o(1))\tau$, with the error uniform. Among them a positive fraction have $s_p,s_q=O(S/n)$, since each bad vertex occurs in at most two such pairs. This follows by discarding endpoints above a sufficiently large fixed multiple of the mean, and is automatic if $S=0$.

Choose five such pairs $(p_r,q_r)$ with $\theta_{p_r}$ tending to five distinct directions **modulo $\pi$**. Indeed for any fixed positive fraction there is a sufficiently small fixed radius for which every arc of that radius contains less than a tenth of that fraction of the vertices, by no concentration. Choose greedily, avoiding both previous directions and their antipodes, and take a subsequence. Write $\Delta_r=\theta_{q_r}-\theta_{p_r}$ using the positive gap.

## 3. Control of the radii except at $O(M)$ vertices

We prove that all but $O(M)$ vertices $z$ of $B$ have both a forward and a backward neighbor $z^\pm$ in $B$ satisfying

$$
 \theta_{z^\pm}-\theta_z=(\pm2D+o(1))\tau,\qquad c_{z^\pm}-c_z=o(1). \tag{3}
$$

The neighbors here need not be consecutive in $B$. All error bounds are uniform.

Fix a small positive angle $\epsilon$ so that every target is at distance at least $2\epsilon$ from the limiting directions and antipodes of at least three of the five pairs. For a pair eligible at $z$ in this sense, if $u=J_{p_r}(z)$ exists, it is at least $\epsilon$ away from $q_r$ and its antipode in angle for large $n$, by the $O(L\tau)$ reflection estimate. Thus, outside $O(M)$ exceptions across the five pairs, every eligible composition is defined by the domain estimate in Section 2 and injectivity.

Take an eligible pair $(p,q)$ at such a $z$ and write $\delta=\theta_z-\theta_p$. The angle at the mate is $\theta_u-\theta_p=-\delta+e$, with $e=O_\epsilon(L\tau^2)$ by the cosine subtraction estimate away from both poles. Substituting in (1) gives

$$
 2e\sin\delta=\tau^2(c_z-c_u)(1-\cos\delta)+O_\epsilon(L^2\tau^4).
$$

Apply this estimate again to $z'=J_q(u)$, this time with initial angle $-\delta+O_\epsilon(\tau)$ because $\theta_q-\theta_p=O(\tau)$. The second reflection negates the first angular error, and the leading terms involving $c_u$ cancel. Consequently, with $t_r(z)=\tan((\theta_z-\theta_{p_r})/2)$,

$$
 \theta_{z'}-\theta_z
 =2\Delta_r+\tfrac12\tau^2 t_r(z)(c_{z'}-c_z)
       +O_\epsilon(L\tau^3+L^2\tau^4). \tag{4}
$$

The remainder is $o(\tau^2)$. In particular the displacement is $(2D+o(1))\tau$, so **all eligible pairs give the same $z'$**, by angular separation in $B$.

For any three pairs relabel them $1,2,3$. Subtract (4) for the second and third from that for the first. Wherever all three are eligible and defined,

$$
 V=\frac4{\tau^2}(\Delta_1-\Delta_2,\Delta_1-\Delta_3)
   =(c_{z'}-c_z)v(z)+o(1),
 \qquad v(z)=(t_2(z)-t_1(z),t_3(z)-t_1(z)). \tag{5}
$$

By making $\epsilon$ sufficiently small initially, no concentration ensures that at least half of $B$ avoids all ten excluded neighborhoods. Choose two targets from these, outside the $O(M)$ exceptions, with distinct limiting angles $\phi,\psi$, passing to a subsequence. The limiting vectors in (5) at these two targets are independent. Indeed if $\alpha_r$ are the limiting pin directions, the component ratio at $\phi$ is

$$
 \frac{\sin((\alpha_1-\alpha_2)/2)}{\sin((\alpha_1-\alpha_3)/2)}
 \frac{\cos((\phi-\alpha_3)/2)}{\cos((\phi-\alpha_2)/2)} .
$$

Equality of the ratios at $\phi,\psi$ would give $\sin((\phi-\psi)/2)\sin((\alpha_3-\alpha_2)/2)=0$, which is impossible. Subtracting (5) at the two targets and inverting this two-by-two system therefore gives $V=o(1)$. As $|t_2-t_1|$ is bounded below by $|\sin((\theta_{p_1}-\theta_{p_2})/2)|$, equation (5) gives $c_{z'}-c_z=o(1)$ uniformly. There are only ten choices of the triple.

This gives the forward neighbors. The map $z\mapsto z'$ is injective since all displacements are $2D\tau+o(\tau)$ and distinct starting points are separated by at least $\tau$. Its range misses only $O(M)$ vertices of $B$, proving the backward assertion of (3) as well.

## 4. The singleton count

Call a vertex in $B$ regular if it has both neighbors in (3). There are $O(M)$ irregular vertices.

**Adjacent regular vertices.** For consecutive regular vertices $x,y$ in the order on $B$ (no other member of $B$ between them), their positive angular gap is at most $5\tau$ and

$$
 |c_x-c_y|=O(1). \tag{6}
$$

Indeed $y$ lies between $x$ and $x^+$, possibly equal to $x^+$. The latter case is immediate. Otherwise rotate $x$ to angle zero. In coordinates $X=z^{(2)}/\tau$, $Y=2(1-z^{(1)})/\tau^2$, the points at angles $\tau u$ for bounded $u$ satisfy

$$
 X=u+o(1),\qquad Y=u^2+c_z+o(1).
$$

This expansion is uniform since $L^2\tau^2=o(1)$. The transformation preserves orientation. Thus $y$ is on or below the chord between the transformed $x,x^+$ in the graph over $X$. As $c_{x^+}=c_x+o(1)$ this gives $c_y\le c_x+O(1)$. Applying the same argument to $y^-,x,y$ gives the reverse bound. This use of convexity needs no bound independent of $n$ on the absolute sizes of the $c_z$.

**Equalities on one side.** Consider two bad targets $x,y$ on the same side of the antipodal direction of a given bad pin $p$, in the localized arc of radius $K L\sigma$. Assign an exact antipode consistently to one side. Let the targets have respective absolute angular offsets $u\tau,v\tau$, $0\le u<v$, and hence $v-u\ge1$. In this arc the cosine subtraction formula gives

$$
 2\big(\cos(u\tau)-\cos(v\tau)\big)
 =(1+o(1))\tau^2(v^2-u^2)
$$

uniformly, since $L\sigma=o(1)$. Subtracting (1), if $y$ is at least as far from $p$ as $x$ then

$$
 v^2-u^2\le O(|c_y-c_x|)+o(1). \tag{7}
$$

Indeed the term involving $c_p+c_x$ times the cosine difference has relative size $O(L\tau^2)=o(1)$, and the two remainders divided by $\tau^2$ are $o(1)$. This estimate also applies when the two offsets have opposite signs, provided $u,v$ still denote their absolute magnitudes.

If the short arc from $x$ to $y$ contains only regular members of $B$, including the endpoints, then (6) gives $|c_y-c_x|\le O(v-u)$, since bad vertices are spaced by at least $\tau$. For a same-side tie, (7) thus gives $v+u=O(1)$. There are only $O(1)$ such pairs per pin.

Otherwise the short arc contains an irregular vertex. Now the crude bound $|c_y-c_x|\le2L$ in (7) gives $(v-u)^2\le O(L)$. Both endpoints are within $O(\sqrt L\,\tau)$ of that irregular vertex. Thus for each irregular vertex there are only $O(L)$ possible unordered pairs in $B$, **independently of the pin**. Each pair has at most one tying pin on the complementary arc. Indeed, for two such pins one obtains a quadrilateral in cyclic order $p,q,x,y$ (interchanging labels if needed). The diagonals would have sum equal to that of two opposite sides, impossible by the strict triangle inequalities at their intersection. All pins being counted here lie on this complementary arc, since the short arc is near their antipodal direction.

Consequently the number of same-side equal pairs of bad targets in the localized arcs, summed over the bad pins, is $O(n+LM)$.

**From pairs to excess.** For a class of size at least three, let $a_+,a_-$ count its bad targets to either side, and let $b_0$ be its number of good targets. Its contribution to $E_p$ is at most

$$
 b_0+\binom{a_+}{2}+\binom{a_-}{2},
$$

by $a-1\le\binom a2$ for integers $a\ge0$. Each good target belongs to such classes at only $O(L)$ pins by localization and the original angular separation. We conclude

$$
 S\le\sum_{p\in B}E_p
 \le O(n+LM+Lg)
 =O(n+Lg)+O(L/n)S .
$$

Since $Lg=o(n)$ and $L/n=o(1)$, this proves $S=O(n)$. In particular

$$
 M=O(1+g),\qquad LM=o(n). \tag{8}
$$

## 5. A bounded block opposite almost every pin

By (8) all but $o(n)$ bad pins have no good or irregular vertex within $KL\sigma$ of their antipodal direction. Indeed each of the $O(M+g)$ exclusions affects only $O(L)$ pins. Fix any of these remaining pins $p$ and take a distance $t$ realized by at least three targets. All targets at or above $t$ lie in this arc. Two of the tied targets are on the same side, hence have offsets $O(\tau)$ by Section 4. In fact **every** target at or above $t$ has offset $O(\tau)$.

To see this take one of the two targets of bounded scaled offset $u$ and compare any target at least as far with absolute scaled offset $v>u$. All intervening vertices in the arc are regular members of $B$, so by (6) their endpoint deficits differ by at most $O(u+v)$. Equation (7) gives $v^2-u^2\le O(u+v)+o(1)$, proving a uniform bound on $v$.

Thus the entire block from the first to the last target at or above $t$ lies in an arc of radius $H\tau$ about the antipode, for some constant $H$ along the sequence. Return to the particular translation (2) from the minimum-gap pair. Discard from consideration the $o(n)$ bad pins having any of its exceptional vertices, forward or inverse, within $H\tau$ of their antipodal directions. Each exception removes only $O(1)$ pins by separation within $B$. In the case $D=2$, likewise exclude the $o(n)$ exceptional starts of gaps of type 1 there. These exclusions are made only after reducing to the bounded block.

We claim each remaining bad pin has at least three **farthest** targets for sufficiently large $n$. Otherwise choose a violating pin along a subsequence. The block contains three tied targets and a strictly farther one. Pass to a subsequence fixing the block length and the four positions. Write angles as $\theta_p+\pi+\tau x_j$ in increasing order. The $x_j$ are bounded. By (6) so are $c_j-c_0$, with $c_j$ denoting the deficit at position $j$ of the block, numbered from zero. Pass to limits denoted by $x_j$ and $b_j=\lim(c_j-c_0)$.

Every limiting gap equals 1 or 2. A gap 1 followed by 2 is impossible, since the forward translation (2) from the first of those three positions would land strictly inside the second gap. A gap 2 followed by 1 is excluded by the inverse from the last position. Thus the gap has a common value $e$. If $D=2$ then $e=2$ by the exclusions above. When $D=e$, (3) moves forward two positions wherever both lie in the block, by separation. Hence $b_{j+2}=b_j$. When $D=1,e=2$ it moves forward one position, so the same conclusion holds.

Rotating the antipodal direction to the positive horizontal axis, use the coordinates of Section 4 with $c_0$ subtracted from $Y$. The limiting points are $(x_j,x_j^2+b_j)$. Consecutive triples have nonnegative orientation, so $b_j-b_{j-1}\le e^2$ at each interior index, using $b_{j-1}=b_{j+1}$. Since the block has at least four positions, both parities occur in the interior. The two alternating values thus differ by at most $e^2$ in absolute value.

By (1) the tied positions have equal limiting costs $x_j^2+2b_j$, and the strictly farther one must have cost at most that value. Indeed one subtracts the common part $4-2\tau^2(c_p+c_0)$ from the squared distances and divides by $-\tau^2$. Two tied positions of the same parity must have opposite coordinates $-ke,ke$, with $k$ a positive integer. The third must have the other parity, hence coordinate $le$ for an integer $l$ of parity opposite to $k$. We get

$$
 |k^2-l^2|\le2 .
$$

The difference is odd, and factorization gives $k=1,l=0$. The three tied positions are $-e,0,e$. Every other position has strictly larger cost by period two, contradicting the existence of the fourth position.

## 6. Contradiction

Index all vertices periodically in boundary order. At pin $i$ let $f_i,l_i$ be the first and last farthest targets in the list $i+1,\ldots,i+n-1$. Then $l_i\le f_{i+1}$, since otherwise the diagonals in cyclic order $i,i+1,f_{i+1},l_i$ have sum at most that of two opposite sides. Therefore

$$
 \sum_{i=1}^n (\#\{\text{farthest targets at }i\}-1)
 \le \sum_{i=1}^n (f_{i+1}-f_i)=n .
$$

At most $n/2$ pins have three or more farthest targets. Section 5 gives $n-o(n)$ such pins, the required contradiction.

## Scope

This proof is independent of computer searches and of any asymptotic claim for unrestricted convex polygons. The effective size of the constants and the unrestricted conjecture are separate questions. No formal verification or priority claim is intended.
