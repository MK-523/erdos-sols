# The half-distance bound in every fixed quadratic annulus

**Proposed theorem.** For every fixed $\lambda\ge0$ there are constants $\varepsilon(\lambda)>0$ and $N(\lambda)$ with the following property. Let $P$ be the vertices of a strictly convex planar $n$-gon, $n\ge N(\lambda)$, and let $s$ be the minimum distance between distinct vertices. Suppose all the vertices have radii between $a$ and $b$ about some common center, where

$$
 b^2-a^2\le\lambda s^2.
$$

Then at least $\varepsilon(\lambda)n$ vertices each determine at least $\lfloor n/2\rfloor$ distinct positive distances.

This is a proposed partial result on [Erdős problem 982](https://www.erdosproblems.com/982). The proof is by contradiction and gives no explicit threshold. The restriction that $\lambda$ is fixed is essential to the argument. The annulus need not be centered inside the polygon.

## 1. Angular reflection and the number of exceptions

Call a vertex good if it determines at least $\lfloor n/2\rfloor$ distinct positive distances, and bad otherwise. If the theorem fails, there is a sequence with $n\to\infty$ and only $o(n)$ good vertices. Translate the center to the origin and scale by $1/b$. We continue to use $P$ for the scaled vertex set, suppressing the sequence index. Write $\sigma=s/b$ and use $|x|$ for the scaled radius. We have

$$
 1-\lambda\sigma^2\le |x|^2\le1.
$$

Enlarge $\lambda$ to at least 1. Packing disks of radius $\sigma/2$ gives $\sigma\to0$. For all large $n$ the radii are $1+O(\sigma^2)$ uniformly. For angles write $\|t\|$ for the distance to $2\pi\mathbb Z$ and $\theta_x$ for the polar angle of $x$. Different vertices have angular separation at least $(1-o(1))\sigma$, since

$$
 |x-y|^2=(|x|-|y|)^2+2|x||y|(1-\cos(\theta_x-\theta_y))
 \le O(\sigma^4)+\|\theta_x-\theta_y\|^2.
$$

In particular $n\sigma$ is bounded. All constants in this proof can depend on $\lambda$.

A pin is a vertex used as the center for measuring distances. Suppose $p$ sees distinct targets $x,y$ at equal distance. Set

$$
 \Delta=\|\theta_x-\theta_y\|,\qquad
 \Sigma=\|\theta_x+\theta_y-2\theta_p\|.
$$

The squared distance formula gives
$|\cos(\theta_x-\theta_p)-\cos(\theta_y-\theta_p)|=O(\sigma^2)$.
The difference of cosines has absolute value $2\sin(\Delta/2)\sin(\Sigma/2)$, so

$$
 \Delta\Sigma\le C\sigma^2.\tag{1}
$$

Here $C$ is independent of the pin and targets. Since $\Delta\ge\sigma/2$, we have $\Sigma\le2C\sigma$. If the direction of $x$ is at angular distance at least $L\sigma$ from both $\theta_p$ and $\theta_p+\pi$, then $\Delta+\Sigma\ge2L\sigma$. For $L\ge2C$ this gives

$$
 \Sigma\le C\sigma/L.\tag{2}
$$

Fix a sufficiently large constant $L_0\ge2C$ such that $C/L_0<1/5$. A target in a class of three or more equal distances must be within $L_0\sigma$ of the pin direction or of its opposite. Otherwise its two mates would be within $2C\sigma/L_0$ of each other by (2), contradicting separation. All members of that class lie at the same end, since distances in the two neighborhoods tend uniformly to 0 and 2 respectively. The first end is impossible. There, among three targets, two would be on the same side of the pin direction. Their distances to $p$, divided by $\sigma$, equal their absolute angular differences from the pin divided by $\sigma$, up to $o(1)$, by the radius bound. The two scaled angular differences differ by at least $1-o(1)$.

Consequently, every target in a class of size at least three lies within $L_0\sigma$ of the antipodal direction. There are only boundedly many such targets per pin. If the positive distance classes at a bad pin have sizes $s_1,\ldots,s_K$, then

$$
 \sum_{j=1}^K(s_j-2)=n-1-2K>0
$$

by the definition of a bad pin. Hence **each bad pin has a triple**, and the number of singleton classes at each bad pin is bounded by a common constant $C_0$.

## 2. Two limiting lattices at opposite directions

Let $B$ consist of the bad vertices and let $\rho$ denote the minimum separation within $B$. Thus $|B|=n-o(n)$, $\rho\ge\sigma$, and the same annulus and angular separation estimates apply to $B$ with $\rho$ replacing $\sigma$. In particular $n\rho$ is bounded. Triples and singletons still refer to the entire original set.

Choose a closest pair within $B$. Their ordered angular difference, taken positive along the short arc, is $(1+o(1))\rho$ by the radius bound and the squared distance formula. For either member $p$ of this pair, let $L=\sqrt n$. Omit from $B$ all vertices within $L\rho$ of its direction or the opposite direction, and omit all singleton targets at $p$. This discards $O(\sqrt n)$ vertices. Each remaining target has a unique mate at equal distance in $P$, by §1. Omit also every target whose mate is good, discarding at most $o(n)$ further vertices by uniqueness. The resulting mate map is an injection into $B$. By (2) it is angular reflection about the radius to $p$, with uniform error $o(\rho)$.

Compose the two mate maps in the order of the closest pair. This gives an injection between two subsets of $B$, each missing only $o(n)$ vertices, which increases the angle by $(2+o(1))\rho$ modulo $2\pi$ uniformly. Its inverse decreases the angle by the same amount, with the same uniform error bound.

Let $\mathcal E$ consist of all good vertices and all bad vertices missing from either the domain or the range. Then $|\mathcal E|=o(n)$. Choose $L_n\to\infty$ so slowly that $L_n(1+|\mathcal E|)=o(n)$. We may choose a base vertex $P_0$ in $B$ such that the angular windows of radius $L_n\rho$ around its direction and its opposite both avoid $\mathcal E$. In fact, each exceptional vertex excludes only $O(L_n)$ choices of the base by angular separation within $B$. Choose $Q_0$ among the members of a triple at $P_0$. Its direction differs from the opposite direction by at most $L_0\sigma\le L_0\rho$. Both windows therefore contain only bad vertices, each having an image and a preimage under the partial translation.

Rotate to make the direction of $P_0$ zero. In angular order index the vertices near $P_0$ by $P_j$ and those near $Q_0$ by $Q_j$, with $j$ increasing counterclockwise and $j=0$ at the chosen base points. For any fixed integer $j$, the vertices with that index exist in these disjoint windows for all sufficiently large $n$. Indeed the partial translation and its inverse move by at most $3\rho$ in their respective directions there. In particular the scaled angles

$$
 X_j=\theta_{P_j}/\rho,\qquad Y_j=(\theta_{Q_j}-\pi)/\rho
$$

are bounded for fixed $j$, using local lifts of the angles. Pass to a diagonal subsequence on which they converge for every integer $j$. The limiting sets have consecutive gaps at least 1. Both are invariant under addition and subtraction of 2, since every vertex in a bounded scaled window has both an image and a preimage, and these have bounded indices. A nonempty set with those properties is one translate of $2\mathbb Z$ or consists of two translates spaced exactly 1 apart. Thus for some real $d$,

$$
 X_j\longrightarrow \alpha j,\qquad
 Y_j\longrightarrow d+\beta j,\qquad
 \alpha,\beta\in\{1,2\}.\tag{3}
$$

The indexing here needs only polar order. For all sufficiently large $n$ the origin is in fact inside the hull. In the two windows there are points with directions on both sides of 0 and of $\pi$, with no angular gap of size $\pi$ or larger. This also ensures that the angular orders agree with boundary order. 

## 3. From boundedly many exceptions to exact local symmetry

Write $U_j$ for either sequence $P_j$ or $Q_j$. For $i\in\mathbb Z$ and $a\ge1$ define the equality

$$
 E(i,a):\quad |U_i-U_{i-a}|=|U_i-U_{i+a}|.
$$

Pass again to a diagonal subsequence so the truth of each of these countably many equalities in both sequences stabilizes. Below, saying an equality holds means it is exact for all large members of this subsequence.

At each fixed $i$ at most $C_0$ positive integers $a$ can fail $E(i,a)$. Indeed, any mate of $U_{i+a}$ at $U_i$ must be within $O_{i,a}(\rho)$ in angle. All such vertices are in the chosen window, hence bad, and therefore have bounded local indices by separation in $B$. By (3), distances between any two fixed local vertices, divided by $\rho$, converge to their index difference in absolute value times the corresponding lattice step. Thus the only possible distinct mate for all large $n$ is $U_{i-a}$. More than $C_0$ failures at $i$ would give more than $C_0$ singleton classes by considering a fixed finite list of such failures.

We claim that **all but finitely many indices satisfy both $E(i,1)$ and $E(i,2)$**. The following finite use of the exact equalities is important.

Fix $e\in\{1,2\}$, and take an integer $k\ge3$. Form the two chains

$$
 A_r=U_{i+e+rk},\qquad B_r=U_{i-e-rk},\qquad 0\le r\le10.
$$

Require the following equalities.

* In both chains require $E(j,k)$ at the index $j$ of every position $1\le r\le9$, and $E(j,2k)$ at every position $2\le r\le8$.
* Require $E(i,e+2rk)$ for $1\le r\le5$.

The first set of requirements makes each chain equilateral and its two-step chord lengths alternate by parity. The cosine rule forces its exterior turns to alternate too. Indeed the signs of the turns are fixed in a chain, since its points are taken in order from a strictly convex polygon. The shift by two positions is therefore a rotation. To see this directly, consecutive edge directions after the shift differ from their original directions by the sum of the two alternating signed turns. The same direct isometry thus maps every point at positions $0,\ldots,8$ to its partner two steps later. Its angle is nonzero modulo $2\pi$, as both turns have the same strict sign and magnitude below $\pi$.

It follows that the six numbers

$$
 |U_i-A_{2r}|^2-|U_i-B_{2r}|^2,\qquad 0\le r\le5,
$$

are the values of a sum of at most five complex exponentials $\sum c_j z_j^r$ with nonzero bases. The bases are 1 and the two rotation factors and their inverses, with repetitions combined. This follows by expanding squared distance from a fixed point on a rotation orbit. The last five values vanish by the second requirement. The Vandermonde matrix on the distinct nonzero bases, using consecutive powers starting at 1, is invertible. Thus the value at $r=0$ also vanishes, giving $E(i,e)$.

To count the indices where this fails, restrict $|i|\le N$ and $3\le k\le N+2$. For each of the 37 required equalities its pair of arguments $(j,a)$ determines $(i,k)$ uniquely, with $|j|\le10N+20$. Since there are at most $C_0$ failures per center, at most $37(20N+41)C_0$ pairs $(i,k)$ fail some requirement. Any $i$ failing $E(i,e)$ loses all $N$ choices of $k$. The resulting bound on the number of failing indices is uniform in $N$, proving the claim for both values of $e$.

## 4. Geometry on the two tails

We now work on the positive tails of the two index sets, beyond all the exceptions in §3. On any fixed sufficiently long finite segment of a tail, all side lengths are equal and the exterior turns alternate, by exactly the argument with $k=1$ above. Thus the shift by two is a rotation on that segment. Overlapping segments with two common source points and their shifted partners give the same rotation. We can fix a base index in each tail and define the rotation from the first few points there. For any fixed later index, all the assertions about this rotation then hold for large enough $n$. No uniformity over an infinite segment of any one polygon is needed.

For clarity we give the limiting estimate on the rotation center. Use local axes with the first radial ray in the segment as horizontal direction. Write $\tau$ for the lattice step $\alpha$ or $\beta$, and $U$ for the point at the base index. If $U_j$ now denotes the point **$j$ steps beyond this base** and $O=(u,v)$ the rotation center, then for any fixed positive even $j$,

$$
 2O\cdot(U_j-U)=|U_j|^2-|U|^2=O(\rho^2).
$$

More explicitly, after dividing by $\rho^2$ the coefficients of $(u,v/\rho)$ on the left are

$$
 -\tau^2j^2+O(\lambda)+o(1),\qquad 2\tau j+o(1),
$$

by (3) and the radius bounds. The right side has magnitude at most $\lambda$. Take $j=2h,4h$ for a large fixed integer $h$. The determinant of the coefficient matrix has magnitude bounded below by a positive constant times $h^3$ for all sufficiently large $n$, since its leading terms have different ratios and the bounded radial errors contribute only $O(\lambda h)$. Solving gives

$$
 \limsup |u|=O(\lambda/h^2),\qquad
 \limsup |v|/\rho=O(\lambda/h).
$$

The same centers work for every fixed $h$ eventually. Letting $h\to\infty$ proves $u=o(1)$ and $v=o(\rho)$. These estimates also hold in the original horizontal and vertical axes, as the base direction differs from 0 or $\pi$ by $O(\rho)$.

In particular, for any fixed points of either tail, their directions measured from either rotation center have changed from their original polar angles by $o(\rho)$. This follows from the perpendicular component of the change of origin, which is $o(\rho)$ for these directions, and radii tending to 1. On a given tail the angular increments about its center are therefore positive and asymptotic to $\tau\rho$. They are exactly equal on any fixed segment for all large $n$. Indeed the intermediate point between two consecutive positions of the same parity is equidistant from the two points, as is the center. Its direction is the midpoint of the other two directions, since all three rays lie in a small angular interval. Write $\gamma$ for the common angular increment on this segment, and $R,S$ for its two alternating radii about the rotation center. Strict convexity at each intermediate point now gives

$$
 R>S\cos\gamma,\qquad S>R\cos\gamma,\qquad
 |R-S|<\max(R,S)(1-\cos\gamma).\tag{4}
$$

For instance, the chord of two neighbors of radius $R$ crosses the intermediate ray at radius $R\cos\gamma$, and the intermediate point lies farther out by the orientation of this triple.

## 5. Opposite triples are incompatible

Fix two consecutive indices $i,i+1$ sufficiently far in the positive $P$ tail. For all large $n$, any triple seen at either pin consists of vertices in a fixed finite segment of the positive $Q$ tail. Indeed their angles are within $L_0\sigma\le L_0\rho$ of the opposite direction, and (3) puts all possible indices beyond the start of the tail if $i$ was chosen large enough. On a subsequence fix three tied indices for each pin.

For one such pin, say $P_i$, two of the three $Q$ targets have the same parity. They have the same radius around the $Q$ rotation center. Their directions therefore reflect into one another about the pin direction as seen from that center. Their midpoint index $r$ is an integer, and the direction of $Q_r$ is exactly opposite the pin direction. Here we use the equal angular increments from §4 and that the two sets of rays are nearly antipodal. Comparing scaled angles using (3) and the center estimate gives

$$
 \alpha i=d+\beta r.\tag{5}
$$

The third target must have the other parity, since the circle about the pin meets a circle about the distinct rotation center in at most two points. Write the first two indices as $r-h,r+h$ for $h\ge1$, and the third as $r\pm k$ for $k\ge0$. Thus $h,k$ have opposite parities. Write $R$ for the radius of the first two, $S$ for the third and $T$ for the radius of the pin, all measured from the $Q$ rotation center. Equality of the distances gives

$$
 (R-S)(R+S+2T)=2T\big[R(1-\cos(h\gamma))-S(1-\cos(k\gamma))\big].
$$

Divide by $\gamma^2$. The right side tends to $h^2-k^2$ and by (4) the left side has limiting absolute value at most 2. Consequently $h=1$ and $k=0$, since the next possible absolute difference of squares of integers of opposite parity is 3. The displayed equality now gives $R>S$. In particular the midpoint $Q_r$ has the smaller of the two alternating radii.

The same conclusion holds for the chosen triple at $P_{i+1}$, using the very same finite $Q$ segment and rotation center. Its midpoint index $r'$ therefore has the same parity as $r$. Subtracting (5) for the two pins gives $\alpha=\beta(r'-r)$ and hence $\alpha\ge2\beta$. Repeating the argument with the two tails interchanged gives $\beta\ge2\alpha$, impossible. This proves the proposed theorem.
