# A sharp bound for any fixed number of concentric circles

**Research draft.** Let $P$ be a finite set in the plane with no three points collinear. Around any point $O$, let $R\ge1$ be the number of occupied positive radii and put $N=|P\setminus\{O\}|$. On the $i$th radius let $A_i$ be the nonempty set of angles in $\mathbb R/2\pi\mathbb Z$, and $a_i=|A_i|$. Define
$$
 B_{ij}=(A_i-A_j)\cup(A_j-A_i),\qquad b_{ij}=|B_{ij}|,\qquad
 F=\sum_{1\le i\le j\le R} b_{ij}.
$$

**Theorem.** Write
$$
 q_R=2^{R-1},\qquad c_R=R-1+1/q_R.
$$
Then
$$
 F\ge c_R N. \tag{1}
$$
For each fixed $R$, the number $D(P)$ of distinct positive distances satisfies
$$
 D(P)\ge \left(\frac{R-1}{2}+2^{-R}\right)N-O_R(1). \tag{2}
$$
This leading constant is sharp, with examples at every sufficiently large $N$. If $O\in P$ the stronger bounds $F\ge RN$ and $D(P)\ge RN/2-O_R(1)$ hold, again with sharp leading constants under that additional condition.

The angular inequality (1) holds at all sizes, even with varying $R$. It needs only that each line through $O$ contains at most two of the counted sites. The passage from (1) to (2) uses just the coincidence bound in [Classification.md, §1](Classification.md#1-loss-from-coincidences-between-different-pairs-of-radii). Indeed we may assume $D(P)\le (R+1)N$, in which case that section gives $D(P)=F/2+O_R(1)$. No structural theorem about other centers or growth of the distance count is needed here.

We give the equality cases of (1) and a stability statement. In particular, for fixed $R$ and all sufficiently large $N$ the **exact minimum of the angular sum**, with no requirement to include $O$, is
$$
 ( (R-1)q_R+1 )\left\lceil N/q_R\right\rceil. \tag{3}
$$
Equation (3) concerns $F$. The loss from common lengths between different pairs of radii matters for the exact minimum of $D(P)$.

## 1. The largest circle

Order the populations so that $a_1\ge\cdots\ge a_R$. Write $A=A_1$, $a=a_1$ and
$$
 r(t)=|\{(x,y)\in A^2:x+y=t\}|.
$$
For each $B=A_j$ of size $b\le a$, write $d=a+b-b_{1j}$. Fix $u\in B$. The two sets $A-u$ and $u-A$ have size $a$ and their intersection has size $r(2u)$. Their union is contained in $B_{1j}$. Consequently
$$
 r(2u)\ge 2a-b_{1j}=a-b+d.
$$
Also $b_{1j}\ge a$, so $d\le b$. Summing and using $(a-b)(b-d)\ge0$ gives
$$
 \sum_{u\in A_j}r(2u)\ge b(a-b+d)\ge ad. \tag{4}
$$
This includes $j=1$ and allows negative $d$.

Each doubled angle $2u$ represents a single unoriented line through $O$. Counting all the $A_j$ with multiplicities, at most two sites give each such value. Since $\sum_t r(t)=a^2$, (4) implies
$$
 \sum_{j=1}^R(a+a_j-b_{1j})\le 2a.
$$
Together with $b_{1j}\ge a$ this yields
$$
 \sum_{j=1}^R b_{1j}\ge\max\{Ra,(R-2)a+N\}. \tag{5}
$$

## 2. Induction

For $R=1$ we have $F=b_{11}\ge N=c_1N$. For $R\ge2$, remove the largest circle and apply induction. By (5),
$$
 F\ge c_{R-1}(N-a)+\max\{Ra,(R-2)a+N\}.
$$
The first branch of the resulting maximum is strictly increasing in $a$, the second strictly decreasing, since $R-2<c_{R-1}<R$. They meet at $a=N/2$ with value $c_R N$ by $2c_R=R+c_{R-1}$. This proves (1). More precisely, the displayed bound exceeds $c_R N$ by
$$
 \begin{cases}
 (R-c_{R-1})(a-N/2),& a\ge N/2,\\
 (c_{R-1}-R+2)(N/2-a),& a\le N/2 .
 \end{cases} \tag{6}
$$

If $O\in P$, each doubled angle occurs at most once among the noncentral sites. In (5) we now have the lower bound $(R-1)a+N$. Induction with coefficient $R-1$ on the remaining circles gives $F\ge RN$. This also works whenever at most one site lies on each unoriented line through the center.

## 3. Equality of the angular sum

Let $H_h$ be the subgroup of angles of order $h$. A coset $\theta+H_h$ forms a regular $h$-gon of directions, allowing $h=1,2$. Its half-step coset is $\theta+\pi/h+H_h$. Their union is $\theta+H_{2h}$.

For $R=1$ equality in (1) holds exactly for a full coset. For $R\ge2$, after ordering the circles, equality holds exactly for the following patterns, subject to the assumed line condition.

* For some integer $t\ge1$ we have $N=2^{R-1}t$. The populations are $h_i=2^{R-1-i}t$ for $1\le i\le R-1$ and $h_R=t$.
* Each $A_i$ is a full coset $\theta_i+H_{h_i}$. Choose the first freely. At each $i<R$ take $A_{i+1}$ to be a coset of $H_{h_{i+1}}$ inside the half-step coset of $A_i$. If $i=R-1$ and $t$ is odd, one may instead take $A_R=A_{R-1}$.

Indeed equality forces $a=N/2$ at every removal with at least two circles, by (6), and also forces equality in every remaining problem. The row bound must attain $Ra$, so $b_{ij}=a_i$ for every $i\le j$. In particular $A_i-A_i$ has size $a_i$. Every translate $A_i-u$ for $u\in A_i$ then equals $A_i-A_i$, so this difference set is a subgroup and $A_i$ is a full coset.

With $A_i$ a full coset, $b_{ij}=h_i$ forces all of $A_j$ into a single coset of $H_{h_i}$, either $A_i$ or its half-step coset. In fact for each $u\in A_j$ the cosets $A_i-u$ and $u-A_i$ must both coincide with $B_{ij}$. For even $h_i$ the antipode of every direction of $A_i$ already belongs to $A_i$, leaving no room on those lines. Only the final pair can have odd preceding size. There both allowed choices occupy each available line exactly twice.

Conversely each later coset is contained in the specified one of the two cosets at every earlier stage. Indeed whenever the size halves, the union of the next coset with its half-step coset equals the preceding half-step coset. Thus $b_{ij}=h_i$ throughout $i\le j$ and the induction is an equality. For the line condition, a filled even coset uses two sites on each of its lines and has disjoint lines from its half-step coset. The last pair, of equal sizes, obeys the same condition also when $t$ is odd. This verifies the needed bound on all lines through $O$.

## 4. Realization and distance counts

Take any equality pattern of §3 with $O$ outside $P$. Use a common rotation to make all angles rational multiples of $2\pi$. For a concrete example take the first coset $H_{h_1}$ and at each step choose the next coset to contain the angle $\theta_i+\pi/h_i$. Take the radii
$$
 r_i=\pi^{2^{i-1}},\qquad 1\le i\le R.
$$
Any positive transcendental base would do.

There are no collinear triples. For three points with three different radii the determinant of collinearity is a sum of the three pair products of radii multiplied by signed sines of angular differences. All these coefficients are algebraic and the three exponents of $\pi$ are distinct, so vanishing requires all three points to be on one line through $O$. This was excluded in §3. With two points on one circle the coefficient at the square of that radius must vanish, so the two points are antipodal. Their line already contains the two points. Three points on one circle are immediate.

There are no common positive lengths between different unordered radius pairs. The squared length polynomial for a nonzero chord of one radius is a monomial. For two different radii it has distinct smallest and largest exponents, those of the endpoint squares, both with coefficient one. These data distinguish the pairs by transcendence.

For the pattern of §3 the self-pair on layer $i$ gives $\lfloor h_i/2\rfloor$ lengths. For $i<j$ and even $h_i$, the half-step coset of differences has no fixed points under inversion and gives $h_i/2$ lengths. For the final two layers of odd size $t$ the difference set has one fixed point, zero or $\pi$, giving $(t+1)/2$ lengths. Thus
$$
 D(P)=\lfloor F/2\rfloor=\lfloor c_R N/2\rfloor.
$$
For $R=1$ this follows from the ordinary chord count. The same construction at the next multiple of $q_R$ followed by deletion of fewer than $q_R$ points gives the leading constant in (2) at every sufficiently large $N$, retaining all radii.

For the case $O\in P$ choose an odd integer $t$, take $A_i=\theta_i+H_t$ with $\theta_i=2\pi i/(2Rt)$ and the same transcendental radii. Since $2(\theta_i-\theta_j)\notin H_t$ for distinct $i,j$, the unoriented lines on different layers are disjoint. Odd size prevents antipodes within a layer. The preceding determinant argument applies to noncentral triples as well. Each self-pair gives $b_{ii}=t$, and each mixed pair has $b_{ij}=2t$ from disjoint cosets. Hence $F=RN$ with $N=Rt$. The $R$ radii are additional distances, since none is a chord on its own odd polygon (that would need a step of order six), and transcendence excludes collisions elsewhere. We get $D(P)=R(N+1)/2$. Taking the next odd $t$ with $Rt\ge N$ and deleting fewer than $2R$ sites gives the sharp leading constant at all sufficiently large orders with a central site.

## 5. Stability and the exact rounded angular minimum

For fixed $R$ and $K$, suppose
$$
 F\le c_R N+K.
$$
For sufficiently large $N$ depending only on $R,K$, the angles are obtained by deleting $O_{R,K}(1)$ sites from a pattern of §3. This assertion concerns the angular configuration. Completion on the original radii could introduce collinearities away from $O$.

To see this, (6) at each step gives
$$
 a_i=\tfrac12\sum_{j=i}^R a_j+O_{R,K}(1)\quad (i<R)
$$
because the row slack and the excess in the remaining problem are both nonnegative and at most $K$. Thus all sizes are $\gg_R N$, the successive ratios $a_i/a_{i+1}$ tend to two except for the last ratio tending to one, and each row for $i<R$ differs from $(R-i+1)a_i$ by $O_{R,K}(1)$ by (5). The same last bound for the final row is the one-circle excess. As each summand is at least $a_i$,
$$
 b_{ij}=a_i+O_{R,K}(1)\qquad(i\le j). \tag{7}
$$

For any finite nonempty set $A$ in an abelian group with $|A-A|<3|A|/2$, the difference set is a subgroup. Indeed for $d=x-y\in A-A$, the two sets $A-x,A-y$ inside $A-A$ have intersection of size greater than $|A|/2$. Thus more than half of $u\in A$ have $u+d\in A$. For two differences $d,e$ choose a common such $u$, giving $d-e\in A-A$. Apply this to each diagonal of (7). We obtain
$$
 A_i\subseteq C_i=\theta_i+H_{h_i},\qquad
 h_i=b_{ii}=a_i+O_{R,K}(1).
$$

For $i<j$, (7) is strictly less than $2a_i$ for large $N$. If $A_j$ met two cosets of $H_{h_i}$, two disjoint translates of $A_i$ would be in $B_{ij}$. If it met only one, but inversion sent the difference coset to a different one, again there would be two disjoint sets of size $a_i$. Therefore $A_j$ lies in $C_i$ or its half-step coset. In particular $H_{h_j}=A_j-A_j\subseteq H_{h_i}$, and the same containment of cosets holds for all of $C_j$. The ratios $h_i/h_{i+1}$ are integers with the above limits. For sufficiently large $N$ they are exactly two down to the final ratio one.

At even $h_i$, the full coset $C_i$ has only $h_i/2$ lines, with all but $O_{R,K}(1)$ of their $h_i$ possible site positions already used in the line count. No later layer can fit on these lines. Thus the completed cosets follow exactly the rules of §3, including the two options at the last pair of odd size. Put $N'=\sum_i h_i$. For each $i\le j$ we have $a_i+a_j>h_i$ for large $N$, so the difference coset is full by the pigeonhole principle within $H_{h_i}$. Hence
$$
 F=\sum_{i=1}^R (R-i+1)h_i=c_R N',\qquad
 q_R\mid N',\qquad N\le N'=N+O_{R,K}(1). \tag{8}
$$
Conversely deleting boundedly many sites from such a full pattern keeps the difference cosets full for large $N$. For fixed $R$, (2) is therefore attained up to an additive bounded error precisely by bounded deletions from the indicated angular patterns, assuming the no-three-collinear condition on the retained points. Indeed a distance count within bounded error forces the angular hypothesis by [Classification.md, §1](Classification.md#1-loss-from-coincidences-between-different-pairs-of-radii), and a bounded deletion has $D(P)\le F/2+O_R(1)$ by the cosine formula.

Finally, the construction at $N'=q_R\lceil N/q_R\rceil$ gives $F\le c_R N'$ by deletion. Thus an angular minimizer satisfies the stability hypothesis with $K=c_R q_R$. By (8) its sum is $c_R$ times a multiple of $q_R$ at least $N$, proving (3). Equality in (3) at large orders is exactly deletion from a pattern at that next multiple, with all the preceding stipulations.
