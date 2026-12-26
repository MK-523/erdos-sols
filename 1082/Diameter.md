# The diameter when very few radii can be large

**Proposed theorem.** Let $P$ be a set of $n\ge4$ points of the Euclidean plane without a collinear triple, and let $D(P)$ count positive distances. Then
$$
 D(P)>\max\{219n/625,\ 0.35064n-0.32\}.
$$
In particular $D(P)\ge349n/996$. The requested half bound in [Erdős 1082(i)](https://www.erdosproblems.com/1082) remains unresolved by this argument.

The second estimate is [Shifted.md](Shifted.md). Take a least counterexample to the first estimate, writing $C=219/625=0.3504$. For $4\le n<137$ we have $\lfloor Cn\rfloor=\lfloor7n/20\rfloor$, so [SevenTwentieths.md](SevenTwentieths.md) applies. At $n\ge1334$ the second estimate suffices. Thus $137\le n\le1333$. A deletion of $j$ points leaving at least four loses at most $Cj$ lengths. In particular two deletions cannot erase a length, and five cannot erase two.

## A sparse diameter lemma

Use the normalization and notation of [Tail.md](Tail.md), in particular $r_x=|x|^2-1$, $\sum_x r_x^2=nt$. At a given length $d$, put $z=d^2/4$ and $v=z-1$. We claim
$$
 v\ge4,\qquad 8v^2>nt
 \quad\Longrightarrow\quad d\text{ is the diameter and }m_d\le30/n .
$$
By [Radius.md](Radius.md), any length other than the diameter has $(z-1)_+^2\le(n-8)t/8$, so only the bound on its multiplicity remains.

Let $G$ be the graph of diameter edges. The diameter count of [Finite.md](Finite.md) applied to the incident vertices bounds the number of edges by their number. It therefore suffices to show that at most 15 vertices are incident. Write $x=\max_i r_i/v$ and $w=1/v\le1/4$. We have $1\le x\le2$. Indeed each edge has $r_i+r_j\ge2v$. On deleting a vertex of maximum radius the remaining graph has no one-vertex cover. It has two disjoint edges or a triangle, since a pairwise intersecting family of edges without a common vertex contains a triangle. Either case costs at least $4v^2$ in the sum of squared centered radii. For the triangle use $\sum_{i\text{ in triangle}}r_i\ge1+4v$ by the centroid identity. Hence $x^2<4$.

For every incident vertex $i$, the triangle inequality gives
$$
 \frac{r_i}{v}\ge y(x,w)
 =\left(2\sqrt{1+w}-\sqrt{x+w}\right)^2-w
 =4+x+4w-4\sqrt{(1+w)(x+w)} .
$$
The difference of square roots being squared is positive here. The function decreases with $x$ and is nonincreasing in $w$, by differentiation and the arithmetic-geometric mean inequality.

Suppose 16 or more vertices are incident. Because $G$ has no two-vertex cover, the case analysis in [Radius.md](Radius.md) gives one of these possibilities.

* There are three disjoint edges on six vertices $S$. They contribute at least $6v^2$ in the sum of squared centered radii.
* There is a five-cycle, or a triangle and a disjoint edge, on five vertices $S$. Their sum of centered radii is at least $[5.52+0.52w]v$, since $10-2\sqrt5>5.52$ in the cycle estimate there. Their sum of squared centered radii is again at least $6v^2$.
* Two equilateral triangles share an edge. The two remaining vertices are separated by $\sqrt3\,d$, contradicting the diameter.

If a vertex attaining $x$ is outside $S$, then $x<\sqrt2<3/2$. Hence $y(x,w)\ge y(3/2,1/4)>1/2$. At least ten incident vertices outside $S$ now contribute more than $2v^2$, which is impossible.

If the vertex is in the six-point set, its matched neighbor contributes at least $(2-x)^2v^2$ and the other two edges together contribute at least $4v^2$. In the five-point case apply Cauchy–Schwarz on the four other vertices. Dividing by $v^2$ and counting the incident vertices outside $S$ gives, respectively,
$$
 8>6+2(x-1)^2+10y(x,w)^2,\qquad
 8>x^2+(5.52+0.52w-x)^2/4+11y(x,w)^2 .
$$
Both inequalities are impossible. The function `diameter_count()` in [diamond.py](diamond.py) checks the rectangle $[1,2]\times[0,1/4]$ in 2,500 squares of side $1/100$. It evaluates a positive lower bound on $y$ at the upper-right corner by rounding the square root up at scale $10^7$. For $x^2,(x-1)^2$ it uses the smaller $x$, and for the square of $5.52+0.52w-x$ the smaller $w$ and larger $x$. The resulting lower bounds exceed eight throughout. This proves the claim.

## Interval proof

Use the arguments of [Integer.md](Integer.md) with $\alpha\le C$ and the same $C$ for deletion. We have $1/23\le\epsilon\le0.06$, since $3C-1+1/137<0.06$. The small-$t$ comparison with $0.351$ from [Affine.md](Affine.md) applies, so $t>0.015$. For $Z_*=\max_d (3-m_d)_+$ we have
$$
 H\le0.1536+(3-Z_*^2)u.
$$
If $Z_*\le\sqrt3$, use $H\le0.18$. Otherwise $(2+16CZ_*)H\le(2+16CZ_*)(0.1536+(3-Z_*^2)/1333)$, increasing up to $Z_*=3$ where it is less than $2.81$. Since $16H\sqrt{CU}\le16(0.12)\sqrt{0.3504(0.06)}<0.28$, we obtain
$$
 0.19V^2\le0.28V+0.18(2.624),\qquad V=\sqrt t/L.
$$
This gives $V<2.8$ and $t<16$.

Each record has the format of [Uniform3503.md](Uniform3503.md). The [checker](check_3504.py) uses the local inequality of [Shifted.md](Shifted.md) on $0\le z\le Z$ with any $m,\ell\ge0$. It verifies $8(Z-1)^2\ge n_1 T$, where $n_1$ and $T$ are the upper endpoints for $n$ and $t$. If $6(Z-1)^2\ge(n_1-6)T$ this suffices by [Radius.md](Radius.md).

In all other records the program also verifies $Z\ge5$. Thus for $z>Z$ the sparse diameter lemma applies. We need only consider
$$
 Z\le z\le 1+\sqrt{(n_1-6)T/6},\qquad 0\le m\le \delta=30/n_0
$$
where $n_0$ is the lower endpoint. [diamond.py](diamond.py) rounds the upper endpoint in $z$ outward and checks this extra strip in homogeneous coordinates. Besides the unrestricted quartic test, it can use the following identity with $b=m/\delta\in[0,1]$:
$$
 A m^2-Bm+D
 =D(1-b)^2+(2D-\delta B)b(1-b)+(D-\delta B+\delta^2 A)b^2 .
$$
The three coefficients are checked by their polarized vertex entries. As before one may replace polarized entries of $B$ by their positive parts. The code accounts for the additional integer scale used on $A$. Only the original quadratic penalty branch is needed on this extra strip. Thus all distances of the chosen set satisfy the local inequality.

The remaining corner argument is unchanged, with $C=0.3504$ for both $\alpha$ and the deletion coefficient. The 239 records in [rows3504.txt](rows3504.txt) cover every integer $137\le n\le1333$ and all $0.015\le t\le16$. The necessary inequality fails on all rectangles. After checking [Shifted.md](Shifted.md) and its inputs, run `python3 check_3504.py` with assertions enabled. The program inspects 157,092 triangles at maximum depth 12. The minimum corner margin exceeds $4.42\cdot10^{-8}$. The intermediate bounds for $0.3501$ and $0.3503$ are not needed as inputs.

## Rounding

For $k=D(P)$, $625k-219n$ is a positive integer. For $n\le996$ this gives $k/n\ge219/625+1/(625\cdot996)=349/996$. Equality $625k-219n=1$ requires $n\equiv371\pmod{625}$, impossible for $997\le n\le1342$. In this interval the stronger numerator two suffices. From $n=1343$ onward use $(0.35064-349/996)n>0.32$.
