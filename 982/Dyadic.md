# A dyadic criterion for Erdős 982

The counting argument comes from [Wu and Peng, Average pinned distances in the rational plane, Theorem 1 and Proposition 3](https://hexagonmath.org/pdf/2612.00264v1). Here we extend the arithmetic step and describe equality under a general separation hypothesis. This is a written proof with no priority claim.

Let $P$ be a planar set of $n\ge 2$ points, no three collinear. Suppose that, after a similarity, its coordinates lie in a real field $K$ with a discrete valuation $v:K^\times\to\mathbb Z$ for which $e=v(2)$ is positive and odd. Then

$$
 S(P):=\sum_{p\in P}D(p)\ \ge\ n^2/2 .
$$

Hence some point sees at least $\lceil n/2\rceil$ positive distances, one more than required for odd $n$.

This includes **every real number field of odd degree**. Indeed, the [degree formula](https://crypto.stanford.edu/pbc/notes/numberfield/ramification.html) gives $[K:\mathbb Q]=\sum_{\mathfrak p\mid 2}e_{\mathfrak p}f_{\mathfrak p}$, where $e_{\mathfrak p}=v_{\mathfrak p}(2)$ and $f_{\mathfrak p}$ is the residue degree. An odd sum requires an odd ramification index. One odd index suffices even if the degree is even.

## Separating the targets

Set $v(0)=+\infty$. For a difference vector $(x,y)$ put $u=x+y$. Then

$$
 v(x^2+y^2)=\min\{2v(u),\, e+2v(y)\}.
$$

Indeed $x^2+y^2=u^2-2uy+2y^2$. For $uy\ne0$ the displayed valuations have opposite parity and the middle term has valuation strictly above their mean. The zero cases follow directly.

For any subset of size at least two let $k$ be the minimum valuation of its nonzero squared distances. Choose $g(x,y)=x+y$ for even $k$ and $g(x,y)=y$ for odd $k$. Take a minimizing pair $p_0,p_1$ and set $t=g(p_1)-g(p_0)$. Label every site $z$ by the residue of $(g(z)-g(p_0))/t$. The formula above shows that these quotients are integral and the two chosen labels are 0 and 1.

For any two sites, divide their squared distance by $t^2$ for even $k$ or $2t^2$ for odd $k$. Its residue is the square of the difference of the labels, since the other two terms in the expansion have valuation greater than $k$. Squaring is injective in a field of characteristic two. Hence any two targets at equal distance from any pin have the same label.

Separating one label from all others gives two nonempty parts whose positive distance lists are disjoint at every pin. This works afresh in every subset. Call this property hereditary separation.

Another sufficient condition for hereditary separation is a valuation on $K(i)$ fixed by conjugation with residue characteristic two and with conjugation trivial on the residue field. In complex coordinates translate and divide by a nonzero difference of minimum valuation. The normalized sites are integral and include 0 and 1. The residue of $(z-p)\overline{(z-p)}$ is then the square of the residue of $z-p$. The same label argument applies. For number fields this includes ramification of the quadratic extension $K(i)/K$ at a prime above two, since the prime has a unique extension and the residue degree is one.

## The count under hereditary separation

Write $T(X,Y)$ for the sum over pins in $X$ of their numbers of distinct positive distances to $Y$. Let $I(X,Y)$ count pairs of distinct targets in $Y$ equidistant from a pin in $X$, with the pin specified and the pair unordered. Since a distance of multiplicity $j$ loses $j-1\le\binom j2$ entries and each perpendicular bisector contains at most two sites,

$$
 |X||Y|-|X\cap Y|-T(X,Y)\le I(X,Y),
 \qquad I(P,Y)\le |Y|(|Y|-1).
$$

Induct on $n$, starting with $S(P)=2$ for $n=2$. For a separating partition $A,B$ with sizes $a\ge b>0$ we have $a\ge 2$ in the induction step. Thus $T(P,B)\ge ab$, $U=T(A,A)\ge a^2/2$ and $I(B,A)\le U$. At pins in $B$ the sizes of classes in $A$ sum to $ab$ and their squares sum to $ab+2I(B,A)$. Cauchy gives

$$
 T(P,A)\ge U+\frac{(ab)^2}{ab+2U}
 \ge \frac{a^2}{2}+\frac{ab^2}{a+b}
 \ge \frac{a^2+b^2}{2}.
$$

The middle inequality follows since the derivative in $U$ of the first expression is at least $1/2$ for $U\ge a^2/2$. Adding $T(P,B)$ proves the result by separation.

## Equality and the role of the field

For any no-three-collinear set with hereditary separation, equality for $n\ge4$ occurs precisely when $n=2^r$ and the points lie at successive angles $2\pi/n$ around one center, with two alternating positive radii, possibly equal. The geometric description is conditional on hereditary separation.

To see necessity, equality forces $a=b$ and $U=a^2/2$. Swap the halves to obtain equality in the other half too. Equality in Cauchy and $I(B,A)\le U$ forces every cross class to have size two. Also every pair in $A$ has exactly two witnesses in $P$, since $I(A,A)\ge a(a-1)-U$ and $I(B,A)=U$. The same holds in $B$. Iterating shows that $n$ is a power of two. For $n=4$ the two pairs bisect one another perpendicularly, giving a rhombus.

Use induction, keeping the separating halves as the two alternating sets. Let $n\ge8$. Inside $A$ its two halves are regular sets of $a/2$ points about a common center $O$ with possibly different radii. A regular pair here means two opposite points. Each pair in either of these smaller halves already has both witnesses inside $A$. At any pin $p\in B$, the matching in $A$ must therefore pair one point from each smaller half. The sums of squared distances to those halves coincide. For a half of radius $R$ the sum is $(a/2)(|p-O|^2+R^2)$ by its centroid. Hence the radii coincide and $A$ is a regular $a$-gon. Likewise $B$ is regular.

No pin in $B$ can be the center of $A$, since all cross classes have size two and $a\ge4$. The line through such a pin and $O$ reflects the regular $a$-gon onto itself without fixing a vertex. The $a/2$ possible axes each contain at most two pins of $B$, so each contains exactly two.

These lines pair up all vertices of $B$ by chords through $O$. If $O$ is outside the circumcircle of $B$, the line map taking each endpoint to its partner is an order-reversing involution on that circle. Indeed the two arcs between the tangencies are traversed in opposite orders as a ray sweeps the circle. On a regular polygon an order-reversing permutation has index form $j\mapsto c-j\bmod a$. The chords joining such partners are parallel, since their endpoint angle sums agree modulo $2\pi$. This contradicts concurrence of at least two distinct lines. Nor can $O$ lie on the circle, since each line already meets it at two vertices different from $O$. Thus $O$ is inside. All paired chords cross at $O$, so each chord separates the other $a-2$ vertices into equal halves. Its endpoints are antipodal and $O$ is the center of $B$. The edge axes of $A$ now give exactly the claimed angular offset.

Conversely, in such an alternating set, reflection about a pin's radial line pairs all other vertices except the antipode. Thus each pin sees at most $n/2$ lengths and the sum bound under hereditary separation forces equality.

Under the original odd-index hypothesis, $n\ge16$ is impossible at equality. A regular $a$-gon with $a$ a multiple of eight would supply two radii at angle $\pi/4$. Their normalized dot product $1/\sqrt2$ belongs to $K$, since their center is the midpoint of opposite vertices and one divides by a squared radius. This contradicts odd $v(2)$.

This extension does not reach the full real problem. For instance, an equilateral triangle has no separating bipartition. The stronger sum inequality fails there even though Erdős's single-vertex target holds.
