# Farthest targets, ties and the limits of the crossing argument

Let $K$ be the largest number of distinct positive distances from a vertex of a strictly convex polygon with $n$ vertices. Call a vertex a **farthest target** if it is among the farthest vertices from at least one vertex. Write $M$ for the number of farthest targets and $b=n-M$.

The three results here concern [Erdős problem 982](https://www.erdosproblems.com/982).

* A bound on ties at every rank follows from the strict quadrilateral inequalities.
* The conjecture holds when $b\le2$ for even $n$ or $b\le3$ for odd $n$. We prove a quantitative version using Euclidean angles in addition to the crossing inequalities.
* For $n=2m$ there are abstract metrics on cyclically ordered points satisfying every strict crossing inequality with $K=m-\lfloor(m+1)/6\rfloor$. This is sharp among such metrics whose two directed lists of $m$ distances at every pin increase strictly on each parity separately. Thus even the full family of rank bounds from the crossing argument cannot by itself prove the conjecture.

## 1. A budget for ties at the cutoff

Use cyclic order and write $d(u,v)$ for distance. For $p,q,x,y$ in that cyclic order we have

$$
 d(p,x)+d(q,y)>d(p,y)+d(q,x). \tag{1}
$$

Indeed the diagonals meet in their interiors, and going through this intersection gives strict triangle inequalities for the two sides. We use (1) in both orientations of the polygon.

Fix $1\le k\le n-1$. Number the vertices by integers with period $n$. For pin $i$ use representatives $i+1,\dots,i+n-1$ and choose $k$ farthest targets, breaking ties arbitrarily. Sort the chosen indices in increasing order. Let $L_{i,r}$ and $U_{i,r}$ be the smallest and largest possible values in position $r$, for $1\le r\le k$. All the minima are attained simultaneously by breaking the tie at the cutoff toward smaller indices, and all the maxima by breaking it toward larger ones.

**Rank bound.** For each $r$,

$$
 U_{i,r}\le L_{i+1,r},\qquad
 \sum_{i=0}^{n-1}(U_{i,r}-L_{i,r})\le n.
$$

To see this, compare arbitrary selections $A$ at $i$ and $B$ at $i+1$. A displaced index $y\in A\setminus B$ cannot exceed an incoming index $x\in B\setminus A$. In that case $i,i+1,x,y$ would have the order in (1), whereas selection would give $d(i,y)\ge d(i,x)$ and $d(i+1,x)\ge d(i+1,y)$. Thus the sorted lists move componentwise to the right. Sum the inequalities and use $L_{n,r}=L_{0,r}+n$.

At pin $i$ let $s_i$ be the size of the tie class containing the $k$th farthest distance and $t_i$ the number selected from it. If its indices are $a_1<\cdots<a_{s_i}$, the change in the sum of the selected indices is

$$
 \sum_{j=1}^{t_i}(a_{s_i-t_i+j}-a_j)\ \ge\ t_i(s_i-t_i).
$$

Summing the rank bound gives

$$
 \sum_i t_i(s_i-t_i)\le nk. \tag{2}
$$

For $k=1$ we can number just the $M$ farthest targets, retaining them in cyclic order. Their lifted indices increase by $M$ on one circuit, so the same proof gives

$$
 \sum_p(h_p-1)\le M,\qquad
 h_p=\#\{\text{farthest vertices from }p\}. \tag{3}
$$

Indeed all the possible selections in this case already belong to this shorter list.

## 2. How many vertices must fail to be farthest targets?

**Theorem.** If $K<\lfloor n/2\rfloor$, set $\delta=n-1-2K$. Then

$$
 M\delta+b\max(0,\delta+2-b)\ \le\
 b\big(\lfloor n/2\rfloor-1\big). \tag{4}
$$

In particular a counterexample needs $b\ge3$ for even $n$ and $b\ge4$ for odd $n$. Indeed, for even $n$ take $\delta\ge1$ and $b\le2$ in (4), and for odd $n$ take $\delta\ge2$ and $b\le3$.

### A record property

Suppose $t$ sees $v$ among its $k$ farthest vertices, so at most $k-1$ vertices are strictly farther from $t$. Let $p$ be strictly between $t$ and $v$ along either boundary path. Among vertices $x$ strictly between $p$ and $v$ on that path, at most $k-1$ satisfy $d(p,x)\ge d(p,v)$. Indeed (1) in the order $t,p,x,v$ gives $d(t,x)>d(t,v)$ for every such $x$.

In particular, for a pin $p$, every farthest target $v$ other than $p$ that is **not** farthest from $p$ is a strict record from one of the two ends of the list of other vertices starting after $p$. Its distance from $p$ exceeds all earlier distances, or exceeds all later distances. Here one uses a witness $t\ne p$ at which $v$ is farthest.

For each pin $p$, consider the distance classes other than its farthest class. In each class of size $s$, mark the $(s-2)_+$ vertices strictly between the first and last members of this class in the list starting after $p$. Let $L_p$ be the total marked at $p$. Every marked vertex is one of the $b$ vertices that are never farthest targets, by the record property. Moreover

$$
 L_p\ \ge\ n-1-h_p-2(K-1)=\delta+2-h_p. \tag{5}
$$

For a vertex $y$ that is never a farthest target, $L_y\le b-1$, and hence

$$
 h_y-1\ge\max(0,\delta+2-b). \tag{6}
$$

### Bounding the number of pins that mark one vertex

Fix such a $y$. We claim that at most $\lfloor n/2\rfloor-1$ farthest targets $p$ mark $y$.

View all other vertices in their angular order from $y$. Strict convexity gives an angular interval of width less than $180^\circ$, in the same order as the boundary list starting after $y$. If $p$ marks $y$, there are vertices $x$ before $p$ and $z$ after $p$ in this list satisfying

$$
 d(p,x)=d(p,y)=d(p,z).
$$

Whenever $d(y,x)\le d(y,p)$, the angle $xyp$ is at least $60^\circ$, by the cosine rule in this isosceles triangle. The same holds with $z$ in place of $x$.

Choose $q$ farthest from $y$. A farthest target $p$ before $q$ satisfies $d(y,p)\ge d(y,x)$ for every earlier $x$. If $p$ is itself farthest from $y$ this is immediate. Otherwise it must be a strict record from the beginning, since $q$ is later and farther. Similarly a farthest target after $q$ dominates every later vertex.

Call a ray central if its angular distances from the two extreme rays are both at least $60^\circ$.

* Suppose we can choose $q$ on a central ray. For each farthest target $p$ marking $y$ strictly before $q$, draw an arrow $p\to x$ to one earlier witness. After $q$ draw $p\to z$ to one later witness. Each arrow spans at least $60^\circ$. Each side of the ray $yq$ has width less than $120^\circ$, so no two arrows can form a directed path of length two. No vertex receives two arrows. Indeed two pins sending arrows to the same $x$ would both be on the same open boundary path between $y$ and $x$ and on the perpendicular bisector of $yx$. This bisector meets each such path only once, as it crosses the interior of the convex polygon and separates $y$ from $x$. Thus the arrows have pairwise disjoint endpoints, all different from $q$ and $y$.

  If $q$ also marks $y$, it has an earlier and a later witness. Both lie at angular distance at least $60^\circ$ from $q$, so neither can be a source of the other arrows, by the same width bound. Neither can receive another arrow, by the bisector argument. We may therefore count both witnesses for $q$. In either case, if $T$ farthest targets mark $y$, then $2T\le n-2$. Without $q$ we use $2T$ vertices excluding $q,y$. With $q$ we use $2T+1$ vertices excluding $y$.
* Suppose no vertex farthest from $y$ lies on a central ray. None of these vertices can mark $y$, since it would need witnesses at angular distance at least $60^\circ$ on both sides. Reverse the order if necessary so a chosen $q$ is within $60^\circ$ of the first ray, with strict inequality. No farthest target before $q$ can mark $y$, since there is no earlier witness far enough in angle. All farthest targets after $q$ marking $y$ are strict records from the end, with mutually distinct distances below the maximum. Their number is at most $K-1$.

This proves the claim. Sum (5) over the $M$ farthest targets. Using (3), (6) and the claim in succession gives

$$
 M\delta+b\max(0,\delta+2-b)
 \ \le\ M\delta+\sum_{y\ \mathrm{never\ farthest}}(h_y-1)
 \ \le\ \sum_{p\ \mathrm{farthest\ target}} L_p
 \ \le\ b\big(\lfloor n/2\rfloor-1\big).
$$

This proves (4).

## 3. An abstract metric obstruction and its optimality in a subclass

Now suppose $n=2m$. We only require a metric on the cyclically ordered points with the strict crossing inequalities (1). In each direction from each pin consider the list of distances at steps $1,\ldots,m$. Assume for now that within every such list the odd steps increase strictly and the even steps increase strictly.

**Sharp estimate in this class.** The least possible $K$ is

$$
 m-\left\lfloor\frac{m+1}{6}\right\rfloor
 =\frac{5n}{12}+O(1). \tag{7}
$$

### Lower bound

Each equality within one directed list must be between two steps $a$ and $a+g$ of opposite parity. No value occurs three times. Thus the number of equalities is exactly the deficit of the number of distinct entries from $m$.

Charge this equality to the oriented boundary edge $x\to x+1$, using the direction of the list for increasing indices, where $x=p+a$ and $p$ is the pin. Since $g$ is odd, monotonicity on one parity gives

$$
 d(p,x)\ =\ d(p,x+g)\ \ge\ d(p,x+1).
$$

The same undirected edge cannot receive a charge in the other direction. Such a charge would give a pin $q=x+1+a'$ with $1\le a'\le m-1$ and $d(q,x+1)\ge d(q,x)$. The four vertices $p,x,x+1,q$ are distinct and in that order since $a+a'+1<2m$. The two weak inequalities contradict (1).

For one fixed oriented edge, consider two charges with parameters $(a,g)$ and $(a',g')$, with $a<a'$. We must have $g<g'$. Otherwise monotonicity of the parity containing the two later steps gives

$$
 d(p,x+g')\le d(p,x+g)=d(p,x).
$$

But for $p'=x-a'$ we have $d(p',x)=d(p',x+g')$. This contradicts (1) in the order $p',p,x,x+g'$. There cannot be two charges with the same $a$, since that would give three equal distances in one list.

Consequently if an edge receives $r>0$ charges, the last one has $a\ge r$ and $g\ge 2r-1$, so $m\ge3r-1$. The total number of charges is at most $n\lfloor(m+1)/3\rfloor$. There are $2n$ lists, hence some list has at most $\lfloor(m+1)/6\rfloor$ equalities. This proves the lower bound.

The parity condition includes every strict crossing metric satisfying $d(i,i-k)=d(i,i+k)$ for all $i,k$. Indeed for $1\le s\le m-2$ the targets $x=i+s$ and $x+2$ are equidistant from $q=x+1-m$ by symmetry at $q$. Applying (1) to $q,i,x,x+2$ gives $d(i,x+2)>d(i,x)$. Reverse the order for the other list.

### Construction

Label vertices by residues modulo $2m$, and put $w_i=\log 3$ for odd $i$ and $w_i=0$ for even $i$. Let $s(i,j)$ be the shorter step distance around this cycle. Define

$$
 f(0)=0,\qquad f(s)=\log\big(5(2s-1)\big)\quad (1\le s\le m),
$$

$$
 d(i,i)=0,\qquad d(i,j)=f(s(i,j))+w_i+w_j\quad(i\ne j).
$$

The increments of $f$ are strictly decreasing and positive. They start with $\log5,\log3,\log(5/3),\ldots$. This makes $f$ increasing and subadditive for arguments summing to at most $m$. For larger sums reduce the two arguments until they sum to $m$. It follows from the triangle inequality for $s$ that $f\circ s$ is a metric. The nonnegative vertex weights preserve the triangle inequality.

To check strict crossing, let $F(t)=f(\min(t,2m-t))$ for integers $0\le t\le2m$. Its successive differences decrease strictly, including at the midpoint. If the first three cyclic gaps of $p,q,x,y$ are $a,b,c$, the inequality is

$$
 F(a+b)-F(b)>F(a+b+c)-F(b+c).
$$

This compares the sum of $a$ successive differences with the sum shifted $c$ places to the right. The weights cancel. Also the two directed lists at each pin agree entry by entry, and each increases on both parities.

For a fixed pin $i$, every integer $1\le k\le\lfloor(m+1)/3\rfloor$ with $i+k$ odd gives equal entries at steps $k$ and $3k-1$. The first target has weight $\log3$, the second has weight zero, and

$$
 2(3k-1)-1=3(2k-1).
$$

These pairs are disjoint since a smaller step always gives an odd target and a larger step always gives an even one. There are at least $\lfloor(m+1)/6\rfloor$ pairs at every pin. This attains (7).

For example $n=22$ gives $K=9$. For all even $n\ge10$ the construction falls below the conjectured $m$. There is a direct obstruction to realizing this original metric as a strictly convex planar polygon in the given cyclic order. Each triple of consecutive vertices starting at an even index would form an equilateral triangle by the equality for $k=1$ and equality of all sides. Each odd vertex would therefore have exterior turn $120^\circ$, impossible with at least five such vertices in a strictly convex polygon.

The example leaves open how low $K$ can go for a strict crossing metric without the parity assumption. It also leaves the general Euclidean problem open.

## 4. The same comparisons in higher-dimensional Euclidean space

A separate modification gives an example consisting of $n$ affinely independent points in $\mathbb R^{n-1}$. Put $B=\max_{i,j}d(i,j)$ and $H=4nB$. Define $d'(i,i)=0$ and $d'(i,j)=H+d(i,j)$ for $i\ne j$. All comparisons of distances at a pin, including all ties, are unchanged. Each side of (1) increases by $2H$, so both strict crossing inequalities for each cyclic quadruple still hold. Here the cyclic order is just an indexing of the points. The inequalities are numerical conditions on their distances.

For any nonzero real vector $a=(a_i)$ with $\sum_i a_i=0$ we have

$$
\begin{aligned}
 \sum_{i,j}a_i a_j\,d'(i,j)^2
 &\le -H^2\sum_i a_i^2+(2HB+B^2)\left(\sum_i|a_i|\right)^2\\
 &\le \big(-H^2+n(2HB+B^2)\big)\sum_i a_i^2<0.
\end{aligned}
$$

The first term uses $\sum_{i\ne j}a_i a_j=-\sum_i a_i^2$, the second line uses Cauchy–Schwarz, and the last coefficient is $n(1-8n)B^2$.

Fix an index $o$ and form the matrix

$$
 G_{ij}=\frac{d'(i,o)^2+d'(j,o)^2-d'(i,j)^2}{2}
 \qquad(i,j\ne o).
$$

For any nonzero vector $u$ on the remaining indices extend it to $a$ by $a_o=-\sum_{i\ne o}u_i$. Expansion gives $u^\top G u=-\frac12\sum_{i,j}a_i a_j\,d'(i,j)^2>0$. Thus $G$ is the Gram matrix of $n-1$ linearly independent vectors in $\mathbb R^{n-1}$. Taking these vectors as the points indexed by $i\ne o$ and taking $o$ at the origin realizes all the distances $d'$.

Consequently even adding inequalities valid for Euclidean distances in every dimension to (1) cannot yield Erdős's planar bound. The modified example has the same value of $K$ in (7).

## Context

Total monotonicity of the cyclic distance matrix in the farthest-neighbor problem is a classical application of matrix searching. See A. Aggarwal, M. M. Klawe, S. Moran, P. Shor and R. Wilber, [Geometric applications of a matrix-searching algorithm](https://doi.org/10.1007/BF01840359), *Algorithmica* **2** (1987), 195–208. All inequalities used here are proved above. No claim of priority is made.
