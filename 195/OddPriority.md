# Eventual periodic priorities must be binary

Let $t$ be any injective rank into the natural numbers on the nonnegative integers. Assume there is no nonconstant arithmetic progression $a<b<c<d$ with $t(a)<t(b)<t(c)<t(d)$. This assumption concerns just the increasing direction on one ray.

Fix an integer priority $p$ of period $q>0$, allowing ties. Suppose that for all sufficiently large $x$ and all $y>x$ in either of the bands
$$0\le 2x-y<2q \qquad\text{or}\qquad 0\le 3x-2y<q,$$
we have
$$p(x)<p(y)\quad\Longrightarrow\quad t(x)<t(y).$$

**Theorem.** The priority $p$ is represented by a finite binary tree. At each nonconstant node, one parity has every priority value at most every priority value in the other parity. Restrict to each parity and rescale by $z\mapsto 2z+r$ for $r=0,1$, and the same conclusion holds recursively. All leaves are constant. In particular any odd period forces a constant priority.

The bands have bounded width, one near $2x$ and one near $3x/2$. There is no condition on other pairs or on ties. This rules out a persistent ternary split of the folded odd magnitudes even if the split is enforced only on those bands. Indeed the positive odd ray has coordinates $2z+1$, in which divisibility by three has period three. The theorem leaves room for priorities changing with scale, as well as orders with no such periodic rule.

## Two forced comparisons

Choose $L$ so large that the band rule holds starting at $L/2$, that $L\ge4q$, and that every $a\in[0,2q)$ has smaller rank than every integer $b\ge L/2$. This is possible by injectivity into the natural numbers.

**Descent.** For $c\ge L$ and any residue $u$ with $p(u)<p(c)$, there is $d>c$ in residue $2c-u$ with $t(d)<t(c)$. To see this, take $b$ to be the first integer at least $c/2$ congruent to $u$, and take $a=2b-c$, $d=2c-b$. Then $0\le a<2q$ and the first band gives $t(a)<t(b)<t(c)$. Avoidance forces $t(d)<t(c)$.

One immediate consequence is that for any $b,c$ the two inequalities
$$
 p(2b-c)<p(b),\qquad p(2c-b)<p(c) \tag{1}
$$
cannot both hold. Otherwise starting at any sufficiently large point in residue $b$, descent alternates between residues $b$ and $c$ forever.

**Doubling.** Let $r$ have earliest rank among the integers at least $L$. Descent shows that $p(r)$ is minimal. For any $u$ we have
$$p(2u-r)\le p(u).$$
Indeed choose $a\in[0,q)$ congruent to $2r-u$, and put $c=2r-a$, $d=2c-r$. Then $t(a)<t(r)<t(c)$, so $t(d)<t(c)$. As $3c-2d=a$, the second band excludes $p(c)<p(d)$.

## Odd periods and reduction to powers of two

For odd $q$, doubling about $r$ permutes the residues. The doubling inequality must therefore be an equality at every residue. If $p(c)>p(r)$ anywhere, apply descent with $u=r$. The resulting $d$ has $p(d)=p(c)>p(r)$, so descent can repeat forever. This proves constancy.

For even $q$ restrict to either parity $z\mapsto 2z+s$. The period becomes $q/2$. Each of the two expressions defining the bands transforms by $w\mapsto 2w+s$, giving exactly the required widths for $q/2$. Consequently after $\nu_2(q)$ restrictions every leaf is constant, so $p$ has a period that is a power of two.

## Why every split must separate the priorities

We prove the tree property by induction, the constant case having been proved. Suppose both parity restrictions have it. Each parity therefore consists of a lower and an upper class modulo four, denoted by $E_-,E_+$ for the even side and $O_-,O_+$ for the odd side. If a whole parity is constant, its two classes may be labeled in either order.

Suppose neither parity comes weakly first. We can then choose
$$x\in E_+,\quad y\in O_-,\quad z\in O_+,\quad w\in E_-,$$
with $p(y)<p(x)$ and $p(w)<p(z)$. Applying (1) to the middle pair $x,2x-y$ of the progression starting $y,x$, and then to $z,2z-w$, shows
$$
 p(2x-y)\le p(3x-2y),\qquad p(2z-w)\le p(3z-2w).
$$
Since $2x-y\in O_+$, $3x-2y\in E_-$, $2z-w\in E_+$ and $3z-2w\in O_-$, the four values form a weak cycle and all equal some $m$. Thus both lower classes have priority at most $m$ everywhere, and both upper classes have priority at least $m$ everywhere.

No even and odd pair can both have priority strictly above $m$. Such a pair, as the middle terms of a progression, has its outer terms in the two lower classes, giving (1). Likewise no even and odd pair can both have priority strictly below $m$. Use the pair as the outer terms modulo a power of two divisible by four that is a period of $p$. Division by three is possible modulo this power of two, and the two middle terms lie in the two upper classes, again giving (1).

If $p(x)>m$ then $p(z)\le m$, so $p(w)<m$. The preceding paragraph forces every odd priority to equal $m$. Now $j=(x+w)/2$ is odd since $x,w$ lie in different even classes modulo four. The middle pair $x,j$ contradicts (1), as $2x-j$ is odd and $2j-x=w$. If $p(x)\le m$ then $p(y)<m$ and $p(z)>m$, and the same argument uses the middle pair $z,(z+y)/2$. This proves separation and completes the induction.

[OddPriority.lean](OddPriority.lean) verifies the theorem as `binary_necessary`, with the odd-period case also available as `odd_period`. The file uses Lean 4.33.1 and the standard library. The formal proof of odd-period constancy propagates a lower bound on tail ranks backwards under doubling, which is equivalent to ruling out indefinite descent.
