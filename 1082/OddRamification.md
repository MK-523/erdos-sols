# Half the order from odd ramification

Let $P$ be a set of $n\ge 2$ points of the Euclidean plane with no three collinear, and let $D(P)$ count its positive distances. Suppose that after a similarity the points belong to a subfield $E\subseteq\mathbb C$ stable under complex conjugation. Assume $E$ has a nonarchimedean valuation preserved by conjugation, with conjugation acting trivially on its residue field $F$.

**Theorem.** In residue characteristic zero, $D(P)>n/2$ for $n\ge3$. In residue characteristic $p\ge11$,
$$
\begin{aligned}
  D(P)&> n/2 &&(3\le n\le p-2),\\
  D(P)&\ge\lfloor n/2\rfloor &&(2\le n<8p).
\end{aligned}
$$
The residue field need not be a prime field. This complements the characteristic-two argument, in which a pin can distinguish residue classes directly. Here a squared distance distinguishes a residue difference only up to sign.

In particular, normalize a baseline to $0,1$ and let the normalized squared distances generate $K\subseteq\mathbb R$. For any third point $w$, let $\Delta=|w|^2-(\operatorname{Re} w)^2$. Polarization puts $\operatorname{Re} z$ and $\operatorname{Im} z/\operatorname{Im} w$ in $K$ for every site $z$, so we can take $E=K(\sqrt{-\Delta})$. A discrete valuation of $K$ with odd value on $\Delta$ suffices. Indeed the two terms of $a+b\sqrt{-\Delta}$, with $a,b\in K$, have distinct values when nonzero, one integral and one half-integral. The smaller gives the extended valuation, preserved by conjugation, and every integral element reduces to the residue of its $a$-term. This formula is multiplicative since the product of the two least terms is uniquely least. Thus, for rational normalized squared distances, any prime $p\ge11$ with $p>n/8$ appearing to odd exponent in $\Delta$ gives the half bound. For a rational function field $K=\mathbb Q(t_1,\ldots,t_s)$, an irreducible polynomial appearing to odd exponent already gives the strict bound in residue characteristic zero.

## Residues and a target count

The valuation hypothesis is inherited by subsets. At each use, translate by one site and divide by a nonzero difference of minimum valuation. All sites now have integral coordinates in the valuation ring, with at least two different residues. Equal distances give equal squares of the differences of endpoint residues, hence equal differences up to sign.

Let $P_i$ be the class of sites with residue $i\in F$, and write $a_i=|P_i|$, $a=\max_i a_i$, $R=\{i:a_i>0\}$. Let $k=D(P)$, and let $u$ count all lengths within classes, taking their union. The other $v=k-u$ lengths occur across classes. For each $d\ne0$ let $B_d=B_{-d}$ be the number of lengths with residue difference $\pm d$. Put $B_0=a$, so $\sum_d B_d=a+2v$. All sums over $F$ have finite support.

Let $I(X,Y)$ count instances of a pin in $X$ equidistant from two distinct unordered targets in $Y$. A base has at most two witnesses on its perpendicular bisector. A nonempty class of $r$ equidistant targets contributes $\binom r2\ge r-1$. For a class $P_j$ of size $c$, we get
$$
 I(P,P_j)\le c(c-1),\qquad I(P_j,P_j)\ge c(c-1-u),\qquad
 I(P\setminus P_j,P_j)\le c\min(u,c-1).
 \tag{1}
$$
For a largest class and $b=n-a$ outside pins, Cauchy–Schwarz on the at most $bv$ distance classes with total size $ab$ gives
$$
 \tfrac{ab}{2}(a/v-1)\le au,\qquad k\ge u+\frac{ab}{b+2u}.
 \tag{2}
$$
These are the target counts also used in the cut argument.

Suppose $a\ge n/2$ and inductively $u\ge\lfloor a/2\rfloor$. For $n\ge4$, the right side of (2) increases for $u\ge(a-1)/2$ since $(n-1)^2>2ab$. Hence
$$
 k\ge (a-1)/2+ab/(n-1)>(n-1)/2.
 \tag{3}
$$
For the strict bound below we use $u\ge a/2$, which works in (2) also at $n=3$. It gives $k\ge a/2+ab/n\ge n/2$, strictly unless $a=b$ and $u=a/2$.

## A bound from translating the class sizes

For each occupied $i$ define
$$
 L_i=\sum_{d\in F}(a_{i+d}-B_d)_+,\qquad
 g=n-2k,\qquad f(c)=c(u+1-c)_+.
$$
For every pin of residue $i$, the number of repeats within each other target class $P_{i+d}$ is at least $(a_{i+d}-B_d)_+$. Thus (1) yields
$$
 \sum_i a_i L_i\le nu-\sum_j f(a_j),\qquad
 L_i\ge n-a_i-2v=2u-a_i+g.
 \tag{4}
$$
The second inequality sums the untruncated differences over $d\ne0$.

For $h\ne0$ put $V(h)=\tfrac12\sum_d |a_d-a_{d+h}|$. For distinct occupied $i,j$, adding the positive parts at each $d$ dominates their untruncated maximum, so
$$
 L_i+L_j\ge n+V(j-i)-(a+2v)=2u+g-a+V(j-i).
 \tag{5}
$$
In characteristic zero, the sequence of sizes along a progression of step $h$ through a largest class goes from zero up to $a$ and back to zero. Hence $V(h)\ge a$. In characteristic $p$ this progression is cyclic of size $p$, and
$$
 V(h)\ge a-\min_{t\in\mathbb F_p}a_{i_*+th}
 \quad\text{for any fixed }i_*\text{ with }a_{i_*}=a.
 \tag{6}
$$

If $a\le n/2$, pair each site of a list grouped by residue with a site $\lfloor n/2\rfloor$ positions later, cyclically. This is a permutation with different residues in every pair. Consequently whenever $V(h)\ge a-m$ for all $h\ne0$, (4) and (5) imply
$$
 \sum_j f(a_j)\le n(m-g)/2.
 \tag{7}
$$

## Strict bound at small orders and in characteristic zero

Induct on $n\ge3$, using $D=1$ at order two. Assume characteristic zero or $n\le p-2$. For $a\ge n/2$, (2) and induction prove the strict bound except possibly $a=b=2$, $u=v=1$. In this case all four cross lengths are equal and the two internal lengths are equal. The two segments bisect each other perpendicularly, giving a square. The ratio of consecutive directed sides is a square root of $-1$ sent to its negative by conjugation. Its residue is nonzero, contradicting trivial residue conjugation in characteristic different from two.

For $a<n/2$, (6) gives $V(h)\ge a$ since the support has fewer than $p$ elements, and the same holds in characteristic zero. By (7), $g\le0$. Suppose equality. Now $n$ is even. Any two sites of different residues can be prescribed as a pair, since after their removal each class has size at most $n/2-1$ and the remaining sites pair by the same cyclic construction. Hence (4) and (5) force
$$
 V(j-i)=a \qquad(i,j\in R,\ i\ne j).
$$

To see the contradiction, write $R_t=\{i:a_i\ge t\}$. The quantity $V(h)$ is the sum for $1\le t\le a$ of the numbers of elements of $R_t$ whose predecessor at step $h$ is outside $R_t$. Every term is positive, as no finite progression orbit is fully occupied. Equality forces the support $R=R_1$ to be one interval of step $h$ for every nonzero difference of occupied residues. Choose one such difference $h$. The interval has at least three elements since $a<n/2$, so $2h$ is another difference. Its first two elements both have predecessor at step $2h$ outside the interval, since in finite characteristic its size is at most $p-2$. This is impossible.

## A local bound at order seven

For $p\ge11$, seven sites under the field hypothesis determine at least five lengths. To see this, suppose $k\le4$ and write $r=|R|$. First
$$
 v\ge\min(r,6)-1.
 \tag{8}
$$
Indeed for $q=\min(r,6)$ choose $S\subseteq R$ of size $q$. If $|S-S|\le2q-2$, enlarge $S-S$ to a set $T$ of size $2q-2$ in $F$. The polynomial $\prod_{t\in T}(X-Y-t)$ vanishes on $S\times S$, yet its coefficient of $X^{q-1}Y^{q-1}$ is $(-1)^{q-1}\binom{2q-2}{q-1}\ne0$ since $2q-2<p$. This is impossible. Reducing in each variable modulo $\prod_{s\in S}(X-s)$ and its counterpart in $Y$ preserves this coefficient of highest total degree, whereas the reduced polynomial must vanish identically by interpolation. Every crossing length contributes at most two nonzero differences, proving (8).

For $a=1$ this is already impossible. For $a\ge4$, the strict bound on the largest class gives $u\ge3$. Size six gives $u\ge4$ and leaves no crossing length. For sizes four or five, at most one crossing length remains, which would put all points in the largest class on the perpendicular bisector of two outside pins. For $a=3$ we have $u\ge2$, $v\le2$ and $r\ge3$. Thus $r=3$ and $v=2$. Every pair of classes has just one crossing length, since (8) was proved by counting different signed residue differences. At least two classes have sizes at least three and two, respectively, giving the same bisector contradiction. Finally, $a=2$ gives $r\ge4$, $v\le3$, so $r=4$ and $v=3$. Again each pair of classes has just one crossing length. There are three two-point classes. The three segments they define would have to be pairwise perpendicular, which is impossible.

## Orders below eight times the residue characteristic

Suppose $p\ge11$. Take a counterexample of least size $n<8p$ under the field hypothesis. Deleting one point shows $n$ is even and $k=n/2-1$, so $g=2$. By induction $u\ge\lfloor a/2\rfloor$, and (3) gives $a<n/2$.

We first show
$$
 a\ge u+3.
 \tag{9}
$$
Indeed (4) gives $a\ge u+2$. If equality holds then all occupied classes have size $a$, and every inequality used in (4) is tight. Every pin then sees all $u$ internal lengths, since otherwise the second bound in (1) would improve. Every pin also sees every crossing length. To see this, for each pin sum over target classes with nonzero residue difference $d$. Its number of witnesses counted with pairs in each such class is at least the number of targets minus the number of used lengths there. The latter count of lengths is at most $B_d$, and the sum of all $B_d$ for $d\ne0$ is $2v$. Equality at $n-a-2v=u$ forces every available length to be used in each direction. In particular every site is an endpoint of a diameter, hence an exposed vertex. [Altman's convex polygon theorem](https://doi.org/10.1080/00029890.1963.11990057) gives $k\ge\lfloor n/2\rfloor$, a contradiction. A proof of this input is also given in [Zhou's explicit bounds note, Lemma on the convex hull](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex).

By the strict bound through six and the local bound at seven, (9) precludes $a\le 7$. Thus $a\ge8$ and $u\ge4$. Fix a largest class $i_*$ and put
$$
 m=\max_{h\ne0}\min_{t\in\mathbb F_p}a_{i_*+th}.
$$
By (6) and (7), $2\le m\le n/p<8$. If $m=2$, an occupied class of size two gives $f(2)>0$, contradicting (7). So $3\le m\le7$. Choose a line $H=i_*+\mathbb F_p h$ attaining this maximum. There $f(a_j)\ge m(u+1-a_j)$, so
$$
 m\big(p(u+1)-n\big)\le n(m-2)/2,\qquad
 u+1\le(3/2-1/m)n/p<12-8/m.
$$
Consequently $a\le 2u+1\le19$. If $m=3$ this improves to $a\le17$, so in all cases $2m>a/3$.

It remains to exploit the disjoint length palettes around the class $i_*$. We give the needed form of the many-palette inequality from the companion note on residue classes. Group all outside pins by the unordered pair of opposite nonzero differences $\{d,-d\}$ of their residues from $i_*$. In a group of $s$ pins let $w$ be the number of lengths to the largest class. Its contribution to the outside witness count in (1) is at least $as-sw$ and at least $2as-3sw$, using $\binom r2\ge2r-3$ for nonempty groups. This implies a lower bound $a(F_a(s)-w)$, with
$$
 F_a(s)=\min\{2s,(a+s)/2,a\}.
$$
For $s\le a/3$ use the second estimate. For $a/3\le s\le a$ use weight $(a/s-1)/2$ on the second estimate and the rest on the first. For $s\ge a$ scale the first by $a/s$, using nonnegativity. Since the palettes are disjoint and the outside witness bound is $au$, summing gives
$$
 \sum F_a(s)\le k,\qquad
 \sum\min\{3s,a,2a-s\}\le 2k-(n-a)=a-2.
 \tag{10}
$$
Every group has size at most $2a$, so all summands are nonnegative.

For the $(p-1)/2$ groups on $H$, we have $s\ge2m>a/3$. Thus (10) forces $s>a$ in every one of these groups, as otherwise its term alone would be $a$. Their terms are therefore $2a-s$. Adding just these terms yields
$$
 a-2\ge (p-1)a-\sum_{j\in H\setminus\{i_*\}}a_j\ge pa-n.
$$
This gives $n\ge(p-1)a+2$, which forces $a=8$ since $p\ge11$. We now have $u=5$ by (9) and the strict bound on eight sites.

Write $n=8p-d$ with $d\in\{2,4,6\}$, and let $e$ count sites off $H$. For groups on $H$ the terms of (10) sum to $d+e$, so $d+e\le6$. Every off-line group has size $s\le e\le4$, with term $\min(3s,8)\ge2s$. Hence $d+3e\le6$, giving $e=0$ except possibly $e=1$ when $d=2$.

Each group on $H$ has size at least $s_0=16-d-e$ since the total deficit there is $d+e$. The outside witness count for the largest class is at most $au=40$. Each group on $H$ contributes at least $s_0(8-w)_+$ by the first witness estimate above. Summing and allowing one further length if $e=1$ gives
$$
 4p-1-d/2=k\ge 5+4(p-1)-40/(16-d-e)+e.
$$
For $e=0$, the difference between the right side and the left is respectively $1/7$, $2/3$, $1$ at $d=2,4,6$. For $e=1$ and $d=2$ the difference is $4-40/13>0$. This gives the final contradiction.

The proof leaves open odd residue characteristics small relative to $n$, as well as cases in which no suitable valuation exists. No claim is made here about the stronger pinned question.
