# A uniform 0.351 bound

**Proposed theorem.** A set $P$ of $n\ge4$ points of the Euclidean plane with no three collinear determines
$$
 D(P)>\max\left\{0.351n,\ 0.3514n-\frac13\right\}.
$$
In particular $D(P)\ge245n/698$. This is a computer-assisted partial result for Erdős 1082(i).

## Which orders remain?

Take a least counterexample to $k=D(P)>Cn$, $C=351/1000$. By [Diameter.md](Diameter.md) and [Positive.md](Positive.md) we must have
$$
 \lfloor Cn\rfloor>\left\lfloor\max\{0.3504n,\ 0.3514n-1/3\}\right\rfloor .
$$
The affine bound suffices from 834 onwards. The comparison leaves 84 orders between 57 and 755, inclusive, with $k=\lfloor Cn\rfloor$ since the real bounds differ by less than one. We use the same notation as in [Positive.md](Positive.md).

For any deletion of $j$ points leaving at least four, at most $Cj$ labels vanish by minimality. In particular, deleting two vertices preserves every length and deleting five cannot erase two. For the tail argument with at most three surviving points we use **two short lengths**. The sum of squared distances over unordered pairs is $n^2$ by the normalization. At least $n(n-2)/4$ pairs therefore have length at most two. If they all have the same length, its graph has average degree $m\ge(n-2)/2$. Two vertices have at most two common neighbors by circle intersection, so counting paths of length two and using convexity gives $m(m-1)\le2(n-1)$. This is impossible in the stated range. Hence for $y\ge0$ at most $k-2\le C(n-3)$ labels can have $v>y$. This gives (1) of [Positive.md](Positive.md) in the remaining deletion cases.

## The radius restrictions

In addition to the bounds of [Radius.md](Radius.md), every $v=(z-1)_+$ satisfies
$$
 6v^2\le nst .
$$
For $v>0$ repeat the first matching argument there, using $\sum_x(r_x)_+^2=nst$. Three disjoint edges cost at least $6v^2$. For a five-cycle or a triangle and a disjoint edge, five vertices have total centered radius at least $(10-2\sqrt5)v$, so their squared positive parts sum to at least $(10-2\sqrt5)^2v^2/5>6v^2$. For two triangles sharing an edge the opposite vertices alone have total centered radius at least $6v$, also sufficient. Thus
$$
 6v^2\le\min\{n-6,ns\}\,t. \tag{1}
$$

## The range of $t$

Write $\epsilon=3k/n-1+1/n$. On the candidate orders use the following bounds $1/23<\epsilon\le E$, $\sqrt{3E}<B$, $\sqrt{t_{\min}}<b$.

| Orders | $E$ | $B$ | $t_{\min}$ | $b$ |
|---|---:|---:|---:|---:|
| 57 through 77 | 0.071 | 0.462 | 0.003 | 0.055 |
| 78 through 134 | 0.065 | 0.442 | 0.008 | 0.090 |
| 135 through 755 | 0.060 | 0.425 | 0.015 | 0.123 |

The proof of [Integer.md](Integer.md) gives $2G_*\le E+\sqrt{3CE}<0.35<3\alpha$. As there,
$$
 \langle (3-m)_+ m\rangle\le 1.5E+1.44\sqrt{CU}-U/4
$$
since $1.5-1/(46C)<1.44$. Also $\sqrt\Delta+2\sqrt{UH}\le \sqrt\Delta+3E-\Delta\le\sqrt{3E}$ since $3E<1/4$. For $t\le t_{\min}$ the small-variance estimate after completing the square gives the contradiction
$$
 1/2\le 3E+1.5E+1.44^2 C/5+1.5t_{\min}+b B<1/2.
$$

Use the upper bound of [Integer.md](Integer.md) with $Z_*=\max_d(3-m_d)_+$ and $V=\sqrt t/L$. For $Z_*\le\sqrt3$ use $H\le0.213$. Otherwise use $H\le 9C-3+(3-Z_*^2)/755$. The latter multiplied by $2+16CZ_*$ is increasing up to $Z_*=3$ by differentiation. Both cases give $(2+16CZ_*)H<2.85$. Also $16H\sqrt{CU}\le16(0.142)\sqrt{0.071C}<0.36$. Therefore
$$
 0.15 V^2\le0.36 V+0.213(2.7),
$$
forcing $V<4$ and $t<32$.

## Rectangles and rounding

Each [record](uniform_split.txt) prepends two integer orders $n_0,n_1$ to the record in [Positive.md](Positive.md). Use the local test (3) of that note for $z\le Z$. If $6(Z-1)^2\ge\min\{n_1-6,n_1b_*\}T$, this suffices by (1). In the other cases the program checks $Z\ge5$ and $8(Z-1)^2\ge n_1 T$. Thus for $z>Z$ the [sparse diameter lemma](Diameter.md) applies. The extra interval is verified up to $1+\sqrt{(n_1-6)T/6}$ for $m\le30/n_0$, using only the first branch of the degree penalty.

Use the same corner check as in [Positive.md](Positive.md) with $h C$ replacing $h(C-u/3)$ and $-x(9C-3+3u)$ replacing $-x(9C-3)$. Check $u=1/n_0,1/n_1$ and $t=t_0,T$. The same concavity and affine dependence apply. The [checker](check_uniform_split.py) restricts to records containing each candidate order and checks the entire rectangle $[0,1]\times[t_{\min},32]$ in $(s,t)$. Consequently a least counterexample is impossible.

Finally the ratio of the least integral $k$ strictly exceeding both lower bounds to $n$ is at least $245/698$ by direct enumeration through $n=1000$. For $n>1000$ use $(0.3514-245/698)n>1/3$. This rounding is attained by the bounds at $n=698$. It does not assert the existence of a set attaining equality.

Run **python3 check_uniform_split.py** with assertions enabled after [Positive.md](Positive.md) and its prerequisites. The 575 records require 332,270 triangle checks to depth at most 13. The minimum corner margin exceeds $0.0000071717$.
