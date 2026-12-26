# A sharp bottleneck for binary extensions

A finite first block on a ray might be assigned a binary order, followed by the *same* comparison rule on later unused pairs. The next theorem rules out this repair even if the first block can have arbitrary holes above its initial interval.

Let $S\subseteq\mathbb N_0$ be finite and $\prec$ a binary order as in [the construction](README.md). Impose the following condition for every ordered pair in $S$.
$$a\prec b,\quad 3b-2a\ge0\quad\Longrightarrow\quad 2b-a\in S\ \text{or}\ 3b-2a\in S.$$
This condition is necessary if both missing continuations on the ray would always be compared by the same binary preference as the first pair. Indeed, their comparison would put them in progression order.

**The largest possible length of the initial interval in $S$ is nine.** For attainment use the following list in occurrence order.

$$30,\ 14,\ 22,\ 6,\ 18,\ 2,\ 10,\ 12,\ 4,\ 8,\ 0,\ 7,\ 3,\ 5,\ 1.$$

One can verify the child comparisons and the condition directly on its 105 ordered pairs. The theorem is about this condition, which an arbitrary enumeration need not obey.

## Proof of the upper bound

Suppose a smallest finite witness contains $[0,9]$. Split it into the preferred parity $2x+r$ and the other parity $2y+1-r$, giving normalized sets $X,Y$. Both contain $[0,4]$. Restricting to a parity, rescaling and dropping an initial interval preserves the condition after translation. Indeed each affine map $z\mapsto 2z+u$ with $u\ge0$ transports the two continuation formulas exactly, and binary preferences restrict to binary preferences. Hence neither normalized set can contain ten consecutive values. Otherwise that interval, after dropping the lower values and translating, would give a smaller witness.

Write $\delta=1-2r$. For $x\in X,y\in Y$, whenever the second index below is nonnegative, we have
$$2y-x+\delta\in X\qquad\text{or}\qquad 3y-2x+\delta\in Y.$$

Within $Y$ let $F,D$ be its favored and disfavored parity subsets, without rescaling, and put $B=\max D\ge3$. Each $i\in F$ below $B$ forces $2B-i\in F$ since the other possible continuation $3B-2i$ has parity $D$ and exceeds $B$. Also for every $t\in F$,
$$x\in X,\quad 3t-2x+\delta>B\quad\Longrightarrow\quad 2t-x+\delta\in X,$$
since the alternative in $Y$ would again be in $D$ above $B$.

* For odd $B\ge5$, use $t=2B,2B-2,2B-4$ and $x=0,\ldots,4$. The three intervals give thirteen consecutive elements.
* For $B=3$ take $t=4,6$. For $\delta=-1$ use $x=0,\ldots,3$ to get $[4,11]$. For $\delta=1$ use $x=0,\ldots,4$ to get $[5,13]$. Both join $[0,4]$.
* For $B=4$ take $t=5,7$ and $x=0,\ldots,4$. These force $[5,13]$ for $\delta=-1$ and $[7,15]$ for $\delta=1$. In the second case $t=3$ with $x=1,2$ gives $6,5$ as well.
* For even $B\ge6$, the two values $t=2B-3,2B-1$ force $[4B-10+\delta,4B-2+\delta]$. This gives nine consecutive values. If $5$ or $9$ is in $X$, use that value of $x$ with the first or second $t$, respectively, to add the preceding integer. If $5\in Y$, then $t=2B-5$ gives an additional overlapping interval. Hence we may assume $5,9\notin X$ and $5\notin Y$.

In the last case, $\delta=1$ is impossible by taking $x=y=4$. For $\delta=-1$, the pair $3\prec4$ within $Y$ forces $6\in Y$ since $5\notin Y$. Now $6\notin X$ since $x=y=6$ would force $5$ in one child. In $X$, the order $0\prec3$ would require $6$ or $9$, and $3\prec4$ would require $5$ or $6$. Thus $4\prec3\prec0$, contradicting separation of parity classes. This completes the descent.

**Corollary.** Such an $S$ contains no ten-term arithmetic progression of any positive step. Otherwise pull the set back along $z\mapsto u+dz$ from the nonnegative integers, with $u$ the first value and $d$ the step. Both continuation formulas commute with this map. The order pulls back to a binary order because multiplication by $d$ shifts the depth by $\nu_2(d)$ and sends the two children of each node into distinct children there. This gives the forbidden initial interval.

The Lean file [BinaryObstruction.lean](BinaryObstruction.lean) verifies the upper bound, the nine-value coverage property and the listed example's ordering. Run `lean BinaryObstruction.lean` with Lean 4.33.1. The corollary above is a written deduction.
