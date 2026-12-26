# Three times the largest zero-sum size when the steps are short

In the bounded integer problem, decompose a largest zero-sum subset of size $H>0$ into minimal cycles $C_i$ as in [Linear.md](Linear.md). Write $q_i=|C_i|$ and $Q=\max_i q_i$. Let $T$ be the remaining labels. Write $L$ for the largest absolute value of any label.

**Corollary.** If $n\ge3H$ and $3QL\le m$, a permutation exists with all partial sums including zero distinct in $[-m,m+s]$.

In fact, a more flexible sufficient condition is that there be $2H$ labels in $T$ of magnitude at most $b$, with $b>0$, such that
$$
 \sum_{x\in C_i,\ x>0} x\le Qb/2\quad\text{for all }i,\qquad
 3Qb\le m,\qquad
 |x|\le m-Qb\quad\text{for every other label of }T.
$$
The corollary follows by taking $b=L$, since the mass of each sign in a cycle is at most the number of labels of its less numerous sign times $L$.

## Pieces with interchangeable order

Use only the $2H$ selected labels in the construction of pieces. As in [Group.md](Group.md), make each $C_i$ into a simple block by inserting one distinct selected label. Place $q_i-1$ further selected labels on each side, assigned by the outward greedy argument of that proof. At outward step $d$ there are at most $q_i-d$ forbidden values and at least $q_i-d+1$ candidates, because one extra label per piece is still budgeted. Give each piece one final selected label on the outside of its left part. This uses exactly $2q_i$ labels per piece and the resulting piece is simple. A zero interval using only that cycle could have length at most $q_i$ and is already excluded.

We may reverse the core of any piece (the block and its two adjacent parts) **before** putting the extra label on the left. This keeps the core simple. The extra label is at distance at least $q_i+1$ in interval length from any possible contact using a cycle step. It therefore introduces no zero interval. Pieces can be arranged in any order with any leftover $T$ labels as individual steps. Indeed, between consecutive cycle blocks lie at least $q_i+q_j-1$ labels of $T$, so the argument of Group.md excludes all remaining collisions.

## Controlling the height

A piece has displacement of magnitude at most $2Qb$. Its positive mass and negative mass are each at most $Qb/2+2Qb\le m$ by the hypotheses. We claim a piece of nonnegative displacement can be oriented so its relative heights never drop below $-Qb$.

Let $z$ be the displacement of its core and $c$ the signed initial extra label. Thus $z+c\ge0$ and $|c|\le b$. Let $D$ be the span of the core's heights, including both endpoints. If the core has positive and negative masses $P,N$, then
$$
 D\le\max(P,N)=\frac{P+N+|z|}{2}
 \le\frac{(3Q-1)b+|z|}{2}.
$$
The last inequality uses the $2q_i-1$ selected labels in the core and total absolute cycle mass at most $Qb$.

If the original core has extreme heights $l,h$ from zero, the reversed core has minimum $z-h$. The two depths below the start thus sum to $D-z$. Choose the orientation with smaller depth. Including the initial extra label the resulting depth is at most
$$
 \max\left(0,\frac{D-z}{2}-c\right)
 \le\max\left(0,\frac{(3Q-1)b+|z|-2z}{4}-c\right)
 \le\frac{(3Q+2)b}{4}\le Qb.
$$
For the penultimate inequality the expression decreases with $z$, so use $z=-c$ and $|c|\le b$. The last uses $Q\ge2$. For pieces of negative displacement apply the same estimate with signs negated, giving upward excursion at most $Qb$.

Now order pieces and individual remaining labels by the bounded sign rule, taking a positive displacement at height at most $s$ and a negative one above $s$. No piece has zero displacement since its $T$ labels form a nonempty subset of a zero-sum-free set. All displacement magnitudes are at most $m-Qb$, so the unit boundary heights lie in $[-m+Qb,s+m-Qb]$. The endpoint ensures the required sign is present until the end. From a height at most $s$ the upward excursion in a positive piece is at most $m$ by the mass bound and its downward excursion at most $Qb$ by orientation. The negative case is symmetric. Consequently every vertex lies in the full band, as required.
