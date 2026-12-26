# A single ternary split in the middle window already fails

Suppose an injective rank function lists the windows
$$A=[0,n-1],\qquad B=[-M,-1],\qquad C=[n,2n]$$
in that order, with $n\ge29$ and $M\ge5(n-1)$. Intervening entries are allowed.

**Theorem.** If one residue modulo three in $B$ comes entirely before or entirely after the other two residues, there is an ordered four-term arithmetic progression. The other two residues can be interleaved arbitrarily, and the orders of $A$ and $C$ are unrestricted.

The [three-block coverage conditions](ThreeBlocks.md) provide these windows in affine coordinates. In particular a repair that only separates one child of a ternary node in the middle block cannot work under those conditions.

## Two progressions force a comparison

Write $\prec$ for occurrence order, reversing it throughout the proof if the distinguished residue $r$ comes first. Reversing order preserves four-term avoidance. Thus $r$ is last in $B$ for $\prec$.

Suppose no ordered four-term progression occurs. Take $y,s>0$ and $z\ge0$ with $-y\not\equiv r$, $s\equiv0$ and $z\equiv r$ modulo three. Use the two progressions
$$
\begin{aligned}
&z,\quad -y,\quad -(2y+z),\quad -(3y+2z),\\
&-(2y+z),\quad -(y+s),\quad z-2s,\quad y+2z-3s.
\end{aligned}
$$
Choose the parameters so $z$ is in the window preceding $B$, the last term of the second progression is in the following window, and all other terms are in $B$. For the internal terms it suffices that $3y+2z\le M$ and $0<2s-z\le M$.

The last two terms of the first progression occur in order because only its last term of that pair has residue $r$. Hence $-(2y+z)\prec -y$. Similarly the middle two terms of the second progression occur in order, and its final term comes later. Thus $-(y+s)\prec -(2y+z)$. Combining these gives
$$-(y+s)\prec -y.$$

## Distinguished residue last in occurrence order

The windows for $\prec$ are $A,B,C$. Take $z=r\in\{0,1,2\}$ and $s=3$. Choose $y\in\{n+9,n+10\}$ with $-y\not\equiv r$. Apply the comparison at $y,y+3,y+6$. The largest required magnitude in $B$ is at most $3n+52\le5(n-1)$. The exterior endpoints in $C$ range from at least $n$ to at most $n+11$. We obtain the ordered progression
$$-(y+9),\quad -(y+6),\quad -(y+3),\quad -y.$$

## Distinguished residue first in occurrence order

The reversed windows for $\prec$ are $C,B,A$. Take $s=3\lceil2n/9\rceil$ so $2n\le3s\le2n+8$. Choose $y\in\{1,2\}$ with $-y\not\equiv r$. Apply the comparison twice.

* At $y$ choose $z$ to be the first integer of residue $r$ at or above $\lceil3s/2\rceil$.
* At $y+s$ choose $z$ to be the first integer of residue $r$ at or above $n$.

In each case $n\le z\le n+6$ and $0<2s-z\le M$. The required magnitude $3y+2z$ in the first application is at most $2n+18$. In the second it is $3(y+s)+2z\le4n+18$. The exterior endpoints are respectively $y+2z-3s$ and $y+2z-2s$, both in $A$. Therefore
$$-(y+2s)\prec -(y+s)\prec -y\prec s-y,$$
where the last term lies in $A$. Reversing this progression gives one in occurrence order.

## Verification

[TernarySplit.lean](TernarySplit.lean) proves both cases, all parameter inequalities and the rank reversal in the theorem `ternary`. Run `lean TernarySplit.lean` with Lean 4.33.1.
