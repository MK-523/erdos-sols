# A linear bound on gaps through every fixed integer

**Theorem.** There is a one-sided enumeration of all integers such that every arithmetic progression $a,b,c,d$ in occurrence order, with either sign of the common step $h$, satisfies
$$
 |h|<5|a|,\qquad
 3|h|\le 28\min(|b|,|c|,|d|).
$$
In particular **each integer $x$ belongs to only $O(|x|)$ ordered four-term progressions in all four positions combined**. Zero belongs to none. The position of each $x$ also grows linearly in $|x|$.

This is a separate construction from [the direction theorem](Direction.md). Its ranks may allow progressions of either sign. It controls every fixed integer simultaneously, including progressions whose first term is on the opposite side of zero from the rest.

## Four intervals at each power of three

For $u=|x|>0$ let $s$ be the power of three with $s\le u<3s$. Define the weight by the following table.

| Range of $26u/s$ | Weight $w(u)$ |
| --- | ---: |
| $[26,34)$ | 3 |
| $[34,45)$ | 7 |
| $[45,59)$ | 25 |
| $[59,78)$ | 16 |

Set $w(0)=3$. Order the integers by increasing cost $C(u)=w(u)u$, breaking ties by smaller weight first, then negative first. The two points of each positive radius are consecutive. An injective natural rank is
$$
 t(x)=64 C(|x|)+2w(|x|)+\mathbf 1_{x\ge0}.
$$
Every rank has finitely many predecessors, so sorting gives a one-sided enumeration. All points of magnitude less than $3|x|/25$ precede $x$, and all those of magnitude greater than $25|x|/3$ follow it, proving linear position growth.

## The inversion that controls small starting values

Suppose $4|a|\le|b|$ in a nonconstant progression. Then $b,c,d$ have the same sign. With $B=|b|$, $C'=|c|$ and $D=|d|$, we have
$$
 0<B,\qquad 7B\le4C'\le9B,\qquad D=2C'-B.
$$
We claim
$$9w(C')<4w(B)\qquad\text{or}\qquad 14w(D)<9w(C').$$
The first inequality puts $c$ before $b$ since $C'\le9B/4$. The second puts $d$ before $c$ since $D\le14C'/9$.

Here is the finite check for the claim. Use the scale $s$ of $B$, and write $X=26B/s$, $Y=26C'/s$, $Z=26D/s$. Then $26\le X<78$, $7X\le4Y\le9X$, $Z=2Y-X$. The same four intervals apply to $Y,Z$, with endpoints also multiplied by 3 or 9 to cover their full ranges.

| $Y$ | $w(C')$ | Sufficient conclusion |
| --- | ---: | --- |
| $[45,59)$ | 25 | $w(D)\le16$ |
| $[59,78)$ | 16 | $w(D)\le7$ |
| $[78,102)$ | 3 | $w(B)\ge7$ |
| $[102,135)$ | 7 | $w(B)\ge16$ |
| $[135,177)$ | 25 | $w(D)\le16$ |

For example $Y\in[59,78)$ implies $78<Z<135$, since $10Y/7\le Z\le14Y/9$. For $Y\in[102,135)$ we have $X\ge4Y/9>45$. The remaining rows follow by the same bounds. Hence a progression in rank order must have $|b|<4|a|$, giving $|h|<5|a|$.

Finally, whenever $x$ precedes $y$ we have $3|x|\le25|y|$, so $3|y-x|\le28|y|$. Apply this to the three adjacent pairs to finish the proof.

[ScaleOrder.lean](ScaleOrder.lean) checks the weight intervals, inversion, rank injectivity, rank bounds and the full gap theorem in Lean 4.33.1. The theorems `rank_inj`, `rank_bounds` and `gap` require only the standard library. Sorting any injective natural rank is also verified as `enumerate` in [Merge.lean](Merge.lean).
