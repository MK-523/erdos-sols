# An affine bound with no upper limit on the distance parameter

**Proposed result.** A set of $n\ge4$ points in the plane with no three collinear determines
$$
 D(P)>0.35045n-\frac13
$$
distinct positive distances. Together with [SevenTwentieths.md](SevenTwentieths.md) and [Tail.md](Tail.md), this gives the maximum of the three lower bounds.

## Reduction

Write $C=0.35045$. Take a least counterexample to the displayed bound. By [SevenTwentieths.md](SevenTwentieths.md) we have $n>500$, since $500(C-7/20)\le1/3$. For $u=1/n$ and $\alpha=D(P)/n$ the bound $\alpha\le C-u/3$ gives
$$
 H+U+\Delta=9\alpha-3+3u\le9C-3=0.15405
$$
in the notation of [Tail.md](Tail.md). A deletion of $j$ points loses at most $Cj$ labels if at least four points remain, since the subtractive constants cancel. With two or three survivors the loss is at most $Cn-1/3-1\le C(n-3)$, and with one survivor the argument from [Tail.md](Tail.md) applies for the absolute tail count. This proves $\langle (z-1)_+^2\rangle\le Ct$.

For the small-$t$ estimate of [Integer.md](Integer.md), $\epsilon$ is still in $[1/23,0.06]$. We may bound $\alpha$ by $0.351$ throughout that estimate, since $0.06+\sqrt{0.351(0.18)}<0.312$ and $1.5-1/(46\cdot0.351)<1.44$. The final numerical comparison becomes
$$
 0.18+0.09+1.44^2(0.351)/5+0.0225+0.123(0.425)<0.5.
$$
Hence $t>0.015$. The row identity of [Tail.md](Tail.md) and $|\lambda|\le2+4(z-1)_+$ give
$$
 \sqrt t\le \sqrt{H\langle\lambda^2\rangle}
 \le\sqrt{(9C-3)C}(2+4\sqrt t)
 <\frac4{17}(2+4\sqrt t).
$$
It follows that $t<64$.

## Certificate for the whole quadrant

Use (1) of [Integer.md](Integer.md) on the whole region $m,z,\ell\ge0$. The records in [affine.txt](affine.txt) have the same format with the two integer order endpoints omitted. The field $Z$ now denotes the last *finite split* in $z$. After the strips up to $Z$, include the cone on
$$
 (Z,0,1),\qquad (Z,0,0),\qquad(0,Z,0).
$$
The affine points of this cone cover $z\ge Z$, $\ell\ge0$. The same homogeneous polynomial calculation works on it. The trial tangent parameter is capped at $10^5$, which preserves its validity. The extra cone and the selection of trial tangents are the changes made in [check_allz.py](check_allz.py).

In the corner expression of [Integer.md](Integer.md) substitute $C-u/3$ for the two occurrences of the upper bound for $\alpha$. Keep $C$ for the deletion coefficient multiplying $16\kappa t$. The expression remains separately affine in $u$ and concave in $t$. Use $u=0$ and $u=1/500$ at the two ends. All corners have positive margin, contradicting the necessary inequality.

Run `python3 check_affine.py` after the checks in [SevenTwentieths.md](SevenTwentieths.md). The check covers $[0.015,64]$ with 22 records and inspects 33,800 triangles to depth at most 12. Its minimum corner margin exceeds $0.00024722$. The check uses only integer and rational arithmetic for proof decisions. The last record was extended to $64$ by evaluating both ends of the new interval, since its local inequality uses only the lower endpoint of $t$.
