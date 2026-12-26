# A permutation that confines every progression to comparable magnitudes

Here are two explicit permutations of all integers. The first has the following property for every ordered four-term progression $a,b,c,d$ of step $h$.

$$
  |h|<5|a|,\qquad
  |h|\le13\min(|b|,|c|,|d|),\qquad
  \max(|a|,|b|,|c|,|d|)<13|h|.
$$

Thus each fixed nonzero step occurs only finitely often, and every integer belongs to only finitely many progressions. The second permutation also **avoids all odd steps**, with the same first and last inequalities and 445 in place of 13 in the middle inequality.

Both existence theorems, including bijectivity, are proved in [BandOrder.lean](BandOrder.lean) as `basic` and `combined`. Both constructions still have infinitely many examples in both directions, as verified by `survivors`. They are separate from [direction control](Direction.md) and the [bound per start](Staged.md).

## Construction

Give zero width zero. For $x\ne0$ let $s$ be the power of three with $s\le |x|<3s$. Assign the integer width $w(x)$ by the table.

| Range of $26\lvert x\rvert/s$ | Width | Preferred bit |
| --- | ---: | ---: |
| $[26,34)$ | $8s$ | 0 |
| $[34,45)$ | $32s+1$ | 1 |
| $[45,59)$ | $120s$ | 0 |
| $[59,78)$ | $104s+1$ | 1 |

Sort in increasing width. Within a single width compare integers by the first bit where they differ, starting at the least significant bit. For negative integers use Euclidean division. Prefer the bit $w(x)\bmod2$. For example at width 8 the two points $-1,1$ have the same lowest bit, and the next bit places 1 first.

The table gives $6|x|\le w(x)\le72|x|$. In particular $w$ tends to infinity, and $w$ low bits suffice to distinguish any two points of equal width. [BandKey.lean](BandKey.lean) encodes this order in the disjoint rank intervals $[2^w,2^{w+1})$. The large rank gaps are immaterial. [Merge.lean](Merge.lean) proves that sorting by any injective natural rank gives a one-sided bijection.

## The two bounds

If $4|a|\le|b|$, put $B=|b|$, $C=|c|$ and $D=|d|$. Then $b,c,d$ are on the same ray and
$$7B\le4C\le9B,\qquad D=2C-B.$$
In this range either $w(c)<w(b)$ or $w(d)<w(c)$. To check this, normalize at the power $s$ for $B$. The following table lists a sufficient comparison in every possible interval for $26C/s$.

| Interval | Earlier point |
| --- | --- |
| $[45,59)$ | $d$ before $c$ |
| $[59,78)$ | $d$ before $c$ |
| $[78,102)$ | $c$ before $b$ |
| $[102,135)$ | $c$ before $b$ |
| $[135,177)$ | $d$ before $c$ |

The intervals follow from $26\le26B/s<78$ and $10C/7\le D\le14C/9$. This proves $|h|<5|a|$. The other three lower bounds on term magnitudes follow by applying $|x|\le12|y|$ to adjacent points in rank order.

In the other direction, suppose the largest magnitude $M$ is at least $13|h|$. Every term has magnitude between $M-3|h|$ and $M$, a range of ratio at most $13/10$. Successive boundaries in the table have ratio strictly greater than $13/10$, including the boundary between scales. Consequently the terms occupy at most two adjacent bands, whose preferred bits are opposite.

Three consecutive terms in one band cannot occur in order. At the first bit where the step is nonzero, the bits alternate. The only remaining distribution is two terms per band. The first and third terms have identical bits at this position, and so do the second and fourth. Opposite preferences therefore exclude the order. [Bands.lean](Bands.lean) verifies the interval estimates and [BandKey.lean](BandKey.lean) verifies both bit arguments.

## Eliminating odd steps

Keep the widths of nonnegative evens and negative odds. Multiply all other widths by 37. This preserves the preferred bit. Since $37\cdot6>3\cdot72$, a point with unchanged width precedes every multiplied point at least one third its magnitude. [SignSplit.lean](SignSplit.lean) proves that this priority rule excludes odd steps.

For even steps the four values have the same parity. When $4|a|\le|b|$, the last three terms have the same sign, so their comparison of widths is unchanged. When $M\ge13|h|$, all four have the same sign and again the argument is unchanged. The adjacent estimate now uses $37\cdot12+1=445$.

For either permutation, if $s$ is a power of three, both $s,3s,5s,7s$ and its negative occur in order. Their original widths are $8s,24s,96s+1,312s+1$. On each ray the multiplier is constant along this progression.

[BandOrder.py](BandOrder.py) checks both orders on a finite restriction. Running it with radius 1024 checks 698,709 sets, with 15,672 increasing and 15,674 decreasing occurrences in the base order, and 16,312 increasing and 16,852 decreasing in the weighted order. See the [check commands](README.md#checking-the-results) for the Lean proofs.
