# Reflected rays and adjacent pairs

Choose an injective natural rank $p$ for the positive odd integers. Fold the two rays together by assigning

$$
R(x)=|2x+1|,\qquad t(x)=p(R(x)),\qquad \sigma(x)=-1-x .
$$

The integers $x$ and $\sigma(x)$ are the two points with radius $R(x)$. The rank $t$ prescribes one order on each ray, with the orders related by reflection. Ranks may have gaps.

**Theorem.** The following are equivalent.

1. Some one-sided enumeration of all integers preserves both ray orders and has no ordered four-term arithmetic progression.
2. No nonconstant arithmetic progression $a,b,c,d$ in either direction satisfies $t(a)\le t(b)\le t(c)\le t(d)$.
3. Listing radii in increasing $p$-rank and writing the two points of each radius consecutively, negative first, avoids every ordered four-term progression.

If the conditions hold, either order within each pair may be chosen independently. Arbitrary interleaving therefore gives no additional freedom to achieve avoidance when the two ray orders are reflections.

## Why weak comparisons matter

Suppose an avoiding interleaving exists and there is a weakly increasing progression in folded rank. Within one ray all comparisons are strict. Thus the progression must cross the cut, and it can cross only once. Write $x,y$ for the consecutive terms at the crossing.

The interleaving must put $y$ before $x$ to break the progression. Reflecting all four terms gives another weakly increasing progression, so it must also put $\sigma(y)$ before $\sigma(x)$. But $t(x)\le t(y)$ means that on their common ray $x$ is no later than $\sigma(y)$. On the other ray $\sigma(x)$ is no later than $y$. Together these comparisons give a strict cycle, also when $x=\sigma(y)$.

Conversely, listing the two points of each radius together gives nondecreasing folded rank. Every ordered progression would therefore violate condition 2. For negative first, the injective rank is

$$
2t(x)+\mathbf 1_{x\ge0}.
$$

Sorting by this rank gives a one-sided bijection even with gaps. The two points stay together because their ranks are consecutive integers.

## An exact test for ties

In condition 2 one can instead exclude strictly increasing folded progressions and impose just one additional condition. For every positive odd $r$, the middle rank $p(3r)$ must lie strictly outside the interval between $p(r)$ and $p(5r)$.

Indeed, a tie of the first two entries forces the progression to have the form

$$
-1-y,\quad y,\quad 3y+1,\quad 5y+2.
$$

Its radii are $r,r,3r,5r$ with $r=|2y+1|$. A tie of the last two entries gives the reverse pattern. A middle tie forces the endpoints to be reflections as well. Weak monotonicity would then make all four ranks equal, impossible because every rank is used twice.

## Verification

[Mirror.lean](Mirror.lean) uses [Merge.lean](Merge.lean). The theorem `folded_criterion` gives the equivalence for actual one-sided bijections. The theorem `pair_iff` identifies the explicit rank, `refine_weak` permits either order within each pair, and `folded_test` verifies the condition on odd triples. The formalization takes $p$ injective on natural numbers and uses only its odd inputs. The more general theorem `mirror` applies directly to any reflected rank injective on each ray.

Run these commands in this directory with Lean 4.33.1.

```sh
build=$(mktemp -d)
lean -o "$build/Merge.olean" Merge.lean
LEAN_PATH="$build" lean Mirror.lean
```

The remaining construction problem is to find a rank satisfying condition 2. This reduction makes no assertion about pairs of ray orders unrelated by reflection.
