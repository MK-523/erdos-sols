# Both signs and arbitrary holes in the first block

**Theorem.** Let $S$ be the set of values in a finite initial segment of a one-sided permutation of the integers. Suppose
$$
[-512,512]\subseteq S\subseteq[-n,n].
$$
Allow any order of $S$ and any holes outside the inner interval. Suppose that among the unused values in $[-5n,-1]$ and $[1,5n]$ the two orders are binary, with opposite preferences at each common node. Then the permutation has an ordered four-term arithmetic progression. The two continuation windows may interleave arbitrarily.

This extends [the one-ray obstruction](FarPairs.md). It excludes a proposed repair in which the first block in a fresh residue is allowed to contain arbitrary values on both sides of the cut. It does not cover continuations with arbitrary comparisons. The constant is sufficient, with no claim of sharpness.

[Mixed.lean](Mixed.lean) proves this in `mixed_seed`, using [FarPairs.lean](FarPairs.lean). A rank is an injective natural-valued function of the integer. The root comparison is `Look` with the identity map. The deeper conditions `Columns` apply the same rule in coordinates $2f(z)-C$ and their reflections, with $f$ a binary cell map. These maps query one binary node at a time. A shift can swap the two child labels, and reflecting the line swaps the rays, so the preferred label may depend on the map. No relative order between unused points on opposite rays occurs in the hypotheses.

## A missing residue high on a ray

Use the notation of [FarPairs](FarPairs.md). A bounded set satisfying the far-pair rule and containing $[l,l+31]$, $l\ge0$, must omit an entire residue modulo four from $2l+41$ onwards. Otherwise every choice of disfavored residue modulo four has a maximum at least $2l+41$. The descent lemma applied to that interval then gives two intervals in a child, contradicting `no_two_intervals`.

Suppose the order avoids four-term progressions. In any parity let $-C$ be its least member in $S$. In the positive direction define
$$
R_C=\{z:2z-C>0,\ 2z-C\in S\}.
$$
This bounded set satisfies the far-pair rule. In any binary cell take two of its indices $x,y$ with $2x<y$ and $x$ preferred to $y$ on the positive side. If $2y-x$ and $3y-2x$ are absent, the forward order of the two points gives a progression by the positive comparison. In the reverse order the continuations have negative indices $2x-y,3x-2y$, hence lie below $-C$ in the same parity. The opposite comparison on the negative side then gives a progression. The bound $5n$ covers both possibilities. This is `rayValid`.

In particular $R_C$ cannot contain the four indices $x,x+8,x+16,x+24$ with $x\ge C+360$. Write $r=x\bmod8$. The subtree with indices $8z+r$ contains the low interval of length 32 starting at
$$l=\lfloor(C-2r)/16\rfloor+1,$$
because the corresponding original values lie in $[1,512]$. The proposed four indices give four consecutive normalized values at least $2l+41$, contradicting the missing residue. This is `noEight`.

## Forcing the four indices

Let $X$ be the parity preferred on the positive ray and $Y$ the other. Put $-C=\min(S\cap X)$ and $B=\max(S\cap Y)$. Reflect everything if necessary so $C\ge B$. For $y\in Y$ with $360\le y\le512$, compare $-C$ and $y$. At least one of
$$ C+2y\in S,\qquad -(2C+y)\in S $$
holds. Indeed the positive fourth term $3y+2C$ is in $Y$ above $B$, and the negative fourth term $-3C-2y$ is in $X$ below $-C$. If the third terms were both absent, whichever order occurs would extend to four terms by the root comparisons.

On the reflected ray take $R'_B=\{z:2z-B>0,\ B-2z\in S\}$. It has a low interval of length 32 starting at $L=\lfloor B/2\rfloor+1$. Choose its missing high residue $d$ modulo four. Let $y_0$ be the unique number between 360 and 367 satisfying
$$ 2C+y_0+B\equiv 2d\pmod 8. $$
For $y=y_0+8j$, $j=0,1,2,3$, the negative alternative above would put $(2C+y+B)/2$ in the missing residue above $2L+41$. Thus $C+2y\in S$ in all four cases. This puts $C+y_0+8j$ in $R_C$ for all four $j$, contradicting `noEight`.

The proof uses only two successive choices of residue. It needs no Ramsey number or computational search.
