# Three arbitrary finite windows admit a nonbinary solution

Fix positive integers $n,m$ and $k\ge n$. The following windows must appear in the order shown, with free order inside each one.

$$
A=[0,n),\quad B=[-m,0),\quad C=[n,k).
$$

**Theorem.** There is a permutation of their union with no increasing or decreasing four-term arithmetic progression. There are no relative size restrictions. In particular the construction works when the second and third windows are arbitrarily long compared with the first.

This addresses the finite configuration in [ThreeBlocks](ThreeBlocks.md). It shows that no contradiction can follow solely from the order of those three windows, even by taking much larger finite windows. The construction does not extend to an enumeration of all integers.

## Order

Write $+$ for the binary order preferring zero at each bit, least significant bit first. Use Euclidean remainders for negative integers. Write $-$ for the reverse, preferring one at every bit. List four pieces in order.

| Piece | Values within the given windows | Order |
| --- | --- | --- |
| $A$ | $0\le x<n$ | $+$ |
| $B$ | $-m\le x<0$ | $-$ |
| Far part of $C$ | $2n\le x<k$ | $+$ |
| Near part of $C$ | $n\le x<\min(2n,k)$ | $-$ |

The essential change is to put the far part of $C$ before its near part. The combined third window can interleave both parities. For example, if each part contains two consecutive integers, there are both even-before-odd and odd-before-even comparisons.

## Proof

In numerical order the pieces are $B,A,\text{near},\text{far}$. In occurrence order they are $A,B,\text{far},\text{near}$. Any three distinct pieces in occurrence order are neither increasing nor decreasing in value. Hence a monotone progression meets at most two pieces.

No three consecutive terms of the progression occur in order within a piece. At the lowest bit where the step is nonzero, the bits alternate. Thus an ordered four-term progression would have two terms in each of two pieces. The two pieces would have to use the same preference, since the bit comparisons for the first and last pairs agree.

This leaves exactly two possibilities. For $a,b\in A$ one has $c=2b-a<2n$, so $c$ cannot be in the far part of $C$. For $a,b\in B$ and $c$ in the near part of $C$, one has $d=2c-b>2n$, so $d$ cannot be in the near part. This excludes both directions.

[Windows.lean](Windows.lean) constructs ranks for every finite box of radius $R$. The width $2R$ plus the piece index selects four disjoint ranges and gives the stated comparisons. Theorems `inject`, `description` and `noFour` verify injectivity in the box, the order of the pieces and avoidance.

## Why a fourth window requires another change

Suppose $n\ge2$ and $m\ge12$. Even a single parity preference in $B$ makes a continuation impossible if the next negative window includes $[-2m,-m)$ after $B$. Let $p$ be the preferred parity in $B$. Set $a=1-p$ and let $h$ be the largest odd integer at most $(m+a)/2$. Then
$$
a,\quad a-h,\quad a-2h,\quad a-3h
$$
is a decreasing progression in occurrence order. The middle terms belong to $B$ and the first of them has parity $p$. The last term belongs to $[-2m,-m)$ because $3h>m+a$ and $3h\le2m+a$. Only the ordering of $0,1$ before $B$, the parity comparison there and the position of that last interval matter. Theorem `extension` verifies this obstruction. It leaves open changing the internal order of $B$ as well.
