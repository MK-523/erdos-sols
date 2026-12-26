# Nonbinary first blocks at five power-of-two sizes

Take the first interval $A=[0,n)$ in an arbitrary order. Every point of $A$ precedes the negative and positive continuation windows $[-2n,-1]$ and $[n,3n]$. In the negative window prefer the even child at every binary split, and in the positive window prefer the odd child. The bits here are bits of signed integers. The two windows can interleave. Only progressions whose first **two** terms belong to $A$ are tested.

For $n=8,16,32,64,128$ the orders below simultaneously avoid

* every internal four-term progression,
* every increasing four-term progression starting with two points of $A$,
* every decreasing one starting with two points of $A$ and having gap magnitude $2^j$ or $3\cdot 2^j$, $j\ge 0$.

The statements cover every possible continuation in this model because once the first two values are fixed the two remaining values are fixed too. A progression that leaves the interval continues on that same side. These examples do not claim anything about progressions with fewer than two terms in the interval. There is no induction on the block size here.

## Verification

[Seeds.lean](Seeds.lean) checks each rank table by kernel reduction. Byte $x$ counting from the least significant byte gives the position of $x$ starting at zero. The predicate `Valid` requires every rank to be in range and checks every pair of distinct indices $x<y$ using `pair`, which also rejects equal ranks. Thus each rank table is a permutation.

If $x$ comes first, the gap is $h=y-x$. When $y+h$ is in the interval and follows $y$, the fourth term must be present and come before the third. When the third term is outside, it has the same bit as $x$ at $q=2^{\nu_2(h)}$ and the fourth has the opposite bit. The positive continuation prefers one, so $x$ must have bit zero. For the reverse direction one applies the same test from $y$, with the negative window preferring zero. In that direction the check permits an exit for odd parts larger than three. All comparisons use the actual ranks. The SAT solver used to discover the tables is unnecessary for verification.

## Orders and residual counts

The last column is the lower bound from disjoint pairs in the continuation test, summed over gaps. Counts are from a separate direct enumeration. Only the avoidance tests above are certified by the Lean file.

| Size | Surviving decreasing progressions | Forced by paired starts |
| --- | ---: | ---: |
| 8 | 1 | 1 |
| 16 | 11 | 10 |
| 32 | 65 | 57 |
| 64 | 326 | 274 |
| 128 | 1660 | 1209 |

For $n=8$ the only survivor is $6,1,-4,-9$. In every row at least one survivor has odd part five. This agrees with [the gap obstruction](GapSpectrum.md).

* $n=8$ gives `0, 6, 1, 3, 2, 7, 4, 5`.
* $n=16$ gives `0, 10, 14, 12, 1, 13, 3, 2, 15, 9, 11, 6, 4, 7, 5, 8`.
* $n=32$ gives `0, 20, 28, 24, 26, 6, 30, 18, 22, 1, 21, 29, 25, 3, 2, 4, 10, 27, 7, 5, 31, 19, 23, 13, 9, 15, 11, 14, 17, 12, 8, 16`.
* $n=64$ gives `0, 40, 56, 48, 52, 12, 60, 36, 44, 50, 10, 58, 34, 42, 54, 14, 62, 38, 46, 1, 41, 57, 49, 53, 13, 61, 37, 45, 3, 2, 9, 6, 4, 51, 27, 59, 43, 7, 5, 22, 19, 23, 18, 16, 21, 55, 15, 11, 8, 31, 63, 47, 39, 29, 35, 25, 17, 33, 26, 30, 24, 20, 28, 32`.
* $n=128$ gives `0, 96, 80, 112, 104, 24, 40, 120, 72, 88, 100, 20, 116, 68, 84, 108, 28, 44, 124, 76, 92, 98, 82, 114, 10, 34, 106, 26, 90, 58, 122, 74, 102, 22, 2, 6, 8, 86, 54, 42, 118, 70, 14, 18, 46, 110, 30, 94, 50, 38, 62, 126, 66, 78, 1, 4, 12, 36, 32, 16, 97, 81, 113, 105, 25, 121, 73, 89, 5, 101, 21, 85, 53, 117, 69, 13, 45, 109, 29, 17, 93, 49, 61, 125, 77, 99, 83, 115, 11, 107, 27, 91, 59, 123, 75, 103, 23, 3, 7, 9, 87, 55, 43, 119, 71, 15, 47, 111, 19, 31, 95, 127, 51, 37, 39, 63, 57, 35, 41, 67, 65, 56, 33, 52, 79, 60, 48, 64`.

## Why so many progressions survive

Here is a written lower bound that applies even to orders other than the displayed ones. Suppose every increasing progression starting with two points of $A$ is avoided. At gap $0<h<n$, write $q$ for its largest power-of-two divisor. Define
$$
I_h=[\max(0,n-2h),\min(h,n-h))\cap\mathbb Z,\qquad L_h=|I_h|.
$$
Take $b$ in this interval whose bit at $q$ is one. If $b$ precedes $b+h$, the two positive continuations $b+2h,b+3h$ complete an increasing progression, since the first of these has bit one. Thus $b+h$ precedes $b$. Its two negative continuations after $b$ are $b-h,b-2h$, in the preferred order because the former has bit zero. This gives a decreasing progression with first term $b+h$.

In every $2q$ consecutive choices for $b$ there are $q$ with the required bit. More generally, the argument still works if the two preferences are opposite at each binary node but depend on the node. Pair the first $q$ choices with those $q$ places later. Within each pair exactly one is preferred on the right at their common separating node. Consequently the number of decreasing progressions is at least
$$
\sum_{1\le h<n}q\left\lfloor\frac{L_h}{2q}\right\rfloor
\ \ge\ \frac{n^2}{12}-O(n\log(2+n)).
$$
Indeed $L_h$ is zero up to $n/3$, then $3h-n$ through $n/2$, then $n-h$. Summing this triangle gives $n^2/6+O(n)$. Rounding costs at most $\sum_{h<n}q=O(n\log(2+n))$, since each binary valuation costs at most $n$. The estimate is a lower bound, with no optimality claim. These are counts of occurrences, not counts of distinct gap magnitudes.
