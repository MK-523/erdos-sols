# Which decreasing gaps can an arbitrary first order remove?

The first block may use any order, including ones with many ordered triples. This result applies when the two continuation windows still use binary comparisons. It sharpens [the three-block obstruction](ThreeBlocks.md) by forcing particular odd parts of the gaps.

**Theorem.** In increasing affine coordinates, suppose the three windows
$$
[0,n),\qquad [-3n,0),\qquad [n,4n)
$$
occur in the indicated order, possibly with other values between them. Suppose the two later windows are each binary ordered, independently, and the enumeration has no increasing four-term progression.

* For every odd $u\ge5$ with $u+2\le n$, some decreasing four-term progression has gap magnitude $u2^j$ for an integer $j\ge0$.
* For $n\ge5$, the same holds for $u=3$ unless $n$ is a power of two.
* Every odd $u$ with $u+2\le n\le3u-2$ occurs **without** a power-of-two multiplier.

Here the step sizes are in the normalized coordinates. On a progression of spacing $Q>0$ all gap magnitudes are multiplied by $Q$. For example, in a fresh nonnegative block of the [direction construction](Direction.md) with $Q$ a power of two, even perfect alignment of the initial interval cannot remove all gaps of odd part five by reordering only that interval.

## Local forcing

Work first in the smaller windows $[0,n)$, $[-2n,-1]$ and $[n,3n]$, where $n\ge5$. It is enough that the last two windows each prefer one parity. Their preferences must be opposite. If they both prefer $i\in\{0,1\}$, put $b=-1-i$ and $s=n+3-(n\bmod 2)$. Then $b-s,b,b+s,b+2s$ is an ordered increasing progression.

Let $j$ be the parity preferred in the rightmost window. Given odd $u$ with $u+2\le n\le3u-2$, let $b$ be the least integer of parity $j$ at least $\max(0,n-2u)$. Thus $0\le b<u$, $b+u<n$ and $b+2u\ge n$. If $b$ comes before $b+u$, then $b,b+u,b+2u,b+3u$ is ordered. Otherwise $b+u,b,b-u,b-2u$ is ordered. Its last two terms lie in the negative window in its preferred order. Increasing avoidance forces the second alternative.

## Passing to a binary subtree

Restrict the coordinates to $r+qz$ with $q$ a power of two and $0\le r<q$. Let $N$ count the first-window entries in this residue, so $r+q(N-1)<n\le r+qN$ for $N>0$. If $N\ge5$, then $4q<n$. The negative window required in these coordinates lies above $-2n-2q$, and the positive window ends at $r+3qN<3n+3q$. Thus both smaller windows are available. The binary comparisons give parity splits there.

For $u\ge5$, if $n>3u-2$, restrict to the even child. Its length $\lceil n/2\rceil$ is still at least $u+2$. Repeat until local forcing applies. Each restriction doubles the resulting gap. For $u=3$ we need a descendant length of 5, 6 or 7. Length eight is exceptional. For $n\ge9$ the larger child has length at least five. If it is a power of two and $n$ is even, then so is $n$. If $n$ is odd and the larger child is a power of two, the smaller child is at least seven and odd. Induction gives the claim.

[GapSpectrum.lean](GapSpectrum.lean) verifies the two-window preference argument, the local gap and both inductions. Its hypothesis `Tower` requests only the normalized windows at descendants of length at least five. The preceding containment calculation relates those hypotheses to the original three windows.
