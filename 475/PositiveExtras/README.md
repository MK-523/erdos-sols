# Paired magnitudes with additional positive steps

Take both signs of each member of a nonempty set $T\subseteq[1,m]$ and add a disjoint set $E\subseteq[1,m]$ of positive steps. Write $M=\max T$ and $s=\sum E>0$. We seek a permutation whose partial sums, including zero, are distinct and lie in $[-m,m+s]$.

## When the extras outweigh the largest pair

If $s>M$ the desired order always exists. Order $E$ so that no prefix sums to $M$. At each stage at most one choice is forbidden, and the very last step must end at $s>M$. Let $W$ list the remaining paired magnitudes $T\setminus\{M\}$ in decreasing order with alternating signs beginning positive. The vertices $V(W)$ including the start are distinct in $[0,M-1]$, since after the first landing each new landing is strictly inside the last edge. Use the word
$$
 -M,\quad E,\quad W,\quad M,\quad -W^*,
$$
where the star reverses the list.

The steps of $E$ climb from $-M$ to $s-M$ and miss zero. The two copies of the alternating path visit $s-M+V(W)$ and $s+V(W)$, the latter in reverse. The first copy meets the climb only at its end and lies strictly below $s$. The second starts at or above $s$ and ends at $s$. This also gives the required bounds.

The Lean theorem `IntegerPaths.extras_above_pairs` in [Exterior.lean](Exterior.lean) verifies a permutation of the signed labels, the total, the band and all vertices including zero. Its input supplies the smaller paired magnitudes in decreasing order. It permits even more general positive extras than the set formulation above.

## When the extras have smaller total

[OffsetChains.md](OffsetChains.md) gives independent sufficient conditions in terms of the offsets of the largest paired magnitudes. It includes families with a singleton extra and arbitrarily many smaller pairs. The offset proof is written mathematics supported by executable examples.

## Reproduction

Run `./check.sh` with Lean 4.33.1 and Python 3 on the path. The optional LEAN environment variable selects the Lean executable. No Mathlib is required. [verify.log](verify.log) records the four counts from the offset construction checks.
