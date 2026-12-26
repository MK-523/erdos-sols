# Six consecutive pins force an earlier decrease

Let $v_i$ be the vertices of a strictly convex $2m$-gon in counterclockwise order, with $m\ge5$. Use periodic indices and write $d(i,j)=|v_i-v_j|$. A pin $v_i$ has $M_s$ if the two lists of distances to $v_{i+k}$ and to $v_{i-k}$ for $k=1,\ldots,s$ are both strictly increasing.

**Theorem.** If six consecutive pins have $M_{m-3}$, some vertex determines at least $m$ different distances. Thus in any counterexample, at least $\lceil 2m/6\rceil$ pins have a weak decrease among their first $m-3$ targets in at least one direction. For a 22-gon this requires at least four such pins with a weak decrease among their first eight targets.

The proof uses a finite check on seven-letter words. The accompanying [checkSixPins.py](checkSixPins.py) runs with Python 3 and the standard library.

## Transferring increases to the next pin

If $v_i,v_{i+1},v_x,v_y$ occur in that cyclic order, then

$$
 d(i+1,y)-d(i+1,x)>d(i,y)-d(i,x).
$$

This is the strict quadrilateral inequality, obtained by adding the strict triangle inequalities through the intersection of the diagonals. Hence a weak increase between the two targets at $v_i$ gives a strict increase at $v_{i+1}$. The same principle applies in reverse cyclic order.

## The seven targets opposite a pin

Suppose no vertex determines $m$ distances. At each pin $v_i$ with $M_{m-3}$ take the seven targets

$$
 v_{i+m-3},v_{i+m-2},\ldots,v_{i+m+3}.
$$

Record their distances from $v_i$ by ranks within these seven entries. Rank 0 denotes the largest distance, rank 1 the next largest distinct distance, and so on, with ties given the same rank. This produces a word $a_0,\ldots,a_6$ on $\{0,\ldots,6\}$ with no missing rank below its largest rank.

Both endpoint ranks are at most 2. Indeed, each endpoint ends a strictly increasing list of $m-3$ distances, leaving at most two larger distinct values.

No weakly decreasing subsequence of ranks of length five can start at position 0. Such a subsequence would give five weakly increasing distances, starting with the last entry of the strict forward list of length $m-3$. Concatenating with that list, counting the shared entry once, gives $m+1$ weakly increasing distances. Discard the first target $v_{i+1}$ and transfer the $m-1$ adjacent comparisons among the remaining $m$ targets to $v_{i+1}$. The resulting distances increase strictly, a contradiction. Reversing the order gives the corresponding exclusion starting at position 6 and proceeding backward.

## Overlap and finite check

Let $a,b$ be words at consecutive pins. Positions $1,\ldots,6$ of $a$ refer to precisely the targets at positions $0,\ldots,5$ of $b$. By the transfer inequality they must satisfy

$$
 a_{p+1}\ge a_{q+1}\ \Longrightarrow\ b_p>b_q
 \qquad(0\le p<q\le5).
$$

Let $S_1$ be all words satisfying the rank and subsequence conditions above. Given $S_k$, retain in $S_{k+1}$ each word in $S_1$ for which at least one word of $S_k$ can follow it under the displayed implication. The first word of any run of $k$ consecutive pins with $M_{m-3}$ must belong to $S_k$.

The finite check gives

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $\#S_k$ | 13,548 | 7,424 | 3,982 | 2,295 | 992 | 0 |

In particular $S_6$ is empty. This proves the theorem. The counting conclusion follows because every cyclic block of six pins contains at least one failure of $M_{m-3}$, and each pin lies in six such blocks.
