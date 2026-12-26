# Deleting two negatives from the full interval

**Theorem.** Let $1\le a<b\le m+1$ with $a+b=m+2$. Form $U$ from the nonzero integers in $[-m-1,m]$ by deleting $-a,-b$. For every $a\le20$, the labels of $U$ admit an ordering with distinct heights in $[-m,m+1]$ including the initial zero.

The total is $1$. For $a=1$ we have the extra $1$ and opposite pairs of magnitudes $2,\ldots,m$. Use the [final edge test](Reduction.md) or the singleton order. For $a=2$ the result follows from [Dense.md](Dense.md). What follows treats $3\le a\le20$ by recurrence with finite starting certificates. The bound on $m$ is unrestricted.

## Two lists of vertices

Fix $r\ge1$ and write
$$
 S_m=\{-r\}\cup([2,m+1]\setminus\{r+1\}).
$$
Take two lists $A,B$ of distinct vertices in $S_m$, starting respectively at $a,b$. The lists may overlap each other. Require that the consecutive differences in both lists taken together are precisely the signed pairs of magnitudes in $[1,m]\setminus\{a,b\}$. Then the final vertices $X,Y$ satisfy $X+Y=a+b=m+2$.

Visit $0$, then $A$, then $1-B$ in reverse order, then $1$. This uses $a,b$ on the ends and $1-Y-X=-(m+1)$ at the join. The remaining differences are precisely those of the two lists. For $r\le m$ the two sets $S_m,1-S_m$ are disjoint within the band and both miss $0,1$. Thus the path works.

## Increasing the parameter by $2k$

Set $t=2k+2-a$ and $e=k+2-2a$. We use constants with $k\ge a$, $r\le m$, $2\le k-r\ne r+1$ and $t\in[1,2k]$. An alternating list of $2k$ numbers $Z$ encodes a prefix $P$ by leaving its odd positions alone and adding $m$ to the even positions. The conditions are as follows.

1. $Z$ starts with $a$ and ends with $t$.
2. Its low entries in odd positions list
$$
 \{-r,k+r+1\}\cup([2,k+1]\setminus\{r+1,k-r\}).
$$
   Its high offsets in even positions list $[k+2,2k+1]$.
3. For each consecutive pair of entries compute the high offset minus the low entry, regardless of order. The multiset of those numbers together with $e$ is
$$
 \{2-a\}\cup([1,2k]\setminus\{t\}).
$$

Prepend $P$ to $A+k$, and prepend the reversal of $P$ to $B+k$. Here the shift by $k$ acts on every vertex. These are suitable lists at $m'=m+2k$. Indeed their starts are $a,m+t=b+2k$. The prefix vertices are exactly the complement of $S_m+k$ in $S_{m'}$. To see this, the old exceptional negative height becomes $k-r$, and the old omitted height becomes $k+r+1$. This explains the two changes among the low entries. The new high block lies above the shifted interval.

The two prefixes give opposite signed differences in pairs. Their magnitudes are $m$ plus the offsets in condition 3 apart from the added $e$. The joins to the shifted lists give $-(m+e)$ and $m+e$, since
$$
 a+k-(m+t)=-(m+e),\qquad b+k-a=m+e .
$$
All magnitudes are positive since $m+2-a=b>0$. Thus the added pairs are exactly the old omitted $b$ and all the new magnitudes through $m+2k$ except $b+2k$. The internal differences of the old lists are unchanged. This proves the recurrence.

## Finite certificates

For $3\le a\le10$ each explicit row in [arms.js](arms.js) gives $a,k,r,m_0,Z$ in that order. The starting lists for each $m_0\le m<m_0+2k$ are stored as vertex lists keyed by $a,m$ in [seed-arms.json](seed-arms.json).

For $11\le a\le20$ use the [uniform recurrence](Uniform.md) with $k=a$, $m_0=2a-1$ and the value of $r$ in that proof. The 310 corresponding starting pairs are in [more-arms.json](more-arms.json). The recurrence in that note also works for arbitrarily large $a$. Establishing starting paths for all $a$ remains open here.

| $a$ | $k$ | $r$ | Starting range of $m$ |
|---:|---:|---:|---:|
| 3 | 8 | 3 | 8–23 |
| 4 | 4 | 1 | 7–14 |
| 5 | 5 | 1 | 9–18 |
| 6 | 6 | 2 | 11–22 |
| 7 | 7 | 2 | 13–26 |
| 8 | 8 | 2 | 15–30 |
| 9 | 9 | 5 | 17–34 |
| 10 | 10 | 4 | 19–38 |

Every legal $m$ is at least $2a-1$. For $a=3$ the three smaller cases $m=5,6,7$ have direct orders in the checker. For every other case use the starting value congruent to $m$ modulo $2k$, then apply the recurrence.

Run `node arms.js` with both JSON files beside the script. It verifies all three conditions on each template using the offsets alone, checks the 424 starting pairs of lists, and verifies the three direct words. As an additional test it expands each starting pair eight times, checking each of the resulting 3,392 words. The unbounded conclusion uses the recurrence proved above. No search heuristic is needed to replay the certificates.
