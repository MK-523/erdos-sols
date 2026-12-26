# Changing the common endpoint and allowing unequal gaps

Use the [two-path notation](Blocks.md). Take both signs of a nonempty set $T\subseteq[1,m]$ and add disjoint positive extras $E\subseteq[1,m]$ with sum $s$. Both methods here allow arbitrarily many magnitudes.

## Changing the endpoint

Start with a signed word $B$ on an initial segment of $T$, using one sign per magnitude, with largest magnitude $h$. Require a simple path from zero to $d>0$ whose nonzero vertices lie in $[d,h+d]$. Denote its maximum by $H$. In particular one can start with the least magnitude alone. The intermediate values of $d$ need not be smaller than the extra labels.

For the next two magnitudes $a<b$ put $e=b-a$. Apply the following updates as often as desired. The new level is $b$.

| Condition | New word | New endpoint | New maximum |
|---|---|---:|---:|
| $e<d$ | $(B,a,-b)$ | $d-e$ | $b+(d-e)$ |
| $e>d$ | $(b,-B,-a)$ | $e-d$ | $b$ |

Here $-B$ changes signs without reversing the order. For the first update the new high $a+d$ exceeds the old maximum, and the final height is strictly below every old positive vertex. For the second, the translated heights $b-V(B)$ have minimum at least $b-h-d>e-d>0$, and the last step lands at $e-d$. Hence both updates preserve the hypotheses. Equality $e=d$ would revisit zero and is excluded.

**Finishing test.** Suppose at some stage $d<\max E$. If the remaining magnitudes are $x_1<\dots<x_n$ with $n>0$, it suffices that
$$
 x_1>H,\qquad x_{i+1}-x_i\ge d\quad(1\le i<n).
$$
If none remain it suffices that $H\le m$.

Indeed start with $P=Q=B$ and for each remaining $x$ in increasing order replace
$$
 (P,Q)\longmapsto ((x,Q^*,-x),P).
$$
The copy of the old second word has heights $x+d-V(Q)$ strictly above $d$ because $\max V(Q)<x$. At the first step this is the hypothesis, and later the previous level plus $d$ is at most the new magnitude. The new maximum is $x+d$ and the new second maximum is at most $x$. Each exchange preserves all old pairs in the combined words $P,-Q$ by negating their signed multiset. Finish with $P^*$, the extras in increasing order, and $-Q^*$. As in [Blocks.md](Blocks.md), this gives all the required heights distinctly in $[-m,m+s]$.

For instance, with $T=\{8,11,17,20,22,24,26\}$ and $E=\{5\}$, use $8,11,-17$ to change the endpoint from $8$ to $2$. The maximum is $19$ and the remaining magnitudes satisfy the finishing test. Whenever $H\le h$ after an update, one can instead use any applicable theorem from [Blocks.md](Blocks.md) with this new starting word.

## A range of unequal gaps

For this result assume $H\le h$ and $d<\max E$. Suppose the gaps between successive remaining magnitudes lie in $[u,v]$ for integers $1\le u\le v$. The first gap from $h$ is arbitrary. Put $K=\lfloor d/u\rfloor$.

**Theorem.** For every length of the remaining list a desired order exists if
$$
 K\ge6,\qquad (K-1)v+d<2Ku .
$$
In particular this allows $d=Ku$ and gaps anywhere from $u$ to $u+1$ when $u>K-1$. No pattern of the two gaps is required.

Write $L=2K-1$ and let $b$ be the least odd integer strictly greater than $K$. Use the initial block and odd blocks from [Blocks.md](Blocks.md), checking their inequalities separately. Since $(K-1)v<Ku\le d$, any initial length $p\le L$ works by the same peak and valley bound. Consider odd blocks of length $k=2j+1$ in $[b,L]$.

* Their lower half-span is at most $jv<d$. Their total advance from the preceding level is at least $ku\ge(K+1)u>d$, so the preceding first path fits as the new second path.
* At the first odd block it suffices that $pu\ge jv$. Its first magnitude exceeds $h$ by at least $1+pu$.
* At any later block following an odd block of length $l$, it suffices that $(l+1)u>d+jv$. Indeed the current second maximum is bounded by the level before that preceding block plus $d$. The current first magnitude is at least $(l+1)u$ above that level.

Thus an initial length $K\le p\le L$, any number of full blocks $L$, and a final odd block of length between $b$ and $L$ always work. Only the choice of lengths remains.

If $n\le L$ take only the initial block. Otherwise write $n=tL+j$ with $t\ge1$ and $1\le j\le L$ (the letter $j$ now denotes the residue).

1. For $j>b-K$ we have $K+b\le L+j\le2L$. Write $L+j=p+k$ with $K\le p\le L$ and odd $k\in[b,L]$. This works since the possible intervals for $p+k$ overlap as $k$ advances by two. Insert $t-1$ full blocks between them.
2. For $j\le b-K$ and $t=1$ take $p=n-b\ge K-2$ and $k=b$. The interface works since
$$
 \lfloor b/2\rfloor v\le (K-3)v
 < (K-3)Ku/(K-1)\le (K-2)u .
$$
3. For $j\le b-K$ and $t\ge2$ take $p=L+j+2-b$, which is $K$ or $K+1$. Follow it with $t-2$ full blocks, then lengths $L-2,b$. Here $L-2\ge b$. Only the last interface needs a further check. Since $\lfloor b/2\rfloor\le K-3$,
$$
 d+\lfloor b/2\rfloor v\le d+(K-1)v-2v<(2K-2)u .
$$

These choices cover all lengths and prove the theorem.

## Checks

Run `node variable.js`. For all nonempty $T\subseteq[1,15]$ and $s\in[1,15]\setminus T$, the first test using the least magnitude as its initial word and $m=\max(T\cup\{s\})$ finds 172,862 orders among 245,745 inputs. The implementation requires $H\le h$ when no magnitudes remain. In 50,305 successes the initial word alone failed the finishing test. The second construction is checked on 39,424 inputs covering $6\le K\le27$ and lengths through $8(2K-1)$. These are tests of the constructions only.
