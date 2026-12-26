# Two lists of offsets from the largest pair

Let $T,E$ be disjoint nonempty subsets of $[1,m]$. Write $M=\max T$ and $s=\sum E$. Use both signs of $T$ and the positive signs of $E$. The aim is an ordering with all vertices, including zero, distinct in $[-m,m+s]$.

Here is a sufficient condition that allows arbitrary paired magnitudes below a cutoff. One consequence is a family with a top run of about $2s$ paired magnitudes and only two or three omitted positions immediately below that run.

## Setup

Choose $s<v<M$. Suppose the offsets $M-t$ of all paired magnitudes $t\ge M-v$ form the set
$$
 \{0,A,z\}\ \cup\ \{b_1,\ldots,b_l\}\ \cup\ \{c_1,\ldots,c_{2n}\},
$$
with all entries distinct, $l\ge2$, $n\ge0$. Write
$$
 p=b_1<\cdots<b_l=B<A=s-p,\qquad q=A-B,
 \qquad \max(s,z)<c_1<\cdots<c_{2n}.
$$
The final list may be empty. All indices and parameters are integers. Put
$$
 x=p+\sum_{i=1}^n(c_{2i}-c_{2i-1}),\qquad
 D=\sum_{i=0}^{\lfloor l/2\rfloor-1}(b_{l-2i}-b_{l-2i-1}).
$$

Require the following tests.

1. $x+p+D=A$, and $z>p+\max(B,x)$.
2. If $l>2$, put $f=b_1$ for odd $l$ and $f=b_2$ for even $l$. Require $z+q-f\le s$.
3. $A+z\le v$. If $n>0$, require $p+c_{2n}\le v$ and
$$
 A+z\ne c_{2i}+p+\sum_{j=i+1}^n(c_{2j}-c_{2j-1})\qquad(1\le i\le n).
$$
4. Some extra exceeds $x$. In particular this holds for a singleton extra since $x<s$.

**Theorem.** Under these conditions the required ordering exists. The most convenient choice is often $z=s$, in which case the inequality on $z$ in test 1 holds automatically and test 2 just reads $q\le f$.

## The path

In the following instructions $+j$ and $-j$ denote steps $+(M-j)$ and $-(M-j)$ respectively, including $j=0$. The extra steps use their actual lengths. Use three ranges of heights
$$
 C(r)=r\ (1\le r\le v),\qquad
 L(r)=-M+r\ (1\le r\le v),\qquad
 U(r)=M+r\ (1\le r\le s).
$$

Begin by forming the word $W$ on all paired magnitudes below $M-v$, in decreasing order alternating signs starting positive. It may be empty. Its vertices $V(W)$ are distinct in $[0,M-v-1]$, since each new landing after the first is strictly inside the preceding edge interval. Take
$$
 -W,\quad +0,\quad W^* ,
$$
where star means reversal. Its two vertex sets are $-V(W)$ and $M-V(W)$, disjoint from each other and from all three displayed ranges. The current height is $M$.

Use the following operations.

* Take $-p$, arriving at $C(p)$.
* For $i=n,n-1,\ldots,1$ take $-c_{2i},+c_{2i-1}$. This ends at $C(x)$.
* Take $-0$, then all extras in increasing order, then $+A$. This goes through $L(x)$ and $L(x+s)$ to $C(x+p)$.
* Going down the b list from $b_l$, take $-b_l,+b_{l-1},-b_{l-2},+b_{l-3},\ldots$ in pairs, omitting $b_1$ if the list length is odd. This ends at $C(A)$.
* Take $-z,+B$. This goes through $L(A+z)$ to $C(z+q)$.
* From the b list without $b_l$, omit its first member if the remaining length is odd, so an even list remains. Read its members upwards in pairs, with a positive step and then a negative step in each pair. This ends at $C(z+x)$.
* Take $+z$ to $U(x)$. For $i=1,\ldots,n$ take $-c_{2i-1},+c_{2i}$, reaching $U(p)$.
* Take $-A$ to $C(s)$.

Every c offset occurs in both signs. For the b list, $p$ occurs negatively at the start and positively in exactly one of the two b traversals, and $B$ occurs negatively on the downward traversal and positively in the crossing $-z,+B$. Each intermediate b offset receives opposite signs on the two traversals. The other three offsets $0,A,z$ each occur once in each sign.

To justify the endpoints, a pair $-a,+b$ from $C(r)$ goes through $L(r+a)$ to $C(r+a-b)$. A pair $+a,-b$ from $C(r)$ goes through $U(r-a)$ to $C(r-a+b)$. The two b traversals use complementary adjacent differences along the b list. Thus the second increases the central coordinate by $B-p-D=x-q$, using test 1. The upward c traversal reverses the central increments of the downward one on the upper range.

## Distinctness

On the central range the coordinates increase strictly from $p$ to $x$, then from $x+p$ to $A$, and then from $z+q$ to $z+x$. Here $A<s<z+q$ by test 1 and $z+x<A+z\le v$. An empty traversal contributes only its starting vertex. The remaining central coordinates, from the upward c traversal, are
$$
 H_i=c_{2i}+p+\sum_{j=i+1}^n(c_{2j}-c_{2j-1}).
$$
These are also the coordinates on the lower range in the downward c traversal. Indeed the upper coordinate before $-c_{2i-1}$ is $p+\sum_{j=i}^n(c_{2j}-c_{2j-1})$, giving $H_i$ on adding $c_{2i-1}$. For $n>0$ the $H_i$ increase strictly from $H_1=x+c_1>x+\max(s,z)$ to $H_n=p+c_{2n}\le v$, since $H_{i+1}-H_i=c_{2i+1}-c_{2i}$. Thus the final central $s$ is unused.

On the lower range the proper internal extra vertices have coordinates strictly between $x$ and $s$ by test 4. The endpoints are $x$ and $x+s$. The downward b traversal uses strictly decreasing lower coordinates, because the next negative offset is smaller than the current positive offset. The last such coordinate is $A$ plus the last positive offset, at least $A+p=s$. The first is $x+p+B<x+s$. The additional coordinate $A+z$ exceeds $x+s$ since $z>p+x$. It lies at most at $v$ and misses every $H_i$ by test 3. This separates all lower coordinates.

On the upper range the c part decreases strictly from $x$ to $p$. The upward b traversal, when nonempty, uses strictly decreasing upper coordinates, since each successive positive offset exceeds the previous negative one. These decrease from $z+q-f\le s$ to $z+x-b_{l-1}>x$. This accounts for every vertex and proves the theorem.

## A dense top interval with optional omissions

Let $s\ge4$ and $M\ge3s$, and suppose some extra exceeds $x=\lceil (s-2)/2\rceil$. Put
$$
 k=s+2x-2=
 \begin{cases}
  2s-4 &s\text{ even},\\
  2s-3 &s\text{ odd}.
 \end{cases}
$$
Suppose $T$ contains all of $M-k,\ldots,M$, contains none of $M-2s+1,\ldots,M-k-1$, and is otherwise arbitrary below this. This permits the largest paired magnitude to equal the ambient bound and leaves just three or two prescribed holes below the top run.

Take $p=1$, $v=2s-1$, $A=s-1$, $z=s$. Use $1,\ldots,s-2$ for the b list and $s+1,\ldots,k$ for the c list. Here $B=s-2$, $q=1$, $D=\lfloor(s-2)/2\rfloor$, $n=x-1$. Thus $x+p+D=s-1$. Test 2 holds since $f\ge1$ when needed. Test 3 holds since $A+z=2s-1$ and, when the c list is nonempty, $H_n=1+k<2s-1$.

The first list permits independent choices of omitted positions as follows. Partition the b list from its largest end into consecutive six-element sections, leaving the incomplete section at the bottom alone. In each complete section one can keep all six, or just the positions $1,2,4,6$, or just the positions $1,3,5,6$ in increasing order. The extremes remain unchanged. In every case the section contributes exactly three to $D$ using its own adjacent pairs, and changing the section preserves length parity. This gives at least $3^{\lfloor(s-2)/6\rfloor}$ choices at the high end independently of the unrestricted lower labels.

## Two relaxations

The cutoff is a convenient way to protect the initial zigzag. One may instead select just the offsets for the displayed construction, and take any simple nonnegative signed word $W$ on the remaining paired magnitudes, one sign each, with maximum below $M$. Compute the sets $F_C,F_L$ of all central and lower coordinates actually used by the subsequent operations. It suffices that
$$
 (M-V(W))\cap(F_C\cup F_L)=\varnothing.
$$
Indeed this excludes exactly the possible collisions of $M-V(W)$ with central heights and of $-V(W)$ with lower heights. All other possible meetings are excluded by the signs and bounds already proved.

Similarly the last test on the extras only protects the segment from $L(x)$ to $L(x+s)$. It can be replaced by requiring an order of $E$ such that $x$ plus every nonempty proper prefix sum misses the lower coordinates of the downward b traversal. All other lower coordinates are outside that open interval.

## Replacing the first offset by an odd list

For a singleton extra and even $l$, the paired magnitude $M-p$ need not actually be present. In its place take all paired magnitudes at offsets
$$
 0<g_1<g_2<\cdots<g_{2r+1},\qquad
 p=g_{2r+1}+\sum_{i=1}^r(g_{2i}-g_{2i-1}).
$$
Use the theorem with the single nominal offset $p$ for its tests. All other offsets stay the same. This permits replacing the first offset by a list of arbitrarily many smaller offsets. For instance $1,\ldots,2r+1$ replace $p=3r+1$.

Replace the initial step $-p$ by the following word $G$ in offset notation.
$$
 -g_2,+g_1,-g_4,+g_3,\ldots,-g_{2r},+g_{2r-1},-g_{2r+1}.
$$
Starting at height $M$, the successive upper coordinates, counting zero at the start, are $u_i=\sum_{j=1}^i(g_{2j}-g_{2j-1})$ for $0\le i\le r$. The intermediate central coordinates are $u_{i-1}+g_{2i}$ for $1\le i\le r$. Each list is strictly increasing and its internal values are strictly between zero and $p$. The path ends at $C(p)$. Thus these new vertices miss all previously used upper and central coordinates, which start at $p$.

Since $l$ is even, the positive offset $+p$ was the final step of the downward b traversal, from $L(s)$ to $C(A)$. Replace it by the reversal of $G$ with every sign negated. Its vertices are those of $G$ in reverse order translated by $A-M$. Thus its new internal vertices are central and lower coordinates strictly between $A$ and $s$. No central coordinates were used in this open interval. On the lower range the b coordinates start at or above $s$, and the two coordinates of the singleton extra are $x<A$ and $x+s>s$. The other lower coordinates are still larger. Hence these two replacements preserve simplicity, bounds and total.

## Verification

The companion OffsetChains.py implements the main construction and the odd-list variant. It checks the entire sequence of signed labels, the bounds, the endpoint and the absence of duplicate vertices. A run checked 1,188 solid top runs, 5,098 instances covering the specified omission patterns through $s=41$, 997 irregular inputs including 835 with $z\ne s$, and 500 expanded odd lists. These are tests of the implementations. The written argument proves the stated sufficient conditions for all sizes.

These conditions leave cases open. For example, if $E=\{s\}$, $M\ge3s$ and $T$ includes the entire interval $M-2s,\ldots,M$, the dense-interval corollary does not apply. No argument here guarantees that the general offset tests will succeed in those cases or for arbitrary paired inputs.
