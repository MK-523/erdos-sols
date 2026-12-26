# Opposite pairs with an arithmetic progression of larger magnitudes

Take both signs of every element of $T\subseteq[1,m]$ and a disjoint nonempty set $E\subseteq[1,m]$ of extra positive labels. Put $s=\sum E$. The goal is a path from $0$ to $s$ with no repeated height, staying in $[-m,m+s]$.

**Corollary.** Suppose $T$ consists of its minimum $d$ followed by an arithmetic progression, with arbitrary first gap and any positive common difference. If $\max E>d$, a desired path exists.

In particular a single extra $s$ works for every such $T$. If $s<d$ use the [final edge test](Reduction.md) instead. No minimum length or density is required. The proof below also allows a more general starting set and certain unequal gaps. It uses the two paths from [the earlier gap conditions](../TwoEnds/HalfGaps.md).

## Statement

Choose a nonempty initial segment of the increasing list of $T$, ending at $h$. Suppose one sign of each initial magnitude can be ordered into a simple word $B$ from zero to $d>0$ whose positive heights are all in $[d,h]$ and which has no negative height. For example take $B=(d)$, or $B=(y,-x)$ on the first two magnitudes $x<y$, with $d=y-x$.

Write the rest as $x_1<\dots<x_n$. Assume $\max E>d$. If $n>0$ suppose there are positive integers $a,b,t$ with $a\le b$ such that
$$
 a\le x_{i+1}-x_i\le b,\qquad (t-1)b<d\le ta .
$$
If $n\ge2t$, also require $x_t-h>(t-1)b$. Then a desired order exists.

For an arithmetic progression of difference $c$ choose $a=b=c$ and $t=\lceil d/c\rceil$. The extra inequality holds because $x_1>h$. More generally, a first gap at least $a$ suffices under the displayed conditions.

## Two paths

Write $V(P)$ for the set of heights of a word starting at zero, including zero. Write $P^*$ for reversal. We construct two nonnegative simple paths $P,Q$ from zero to $d$ so that $P,-Q$ together use each signed pair once. At current largest magnitude $z$ we require
$$
 \max V(P)\le z+d,\qquad \max V(Q)\le z.
$$
Once done, take $P^*$, then $E$ in increasing order, then $-Q^*$. The outer heights are $d-V(P)$ and $s+V(Q)$, in $[-m,d]$ and $[s,m+s]$. Every strictly internal height of the middle word lies in $(d,s)$ since its last step exceeds $d$. This proves the claim given the two paths.

## Initial block

For any $0\le p\le\min(n,2t-1)$ use $W$ consisting of $x_p,\ldots,x_1$ in descending order with alternating signs starting positive. Take
$$
 P=(W,J,-W^*),\qquad Q=B,\qquad
 J=\begin{cases}B & p\text{ even},\\ B^*&p\text{ odd}.\end{cases}
$$
For $p=0$ both words are just $B$. Otherwise $W$ is a nested zigzag. Its valleys (including zero) differ from each other by at most $(t-1)b$ since each successive increase is a single gap and there are at most $t$ valleys. The same holds for the peaks. Every peak lies at least $x_1>d$ above every valley. Thus $V(W)$ and $d+V(W)$ are disjoint.

If $W$ ends at a valley $v$, every internal vertex of the inserted word is strictly above $v+d$ and at most $v+h<v+x_1$, hence below all peaks. If it ends at a peak $v$, the internal vertices are strictly below $v$ and at least $v+d-h>v+d-x_1$, hence above all translated valleys. This proves simplicity and both maximum bounds.

## Adding any suitable odd block

This step works without bounds on individual gaps. Take $k=2l+1$ new magnitudes $y_1<\cdots<y_k$, each above the old level $z$. Set $u=y_{l+1}$ and $H=\max V(Q)$. It suffices that
$$
 u-y_1<d,\qquad y_k-u<y_1-H,\qquad y_k\ge\max V(P).
$$

Start the new first word with $(y_1,Q^*,-u)$. Use the index sequence
$$
 \sigma=(1,l+2,2,l+3,\ldots,l,2l+1,l+1)
$$
(with just $1$ when $l=0$). For every consecutive pair $i,j$ in this sequence append $y_j,-y_i$. Take the old $P$ as the new second word. Swapping the roles of $P,Q$ negates the old signed multiset, preserving all pairs. The new construction uses exactly one copy of each new sign.

The translated copy $y_1+d-V(Q)$ lies in $[y_1+d-H,y_1+d]$. The other heights after the initial zero alternate between
$$
 d+y_i-u,\qquad d+y_i+y_j-u .
$$
The first list runs through $\sigma$, starting with the landing after $-u$ and ending at $d$. These heights are positive, distinct, and strictly below the translated copy by the first two inequalities. The second list increases strictly since each index exceeds the one two places before it. It begins above $y_1+d$ and ends at $y_k+d$ if nonempty. This proves simplicity. The last inequality bounds the new second path.

## Choosing the blocks

For $n\le 2t-1$ use only the initial block. Otherwise put $L=2t-1$ and write
$$
 n=p+qL+k,\qquad t-1\le p\le L,\quad q\ge0,\quad t\le k\le L,\quad k\text{ odd}.
$$
Indeed the possible sums $p+k$ include every integer from $2t$ through $4t-2$. For each allowed $k$ they form an interval of $t+1$ integers, with consecutive intervals starting two apart. These $L$ consecutive values suffice by division with remainder. For $t=1$ take $p=k=1$.

Use the initial block of length $p$, then $q$ full blocks of length $L$, then one block of length $k$. In any odd block, both half-spans are at most $(t-1)b<d$. Its last magnitude exceeds or equals the preceding level plus $ta\ge d$, so the old first path fits as the new second path.

At the first odd block, $y_1-H\ge x_t-h>(t-1)b$. At any subsequent block the preceding block had length $L$. If the level just before that full block was $z_0$, the current second path has maximum at most $z_0+d$, and $y_1-z_0\ge(L+1)a=2ta\ge2d$. Thus $y_1-H\ge d$. This verifies every step and proves the theorem.

## Checks

Run `node blocks.js` to verify the resulting signed orders and their heights. The script checks 56,384 progression inputs, 55,200 with a four-step initial word and multiple extra labels, and 32,768 with unequal gaps. This is a written proof with finite construction tests.
