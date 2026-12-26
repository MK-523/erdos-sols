# A sharp counting criterion for alternating binary blocks

For a one-sided enumeration of $\mathbb Z$, let $A(N)$ count the ordered nonconstant four-term arithmetic progressions contained in $[-N,N]$. We allow either sign of the step. Each set of four equally spaced points contributes at most once, in its order of occurrence.

**Construction.** Let $F$ be any finite nonnegative nondecreasing function on the positive integers such that
$$
\sum_{k\ge0}\frac{F(3^k)}{3^k}=\infty. \tag{1}
$$
Let $H$ be any finite nonnegative function on the nonnegative integers. There is a single enumeration with
$$
A(N)=o(F(N)).
$$
In the same enumeration, every ordered progression $a,b,c,d$ of step $h$ satisfies
$$
|a|<|b|<|c|<|d|,\qquad |h|>H(|a|).
$$
Thus even a prescribed, arbitrarily fast growing bound on the step in terms of the smallest magnitude can be enforced. Compare the [different threshold for triples](LocalTriples.md).

For example, take $F(N)=N/(\log N\log\log N)$ for sufficiently large $N$, extending it monotonically at small arguments. Condition (1) holds by divergence of $\sum_{k\ge2}1/(k\log k)$. This gives **$o(N/(\log N\log\log N))$ ordered progressions**. One can insert further iterated logarithms as long as (1) still holds.

**Scope of sharpness.** Within the class of alternating binary blocks defined below, (1) is necessary even to obtain $A(N)=O(F(N))$. In fact the positive last terms of ordered progressions in this class have divergent reciprocal sum. The necessity argument uses the block assumptions. It gives no lower bound for arbitrary enumerations and does not settle Erdős 195.

This note gives a written proof. The [Lean development](Thin.md) proves the construction with an integer partial-sum hypothesis and verifies the unconditional case $F(N)=N$. [Series.lean](Series.lean) translates the construction hypothesis to unbounded partial sums of (1) for integer budgets. The real-valued examples and the lower bound for this class of blocks are written arguments.

## The blocks and a test for leaving a block

Set $P_{-1}=\varnothing$, $M_{-1}=1$. Use increasing finite sets $P_i$ for $i\ge0$, and integer bounds $M_i$ such that
$$
[-8M_{i-1},8M_{i-1}]\cap\mathbb Z\ \subseteq\ P_i\
\subseteq\ [-M_i,M_i].
$$
Block $B_i$ lists $P_i\setminus P_{i-1}$. Use a [binary order](README.md#binary-comparisons) on the integers in each block, reversing the two child preferences at every node from one block to the next. Both signs are sorted together. There may be arbitrary holes beyond the required interval. These blocks give a one-sided enumeration since every block is finite and $M_i\ge8M_{i-1}$.

Suppose $a,b,c,d$ occur in order and $b\in B_i$. Both $a,b$ belong to $P_i$, and
$$
c=2b-a,\qquad d=3b-2a.
$$
Hence $c,d\in P_{i+1}$ by the bound $5M_i$ on their magnitudes. No three consecutive terms can occur in order within one block. Also the distribution of two terms each in consecutive blocks is impossible. At the first bit separating the terms, the children alternate, and the two blocks use opposite comparisons.

It follows that
$$
a\in P_{i-1},\qquad b\in B_i,\qquad d\notin P_i. \tag{2}
$$
Indeed, if $a$ were in $B_i$ the last two terms would have to be together in $B_{i+1}$. If $d$ were in $P_i$, the last three terms would be together in $B_i$.

Write $M=M_{i-1}$. Since $|d|>8M$ and $|a|\le M$, we have $|b|>2M$, so $b,c,d$ are on the same ray and $|a|<|b|<|c|<|d|$.

We will also use a sufficient condition. If (2) holds, the step $b-a$ is odd, and $b$ has the parity preferred in $B_i$, then the progression is ordered. In fact $c$ belongs to either $B_i$ or $B_{i+1}$ since $|c|>|b|>M$. In the former case $b$ precedes $c$ by parity. In the latter case $c$ precedes $d$ by the reversed preference.

## Choosing one finite block

Replace $H$ by its running maximum. At stage $i$ take $\varepsilon=2^{-i-1}$. With $M=M_{i-1}$ fixed, choose a power $T=3^k$, $k\ge1$, so large that
$$
T\ge 8M,\qquad T>M+3H(M),\qquad (2M+1)^2\le\varepsilon F(T).
$$
Such a choice is possible because (1) forces $F$ to be unbounded.

For $j\ge0$ prescribe the nonnegative integers
$$
W_j=
\left\lfloor
\frac{\varepsilon}{2(2M+1)}
\big(F(3^{k+j})-F(3^{k+j-1})\big)
\right\rfloor.
$$
Then
$$
\sum_{j\ge0} W_j 3^{-j}=\infty. \tag{3}
$$
To check this, write $G_j=F(3^{k+j})$ also for $j=-1$. The partial sums of $\sum (G_j-G_{j-1})3^{-j}$ through $J$ equal
$$
\frac23\sum_{j=0}^{J-1}G_j3^{-j}+G_J3^{-J}-G_{-1}.
$$
The first sum diverges by (1). Multiplication by the positive constant and the bounded total loss from rounding preserve divergence.

Define successive integer intervals of magnitudes by
$$
l_0=T,\qquad u_0=3T+2M,
$$
$$
l_{j+1}=3l_j-2M,\qquad u_{j+1}=3u_j+2M-W_j.
$$
Stop at the first $J$ with $u_J<l_J$. This happens after finitely many steps, since
$$
\frac{u_J-l_J}{3^J}
=u_0-l_0+\sum_{j=0}^{J-1}\frac{4M-W_j}{3^{j+1}}
$$
eventually becomes negative by (3).

Take $P_i$ to consist of all integers $x$ with $|x|\le T$ or $l_j\le |x|\le u_j$ for some $0\le j<J$. Take $M_i$ to be the largest magnitude in $P_i$. This includes the entire old set and the required interval. The intervals may overlap.

## Counting the exits

By (2) we need only count pairs $a,b$ with $|a|\le M$, $b\in B_i$ and $d=3b-2a$ outside $P_i$. For $|b|\le T$ this is impossible since $|d|\le3T+2M=u_0$ and every magnitude through $u_0$ is covered.

If $l_j\le |b|\le u_j$, then
$$
l_{j+1}\le |d|\le 3|b|+2M.
$$
For $d$ to be absent we must have $|d|>u_{j+1}$, including when the next interval is empty. Thus
$$
3(u_j-|b|)<W_j.
$$
There are at most $W_j$ possible magnitudes, with none if $W_j=0$. Including the two signs and the choices of $a$ gives at most $2(2M+1)W_j$ pairs from this interval. Counting overlapping intervals separately gives a valid upper bound.

Also $l_{j+1}=3^{j+1}(T-M)+M>3^{k+j}$. Therefore an occurrence in $[-N,N]$ is charged only to an index with $3^{k+j}<N$. Summing $2(2M+1)W_j$ over those indices telescopes to at most $\varepsilon F(N)$. Every such occurrence has $|d|>T>M+3H(M)$, hence $|h|>H(|a|)$.

Write $T_i$ for the power chosen at stage $i$. For $T_i\le N<T_{i+1}$, later blocks cannot contribute as the block of $b$. Earlier blocks contribute at most $(2M+1)^2$ because their first two points lie in $P_{i-1}$ and determine the progression. We conclude
$$
A(N)\le (2M+1)^2+\varepsilon F(N)\le 2\varepsilon F(N).
$$
Since $T_i$ increases without bound and $\varepsilon\to0$, this proves the construction.

## A matching obstruction for all blocks in this class

Now allow arbitrary supports satisfying the block hypotheses. Fix $i\ge1$ and put $R=8M_{i-1}\ge64$. Let $p\in\{0,1\}$ be the parity preferred in $B_i$ and put $r=1-p$. All three numbers
$$
r,\quad r+2,\quad r+4
$$
belong to $P_{i-1}$. Use as roots all integers $b_0\in[R/2,R]$ with $b_0\equiv p\pmod4$. There are at least $R/8$ such roots. All belong to $B_i$.

From each root grow a tree. At a point $b$ in $P_i$ take the three children
$$
3b-2a,\qquad a\in\{r,r+2,r+4\}.
$$
Stop a branch as soon as its value leaves $P_i$. Values strictly increase, so the tree is finite. Every internal point lies in $B_i$ and has parity $p$. Each terminal child $d=3b-2a$ gives an ordered progression $a,b,2b-a,d$ by the sufficient condition following (2). All terminal children lie in $B_{i+1}$.

**The terminal values are distinct.** At depth $j$ a value has the form
$$
3^j b_0 - 2\sum_{\ell=0}^{j-1}3^{j-1-\ell}a_\ell.
$$
It lies in $[3^j(R/2-5),3^jR]$. These ranges for distinct depths are disjoint since $3(R/2-5)>R$. At a fixed depth, distinct roots are separated by at least four. The subtracted quantities have total range of width $4(3^j-1)$, less than the resulting separation $4\cdot3^j$. At a fixed root and depth, writing $a_\ell=r+2e_\ell$ gives distinct values by uniqueness of base-three digits $e_\ell\in\{0,1,2\}$.

Give each root mass one and split mass equally among children. The leaves of one tree have total mass one. A leaf $d$ at depth $j$ has mass $3^{-j}$ and $d\le3^j R$, so its reciprocal is at least its mass divided by $R$. Summing over the roots gives at least $1/8$ in reciprocal sum of distinct terminal values for block $i$. Different blocks contribute disjoint sets of terminal values, proving divergence.

Finally, each of these progressions has largest magnitude $d$. If $A(N)=O(F(N))$, the sum of reciprocals of the terminal values in $(3^{k-1},3^k]$ is at most $A(3^k)/3^{k-1}=O(F(3^k)/3^k)$. Divergence forces (1), as claimed.
