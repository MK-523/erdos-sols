# Erdős 195 — an exceptional set of differences of upper Banach density zero

**Status.** Partial result. This construction does not decide whether the largest unavoidable length is 3 or 4. This note gives a written proof. The Lean files have their own, narrower statements.

An enumeration is a bijection from the nonnegative integers to the integers. An ordered progression means that the distinct terms
$$a,\quad b=a+h,\quad c=a+2h,\quad d=a+3h$$
occur in this order, with either sign of the integer $h$. Put $R=\{0,1,\ldots\}$ and $L=\{-1,-2,\ldots\}$.

## Theorem

For every integer $K\ge0$ there is one enumeration of all integers with the following simultaneous properties.

1. Every ordered four-term progression has $a,b$ on one side and $c,d$ on the other.
2. Every such progression has $2^K\mid h$.
3. For each fixed $v\ge0$, only finitely many such progressions have $\nu_2(h)=v$.

In particular, if $D$ is the set of positive absolute differences of the ordered four-term progressions, then
$$\lim_{N\to\infty}\sup_{m\in\mathbb Z}\frac{|D\cap[m,m+N)|}{N}=0.$$
Indeed, for each $s$ the set $D$ lies in the multiples of $2^s$ together with a finite set $F_s$. The supremum is bounded by $2^{-s}+(1+|F_s|)/N$. First take $N$ to infinity, then let $s$ grow. Here $s$ is arbitrary after the enumeration has been fixed.

One may simultaneously protect any prescribed finite set of starting and ending values. Choose $2^K$ larger than all their absolute values. In a two-against-two crossing both endpoints have magnitude at least $|h|$.

## Binary comparisons

At depth $v$ a node is a residue class modulo $2^v$. Its two children are its subclasses modulo $2^{v+1}$. A binary order chooses which child comes first at every node. Two distinct integers are compared at their first separating node. On a finite set this is an ordinary recursive sort, since distinct entries eventually separate.

Every progression of step $h\ne0$ alternates between the children of a single node at depth $v=\nu_2(h)$. Consequently a binary order contains no ordered three-term progression. The comparisons of $a,b$ and $c,d$ in the same binary order agree.

## Construction

Use finite blocks $B_1,B_2,\ldots$ on alternating sides, starting on $R$. A block lists only unused values of its side. At the start of a block let $P$ be the set of all previously listed integers on both sides and set
$$M=\max(\{1\}\cup\{|x|:x\in P\}).$$
The block must include every unused value of its side of absolute value at most $5M$. It can include additional values. In particular $M$ grows without bound and all integers are eventually reached.

Each node eventually receives two permanent child preferences, one for each side, opposite to each other. At depths below $K$ give all nodes these preferences at the outset, arbitrarily subject to opposition. At the start of each block call a node **active** if its depth is below $K$ or it contains at least two elements of $P$. The active nodes form a finite tree closed under taking ancestors. Activity persists.

The following rules specify the current block's binary sort and how its finite support is enlarged.

* At an active node, use its permanent preference for the current side. First construct the contents of the second child recursively, including its targets. Let $H$ be the greatest magnitude included there in this block, or zero if none. Add to the first child's targets every unused integer in it on the current side of magnitude at most $2H+M$. Construct that child recursively. Output the first child before the second.
* At an inactive node, take just the assigned targets. Sort them by a binary order on that whole subtree. At each node in it containing a single old integer, put the child of that integer first. Other choices are arbitrary. No extra targets are added there.
* After the block, at each newly active node set the permanent preference for the side just listed to the **reverse** of the comparison just used there. Give the other side the opposite preference. Previously assigned preferences never change.

All newly active nodes have had a comparison specified, even if just one child contained new entries. Since the active tree at the start is finite and each target enlargement is finite, this constructs a finite block. In the absence of active nodes the root simply uses the inactive rule.

## Proof

Suppose an ordered progression occurs. Let $i$ be the block of $b$, and let $U$ be the separating node at depth $\nu_2(h)$. As $a,b$ have been seen by the end of $B_i$, $U$ is active from the next block onwards. In any later block on a given side, all entries in $U$ are ordered across its children by the permanent preference of that side.

**First suppose that $b,c,d$ are on the same side.** If $U$ was active at the start of $B_i$ and $b$ is in its second child, then $c$ is in its first. We have $|c|\le 2|b|+M$ if $a$ is old. If $a$ is in $B_i$, all three of $a,b,c$ are on the same side, so $|c|\le 2|b|$. Thus $c$ must already be old or appear before $b$ in $B_i$, a contradiction.

If $U$ was active and $b$ is in its first child, $a$ must be old. If $c$ is in $B_i$, it is in the second child and $|d|\le2|c|$ since $b,c,d$ are on the same side. The enlargement puts $d$ before $c$ unless it was already old. If $c$ is later, then $c,d$ must both be in the next block on this side, since $|c|,|d|\le5\max(|a|,|b|)$. Its permanent comparison puts $d$ before $c$.

If $U$ was inactive, the child of $a$ comes first in the current block, either because $a$ is old or because $a,b$ occur in this order in the block. Thus $c$ cannot be in $B_i$ after $b$. Once again $c,d$ must be in the next block on this side. The new permanent preference is reversed, putting $d$ before $c$.

**Next suppose that $a,b,c$ are on one side and $d$ is on the other.** The magnitudes decrease through $a,b,c$, and $|d|\le 2|a|$. If $b$ is later than the block of $a$, the intervening opposite block has already covered $d$. If $a,b$ share a block, $c$ cannot be there by three-term avoidance. The next opposite block covers $d$ before $c$. Both cases contradict the order.

**Only the two-against-two crossing remains.** Here $|h|\le |a|$ and $|c|,|d|\le 3|a|$. If $b$ were in a later block than $a$, both $c,d$ would have been covered by the intervening opposite block. Thus $a,b$ are together in $B_i$, and $c,d$ together in $B_{i+1}$. If $U$ was active at the start of $B_i$, the two opposite permanent preferences rule this out. So $U$ was inactive and became active just after $B_i$. This proves $\nu_2(h)\ge K$ and confines all exceptions at $U$ to one specific pair of finite blocks. There are only $2^v$ nodes at each depth $v$, proving finiteness. $\square$

## Scope and background

The remaining issue is the first block in which a previously inactive node contains two listed entries. The proof gives no uniform finite bound over all depths. Taking $K$ to infinity changes the enumeration and need not preserve finite positions for any fixed integer.

The problem statement is [Erdős 195](https://www.erdosproblems.com/195). For the one-sided enumeration convention see [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean). The argument adapts the binary order and recursive extension idea in [B. S. Ho, a four-term-free permutation of the positive integers](https://arxiv.org/abs/2609.12780). Related work includes [S. Adenwalla](https://arxiv.org/abs/2211.04451) on five-term avoidance on the integers and restricted differences on the positive integers, and [W. Thompson](https://arxiv.org/abs/2609.13350) on finitely many starts. No priority claim is made.

[SignSplit.lean](SignSplit.lean) proves a separate sufficient condition for avoiding odd steps using a sign-dependent parity choice. Run it with Lean 4.33.1 using `lean SignSplit.lean`. It uses only Std.

