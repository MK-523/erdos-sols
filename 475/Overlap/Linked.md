# Covering zero-sum subsets by linked pairs

Use the [notation and lemmas on avoiding heights](Common.md). Two labels are **linked** if every zero-sum subset contains both or neither. This can be checked on inclusion-minimal nonempty zero-sum subsets since every zero-sum subset partitions into such pieces.

**Theorem.** Suppose $U$ has total $s$. If there is a family of disjoint linked pairs such that every nonempty zero-sum subset contains at least one of the pairs, the bounded integer problem has a solution for $U$. No size restriction on $m,s$ or the pairs is required.

Equivalently, in the incidence matrix of minimal zero-sum subsets, every row has a 1 in a column repeated elsewhere. One pair per repeated column type suffices. In particular, this contains the disjoint-minimal-set case because each minimal set has at least two labels.

A free set needs only the elementary band lemma. From any starting height in $I$ to any prescribed legal endpoint, some ordering stays in $I$ whenever the steps have the right total. At height at most $s$ every positive step fits, and above $s$ every negative step fits. If the desired sign is absent, monotonicity suffices. With one chosen pair use the common-label theorem. Henceforth there are at least two pairs.

## Splitting and choosing an initial step

Divide $U$ into $L,R$ by putting one member of every chosen pair on each side, with unpaired labels arbitrary. Then $L,R$ are free. Write $\ell,r$ for their sums. Since $\ell+r=s$, either both lie in $I$ or neither does. Call a label ordinary if its magnitude is at most $m$.

Suppose a chosen pair $a\in L,b\in R$ has $a$ ordinary and $\ell,r,r-b\in I$. Put $W=R\setminus\{b\}$. Its sum cannot equal $s$, since then $L\cup\{b\}$ would have sum zero and contain just one member of another pair. If $W$ admits a bounded order $w$ avoiding $s$, use the order
$$a,\quad L\setminus\{a\},\quad b,\quad \operatorname{reverse}(w).$$
Use the band lemma between $a$ and $\ell$. The heights from just after $b$ through the end are reflections $s-v$ of heights of $w$, hence legal and nonzero. Any zero-sum interval must cross the cut between $L$ and $R$, since both sets are free. It therefore contains $b$, hence $a$ by linkage, so is a prefix. This contradicts the nonzero reflected heights.

The only obstruction from Lemma 2 is $W$ consisting of positives of sum $s$ and one negative $-B$ with $B>m$, all positives greater than $M-B$. Every one of these positives is unpaired since their complement in $U$ has sum zero and $R$ meets each pair just once. Thus there are exactly two pairs. Write $c\in L$ for the mate of $-B$. The label $b$ is ordinary, since $b<-m$ would give $M-B\ge -b>m$ from $r=s-B+b\ge-m$, impossible.

* If $c$ is ordinary, use $c,-B$ as the chosen initial and crossing steps instead. The new remainder has sum $r+B=s+b\in I\setminus\{s\}$ and no large negative.
* Otherwise $c=-D$ with $D>m$. The unpaired labels in $L$ have total $B+D-a-b>0$. Move any unpaired positive $y$ from $L$ to $R$. The new $r$ and $r-b$ are legal since $y\le m<B$, $b\le m$, and both totals increase. The new remainder has sum $s-B+y<s$ and positive mass $s+y$. Lemma 2 applies.

Thus it suffices to find such a split and pair whenever an ordinary member exists.

## A pair with two ordinary members

First ensure legal sums. Regard unpaired labels as paired with fictitious zeros. Orient each pair so that its contribution to $\ell-r$ opposes the current difference. Each contribution has magnitude at most $2m+s$, hence so does the final difference. As the sums add to $s$, both are legal. Discard all fictitious zeros.

If deleting either member of a doubly ordinary pair from its own side leaves a legal sum, use that member as $b$ after naming the sides accordingly. Otherwise, up to interchanging sides, $\ell>s$ and $r<0$, since any ordinary deletion from a total in $[0,s]$ fits.

If any paired positive occurs on the left, it can be deleted there. When its mate is ordinary this gives the required pair. When the mate is a large negative, delete the mate from the right instead, which fits since $r<0$.

Otherwise all positives on the left are unpaired. Move them to the right one at a time until $\ell\le s$. This occurs since without positives the sum is nonpositive. The last move leaves $\ell>s-m$, so both sides stay legal. The original left member of a doubly ordinary pair is negative, and deleting it now leaves a legal sum. Use that member as $b$.

## All pairs contain a large negative, and some member is ordinary

Write the pairs as $(c_i,-d_i)$ where $d_i>m$, taking $c_1$ ordinary. Let $D=\sum_i(d_i-c_i)$. The unpaired positives have total at least $s+D$.

Take $a=c_1$, $b=-d_1$. For each other pair choose one label for the right. When $c_i<0$ take $c_i$. For positive $c_i$, sort these indices in decreasing order of $c_i$ and take alternately $c_i,-d_i$, starting with $c_i$.

These chosen labels excluding $b$ have sum $u$ in $[-D,m]$. Indeed the alternating sum on the positive indices would lie in $[0,m]$ if $-c_i$ were used in place of $-d_i$. Each change back costs $d_i-c_i$, and each negative $c_j$ contributes a loss of at most $d_j-c_j$. Add unpaired positives to the right until $u\ge d_1-m$. There is sufficient mass since $d_1-m\le s$, and $u\le M$ by the step bound. Give all remaining unpaired labels to the left. Both $r=u-d_1$ and $r-b=u$ are legal.

## Every paired label is a large negative

Select a pair $(-D,-d)$ with $D,d>m$. Put $-D$ on the left immediately after an initial list $A$ of positives. List all positives in descending order and take the shortest prefix reaching $D-m$. Its sum is less than $D$ and earlier sums are less than $s$. If its sum equals $s$, include the next positive and swap the last two. There is a next positive since the positive mass is at least $s+D+d$. This gives a list $A$ of sum $\alpha\in[D-m,M]$ with all its heights different from $s$. Every positive outside $A$ is smaller than every member of $A$.

Put $-d$ and one label of each other pair on the right. Write $-N$ for the sum of these other chosen labels. Add positives from outside $A$ to the right until their sum minus $N$ first reaches $d-m$. The available positive mass is at least $s+D+d+N-\alpha>d+N$ since $D>m$. Give the remaining labels to the left. Now $W=R\setminus\{-d\}$ has sum $\beta\in[d-m,M]$, so $r=\beta-d$ and $\ell$ are legal.

Let $P_i$ be the heights of $A$ including zero. Use Lemma 1 of [Common.md](Common.md) to order $W$ as $w$ avoiding the marks $s-P_i$. Their gaps exceed the largest positive of $W$ and zero is unmarked. If $\beta=s-P_i$, the complement of $W$ and the first $i$ labels of $A$ has sum zero while containing exactly one member of another pair. This is impossible. The two-label exception cannot occur since $W$ has positive total and contains a negative of magnitude greater than $m$.

Use
$$A,\quad -D,\quad L\setminus(A\cup\{-D\}),\quad -d,\quad \operatorname{reverse}(w).$$
After $-D$ we are in $I$ by construction, then apply the band lemma to reach $\ell$. As before the reflected heights after $-d$ are legal. Any zero interval would cross the cut, hence include $-d$ and also $-D$. It would equate some $P_i$ to a reflected height, which avoidance rules out. This finishes the proof.
