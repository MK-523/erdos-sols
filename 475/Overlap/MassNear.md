# A quadratic bound up to logarithms in the absolute mass parameter

Let $m,s$ be positive integers. Let $U\subset[-m-s,m]$ consist of $n$ distinct nonzero integers of sum $s$. Define
$$
k=\left\lceil\frac{\sum_{a\in U}|a|}{m}\right\rceil.
$$

**Theorem.** For an absolute constant $C$, if
$$
n\ge C k^2\log^{19}(k+2),
$$
there is an ordering with all heights, including the initial zero, distinct and in $[-m,m+s]$.

We use the scheduling argument of [Mass.md](Mass.md) with a different way to order the runs. In each run we allow local reorderings from a small list. We will process the runs from longest to shortest. We arrange that every short interval of ranks in the next run has few potential collisions with the runs already processed, and then choose its local orders.

## Several targets in one run

For a uniform permutation of $l$ distinct positive labels and $q\ge1$ prescribed distinct targets, the probability that the internal heights include all targets is at most
$$
C_q/l^q,\qquad C_q=(1024 q^2)^q.
$$
Set $C_0=1$. As usual, translations and sign reversal are allowed.

Here is the extension of the one- and two-target argument in [Mass.md](Mass.md). Induct on $q$, taking $l\ge128(q+1)^2$ since otherwise the bound is trivial. Work with increasing internal targets, which specify $q+1$ blocks of prescribed positive mass. The top labels are again the largest $\lfloor l/16\rfloor$.

* If some block of length $j$ has at least half top labels by count, then $j\le l/8$. As in the deletion argument, for a given block index and length the contribution is at most
$$
\frac{16\cdot2^{-j}}{l}\frac{C_{q-1}}{(l-j)^{q-1}} .
$$
  Indeed the last label of a uniform $j$-sample is forced by its prescribed mass, at least $j/2-1$ of the preceding draws must be top labels, and insertion in a successful remainder has only one possible cut. Since $(1-j/l)^{1-q}\le \exp(2qj/l)\le 2^{j/2}$, summing yields at most $48(q+1)C_{q-1}/l^q\le C_q/(2l^q)$.
* Otherwise an anchor block has at least $\lfloor l/16\rfloor/(q+1)$ top labels. The positions in the other blocks nearest the anchor are simultaneously non-top with probability at least $2^{-q}$ conditional on the block sets. Swap these $q$ labels with distinct top labels from the anchor, with at least $(l/(64(q+1)))^q$ choices by the lower bound on $l$. The decoding from [Mass.md](Mass.md) works for any number of blocks. With the anchor index supplied, read the first overshoot of each successive target from the left up to the anchor, undoing the corresponding swap before continuing, then do the same from the right using suffix targets. This contributes at most $(q+1)(128(q+1))^q/l^q\le C_q/(2l^q)$.

## A small list of local orders

Fix an integer $r\ge2$ and put
$$
L=2048r,\qquad D=3L,\qquad d=1+8D^4.
$$

For each length $L\le b\le D$, there is a list of at most $8D^2$ permutations of positions with the following property. For **any** $b$ distinct positive labels in any order and fewer than $r$ specified heights, one of the listed permutations avoids all those heights at internal ranks. This also works after translation or reflection.

To prove this, consider all subset sums of $b$ coordinates of a label vector. Their equality pattern is determined by which vectors in $\{-1,0,1\}^b$ have dot product zero with the label vector. These vanishing vectors are specified by a basis for their span chosen among them, padded to length $b$ with zeros. Indeed precisely the candidate vectors in that span vanish. So at most $3^{b^2}$ patterns occur. To specify the marks it suffices to list at most $r$ representative subsets whose sums equal attainable marks. Ignore unattainable marks and pad with empty subsets, since the empty sum cannot occur at an internal rank. This gives at most $3^{b^2}2^{br}$ relevant cases in total. For each realizable case the chance a uniform permutation fails is at most $1024(r-1)/b\le1/2$. The chance that $8D^2$ independent choices all fail on some case is at most $3^{b^2}2^{br-8D^2}<1$. Fix such a list for each length.

A permitted modification of a run selects any disjoint contiguous windows of lengths between $L$ and $D$ and uses one listed permutation within each selected window. The empty selection is allowed. At any particular internal rank there are at most $d$ possible heights across all modifications, since only the window containing the cut in its interior can matter. There are at most $D^2$ choices of that window and $8D^2$ choices of its permutation. We call this set of possible values the support at that rank.

For a random initial order of a run of length $l$, the chance that **one common modification** can hit $q$ distinct fixed targets at internal ranks is bounded by
$$
d^q C_q/l^q.
$$
Indeed fix the ordered tuple of ranks corresponding to the targets in their monotone order. There are at most $d^q$ tuples of window and permutation choices affecting them. Keep only compatible tuples, so the specified permutations, applied once per distinct window, give a fixed permutation of positions. Other windows have no effect on these ranks. Each compatible tuple thus gives exactly the original probability of hitting the targets at these ranks. Sum over rank tuples using the preceding multi-target bound. Requiring one common modification is essential in this argument.

## Ordering a chain of runs

Use at most $R$ nonempty monotone runs with prescribed pairwise distinct junctions including both ends as in [Mass.md](Mass.md). Define
$$
E=1024r^2 Dd^2,\qquad
h=2\left\lceil \frac{\left(64(r+1)^2 [E(R+1)]^r\right)^{1/(r-1)}}{2}\right\rceil .
$$

A short run has length below $h$. Fix an order for each short run, requiring that its internal supports miss all junctions and all internal supports of other short runs. Under these hypotheses we can arrange every run, using permitted modifications of the fixed orders in short runs, so that all heights are distinct.

First, leave runs of length below $L$ unchanged. Include their internal heights with the junctions in a fixed set $F_0$ of size at most $(L+1)(R+1)$. Permute the long runs (length at least $h$) independently and uniformly. Order all runs of length at least $L$ for processing by decreasing length with fixed tie breaking. Consider the following events.

1. For each long run $B$, some permitted modification places an internal height in $F_0$. By the one-target bound this has probability at most
$$
p_1=\frac{1024 d(L+1)(R+1)}{h}.
$$
2. For each run $A$ of length $l_A\ge L$ and each ordered tuple $B_1,\ldots,B_r$ of long runs earlier in processing order, repetitions allowed, consider the following event. In a segment of at most $D$ consecutive internal ranks of $A$, the union of the supports contains $r$ distinct values $z_1,\ldots,z_r$ such that the earlier runs can have $z_i$ as an internal height of $B_i$, with a single permitted modification per distinct earlier run. The probability is at most
$$
p_2=E^r h^{1-r}.
$$
   To see this, condition on $A$. For each starting rank we can enlarge the segment as far as possible up to length $D$. Its union has size at most $Dd$. For fixed candidate values and an earlier run appearing $q$ times, the bound on realizing them together is at most $(1024r^2d/\max(h,l_A))^q$, since its length is at least $\max(h,l_A)$. Multiply over the independent earlier runs. Summing over all starts and value tuples costs at most $l_A(Dd)^r$. This proves the estimate because $l_A/\max(h,l_A)^r\le h^{1-r}$.

A long run occurs in one event of type 1 and at most $(r+1)R^r$ events of type 2. Each event uses at most $r+1$ random runs. By definition of $h$,
$$
p_1\le\frac{1}{64(r+1)},\qquad
(r+1)R^r p_2\le\frac{1}{64(r+1)}.
$$
For the first inequality use $h\ge E(R+1)$ and $r^2 Dd\ge64(r+1)(L+1)$.

Join events sharing a random run. Give each type $i$ event weight $2p_i$. The sum of the weights of neighbors of any event is at most $1/16$. Thus the product of one minus each neighboring weight is at least $1/2$. All events can be avoided simultaneously by the same conditional-probability induction as in [Mass.md](Mass.md). Explicitly, conditioning on avoidance of non-neighbors leaves the event probability unchanged. The additional denominator for avoiding its neighbors is at least the product just bounded, by inductively conditioning on fewer events. This bounds each conditional probability by its weight, proving positivity by multiplication.

Fix successful initial orders. Process in the stated order. When processing $A$, call the already processed long runs' actual internal heights forbidden. Other short runs need no checks against $A$ when $A$ is short, by the support hypotheses. No earlier run is short when $A$ is long. The heights in $F_0$ are already avoided at internal ranks by event 1 and the short-run hypotheses. The endpoints of $A$ are safe since they are junctions.

Every segment of at most $D$ consecutive internal ranks of $A$ has fewer than $r$ forbidden values in the union of its supports. Otherwise the final orders of the earlier long runs would witness event 2. Partition $A$ into windows of lengths from $L$ to $D$ as follows. While more than $3L$ steps remain, choose the next cut between $L$ and $2L$ steps ahead, avoiding a forbidden value at the unmodified height of the cut. There are $L+1$ distinct candidate heights by monotonicity and fewer than $r$ blocked ones. The last window has between $L$ and $3L$ steps. The cuts will keep their heights under all within-window reorderings. In each window use a listed permutation avoiding the fewer than $r$ forbidden values in the supports of its internal ranks. This is a permitted modification, and it avoids all earlier internal heights. Continuing proves the assertion.

## Applying the schedule

Use the construction of [Mass.md](Mass.md) with
$$
T=8k,\qquad R=2T+1,\qquad w=m/1000,\qquad
r=\max\{2,\lceil\log(k+2)\rceil\}
$$
and $L,D,d,E,h$ as above. A sufficient explicit size is
$$
n\ge204000\,d^2 k h.
$$
The changes to the construction are as follows.

* Orient so at least half the labels are positive as before. Reserve $100000\,d^2 k h$ positives of size at most $w/(2h)$. Fewer than $2000\,k h$ labels exceed this bound. Form the same ordinary blocks. Retain both endpoints and all internal supports in each short block, and just the endpoints in each long block. There are at most $2dh$ retained heights per block.
* Use the same slots, each with $h$ fixed labels and a pool of $3h$ from which $h$ are chosen. Take $J=50000\,d^2 k$ in the construction of the central packs. There is enough reserve since $J+3(1+2T)<100000\,d^2 k$, and $h\ge E(R+1)\ge J$. Thus the argument with widely separated translates of the central sums gives more than $1000\,d^2 k h^2$ possible masses per slot.
* The two-history tests now forbid at most
$$
2\cdot2\cdot2dh(2+2dhT)<1000\,d^2 k h^2
$$
  masses. This guarantees the required disjointness of all retained sets. The actual scheduling inequalities in [Mass.md](Mass.md) use only the step bound $w/(2h)$, the length and fixed-label ordering of the slots, the supply of excess labels and the ordinary block properties. These continue to hold. In particular the loop drawing excess labels uses only the current remaining mass and the at most $8Nh$ labels still assigned to slots when $N$ negative blocks remain.

The resulting chain has at most $R$ runs. The reserved runs are long and the ordinary runs satisfy the modified support hypotheses. Apply the chain argument above. Every run stays in the band since both its endpoints do and it is monotone.

Finally $d=O(r^4)$, $E=O(r^{11})$ and $h=O(k r^{11})$. For the last estimate, $(64(r+1)^2 E(R+1))^{1/(r-1)}$ is bounded since $r\ge\log(k+2)$. Thus $204000\,d^2 k h=O(k^2\log^{19}(k+2))$, proving the theorem.
