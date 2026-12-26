# An upper bound for Erdős problem 357

## Statement and scope

For a positive integer $n$, let $f(n)$ be the largest size of a set $S\subseteq\{1,\dots,n\}$ whose increasing enumeration has pairwise distinct nonempty consecutive sums. The following computer-assisted bound applies to every such set.

$$
\boxed{f(n)\le \frac{1511}{3200}n+\sqrt{2n}+20.}
$$

The coefficient is $0.4721875$. The question whether $f(n)=o(n)$ remains open in this argument.

The proof builds on [grigiq's three-stream scan for 35/72](https://github.com/grigiq/erdos-357-upper-bound/blob/main/EXPLANATION.md) and earlier crossing arguments, including [Snively's manuscript](https://github.com/dreadpiratechan/erdos-357). We assign prices to unoccupied positions, then bound the total price from below by scanning the integer line at three speeds. The first part of the scan uses the constraints on alternating pairs and triples formed from small terms. In the second part, every 21 consecutive occupied positions in the highest range force a vacancy in a lower range. Another comparison at relative scales $9:12:16$ bounds the vacancies left over after this assignment. We combine these facts with tests for collisions between longer blocks.

The proof uses four finite computations in `ExactF.cpp`, `RunW.cpp`, `Middle.py` and `Cross.cpp`. Section 7 gives the reproduction commands. The mathematical reduction and these computations together form a computer-assisted proof. They have not been verified end to end in Lean.

## 1. Available integers and prices

Fix a valid set $S$ with $k$ terms. Put $C=S\cap(n/3,n/2]$ and $s=|S\cap(0,n/3]|$. In $(n/2,n]$ mark each element of $S$ and each sum of two consecutive members of $C$. All marks are distinct since $C$ occupies a consecutive segment of the sequence. Every mark from $C$ exceeds $2n/3$.

Partition the unmarked integers into three classes.

- $H$ consists of those in $(n/2,2n/3]$.
- $M$ consists of those in $(2n/3,3n/4]$.
- $U$ consists of those in $(3n/4,n]$.

Thus $H$ comprises exactly the integers in its range missing from $S$. The number of marks is $k-s-\min(1,|C|)$, since the number of adjacent pairs in $C$ is $\max(0,|C|-1)$. Thus
$$
 |H|+|M|+|U|-s=n/2-k+\varepsilon,\qquad
 \varepsilon=\lceil n/2\rceil-n/2+\min(1,|C|)\le 3/2.
$$

Associate to $y\in H$ a tick $V=3y$ and to $x\in U$ a tick $V=2x$. Process all integer ticks $3n/2<V\le 2n$ in order. At a tie read $H$ before $U$. Divide the ticks into two intervals
$$
 F=(3n/2,9n/5],\qquad W=(9n/5,2n].
$$

Write $z_1<\dots<z_m$ for the terms in $(n/4,n/3]$. Each sum of a consecutive pair of these terms is an $H$, and each consecutive triple sum is a $U$. All these integers are unmarked by distinctness of the sums. Call their events *selected*. The selected events alternate in tick order, since
$$
3(z_i+z_{i+1}) < 2(z_i+z_{i+1}+z_{i+2}) < 3(z_{i+1}+z_{i+2}).
$$
In fact both differences are at least 3. They equal $2z_{i+2}-z_i-z_{i+1}$ and $z_{i+1}+z_{i+2}-2z_i$, respectively.

Set the price of each unmarked integer, including **each member of $M$**, to 6, with one exception. An unselected $H$ in $F$ costs 12. Write $P$ for the total price. We first prove
$$
12(n/2-k)\ge P-12\sqrt{2n}-72. \tag{1}
$$

## 2. Paying for the small terms

Give each unmarked integer 12 units. We must fund both its price and 12 units per sequence term at most $n/3$, up to the error in (1). All sums used to assign funds below come from different intervals and therefore are different. They lie in $(n/2,n]$ and use only terms at most $n/3$, so they are unmarked.

**Terms in $(n/4,n/3]$.** The selected events number $(m-1)_++(m-2)_+\ge 2m-3$, where $a_+=\max(a,0)$. Each has 6 units left after paying its price. The total shortfall from $12m$ is at most 18.

**Terms in $(n/5,n/4]$.** Except for the first three in this band, each has sums $D_3,D_4$ of the last three and four terms in the band ending there. We have $D_3\in H\cup M$ and $D_4\in U$. If $D_3\in H$ then $3D_3>9n/5$, so it lies in $W$. The two prices total at most 12, leaving 12 for the endpoint.

**Terms at most $n/5$.** Ignore endpoints whose prefix sum is at most $n$. There are at most $\sqrt{2n}$ of these, since the $i$th term is at least $i$. At each remaining endpoint take the longest suffix with sum $D_r\le n$. Its length $r$ is at least 5. Prepending the previous term increases the sum to more than $n$, and that term is smaller than the average of this suffix. Hence $D_r>rn/(r+1)$. For $j=r-2,r-1,r$ the last $j$ terms have sum $D_j\ge jD_r/r>jn/(r+1)$. The three sums therefore exceed $n/2,2n/3,5n/6$, respectively. They cost at most $12+6+6=24$. The three slots have 36 units, enough to pay an additional 12.

Every unused slot can cover its own price. The three bands have shortfalls of at most $18$, $36$ and $12\sqrt{2n}$. It follows that
$$
12(|H|+|M|+|U|-s)\ge P-54-12\sqrt{2n}.
$$
Since $12\varepsilon\le18$, this gives (1).

## 3. The finite local check

The graph below gives a lower bound on $P$ by scanning one integer tick at a time. It allows extra paths. The only direction we need is that each valid sequence yields a path with its actual event prices.

### States and transitions

At tick $V$ put $y=\lfloor V/3\rfloor$, $x=\lfloor V/2\rfloor$, $c=\lfloor V/4\rfloor$. The base state consists of the phase $V\bmod 12$, three bit windows, and one flag.

| Window | Integer interval, inclusive | Set tested |
|---|---|---|
| $Y$ | $[y-3,y+3]$ | $S$ |
| $X$ | $[x-2,x+2]$ | $S$ |
| $Z$ | $[c-2,c+3]$ | $C$ |

Bits are ordered from least to greatest, starting with bit zero. The flag records whether we have claimed a pair of $C$ with an endpoint outside $Z$ since the latest reset. It is zero when $c\in C$. On advancing $V$ by one, advance the phase modulo 12. For a center that increases, discard the lowest bit and append either bit at the high end. Otherwise retain the window. Reset the flag when the center $c$ advances to a member of $C$.

A block of length $j$ in a window is a string of $j$ consecutive **set bits in their order**, possibly with unset bits between them. Such blocks in actual windows are genuine consecutive blocks. Retain only states satisfying all the following tests.

1. If $x\in S$, there is no pair in $Z$ summing to $x$.
2. At most one of a triple in $Y$, a pair in $X$, or a quadruple in $Z$ sums to $V$.
3. For each of $2V,2V+1$, a block of length 6 in $Y$ and one of length 4 in $X$ cannot both have that sum.

These are necessary by distinctness since the compared lengths differ. To test these statements with bit indices, subtract the block length times the left endpoint of its window from the target. For example, a triple in $Y$ summing to $V$ has bit indices summing to $9+(V\bmod3)$.

Emit $H$ at multiples of 3 when $y\notin S$. At even ticks consider $x=V/2$. If $x\in S$ or a pair in $Z$ sums to $x$, emit no $U$. Otherwise emit $U$, with one additional option. If the flag is zero and the first five bits of $Z$ vanish for $x=2c$, or the flag is zero and all six vanish for $x=2c+1$, one may suppress $U$ and set the flag.

Indeed, a true pair $a<b$ of adjacent members of $C$ with $a+b=x$ but at least one endpoint outside $Z$ has $a\le c-3$. For $x=2c$ this gives $b\ge c+3$, and for $x=2c+1$ it gives $b\ge c+4$. Adjacency forces the specified bits to vanish. Only one such pair can occur before a reset. For two distinct consecutive-member pairs in increasing order, the right endpoint of the first is at most the left endpoint of the second. The center $c$ is between the two endpoints of each pair at its tick, so it visits a member of $C$ between the two claims. Choosing to suppress exactly the true remote pairs produces the required path. The last tick of each interval can use a successor state from the same actual windows continued one more tick. None of the three tests depends on the interval.

### Integer potentials and runs

Within each interval, a *run* means a maximal string of equal letters in the event word, ignoring empty ticks. An $H$ after the first letter of an $H$ run is called a repeated $H$. The alternating subsequence of selected events uses at most one $H$ per run. Consequently every $H$ run of length $r$ in $F$ has at least $r-1$ unselected events, and has exactly $r$ if it contains no selected event. Denote the number of these wholly unselected $H$ runs in $F$ by $B$. Thus the total price equals the sum of the ordinary prices in the table below, plus $6B+6|M|$. A table entry in one of the three middle columns is an integer weight, to be multiplied by $m_0$ to get the ordinary price. Each repeated $H$ incurs both the $H$ weight and the repeat weight.

| Interval | $H$ | $U$ | Repeated $H$ extra | Multiplier $m_0$ |
|---|---:|---:|---:|---:|
| $F$ | 18 | 18 | 18 | $1/3$ |
| $W$ | 24 | 24 | 0 | $1/4$ |

Add one bit of memory giving the type of the last event. At the start of each interval, initialize it to the opposite of the first event, or arbitrarily if there is none. On every edge $i\to v$ of integer weight $w$ the verifier checks
$$
 D=w-1+g(i)-g(v)\ge0
$$
for an integer potential $g$. It finds $g$ by starting with zero and raising $g(i)$ to at least $g(v)+1-w$ on each edge. It then shifts each value up to the next strictly larger integer congruent to $-t$ modulo $d$, where $t=V\bmod12$ and $d=6$ in $F$ or $d=4$ in $W$. Since $d$ divides 12 and every edge weight, this forces $D$ to be a multiple of $d$. The program directly checks both nonnegativity and divisibility on all edges after this shift.

Write $c=D/d$ for the resulting nonnegative integer cost of an edge, distinct from the window center denoted by $c$ above. Let $\ell_F,\ell_W$ count the integer ticks in each interval, including ticks with no event. They differ from $3n/10,n/5$ respectively by less than 1. On summing $w=1+dc-g(i)+g(v)$, the potential terms telescope. The checked ranges are $0\le g\le32$ in $F$ and $0\le g\le30$ in $W$. Since $32/3+30/4<19$, this gives
$$
 P\ge\frac{\ell_F}{3}+\frac{\ell_W}{4}
 +2\left(\sum_F c+3B\right)+\left(\sum_W c+6|M|\right)-19. \tag{2}
$$

## 4. Checking 360 consecutive edges

The graph in Section 3 only tests short blocks. We now keep a history over portions of a path to check longer blocks and certify some of the extra terms in (2).

### What is checked

For a segment starting at any edge in one interval, the score of a prefix is the sum of its costs $c$ plus the following increments. In $F$ add 3 per disjoint group of complete runs certifying a wholly unselected $H$ run. In $W$ add 6 per disjoint group of 21 consecutive occupied integers certifying a member of $M$. Each procedure ignores the first $p$ edges for group detection, but always counts their costs. Its decisions are made in order and all increases are nonnegative integers.

| Interval | Cost $c$ | Target $a/b$ | $p=\lfloor b/a\rfloor$ |
|---|---:|---:|---:|
| $F$ | $D/6$ | $1/5$ | 5 |
| $W$ | $D/4$ | $3/10$ | 3 |

**Finite assertion.** In every 360 consecutive edges of the path of a valid sequence lying in one interval, there is some $j\in\{1,\ldots,360\}$ such that the first $j$ of these edges have score at least $ja/b$.

A putative failure requires every nonempty prefix to have score strictly below its target. In particular the first $p$ edges must have zero cost. Start reading windows at the state just after these $p$ edges, still requiring a zero-cost incoming path of length $p$.

### Certifying a group of runs in $F$

Read the events after the first $p$ edges. An eligible $H$ run starts either after a $U$ in this reading, or at its very first event if the memory at the cut is $U$. In the latter case there is no preceding $H$ in the same run. If the first event is $H$ with memory $H$, skip this initial run. Wait until the next $U$ is read before treating an $H$ run as complete.

Keep a group of consecutive complete $H$ runs, together with all intervening $U$ runs. Whenever another $H$ run is completed, append it. As soon as the group contains at least two $H$ runs, test it as follows. If every $H$ run contains a selected $H$, then **every intervening $U$ run must contain a selected $U$** by alternation. The chosen events, one per run, must be consecutive in the full selected subsequence. The verifier tries every choice of one event per run, in order, subject to the following necessary conditions.

1. Consecutive chosen ticks differ by at least 3.
2. For three consecutive choices $H,U,H$ at ticks $3a,2b,3c'$, let
$$
 x=b-c',\qquad y=a+c'-b,\qquad z=b-a.
$$
These are the unique possible underlying consecutive terms of the $z_i$ sequence, since their pair and triple sums are $a,b,c'$. Require $x<y<z$.
3. If the preceding $U$ at tick $2d'$ also belongs to the choices, the preceding term must be $w=d'-a<x$. If a still earlier $H$ at tick $3e$ immediately precedes that $U$, require $w+x=e$.
4. If the following $U$ at tick $2f$ belongs to the choices, the next term must be $f-c'>z$.

The procedure also applies the longer-block test on the chosen $H$ values described below. The code uses relative ticks obtained by subtracting a fixed multiple $12Q$ from every tick. This subtracts $2Q$ from each recovered underlying term and preserves all the tests.

If no choice passes, the group contains at least one wholly unselected $H$ run. Record one certificate and start a fresh group at the next $H$ run. Otherwise keep the group to test again when the next $H$ run finishes. This is implemented by `Events::put` and `Events::possible`. In any collection of disjoint edge segments, all the certified $H$ runs are accounted for without overlap, as each tested run is complete within its segment and each successful certificate consumes its group. Thus the number of certificates in those segments is at most $B$. This is where the extra 3 units in the score are justified.

### Certifying a vacancy in $M$ during $W$

Starting after the first $p$ edges, at each even tick $V$ look at the center $x=V/2$ in $X$. Count consecutive occupied centers, ignoring odd ticks and resetting on a missing center. On reaching 21, add 6 to the score and reset the count to zero.

**Vacancy lemma.** Suppose $x,x+1,\dots,x+20$ all belong to $S$ and their even ticks all lie in $W$. Then
$$
 J_x=[\lceil 3x/4\rceil,\lfloor 3(x+20)/4\rfloor]
$$
contains a member of $M$.

Indeed $x>9n/10$ and $x+20\le n$, so $J_x$ lies in $(2n/3,3n/4]$. If there is no vacancy, each integer in $J_x$ is either a singleton in $S$ or the sum of an adjacent pair in $C$, exclusively. Split the integers accordingly into an increasing list of singletons and an increasing list of pair sums $d_0,d_1,\dots$. The singletons form a consecutive block in $S$. Since consecutive-pair sums in $C$ strictly increase, those in $J_x$ also form a consecutive list of such sums. The following three tests exhaust the possibilities in `Middle.py`.

1. If there are at least two pair sums, write $d_i=c_i+c_{i+1}$ for consecutive terms of $C$. Positive integer gaps $g_i=c_{i+1}-c_i$ obey $d_{i+1}-d_i=g_i+g_{i+1}$. Try every $1\le g_0<d_1-d_0$, with all later gaps determined by this recurrence. Reject if no choice keeps all gaps positive.
2. Split the pair sums into their even and odd index lists. In each list, $r$ consecutive entries sum to $2r$ consecutive terms of $C$ because the underlying pairs cover that block without gaps or overlaps. Reject an equality between two consecutive singletons and two consecutive entries in either index list. The underlying block lengths are 2 and 4.
3. For each $h=1,2$, compare the sums of $3h$ consecutive terms in $x,\ldots,x+20$ with sums of $4h$ consecutive singletons or $4h$ consecutive entries of either index list. Reject any equality, since the underlying lengths are $3h$ versus $4h$ or $8h$.

Translation of $x$ by $-4Q$ translates $J_x$ by $-3Q$. It leaves the gap test unchanged, subtracts $6Q$ from each side of the second test and $12hQ$ from each side of the third. Thus four residues suffice. Here are the numbers of partitions rejected, classified by the first failed test.

| $x\bmod 4$ | Partitions | Gap recurrence | 2 versus 4 | Comparison with 21 occupied terms |
|---|---:|---:|---:|---:|
| 0 | 65,536 | 63,875 | 1,062 | 599 |
| 1 | 32,768 | 31,653 | 673 | 442 |
| 2 | 32,768 | 31,653 | 673 | 442 |
| 3 | 32,768 | 31,653 | 673 | 442 |

All 163,840 partitions are rejected. This proves the vacancy lemma. Two disjoint groups have starting points at least 21 apart, so their intervals $J_x$ are disjoint. The increments in any collection of disjoint segments therefore total at most $6|M|$.

### Recording actual positions

At the first reading write the actual tick as $12Q+t$, $0\le t<12$. Hold $Q$ fixed and increase $t$ by one with every new edge, so $t$ thereafter need not be less than 12. The graph phase is always $t\bmod12$. For $Y,X,Z$, the respective strides $s$ are $3,2,4$. Their centers are
$$
\frac{12Q}{s}+\lfloor t/s\rfloor.
$$
The verifier subtracts $12Q/s$ from every recorded coordinate of the given window. In particular the relative position at bit $b'$ is $\lfloor t/s\rfloor-\ell+b'$, where $\ell$ is $3,2,2$ for $Y,X,Z$ respectively.

On the first reading, record every occupied position of every window in increasing order. On each later reading the center of stride $s$ advances precisely when the new $t$ is a multiple of $s$. In this case record the new highest position if occupied. Otherwise record nothing for this window. These instructions recover every occupied position of a single interval for each stream. Since $Z$ is drawn from a consecutive segment of $S$, consecutive entries in any one of the three recorded lists are consecutive terms of $S$.

For a fixed $h\in\{1,\ldots,8\}$, consider sums of $3h$ consecutive entries of $Y$, $2h$ consecutive entries of $X$ and $4h$ consecutive entries of $Z$. The translation removed from each such sum is precisely $12Qh$. Therefore **any shared sum between two different lists at this $h$** violates distinctness, because the original lengths differ. Additionally compare blocks of each odd length $j=1,3,\dots,15$ in $X$ against blocks of length $2j$ in $Z$. Both sums lose $6Qj$ under translation.

After appending a position the routine `Seen::add` tests all newly completed blocks of the lengths just specified against the corresponding blocks in the other lists. The check uses prefix sums of the recorded positions. This tests every pair once its later completion has been recorded, including those completed on the first reading. The routine `matches` scans the possible sums backwards, stopping when the sum is at most the target, since sums of a fixed length strictly increase. At most seven positions are read initially and at most 180 more in any one stream, so 192 prefix-sum entries per stream suffice, including the initial zero. A branch is discarded whenever one of these collisions is found.

### Additional $F$ check on claims outside the $Z$ window

All coordinates below are relative to the same fixed origin at tick $12Q$, so a member of $C$ in the Z stream is translated by $3Q$, and a member of the X stream by $6Q$. Thus the identity $a+b=x$ is preserved. At a relative tick $t$ the recorded Z positions fill the occupied subset of the integer interval $[l,\lfloor t/4\rfloor+3]$, where $l$ is fixed at the left edge of the first reading.

At an even tick for which $x=t/2$ is absent in X, the path of an actual sequence emits U exactly when no pair of consecutive members of $C$ sums to $x$. Any such pair $a<b$ must have $a\le c<b$ where $c=\lfloor t/4\rfloor$. Consequently $a$ must be the last occupied position at or before $c$, and $b$ the first after $c$. The procedure `occurrence` uses the following necessary conditions.

* If both positions are recorded, emission must agree exactly with the test of their sum.
* If the event is suppressed, the pair is required. If only $b$ is recorded, require $x-b<l$. If only $a$ is recorded, require $x-a>c+3$ and prescribe $x-a$ as the next recorded Z position. If neither is recorded, then the first Z position subsequently recorded must satisfy $b>x-l$.

Whenever the right edge of the Z interval advances, `advance` checks the outstanding requirement, if any. In particular it is impossible to pass a prescribed position without recording it. The bound and prescription are forgotten at the next occupied position. Even if a requirement were overwritten or forgotten prematurely, that would only weaken the test. In addition, whenever a second or later Z position is appended, let $w$ be the sum of the two most recent occupied positions. If relative tick $2w$ was processed earlier in this segment, a U at that tick is forbidden. The U array is written when X is absent. In the remaining case X is occupied, and the collision between the X singleton and the recorded Z pair would already have been rejected by `Seen::read` before the array lookup. Thus the check never relies on a stale entry. The relative tick is at most $11+(360-5)=366$, so 256 entries suffice. The prefix arrays have 192 entries each, allowing the initial window, at most 180 appends, and an initial zero. The run arrays have 400 entries, exceeding the 300 possible events over 360 ticks.

### Additional $F$ test of longer sums on the selected small terms

For a group of complete H runs, suppose each has a selected H. The selected choices then alternate H, U, H, continuing without any missing selected event within the group. Write the H values as $a_i=z_i+z_{i+1}$ for consecutive pairs in the increasing sequence of terms in $(n/4,n/3]$, with an arbitrary starting index. Fix any suffix of the currently considered choices ending in an H, and take every second H backwards from its last one. For any count $d\ge2$ of these H values the sum
$$
 a_i+a_{i-2}+\cdots+a_{i-2(d-1)}
$$
is the sum of $2d$ consecutive terms of that sequence. It cannot equal the sum of $d$ consecutive occupied positions in Y. In relative coordinates all H values and Y positions have the identical translation $4Q$. The comparison is therefore exact. In `Events::possible` the stride of four in the run indices goes back two H choices at a time. Checking all these suffixes can discard no genuine selection. Failure of every choice proves that one H run in the group is wholly unselected, which earns three score units. The group is then consumed and cannot earn another award.

### Pruning and checking the finite assertion

Two auxiliary arrays on the states with memory give upper bounds, capped at 12, on how many zero-cost edges could precede or follow a state. They use only the costs $c$, ignoring certificates. The verifier directly checks nonnegativity and, on every zero-cost edge $i\to v$, the inequalities
$$
 L(v)\ge\min(12,L(i)+1),\qquad R(i)\ge\min(12,R(v)+1).
$$
By induction along any zero-cost path of length $d'$, the starting $R$ and ending $L$ are each at least $\min(12,d')$. This suffices for the following pruning, regardless of how the arrays were constructed.

1. Begin with all phases and all states $i$ satisfying $L(i)\ge p$. Put $j=p$ and score zero. This contains every possible failure after its first $p$ steps.
2. Read the windows of the current state, including the successor state when $j=360$. Apply the extra $F$ checks above at the corresponding state or edge. Discard the branch if a collision is detected. If $j=360$ and the branch survives, report a failed verification. Otherwise try every outgoing edge. For $j'=j+1$, update the score by the edge cost and then by the certificate procedure. Discard the branch as soon as its score $q$ satisfies $bq\ge aj'$.
3. For a remaining edge to state $v$ put $e=\min(360,\lfloor b(q+1)/a\rfloor)$. If $e>j'$, all of the next $e-j'$ edges must have zero cost. A positive cost would raise the score to at least $q+1$, meeting the target at that prefix. Extra certificates can only increase the score. Discard the branch if $R(v)<\min(12,e-j')$. Otherwise continue from $v$ with prefix length $j'$ and score $q$.

The finite search reports no surviving branch at length 360. The greatest lengths reaching the end of the state tests are 191 in $F$ and 194 in $W$. This proves the finite assertion.

### Effective lengths of the two checks

Although both searches use the parameter 360, their checked maximum depths let us use shorter lengths. In $F$ every attempted outgoing edge has $j'\le192$. If its score falls short then $q\le38$ and the look-ahead $e$ used in pruning is at most $5(38+1)=195$. In $W$ every attempted outgoing edge has $j'\le195$. If its score falls short then $q\le58$ and $e\le\lfloor10(58+1)/3\rfloor=196$. Thus a path falling short on every prefix through length 195 in $F$ or 196 in $W$ would pass all pruning up to and including a state deeper than the reported maximum. This proves the same finite assertion with these shorter lengths.

## 5. A comparison at relative scales 9, 12 and 16

### Using the first two searches

Take the full interval $F$, or any subinterval of it. Initialize event memory and count the complete runs relative to that interval as in Section 3. While at least 195 ticks remain, remove a nonempty prefix meeting the target. Restart the group procedure at each cut, keeping all graph states and edge costs unchanged. The certified groups are disjoint. Thus for $\ell$ ticks in the interval, the sum of costs plus 3 per wholly unselected $H$ run is at least $(\ell-194)/5$. By the potential calculation the price of its $H,U$ events is at least
$$
 \frac{11}{15}\ell-\frac{32}{3}-\frac25\cdot194.
$$

For $W$ apply the same procedure with length 196, leaving at most 195 ticks. For each group of 21 occupied integers counted in the removed prefixes, **assign one vacancy** in its $J_x$ from the vacancy lemma. These assignments are distinct. Call the remaining members of $M$ free and write $R$ for their number. Let $P_W$ include the price of the $H,U$ events in $W$ and of the assigned vacancies only. We have
$$
 P_W\ge\frac{11}{20}\ell_W-\frac{30}{4}-\frac3{10}\cdot195
 \ge\frac{11}{100}n-67.
$$

Split $F$ into $A=(3n/2,27n/16]$ and $B'=(27n/16,9n/5]$. Write $P_A,P_{B'}$ for their $H,U$ prices and $P_F=P_A+P_{B'}$. Applying the first estimate to $F$ and $B'$ gives
$$
 P_F\ge\frac{11}{50}n-90,\qquad
 P_{B'}\ge\frac{33}{400}n-90. \tag{3}
$$
Each rounding loss from the tick count is less than 1. Let $H_A$ be the number of vacancies $H$ in the integer interval
$$
 I=(n/2,9n/16].
$$
Their ticks are precisely the $H$ events of $A$. By alternation there are at least as many selected $U$ events in $A$ as selected $H$ events there, minus one. It follows that
$$
 P_A\ge12H_A-6. \tag{4}
$$

### The additional inequality

We will prove
$$
 21H_A+115R\ge5|I|-175. \tag{5}
$$
Here $|I|$ counts integers. In a prefix of $j$ successive integers of $I$ starting at $y$, count 21 for every missing member of $S$ there. Also count 115 for each free vacancy in the integer interval
$$
 K(y,j)=[\lceil 4y/3\rceil,\lfloor 4(y+j-1)/3\rfloor].
$$
This interval lies in $(2n/3,3n/4]$. Intervals $K$ for disjoint prefixes are disjoint, even if some integers between them are skipped.

The check `Cross.cpp` proves that in any 120 consecutive integers of $I$ some nonempty prefix has count at least $5j$. It also verifies that in a shorter interval where every prefix falls short, the final count is at least $5j-175$. Remove prefixes meeting the target until none remains. Applying the second statement to the remainder proves (5).

### Necessary tests for a prefix

Record three increasing lists. The first, called $Y$, consists of occupied integers in the current prefix of $I$. The second and third are the singletons and adjacent $C$-pair sums marking integers of $K(y,j)$, denoted by $S$ and $D$ in the program. As in the vacancy lemma, each list of singletons is a consecutive part of the original sequence, and each list of pair sums is a consecutive part of the list of adjacent $C$-pair sums. An $h$-block in $D$ will always mean $h$ consecutive entries of one of its two parity lists. It is a sum of $2h$ consecutive terms.

The following tests use distinctness of the original sums.

1. Apply the positive-gap test of the vacancy lemma to $D$. In addition require $g_0\equiv d_0\pmod 2$, because $d_0-g_0$ is twice the first underlying term.
2. Reject equal sums of $h$ consecutive singletons in $K$ and an $h$-block in $D$ for $h\ge2$.
3. Reject equal sums of $4h$ consecutive terms in $Y$ and either $3h$ consecutive singletons in $K$ or a $3h$-block in $D$. The original lengths compared are $4h$ versus $3h$ or $6h$.
4. For each possible start $x$ of an occupied group of 21 used in $W$, compare the sums of $3h$ consecutive integers in this group with those of $4h$ consecutive singletons in $K$ or a $4h$-block in $D$. Also compare sums of $9h$ integers of that group with those of $16h$ consecutive terms of $Y$. Here $h\ge1$ and only lengths fitting in the group are needed. Any equality rules out that start $x$.

For the last test, `forbid` takes the sum $v$ to be compared with $w$ consecutive integers in a group of 21. If $u=(v-w(w-1)/2)/w$ is an integer, it excludes every start $x$ with $u+w-21\le x\le u$. This marks precisely those groups containing the block $u,\ldots,u+w-1$.

Every assigned vacancy $m$ encountered in $K$ must have an unexcluded start $x$ with
$$
 \lceil4m/3\rceil-20\le x\le\lfloor4m/3\rfloor,
$$
equivalently $m\in J_x$. In increasing order of these vacancies the starts must increase by at least 21, since the actual groups are disjoint and the $J_x$ are in the same order. The routine `canAssign` recomputes the earliest possible start for each successive vacancy under these restrictions. By induction this greedy choice is no later than any feasible choice at that index. Failure rules out the prefix.

### Translation and enumeration

Translate the starting integer $y$ by a multiple of 9 into $[27,35]$. The accompanying translations of $K$ and of the possible $X$ groups are the same multiple of 12 and 16 respectively. These translations preserve the bounds, the gap and parity conditions, and all sum comparisons. For instance $4\cdot9=3\cdot12$ and $4\cdot12=3\cdot16$. No assertion about the existence of the translated underlying sequence is needed.

Start with empty lists, no excluded starts, and zero cost. After processing $i$ integers of $I$, let $y'$ be the next integer and $m$ the next unprocessed position of $K$, initialized at $\lceil4y/3\rceil$. Process all $m$ with $3m\le4y'$ before processing $y'$. Each $m$ may be a singleton, pair sum, assigned vacancy, or free vacancy. Each $y'$ may be present or missing. Add 115 for a free vacancy and 21 for a missing $y'$. Stop a branch once its cost reaches $5(i+1)$, since the prefix ending at $y'$ will then meet the target. Otherwise try every choice compatible with the necessary tests, updating block comparisons on each append. Backtracking restores the list lengths and the set of excluded starts.

The largest $i$ reached after the tests is 83, strictly below 120. The maximum recorded value of $5(i+1)$ minus the cost so far is 175, including the states just after each completed prefix falling short. This implies both assertions used for (5). Arrays of 256 entries suffice because there are at most 120 positions of $I$ and 160 positions of $K$. After translation, $27\le y'\le154$ and $36\le m\le205$, so all indices of the excluded-start array are nonnegative and less than 512.

## 6. Combining the inequalities

The total price is $P=P_F+P_W+6R$. From (4), (5) and $|I|\ge n/16-1$ we obtain
$$
 6R\ge\frac{30n/16-1080-63}{115}-\frac{21}{230}P_A
 \ge\frac{30n}{16\cdot115}-10-\frac{21}{230}P_A.
$$
Substitute $P_A=P_F-P_{B'}$ and apply (3) and the bound on $P_W$.
$$
\begin{aligned}
 P&\ge \frac{209}{230}P_F+\frac{21}{230}P_{B'}+P_W+\frac{30n}{16\cdot115}-10\\
 &\ge\left(\frac{209}{230}\frac{11}{50}+\frac{21}{230}\frac{33}{400}
            +\frac{11}{100}+\frac{30}{16\cdot115}\right)n-167\\
 &=\frac{267}{800}n-167.
\end{aligned}
$$
Finally (1) gives
$$
 k\le\left(\frac12-\frac{267}{9600}\right)n+\sqrt{2n}+\frac{239}{12}
 \le\frac{1511}{3200}n+\sqrt{2n}+20.
$$

## 7. Reproduction

Use Python 3 and a C++17 compiler in the directory containing the four verifiers.

```sh
python3 Middle.py
c++ -O3 -std=c++17 ExactF.cpp -o ExactF
./ExactF 0 5
./ExactF 5 12
c++ -O3 -std=c++17 RunW.cpp -o RunW
./RunW
c++ -O3 -std=c++17 Cross.cpp -o Cross
./Cross
```

The two arguments of `ExactF` specify a half-open range of starting phases. The two runs together cover all 12 phases, or one can run `./ExactF` with no arguments. `ExactF` and `RunW` build the same 3,966,722 base states and 9,408,237 transitions before adding the event-memory bit. The expected results for the search are as follows.

| Interval | Initial phases | Potential height | Target | Search visits | Deepest |
|---|---|---:|---:|---:|---:|
| $F$ | 0–4 | 32 | $1/5$ | 646,789,010 | 185 |
| $F$ | 5–11 | 32 | $1/5$ | 721,429,463 | 191 |
| $W$ | 0–11 | 30 | $3/10$ | 753,900,763 | 194 |

The separate Python check gives the partition counts in the vacancy lemma. All threshold comparisons use integers.

The additional `Cross.cpp` check reports the following counts.

| Starting residue modulo 9 | Visits | Deepest | Largest deficit |
|---:|---:|---:|---:|
| 0 | 48,005,188 | 78 | 165 |
| 1 | 57,383,256 | 81 | 165 |
| 2 | 65,528,432 | 81 | 160 |
| 3 | 54,392,681 | 77 | 155 |
| 4 | 63,780,471 | 82 | 165 |
| 5 | 63,928,794 | 83 | 175 |
| 6 | 49,638,932 | 83 | 170 |
| 7 | 83,045,305 | 83 | 175 |
| 8 | 58,940,640 | 82 | 170 |
