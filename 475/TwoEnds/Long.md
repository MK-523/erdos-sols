# Controlling long intervals in bounded integer paths

Research note · December 25, 2026

## Result

Let $m,s$ be positive integers. Let $U$ consist of $n$ distinct nonzero integers in $[-m-s,m]$ with sum $s$. We seek an order with all vertex heights $S_0=0,S_1,\ldots,S_n=s$ distinct and in $[-m,m+s]$. A repeated height is equivalent to a nonempty consecutive block of steps summing to zero.

**Theorem 1.** There is an ordering with all heights in the required bounds and no zero-sum consecutive block of length at least
$$
 \left\lceil(2n+6)/3\right\rceil.
$$
More generally, for each such interval of positions we may prescribe one forbidden value of its sum. If the whole list is among these intervals, its forbidden value must differ from $s$.

**Theorem 2.** If no two possible sizes of nonempty zero-sum subsets of $U$ are consecutive, there is an ordering with the required bounds and no zero-sum consecutive block of length at least
$$
 \left\lceil(n+5)/2\right\rceil.
$$

Consequently the full distinctness conclusion follows if the shortest nonempty zero-sum subset has at least the applicable threshold. If there is no such subset, simply use the bounded ordering rule below. The second hypothesis holds, for example, when all labels are odd, since every zero-sum subset then has even size. Neither theorem imposes any balance between the sign counts or any restriction on the spread of the magnitudes.

These are sufficient conditions for the integer statement that would imply Erdős problem 475. They leave open the general case with short zero-sum subsets. The first proof can be used without finding the family of zero-sum subsets.

## A common formulation

For $0\le k<n/2$, take any $Z\subseteq\{0,\ldots,k\}$. For nonnegative $r,t$ with $r+t\in Z$ assign any forbidden value $f(r,t)$ to the sum of the steps after deleting the first $r$ and last $t$ positions. Require $f(0,0)\ne s$ if applicable. We will enforce
$$
 S_{n-t}-S_r\ne f(r,t) .
$$

It suffices that one of the following holds.

1. $n\ge3k+6$.
2. $n\ge2k+5$ and $Z$ contains no two consecutive integers.
3. The following more precise test holds for every $0\le i<k$, $i\le j\le\min(k,i+2)$. Set
$$
 a=|Z\cap[i+1,i+1+j]|,\qquad
 b=|Z\cap[i+2,i+2+j]|,\qquad
 L=2+\mathbf{1}_{j=i+1}.
$$
The test is
$$
 n\ge i+j+L+2(a+b)+1.
$$

For Theorem 1 use $k=\lfloor(n-6)/3\rfloor$ and all the indices through $k$. For Theorem 2 use $k=\lfloor(n-5)/2\rfloor$ and let $Z$ consist of $n-h$ in this range for all sizes $h$ of nonempty zero-sum subsets. Use forbidden value zero. If the formula gives a negative $k$, there are no requested intervals. For $k=0$ the only possible test is on the whole list. A bounded ordering alone suffices in either case.

## Fitting a step at one end

Begin the left path at 0 and the right path at $s$. A label $x$ moves the left endpoint by $x$ when used on the left. It moves the right endpoint by $-x$ when used on the right, as that portion of the word is built backwards. An unused label **fits** at a given end if the resulting height is in the allowed interval.

At a fixed active end, view the unused labels as directed moves from that end. Their sum is the difference from the active to the other endpoint. The largest allowed moves in the two directions have sizes $m,m+s$ in some order. Their sum equals the width of the interval. Consequently at least one direction always has all of its labels fitting. The **capacity** of this end is the number of fitting labels, before any forbidden-sum tests.

With $N$ labels left, the useful capacity bound is $\lceil N/2\rceil$. Both ends satisfy this initially. All positive labels fit, and a negative label fails only if its magnitude exceeds $m$. The total magnitude of the negative labels is less than the total mass of the positive labels, which in turn is at most $m$ times their count. Thus fewer negatives fail than there are positives.

**Restoring capacity.** At either end let the more numerous direction have $p$ labels, the other $q$ labels, with $p\ge q\ge1$. In a tie either direction can be designated as the smaller one. If the largest label in absolute value of the smaller direction fits, taking it leaves capacity at least $p$, in particular at least $\lceil(p+q-1)/2\rceil$.

Indeed let $D$ be the room in the more numerous direction and let $B$ be the magnitude taken. The sum of the $p$ magnitudes is at most $D+qB$ since the opposite endpoint is legal. After this step, room in the more numerous direction is $D+B$. If all $p$ labels fit, we are done. Otherwise, all $q-1$ remaining labels in the smaller direction fit. If $u$ of the $p$ magnitudes exceed $D+B$, then
$$
 u(D+B+1)\le D+qB,\qquad u\le q-1 .
$$
The capacity is at least $p-u+q-1\ge p$.

**One fixed second move.** Before choosing the first move of a turn, designate the less numerous direction. In a tie designate a direction having a fitting label. Let $B_*$ be its largest-magnitude signed move if that direction is nonempty. For any fitting first move $x$ that leaves capacity below $\lceil(N-1)/2\rceil$, the same $B_*$ is still available, fits, and restores capacity on the next move.

To see this, after $x$ the counts must be unequal. Otherwise a fully fitting direction would give enough capacity. All moves of the smaller direction must fit. This direction is nonempty, because if only one direction remained, all moves would fit by the position of the opposite endpoint. For unequal counts before $x$, the smaller direction therefore stayed the same. If the original counts were $p,p$, the smaller direction after $x$ has $p-1$ labels. No move at all of the untouched direction can now fit, since one such move would give capacity $p$. Its room only increased on taking $x$. It had no fitting move before $x$ either, so our designation picked the direction of $x$. In both cases $x$ could not itself have been $B_*$, by the preceding restoration argument. This proves the assertion.

## Constructing the first and last k positions

A turn takes one or two labels at the same end. Grow the shorter end. When their lengths are equal choose the end that did not just move, with the initial tie arbitrary. Stop when both lengths reach $k$. Let $i$ be the length of the active end and $j$ that of the other at the start of a turn. Then
$$
 i\le j\le i+2,\qquad i<k,\qquad j\le k .
$$
Each turn maintaining this schedule can restore the capacity bound for the active end, unless that end has finished.

Let $\ell$ be the number of individual moves made by the other end since the active end last moved, or since initialization if it has never moved. We have $\ell\le3$, and $\ell=3$ requires $j=i+1$. In fact, when the active end finished its last turn, the other length $v$ satisfied $v\ge i-2$. If the other end took just one turn since then the count is at most two. For two or more successive turns it must still have been strictly shorter immediately before its last turn, by the tie rule. Thus it could have advanced by at most one step before that last turn, and by at most two on it. Equality requires $v=i-2$ and $j=i+1$.

Set $N=n-i-j$. A step at the other end removes at most one fitting label from this end, since it does not change this end's position. Consequently the capacity at the start of the turn is at least
$$
 \left\lceil\frac{N+\ell}{2}\right\rceil-\ell
 =\left\lceil\frac{N-\ell}{2}\right\rceil.
$$
Under each of the three sufficient conditions this is at least $a+b+1$. For condition 3 this follows directly from $\ell\le L$. For condition 1 use
$$
 a\le j+1,\quad a\le k-i,\quad b\le k-i-1 .
$$
In particular $2(a+b)\le(j+1)+(k-i)+2(k-i-1)$, so
$$
 i+j+\ell+2(a+b)+1\le 3k+2(j-i)+\ell\le3k+6 .
$$
For condition 2 the two counts are at most $\lceil(k-i)/2\rceil$ and $\lceil(k-i-1)/2\rceil$. Hence their sum is at most $k-i$, giving
$$
 i+j+\ell+2(a+b)+1\le2k+(j-i)+\ell+1\le2k+5 .
$$

For any fitting candidate first step, test the new height against the already built vertices of the other end. For each other depth $t$ between 0 and $j$ there is only a test when $i+1+t\in Z$. The forbidden sum for that particular interval forbids just one new height, hence at most one choice of label. There are at most $a$ exclusions.

If the new depth is $k$, end the turn. Otherwise, if the remaining capacity is already at least $\lceil(N-1)/2\rceil$, also end the turn. For candidates where it is lower use the fixed second move $B_*$ above. The second height is the old height plus the first directed move plus $B_*$. Thus each of the at most $b$ tests at the second depth excludes at most one first candidate, even when its forbidden value differs from all the other ones. At least one candidate survives both tests. Take it and the second move if required. This proves the capacity assertion by induction and checks every required comparison when the later of its two endpoints is built.

## Filling the middle

The remaining labels take the left endpoint exactly to the right endpoint in total. From the left, at heights at most $s$ take a positive step, and above $s$ take a negative one. The first choice stays below or at $s+m$, and the second stays above $-m$. If one sign runs out, the rest move monotonically to the already legal right endpoint. This same rule works for the whole input when no outside steps have been assigned.

All required interval comparisons have both endpoints among the constructed ends, so the middle cannot undo them. This proves the common statement. For the distinctness consequence, if $S_i=S_j$ with $i<j$, then the intervening $j-i$ labels form a nonempty zero-sum subset. Under the respective lower bound on zero-sum subset sizes, this exact interval was tested, a contradiction.

## A family at total one

Take any even $g\ge8$ coprime to 5. Set $n=2g-5$ and choose the residue $a$ with $-5a\equiv1\pmod g$. Any input of size $n$ and sum one whose labels are all congruent to $a$ modulo $g$ has a bounded simple order. Indeed a zero-sum subset must have size divisible by $g$ and the only possible size is $g=(n+5)/2$.

Such inputs exist with a zero-sum subset. Use two groups of sizes $g$ and $g-5$, of totals zero and one respectively. In each group take all but one of the labels to be distinct positive integers in the prescribed residue class, and use the last label to force its total. It has the correct residue. Choose the second group's positive labels large enough that the negative labels differ. Taking $m$ to be the larger of the maximum positive step and the greatest negative magnitude minus one allows equality at a boundary. The first group certifies that the threshold in this example is attained. No sharpness of the sufficient bound is claimed.

## Why fixed sign orders do not suffice

For $m=15,s=3$ take the positive list $(4,5,9,10,11,13,14,15)$ and negative magnitudes $(1,2,3,6,7,8,16,17,18)$. Even allowing arbitrary rotations and reversals of each sorted list, no interleaving of the two resulting lists solves the full distinctness problem. The small exhaustive recursion in Long.py tries all $16\cdot18=288$ pairs of orders. At each node the only possible moves take the head of a remaining list, rejecting a repeated or out-of-bounds vertex.

The unrestricted order
$$
 (15,-2,-3,-18,14,-17,13,-16,11,10,9,-8,-7,-6,-1,5,4)
$$
has vertices
$$
 0,15,13,10,-8,6,-11,2,-14,-3,7,16,8,1,-5,-6,-1,3 .
$$
Thus the obstruction concerns only that proposed method.

## Verification

GirthBounds.lean checks the numerical inequalities for the elapsed steps, capacity, sign counts, both thresholds and the profile test. The greedy argument and the set-counting steps are written mathematics. Long.py implements the construction, checks the output independently against the specified interval constraints and includes the unsuccessful fixed-order test. The accompanying replay recorded 13,611 constructed orders, 5,223 uses of the second step and 147 rejections at the second comparison. The computer examples illustrate the construction. The general claims rely on the proof above.

