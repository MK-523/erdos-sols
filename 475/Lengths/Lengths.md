# Avoiding prescribed lengths in bounded integer rearrangements

## Statement

Let $m,s\ge1$ be integers. Let $U$ consist of $n$ distinct nonzero integers in $[-m-s,m]$ with sum $s$. Seek an ordering with heights $v_0=0,v_1,\ldots,v_n=s$ in $[-m,m+s]$. Given a set $\mathcal L$ of lengths we also ask that
$$
 v_i\ne v_j \qquad (0\le i<j\le n,\ j-i\in\mathcal L).
$$
This means no consecutive block of a prescribed length sums to zero.

**Theorem.** Let $t\ge1$ be an integer. Any set $\mathcal L\subseteq[1,n]$ of at most $t$ lengths can be avoided in this sense if
$$
\begin{aligned}
 K&=8t+8, & H&=16t(K+3)+4K+20,\\
 D&=128tH^2, & h&=4096D^2,\\
 n&\ge (H+1)(h^2+H)+H .
\end{aligned}
$$
This is a polynomial in $t$ of degree 22. The prescribed lengths can be chosen for the input and need not be consecutive or small.

If at least H steps of one sign have magnitude at most $m/H$, the proof works already for $n\ge H+K+2$. If every possible size of a nonempty zero-sum subset belongs to $\mathcal L$, the order has all vertices distinct, including zero. In particular any fixed number of possible sizes suffices once $n$ is sufficiently large in terms of that number. There is no lower bound on the shortest size. The proof also gives bounded avoidance of the first $t$ lengths regardless of other subset sizes.

The hypotheses do not cover every input. For example $r$ disjoint opposite pairs give at least $r$ different zero-sum subset sizes. The unrestricted integer assertion and Erdős problem 475 remain unresolved by this argument.

## 1. A permutation lemma for interval sums

Let $R$ be a set of $h\ge4096D^2$ distinct integers, where $D\ge1$ is an integer. Each test prohibits one sum on a nonempty proper interval of positions in a permutation of $R$. A cut $i$ is the boundary after $i$ positions. A test on positions $i+1,\ldots,j$ is incident with cuts $i,j$. Suppose the following hold.

* Each interior cut is incident with at most $D$ tests. There is no direct bound on the two outer cuts.
* For tests on a singleton or the complement of a singleton, translate the condition into a forbidden label at one position, using the known total of $R$. Any one label is forbidden at at most $D$ positions.

Then some permutation passes every test.

### Excluding the one-position tests

These tests ban at most $D$ labels at any one position. For an interior position only singleton tests are possible, and at the two ends singleton and complementary tests use the same interior cut. Also forbid each banned label at the immediately neighboring positions, when present. The resulting table has at most $3D$ bans per row and column. There is an allowed permutation. In a permutation minimizing violations, any offending cell could be repaired by swapping its label with one at another position, as at most $6D$ choices fail one of the two new cell conditions.

Choose a uniformly random allowed permutation. If $I,J$ are two fixed sets of positions such that their indicator rows and the all-ones row are linearly independent over the rationals, then
$$
 \Pr\left(\sum_I x_i=u,\ \sum_J x_i=v\right)\le 64/h^2 . \tag{1}
$$
Partition positions by the two membership bits. There are at least three nonempty classes. Choose the largest, of size at least $h/4$, and fix one pivot in each of two other classes. From a solution swap the labels at those two pivots with labels at two different positions of the largest class. There are at least $(h/4-6D)(h/4-6D-1)\ge h^2/64$ ordered choices preserving every cell condition. The output determines the two original pivot labels. The changes to the sums are linear combinations of the two label differences with coefficient vectors given by subtracting the common class's bits from each pivot's bits. These vectors are independent since any three distinct corners of the unit square are noncollinear. The positions now holding the two original labels identify the swaps. Counting the distinct outputs proves (1).

### Repairing the remaining tests

All remaining intervals and their complements have length at least two. Keep one ordinary version of each test, and consider also the tests resulting from swapping positions across either or both of its interior endpoint cuts. There are at most three changed versions. A changed support is never an ordinary interval or its complement. On a circle of positions, the original support has two changes of bit. Swapping across one endpoint produces four changes. Swapping across both produces six changes if both runs have length at least three, and four changes if one has length two. Both runs cannot have length two since $h>4$. Thus each changed row is independent of any ordinary row modulo the constants, since two nonconstant binary rows can be affinely dependent only if equal or complementary.

Call an ordinary test bad if its sum is the forbidden value. We exclude two types of outcomes.

1. Two bad tests from distinct classes of supports up to complementation have interior endpoint cuts at distance at most one.
2. A bad test and a failed changed version of a test have a common interior cut, with that cut swapped in the changed version.

There are at most $hD$ ordinary tests since each has an interior endpoint. Per test there are at most $6D$ candidates of each type. By (1) the probability of any excluded outcome is at most $768D^2/h<1$.

Outside these outcomes choose one interior endpoint cut of each bad class and swap across it. Intervals that are complements within the linear order must be a prefix and a suffix sharing the same interior cut. Identical intervals also share that cut. Thus one choice serves the whole bad class. The swaps are disjoint by the first exclusion. Any interval affected changes exactly as in one of the changed versions, since swaps internal or external to it do not affect its sum. The second exclusion ensures that no affected test fails. Every bad test was affected. Finally a label moves by at most one position, so the enlarged cell bans protect every original one-position test. This proves the lemma.

## 2. Building a bounded initial part

Work in a band $[e-A,e+B]$ with positive moves at most $B$, negative magnitudes at most $A$, and a fixed legal destination. At the current position the remaining moves sum to the displacement to that destination. Call a move fitting if it stays in the band, and call the number of fitting moves the capacity. At least one entire sign fits since the two step bounds add to the band width.

Suppose there are $p\ge q\ge1$ moves of the two signs. In a tie designate either sign as smaller. If the largest magnitude $b$ of the smaller sign fits, taking it leaves capacity at least $p$. Indeed let $d$ be the room in the other direction before taking it. The sum of the $p$ magnitudes is at most $d+qb$ by the destination constraint. After the move, if any of the $p$ magnitudes fail to fit, all $q-1$ of the smaller sign fit. At most $q-1$ magnitudes can exceed $d+b$, because $q(d+b+1)>d+qb$.

If capacity is at least $\lceil N/2\rceil$ for $N$ remaining moves, we can avoid up to $t$ forbidden heights at each of the next two ranks by a turn of one or two moves when $N>4t$. The turn restores the same capacity bound for the remaining count. Here the forbidden heights at the second rank are fixed in advance. With forbidden intervals the only additional comparison to the first new height has distance one and is automatically safe.

Designate the less numerous sign, choosing a sign with a fitting move in a tie. After a fitting candidate $x$, stop if the new capacity is at least $\lceil(N-1)/2\rceil$. If it is lower the counts are now unequal, and the smaller sign fits completely. It is nonempty because a single remaining sign would fit by the destination constraint. It is the designated sign. For initially unequal counts the order could not reverse strictly in one step. For initially equal counts $p,p$, no label of the untouched sign can now fit, since one such label together with all $p-1$ of the other sign would suffice. Its room only increased, so that untouched sign had no fitting move initially. This proves the assertion also in a tie.

The designated sign's original largest magnitude cannot have been the candidate $x$ in the low-capacity case, by the preceding observation about taking that magnitude. Its signed move is thus fixed in advance, still present, fitting and capable of restoring the bound. At most $t$ first candidates fail the first test and at most $t$ more could fail the second because its added move is fixed. This proves the greedy fact.

## 3. Many small steps of one sign

Assume $n\ge H+K+2$. Reserve $H$ steps of one sign of magnitude at most $w=m/H$, calling their magnitudes R. If these are positive, build the path forward from 0 to $e=s$, with $A=m+s,B=m$. Otherwise build it backward from $s$ to $e=0$ with negated steps, $A=m,B=m+s$. Reversing the traversal preserves all lengths and all vertices. In either orientation the reserved steps are positive, $A,B\ge m$, and $S=\sum R\le m$. The other steps are called ordinary.

### A prefix without reserved steps

Use only ordinary steps, aiming for the legal destination $e-S$. Initially all original positive labels still present fit. If there are $p$ of them, the remaining original negative magnitudes have sum at most $pm+m$ because reserving positive steps removes at most $m$ of positive mass. Thus at most $p$ negative magnitudes exceed $m$, and all others fit at this start in either orientation. This gives the required initial capacity.

Apply Section 2 with two kinds of exclusions. At any new rank avoid every earlier height at a distance in $\mathcal L$, and exclude $e$ when the distance to the final rank $n$ is in $\mathcal L$. Use the greedy fact with $t+1$ in place of $t$. Stop at the first turn boundary with at most $K$ ordinary steps left. There are at least $K-1$ left.

We need a stopping height $z\le e+B-w$ to place a first reserved step. If the current height is higher, some remaining negative has magnitude $b>w$, since the required drop exceeds $B-w\ge m-w>Kw$. Try a fitting first move other than this particular negative. If still higher than $e+B-w$, follow immediately with $-b$, which fits since the new height is above $e$, and which gives the desired upper bound. At most $1+2(t+1)$ candidates are excluded, including the set-aside move. Our capacity is at least $\lceil(K-1)/2\rceil$, which suffices.

### Fixing the last step

Fix any order within each sign of the at most $K$ remaining ordinary steps. Write $Y_j$ for the total magnitude of the last $j$ ordinary negatives, including $Y_0=0$. Choose a reserved step $x_*$ for the very end. We will end with some suffix of those negatives, followed by $x_*$. All the possible heights before this last step or before negatives of the suffix have the form
$$
 V_j=e-x_*+Y_j\qquad\text{at rank }n-1-j.
$$
They are pairwise distinct. Require that none equals $e$ and none conflicts with the prefix at a required distance. This excludes at most $(K+1)(t+1)$ choices for $x_*$. The final height $e$ was already protected. We use these designated future heights for avoidance whether or not all are ultimately used.

### Spacing the ordinary steps

Keep at least $14t$ unused reserved steps besides $x_*$ for a final increasing run. First use one reserved step. Until there are no ordinary positives left, use the following rules with $y$ the current height and $x$ a fresh reserved step other than $x_*$.

* If $y>e$, take one ordinary negative and, if necessary, further negatives until the height is at most $e+B-w$. Then take $x$.
* If $y\le e$ and $y+x\le e$, take one ordinary positive and then $x$.
* If $y\le e$ and $y+x>e$, take $x$, then take one ordinary negative and further negatives if needed until the height is at most $e+B-w$. Then use another fresh reserved step.

Whenever a negative is called for the height is above $e$, so one must remain and it fits. A positive ordinary step in the second rule fits together with $x$. In the third rule $x$ fits because $w\le B$. These rules consume at least one ordinary step and at most two reserved steps per iteration.

When there are no ordinary positives left, let $S'$ be the remaining reserved total including $x_*$. While $y+S'>e+B$, take the next ordinary negative. This fits since $S'\le B$ implies $y>e$. Then use all remaining reserved steps except $x_*$ as one increasing run. Use the remaining negatives and finally $x_*$. The increasing run fits by its stopping test and the final descent ends at $e-x_*\ge e-A$.

### Choosing the reserved steps without collisions

After a reserved step the next uninterrupted string of ordinary steps is either empty, a single positive or some number of consecutive negatives. When choosing the reserved step, test its own landing and all these potential following landings against both past vertices and the designated future heights (including $e$), at distances in $\mathcal L$. For this test the past includes the entire word through the position immediately before the proposed reserved step. Comparisons within the new string starting at the reserved landing are automatically safe by strict monotonicity.

There are at most two possible histories immediately before a candidate $x$, because at $y\le e$ the rule may insert the next ordinary positive before $x$ depending on its size. That positive's landing was already protected by the preceding reserved choice. All other intervening ordinary steps were likewise protected, including an arbitrary final negative string before the increasing run. For each history there are at most $K+2$ proposed landings, each a fixed translate of $x$, at a known rank. At each such rank there are at most $t$ earlier and $t$ later heights to exclude. Therefore at most $4t(K+2)$ candidates fail. There are enough choices since at most $1+2K$ reserved steps have been used in this stage and one is set aside. These early tests never concern a vertex as late as the designated suffix, since more than $2K+2$ reserved steps still separate the early part from the end.

At the final increasing run both endpoints have been checked, the last being one of the $V_j$. At every proper internal rank at most $2t$ heights are forbidden by the now fixed exterior. Apply the rank lemma in Rank.md to the distinct remaining positive steps with those forbidden heights translated by minus the starting height. The run has at least $14t$ steps. Its own heights are strictly increasing. This finishes the small-step case.

## 4. When there are few small steps

Now suppose each sign has fewer than $H$ magnitudes at most $m/H$. Use the stated large bound on $n$. Write $p$ for the number of positive steps and $q$ for the number of negatives. The negative mass is less than $pm$ and hence $q\le Hp+H$. Consequently $p\ge h^2+H$. Partition $(0,m]$ into $h$ intervals of width $m/h$. Among positives above $m/H$ choose $h$ in one interval. Call this reserved set $R$, and write $a=\min R>m/H$. The variation of the sum of any fixed number of its members is at most $m$.

### The sweep

Order the negative magnitudes as $b_1<\cdots<b_q$ and put $Y_j=b_1+\cdots+b_j$, including $Y_0=0$. For any positive list, take the next positive whenever the height is at most $s$, and the next negative otherwise. At each stage where a step is needed, the required sign is present by the endpoint condition. This keeps heights in the band. Write $X_u$ for the sum of the first $u$ positives. The negative of magnitude $b_j$ is taken just after the first positive prefix with
$$
 X_u>T_j,\qquad T_j=s+Y_{j-1},
$$
in the sense that exactly those $u$ positives precede this negative. Indeed the negatives after each positive prefix are used until all crossed thresholds have been dealt with. In any interval of length $Lm$, for integer $L\ge1$, there are at most $(L+1)H+1$ thresholds. Of the gaps, fewer than $H$ can be at most $m/H$, and the larger ones contribute at most $LH$ inside the interval.

### Fixing the early part

Set $C=2H+2$ and $c=2t(C+1)$. Use the unreserved positives in any adaptive order until at most $c$ of them remain. In each trial put in a candidate positive and then all negatives called for by the sweep. There are at most $C$ such negatives, as their thresholds lie in an interval of length $m$. The newly occupied heights are the old height plus the candidate minus a fixed prefix sum of those negative magnitudes. All new heights are pairwise distinct.

At each of these $C+1$ possible positions avoid the earlier heights at the prescribed distances, at cost at most $t(C+1)$ candidates. Also consider the possible terminal heights
$$
 s+\sum_{\nu=q-j+1}^q b_\nu \quad\text{at rank } n-j
 \qquad\left(0\le j\le q,\ \sum_{\nu=q-j+1}^q b_\nu\le m\right).
$$
For each proposed new position avoid these heights at the prescribed future distances, at additional cost at most $t(C+1)$. They are the only possible vertices at or after the very last positive, by boundedness and the fixed negative order. They lie strictly later since at least $h$ positives remain and at most $C$ negatives have suffix sum at most $m$. The initial height zero differs from them all. As long as more than $c$ choices remain, we can thus continue.

### Placing the exceptional positives

Call the remaining unreserved positives $F$, and fix their order. Insert them one at a time into the list of $h$ reserved positions, with at least two reserved steps separating them, and at least two reserved steps before the first and after the last. We can do this so that no zero block of a prescribed length contained in this later part uses zero reserved steps.

Such a block must contain a single exceptional positive $f$ and otherwise only negatives. For each length $\ell\in\mathcal L$ with $\ell\ge2$ there is at most one block of $\ell-1$ consecutive negative magnitudes summing to $f$, since the list is strictly increasing. Let $T_j$ be the threshold for its first negative. With $r$ reserved steps before $f$, let $X$ be the sum of all positives before $f$. The first negative of this hypothetical block is triggered either by $f$ or by the immediately preceding positive. In particular
$$
 X-m\le T_j\le X+m .
$$
Write $X^0$ for the same sum with each reserved step valued at $a$. Then $0\le X-X^0\le m$, and the condition on $T_j$ restricts $X^0$ to an interval of length $3m$. With earlier exceptions fixed, $X^0$ increases by $a$ per slot. There are at most $3H+1$ excluded slots per length. For each successive exception use the first acceptable slot at least two beyond the previous one, starting at slot two. There is room since
$$
 c\big(2+t(3H+1)\big)+2 \le h .
$$

The early part left height at most $s$, so the later part starts with a reserved positive. A block extending from the early part to a later vertex therefore contains at least one reserved step. Those containing all $h$ reserved steps end at a terminal height already protected, because the final positive is reserved. Thus all remaining comparisons use between 1 and $h-1$ reserved steps.

### Counting possible comparisons

For each ordering of the reserved labels, record each vertex by the counts $(u,j)$ of positive and negative steps used. Its absolute rank is $u+j$. Let $r(u)$ be the number of reserved steps among the first $u$ positives. This is independent of their ordering. Write $X_u^0$ for the positive prefix sum with each reserved step replaced by $a$. The height has the form
$$
  \text{sum of the first } r(u)\text{ reserved labels}
   \ +\ X_u^0-r(u)a-Y_j .
$$
For each pair of vertices that can occur together at prescribed distance and using between 1 and $h-1$ reserved steps between them, ban equality of these two expressions. This is a fixed interval test on the reserved list. We enforce that test even for orders where the particular pair of vertices never occurs. We only count pairs that occur for at least one order.

Put $J(x)=|\{j:T_j<x\}|$. At a vertex with $u$ positives, $J(X_{u-1})\le j\le J(X_u)$ for $u\ge1$, since all thresholds crossed by the previous positive were processed before this positive. We therefore have
$$
 J(X_u^0-m)\le j\le J(X_u^0+m).
$$
This also holds at $u=0$, where $j=0$. The width between these two bounds is at most $3H+1$. Thus for a fixed $u$ there are at most $B_0=3H+2$ choices of $j$. For a fixed absolute rank there are also at most $B_0$ choices of $(u,j)$. Indeed take the least possible $u$ at that rank, and note that the lower bound on $j$ cannot decrease at any larger $u$, while the rank $u+j$ stays fixed.

For a fixed interior reserved cut $r$, there are at most two possible positive counts $u$ with $r(u)=r$ by the spacing of the exceptions. Thus at most $2B_0$ possible vertices use that cut. Each has at most $2t$ other ranks to test, with at most $B_0$ vertices per rank. The cut is incident with at most $4tB_0^2\le D$ tests.

### Counting bans for an individual label

Fix $x\in R$. Complementary singleton tests can only affect the first and last positions of R. A singleton test extending out of the early part can only ban $x$ at the first reserved position. A singleton interval in R that also contains an exceptional positive in the actual path can use only a reserved position immediately adjacent to an exception in the positive list. This gives at most $2c$ positions.

In the remaining case the corresponding path interval contains a single positive, the reserved position under consideration. To prohibit $x$ there, a consecutive block of $\ell-1$ negatives must have sum of magnitudes $x$ for some $\ell\in\mathcal L$. For each $\ell$ there is at most one such nonempty block. As in the placement of exceptions, its first threshold lies between $X-m$ and $X+m$, where $X$ is the positive mass just before that reserved position in an order realizing the vertex pair. The mass computed with $a$ in every reserved position lies in a fixed interval of length $3m$ and increases by at least $a$ per reserved position. Thus a given label is banned at at most
$$
 2+2c+t(3H+1)\le D
$$
positions in all. This argument only needs the vertex pair to be realized by some order. The realized label at that position need not be $x$.

Apply Section 1. The resulting reserved permutation passes every interval test. Reconstruct the sweep with that permutation. Any equality at a forbidden distance would either have been excluded earlier or would give one of the failed tests. This proves the theorem.

## What remains

This method bounds the number of forbidden distances, so it cannot yet control the full range of zero-sum subset sizes for arbitrary inputs. The polynomial threshold is an explicit sufficient bound. Its exponent and constants are not asserted to be sharp. The elementary permutation lemma uses disjoint adjacent swaps, with restrictions on individual labels separated from the multi-position tests. The small-step argument uses the prescribed-rank lemma supplied alongside this note. The full proof here is written mathematics. Lean verifies selected arithmetic implications.
