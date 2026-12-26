# Nine consecutive targets and a positive fraction of good pins

Call a vertex of a strictly convex planar $n$-gon **good** if it determines at least $\lfloor n/2\rfloor$ different positive distances to other vertices. Call the other vertices **bad**. We give a criterion for at least $\lceil n/868\rceil$ good vertices and prove the following consequence for [Erdős problem 982](https://www.erdosproblems.com/982).

**Annulus theorem.** Fix $0\le\lambda<6$. Let $s$ be the minimum distance between distinct vertices. Suppose that about some common center the vertex radii lie between $a$ and $b$, with

$$
 b^2-a^2\le\lambda s^2.
$$

For all sufficiently large $n$ depending only on $\lambda$, at least $\lceil n/868\rceil$ vertices are good.

The finite part uses [checkNine.py](checkNine.py) and the [eight-position theorem](Windows.md). The geometric part builds on [the limiting annulus argument](AsymptoticAnnulus.md). The proof gives no explicit threshold for $n$.

## A nine-position criterion

Use periodic indices for the vertices in counterclockwise order. At pin $v_i$ list the targets $v_{i+1},\ldots,v_{i+n-1}$. Rank the distinct distances from greatest to least. At a bad pin there is a first $h$ for which the first $h$ classes together contain more than $2h$ targets. Indeed $n-1>2K$ for the total number $K$ of distinct positive distances at that pin.

Keep exactly $2h+1$ targets in these classes, discarding only surplus members of class $h$. Call its distance the cutoff. At least three selected targets are at the cutoff. Write the digit $h+1-r$ at a selected target of rank $r$, and zero elsewhere. Trim zeros at the two ends. Positions in the resulting word are numbered starting at 0.

**Criterion.** Let $n\ge20$. Suppose at each bad pin one can choose such a word with the following properties.

* A **small** word has length at most eight. In a word of length eight neither position 3 nor position 4 carries digit 1.
* A **large** word has length nine, with every position selected, hence $h=4$. Its middle five digits exceed 1. It is not the word `113242311`. All targets outside the block are strictly below the cutoff. On either path from the pin toward the block the distances to these outside targets increase strictly.
* Every chosen word is small or large.

Then there are at least $\lceil n/868\rceil$ good pins.

A large row forces $n=2m$ even. Indeed there are $n-10$ outside targets, and their distances can use at most $\lfloor n/2\rfloor-5$ distinct values after allowing for the four classes in the block. Each of the two increasing lists outside the block has length at most this number. For odd $n$ this is impossible. For even $n$ each list has length exactly $m-5$. Thus a large word at $v_i$ starts at $i+m-4$ and ends at $i+m+4$.

## Comparing rows

For $i<j<x<y<i+n$, the two inequalities

$$
 |v_i-v_y|\ge |v_i-v_x|,\qquad
 |v_j-v_x|\ge |v_j-v_y|
$$

cannot both hold. The right-hand distances are the diagonals of a strictly convex quadrilateral and their sum is strictly greater than the sum on the left. In particular any weak increase between two common targets at the earlier pin becomes a strict increase at the later pin.

For two words $A,B$ at such earlier and later pins put the start of $A$ at 0 and that of $B$ at offset $d$, extending each by zeros. The test `allowed(A,B,d)` forbids any $x<y$ with

$$
 A(y)>0,\quad B(x-d)>0,\quad A(y)\ge A(x),\quad B(x-d)\ge B(y-d).
$$

Indeed a selected target is at least as far as any unselected target. Since $x$ is selected by the later pin and $y$ by the earlier one, in this order both are common targets and the comparison applies. All offsets use the indicated integer lifts of the target lists.

Call a large row **deep** if all four pins immediately before and all four immediately after it are bad. We show that a consecutive run of bad pins has at most five deep large rows.

### Propagating the nine ranks

Fix a deep large row at $i$ with word $A$. At pin $i+j$ for $1\le j\le4$, the $m-5-j$ targets from $i+j+1$ through $i+m-5$ are still in strictly increasing distance order and strictly below all nine fixed targets of $A$. This follows by transferring the comparisons from pin $i$. Thus at most $4+j$ distinct distances are available for these nine targets at pin $i+j$.

The checker generates possible rank assignments at successive pins in the increasing convention, using integers from 0 to $3+j$ and allowing gaps. For each assignment $a$ in the previous row the next assignment $b$ must obey

$$
 k<l,\quad a_k\le a_l\quad\Longrightarrow\quad b_k<b_l .
$$

The function `extend` generates all such assignments by filling positions from left to right. We may start with the digits of $A$ since only comparisons matter. Apply the same test backward using the reversed word. Of 1,330 possible large words, 56 pass in both directions. Here the initial count uses the four positive digits, at least three outer 1s, at most two 4s and at most four entries in classes 3 and 4, as required by first excess. Removing the excluded word leaves 55, closed under reversal.

### The intervening small rows

If there are no large rows the criterion follows already from the eight-position theorem. Otherwise let $n=2m$. For a small word $s$ denote its reversal by $s^*$, its first and last maximum positions by $u(s),v(s)$, and their difference by $q(s)=v(s)-u(s)$. Let $f_i$ be the absolute index of the first selected farthest target. With the potential $P$ from [the eight-position theorem](Windows.md), define

$$
 F(s)=P(s)-P(s^*)-9q(s),\qquad
 H_i=18(f_i-i-m)-F(s).
$$

Reversing orientation sends $i$ to $-i$ and $f_i$ to $2m-f_i-q(s)$, so $H_i$ changes sign. For consecutive small rows with words $s,t$ put $z=f_{i+1}-f_i$. The potential inequalities in the two orientations give

$$
 P(t)-P(s)\le9z-10,\qquad
 P(s^*)-P(t^*)\le9(z+q(t)-q(s))-10.
$$

Adding and rearranging gives $F(t)-F(s)\le18z-20$, hence $H_{i+1}\ge H_i+2$.

For a small word $s$ immediately after a large word $A$ at $i$, let $d$ be its start relative to the start of $A$. Its height is

$$
 H_{i+1}=18(d+u(s)-5)-F(s).
$$

The first selected farthest index at the later pin is at least the last one at the earlier pin, by the quadrilateral comparison. Thus $d+u(s)\ge v(A)$. The function `lower_bound` minimizes the displayed height subject to this inequality and the allowed comparison with $A$, over all 2,102 eligible small words. It suffices to take $-8\le d\le9$. Smaller offsets violate the index inequality, and $d=9$ is already disjoint and valid for every small word, with larger offsets giving a larger height. For each offset the small words are searched in increasing order of $18(u(s)-1)-F(s)$, so the first valid one minimizes the height for this offset. Denote the resulting lower bound by $L(A)$. The checker verifies $L(A)\ge-5$ for all 55 words.

### Gaps between deep large rows

Take successive deep large rows $A,B$ within a run of bad pins, at indices $i,i+r$. The intervening rows are small, since every index between these two is still at least four places from the ends of the run. Their block starts for $A$ and $B$ differ by exactly $r$. If $r\ge2$, the height at each intervening index satisfies

$$
 L(A)+2(j-1)\le H_{i+j}\le -L(B^*)-2(r-1-j),\qquad 1\le j\le r-1 .
$$

The right side uses reversed orientation. In particular

$$
 2(r-2)\le -L(A)-L(B^*),\qquad r\le7.
$$

These bounds also apply around the cycle if all pins are bad. In that case the gap estimate precedes any comparison of the two large rows, so it also rules out a single large row recurring only after $n$ steps.

Construct a directed graph on the 55 words, with edges labeled $r=1,\ldots,7$. Keep only edges passing the allowed comparison at offset $r$ and, for $r\ge2$, the gap inequality. The checker further eliminates impossible edges as follows.

1. There are 166 edges. Repeatedly deleting sources and sinks leaves a core of seven edges. The core is used only to choose edges to investigate further. Edges outside the core are retained for the final path bound.
2. For a core edge with $r\le4$, the first $r$ targets of the old block are now outside the new block. They have increasing distances strictly below the new cutoff. The other $9-r$ targets have their relative order given by the corresponding prefix of $B$. The ranks on the nine old targets can therefore be encoded by $0,\ldots,r-1$ followed by the first $9-r$ digits of $B$ plus $r-1$. This is a valid encoding even if some ranks are skipped. It must be obtainable by the $r$ successive rank transfers from $A$. Apply this test in both orientations. Four core edges remain after the overlap check, and their core consists solely of the loops at `112343211` with gaps 5 and 6.
3. For those loops, enumerate the possible small words and offsets at each intervening position $i+j$. For offset $d$ the height is $18(d+u(s)-4-j)-F(s)$. The displayed two-sided height bound gives a finite interval of integer offsets. Require the allowed comparison with both large rows, then with every earlier small row in each partial path. The following counts show that neither loop is possible.

| Gap | Choices by position | Surviving partial paths |
|---:|---|---|
| 5 | 4, 9, 9, 4 | 4, 3, 0, 0 |
| 6 | 2, 12, 35, 12, 2 | 2, 3, 1, 0, 0 |

After removing only the failed overlap edges and the two impossible loops from the original graph, there is no directed cycle. Starting with all words and repeatedly taking the set of outgoing neighbors yields the empty set after at most five steps. Thus any path has at most five vertices. To reproduce the check run `python3 -B checkNine.py` with [checkWindows.py](checkWindows.py) alongside it.

### Counting good pins

If all pins were bad and there were a large row, the cyclic list of deep large rows would give a directed cycle, which is impossible. If all were small the eight-position theorem would already contradict this. Thus there is a good pin.

Let $g$ be the number of good pins. There are at most $g$ runs of bad pins. Each run has at most eight large rows within the first or last four places, and at most five deep large rows. Hence there are at most $13g$ large rows. Every small row is marked in the eight-position theorem. Since at least $n/62$ rows are unmarked, we have $n/62\le g+13g$. This proves $g\ge\lceil n/868\rceil$.

## Annulus application

Fix $\lambda<6$ and use the normalization and limiting coordinates of [the asymptotic annulus argument](AsymptoticAnnulus.md). In particular the outer radius is 1, the separation is $\sigma=s/b\to0$, and the radial deficits $c_z=(1-|z|^2)/\sigma^2$ lie in $[0,\lambda]$. If the origin is outside or on the hull, the same argument gives all but $O(1)$ pins good, which suffices. Assume an interior origin.

For each bad pin choose the first excess and truncate as above. The geometric statement with $w=10$ puts every target at or beyond the cutoff into a block of at most nine positions. The restriction at the end of that argument gives the required middle-position condition at lengths eight and nine. At length nine all nine positions must be selected, since the selected count is odd and includes at least the middle five and three cutoff targets. No target outside the block can reach the cutoff.

It remains to check the outside monotonicity and to exclude `113242311`. If either property fails along a sequence with $n\to\infty$, fix the type of failure and pass to the limiting coordinates on the nine positions. Rotate the pin to the positive horizontal axis. Write the block directions as $\pi+\sigma x_j$ for $0\le j\le8$, using the same letters for the limits. We have

$$
 -R\le x_0<\cdots<x_8\le R,\qquad x_{j+1}-x_j\ge1,\qquad
 4\le R\le\lambda+1/2<6.5.
$$

The values $G_j=x_j^2+2c_j$ equal $R^2$ at the cutoff and are at most $R^2$ throughout the block. Smaller $G_j$ means a strictly farther target for all sufficiently late members of the sequence. The ordinates $Y_j=x_j^2+c_j$ have nondecreasing divided differences as functions of $x_j$, by convexity. The same slope property holds on adjoining positions with bounded scaled coordinates.

### Strict increase up to the block

On either wing, the absolute limiting coordinate $a_0$ of the outside endpoint of the block satisfies

$$
 a_0\ge\max(8-R,R-2)\ge3.
$$

Indeed the endpoints are at least $8-R$ from zero on opposite sides. At least one of the outer two positions on each wing is tied at cutoff, since at least three of the four outer positions are tied. Such a tied coordinate has absolute value greater than $R-2$, as $(R-2)^2+2\lambda<R^2$. Both positions on the wing have the same sign because $R<6.5$.

Suppose two targets on the way from the pin toward the block violate strict increase. Their absolute angles from the pin direction satisfy $0<\theta_1<\theta_2<\pi$ for all sufficiently large polygons. The squared distance formula and radius bounds give $\cos\theta_1-\cos\theta_2=O(\sigma^2)$. Since $\theta_2-\theta_1\ge(1-o(1))\sigma$, the difference-of-cosines formula puts both angles within $O(\sigma)$ of 0 or both within $O(\sigma)$ of $\pi$. Near 0 the two distances divided by $\sigma$ equal the respective angles divided by $\sigma$ up to $o(1)$, contradicting the separation.

Near $\pi$ take a further subsequence and use absolute scaled offsets $x>y>a_0$ from the antipodal direction, with $k=x-y\ge1$ and $y-a_0\ge1$. Reflection of the coordinates preserves the slope property. A weak decrease on the way toward the block gives

$$
 x^2+2c_x\le y^2+2c_y,\qquad
 c_y\ge yk+k^2/2.
$$

Thus the slope of $Y$ from $y$ to $x$ is at most $y+k/2$. The slope from $a_0$ to $y$ is no greater, giving

$$
 c_{a_0}\ge c_y+(y-a_0)(a_0-k/2)
 \ge \frac{k(a_0+y+k)}2+a_0(y-a_0)\ge2a_0+1>6 .
$$

This contradicts the radius bound.

### Excluding the word `113242311`

In this word both outer pairs are tied at cutoff. For either wing let $x$ be the signed coordinate of its third position from the end, with sign reversed on the left wing, so the two possible values are $x_6$ and $-x_2$. The last-three-positions estimate in the asymptotic annulus argument gives

$$
 6-R\le x\le R-2,\qquad
 c_x\ge(R-x)(x+1/2).
$$

If $4.5\le R\le5$, the right side is at least 6 by concavity in $x$. Its two endpoint values are $2R-3$ and $(2R-6)(6.5-R)$, both at least 6. If $R>5$, then on $1\le x\le R-2$ that bound exceeds 6, by checking the two endpoints again. We would have $x_6<1$ and $-x_2<1$, impossible since $x_6-x_2\ge4$. Hence $4\le R<4.5$.

Put $u=R-x_6\le 2R-6$. The same bound gives

$$
 R^2-G_6\le u(u-1)\le(2R-6)(2R-7).
$$

For $j=3,4,5$ we have $|x_j|\le R-3$ and $R^2-G_j\ge6R-21$. Since

$$
 6R-21-(2R-6)(2R-7)=1-4(R-4)^2>0,
$$

all three middle positions are strictly farther than position 6 for sufficiently large polygons. But the digit at position 6 is 3 and at position 3 it is 2, a contradiction. This completes the annulus application.
