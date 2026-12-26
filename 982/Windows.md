# A restriction on the farthest distance classes

This note concerns [Erdős 982](https://www.erdosproblems.com/982). It gives an all-size criterion for strictly convex polygons. The underlying count uses a finite check on words of length at most eight. See also the [annulus application](WiderAnnulus.md).

Let $v_i$ be the vertices of a strictly convex $n$-gon in cyclic order. At a pin $v_i$ rank the positive distances in **decreasing** order, giving the farthest distance rank 1. Write $T_i(h)$ for all target vertices in the first $h$ distance classes.

Call a row **marked** if there is a positive $h$ with $|T_i(h)|>2h$ and $T_i(h)$ contained in eight consecutive positions of the list $i+1,\ldots,i+n-1$ (or a shorter interval). We can allow a tie at the cutoff to be truncated as long as all strictly farther targets are included and the selected count still exceeds $2h$.

**Theorem.** At least $\lceil n/62\rceil$ rows are unmarked.

Consequently, if every row with a distance occurring three or more times has all targets at or beyond its nearest such distance contained in eight consecutive positions, at least $\lceil n/62\rceil$ pins determine at least $\lfloor n/2\rfloor$ distances each. Indeed, for a bad pin with $D_i<\lfloor n/2\rfloor$, one has $n-1>2D_i$. Thus there is a first rank $h$ at which $|T_i(h)|>2h$. Its last class has at least three members, so this row is marked under the stated condition.

Equivalently, in a counterexample at least $\lceil n/62\rceil$ pins must have their first excess spread over at least nine positions, even after allowing truncation of the last tied class.

## Encoding the rows

Use integer lifts of all indices. Choose an index $f_i$ of a farthest target in the list following $i$, making the choices periodically so $f_{i+n}=f_i+n$. For consecutive pins $i,i+1$ and common targets $i+1<x<y<i+n$, the following two inequalities cannot hold together.

$$
 |v_i-v_y|\ge |v_i-v_x|,\qquad
 |v_{i+1}-v_x|\ge |v_{i+1}-v_y|.
$$

Indeed, the two distances on the right are the diagonals of a strictly convex quadrilateral. Their sum is strictly larger than the sum on the left. In particular $f_{i+1}$ is at least the **last** farthest index at $i$. If it were earlier, these two targets would be common and the forbidden comparisons would hold.

For a marked row choose its first excess $h$. An earlier excess would also be contained in the qualifying interval, so all earlier ranks together through $r<h$ contain at most $2r$ targets. Keep exactly $2h+1$ entries, discarding only surplus members of class $h$. Choose $f_i$ to be the first of the selected farthest targets. At least one such target is retained, including when $h=1$.

Write the digit $h+1-r$ at a selected target of rank $r$, and zero at all gaps. Trim zeros at both ends. The resulting word has length at most eight, $1\le h\le3$, and has first occurrence of its largest digit at $f_i$. Place this digit at coordinate zero. A positive digit weakly larger than another digit certifies a distance at least as large. This remains true for a comparison with a zero, including a position beyond the ends of the word.

For an unmarked row keep just $f_i$ as a singleton, with a separate label.

## Bounding the advance

Let $A,B$ be consecutive marked words in their centered coordinates, extended by zeros to all integers. Put $d=f_{i+1}-f_i\ge0$. Call this transition admissible if there is no pair $x<y$ with

$$
 A(y)>0,\quad B(x-d)>0,\quad A(y)\ge A(x),\quad B(x-d)\ge B(y-d).
$$

The actual transition is admissible. Here $x,y$ are relative to $f_i$. A selected target of the later pin lies at least at $i+2$, and one of the earlier pin is at most at $i+n-1$. In the forbidden order they are therefore both common targets.

The finite fact checked below supplies integer labels $P$ between $-52$ and $0$ satisfying

$$
 P(B)-P(A)\le 9d-10
$$

for every admissible marked transition. It also checks $-52-P(A)\le9s(A)-10$, where $s(A)$ is the index of the last largest digit relative to the first. Since $d\ge s(A)$, the same estimate holds for a marked row followed by an unmarked row upon setting its label to $-52$. For an unmarked row followed by either kind, the trivial bound is $P(B)-P(A)\le9d+52$.

Let $b$ be the number of unmarked rows. The labels telescope over one period and the advances sum to $n$, giving

$$
 0\le 9n-10(n-b)+52b=62b-n.
$$

This proves the theorem.

## Finite verification

Run `python3 -B checkWindows.py` with standard Python 3.9 or newer. The [checker](checkWindows.py) generates the 4,760 words as follows.

* Choose $2h+1$ occupied positions in a block of length eight, including the first position. Trim trailing zeros.
* Assign each entire class from the largest digit downward. When assigning digit $j>1$, leave at least $2(j-1)+1$ unassigned positions. This is exactly the condition that the selected classes up to this point have not yet exceeded twice their count. Put ones on all remaining positions.
* For $0\le d\le6$, represent a subset of old words by an integer with one bit per word. For each $x<y$, form the set of old words satisfying the two comparisons on $A$. When $B$ satisfies the other two at the shifted positions, remove this set from the possible predecessors. Only $-7\le x<y\le7$ can occur, by $d\ge0$ and the two positive digits.
* Starting with zero labels, repeatedly lower a label whenever a predecessor forces a smaller upper bound. Then check every required inequality using the final labels. For $d\ge7$ the label range alone gives the inequality, since $9d-10\ge53$.

I also obtained exactly the same labels by direct enumeration of the minimum allowable shifts of all ordered pairs of words. The checker in the repository is self-contained. This is a computer-assisted argument, with no claim of Lean verification.

## Limitation of this method

At width nine the local transition test admits a cycle with total advance two in three steps. In order, the centered words are `111234321`, `143211111`, `111`, with shifts $0,0,2$ back to the first word. Each transition passes the displayed test by direct inspection. Thus this particular one-step potential cannot guarantee a mean advance greater than one at width nine. These three words do not give a polygon. Comparisons between nonadjacent pins impose additional conditions.
