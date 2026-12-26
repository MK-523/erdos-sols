# Adding the total to a minimal zero-sum set

Let $m,s\ge1$, $M=m+s$ and $I=[-m,M]$. Suppose $U$ is a set of distinct nonzero integers in $[-M,m]$ of sum $s$, with $s\in U$.

**Theorem.** If $W=U\setminus\{s\}$ is empty or minimal zero-sum, there is an order of $U$ with all heights including zero distinct in $I$.

Here minimal means that no proper nonempty subset sums to zero. Equivalently in the nonempty case, $s$ and some one other label together meet every nonempty zero-sum subset of $U$. Indeed, if $W$ has a proper nonempty zero-sum subset, it and its complement in $W$ cannot both contain the other label. This theorem allows the other label to be arbitrarily large in magnitude within the given bounds.

Assume $W$ nonempty. Then $s\le m$. We typically start with $x,s$ for the largest positive $x$ of $W$. The remaining set $W\setminus\{x\}$ is free, so in any order the heights from $H=x+s$ through the final $s$ are distinct from each other. It suffices to keep them in $I$ avoiding $0,x$. The same principle holds with any first label in place of $x$ whenever the first two steps fit. We use the elementary monotone avoidance fact from [Two.md](Two.md).

## Crossing with two separated marks

Fix $0<x\le m$, $0<\alpha\le m$, $0\le\beta\le m$, $s+\beta\ne x$. Suppose the remaining labels have total $s+\alpha+\beta$ and all their positive labels are strictly smaller than $x$. We can walk from $-\alpha$ to $s+\beta$ in $I$ avoiding $0,x$.

Induct on the number of labels. With no negatives, move up greedily. The two marks are distance $x$ apart, so at most one choice at each step can hit either mark, and the endpoint is safe. Use any negative $-B$ with $B\le m-\alpha$ at the start and recurse.

Otherwise choose any remaining negative $-B$ and put $u=\alpha+B-m>0$. Use positives until their cumulative sum $t$ reaches $u$ for the first time, avoiding the marks. While the sum is below $u$, the remaining positive mass exceeds $s+\alpha+\beta+B-u=M+\beta>m$, so there are at least two choices. Before the last such step the height is below $B-m\le s$. Thus the landings fit and $u\le t<\alpha+B$. Use $-B$ to arrive at a legal negative height and recurse. This proves the crossing assertion.

## At least two large negatives

Call $-B$ large if $B>m$. Take $x,s$ first. Among the large magnitudes choose $B\ne H$ and use $-B$. This fits since $H>s$, and misses both marks since $B>s$. If we land below zero, the crossing assertion with $\beta=0$ finishes.

Otherwise the landing $y=H-B$ lies in $(0,\min(x,s))$. Choose another large magnitude $C$. If the height is below $C-m$, use positives until it reaches that threshold, avoiding the marks. At any height $z<C-m$, the total of remaining positives is at least $s-z+C>M$, so the greedy choice works. We are now at a height in $[C-m,C)$, since the last step was at most $m$ and $y<C$. Use $-C$ and finish by the crossing assertion.

## At most one large negative

Write $q$ for the negative count and $Q$ for the total magnitude of negatives in $W$, equal to its positive mass. First suppose $q\ge3$.

With no large negative, start at $H$ and order the negatives to avoid $0,x$ on the descent. If its nominal end $H-Q$ is marked, reserve one negative $-\beta$ for the very last step, choosing $s+\beta\ne x$. When $Q=H$, also choose $\beta\ne x$. This is possible by distinctness.

Without a reservation there are at least three negatives, so the monotone fact applies. With a reservation the nominal end becomes $\beta$ or $x+\beta$, strictly positive and unmarked, so only one internal mark matters. Stop at the first negative height, if any, and apply the crossing assertion with $\beta$ as reserved or zero if there is no reservation. The first negative height fits since the steps have magnitude at most $m$. If the descent never reaches a negative height, finish with the unused positives to $s+\beta$, greedily avoiding the two marks by their spacing, then append the reserved step if present.

With just one large negative $-B$, if $B=H$ take an ordinary negative $-d$ with $d\ne s$, then $-B$. This reaches $-d$ without hitting either mark. Otherwise take $-B$ first. A negative landing permits the crossing assertion. At a positive landing $0<y=H-B<x$, use the same descent procedure on the ordinary negatives. Only zero can be a mark on that descent, so even two choices suffice. If the nominal end is zero, reserve a last negative $-\beta$ with $s+\beta\ne x$. Here $\beta<y$ since at least two ordinary negatives were present. This handles $q\ge3$.

## Two negatives

If both are ordinary, denote their magnitudes by $a,b$ with $a\ne s$. Use
$$
 -a,\quad s,\quad \text{all positives of }W,\quad -b .
$$
The ascent from $s-a$ to $s+b$ fits and can avoid zero internally. Its starting height is above $-a$, so that earlier height is also avoided. Freeness of $W\setminus\{-a\}$ proves simplicity after the first two steps.

Now let $B>m$ and $d\le m$ be the magnitudes. As before start with $x,s$. If $B=H$ and $d\ne s$, use $-d,-B$ and apply the crossing assertion. If $B\ne H$, use $-B$ and apply the crossing assertion if the landing is negative.

If the landing $y=H-B$ is positive, then $y<x$. For $y\ne d$ take $-d$ and finish with the positives avoiding the marks by spacing. For $y=d$, save $-d$ for last and finish with the positives to $s+d$ unless $s+d=x$.

There are just two cases remaining. Write $p$ for the number of positives in $W$. In each case we can change the first label. For a positive $z<x$ consider
$$
 z,\quad s,\quad -B,\quad \text{other positives of }W,\quad -d .
$$
The ascent goes from $z+s-B$ to $s+d$. When $z+s-B<0$ and $z\ne s+d$, its endpoints are unmarked for the new marks $0,z$, and the start is at least $-m$ since $B\le M$. With at least three remaining positives the monotone fact applies. With two it can fail only if the two labels are exactly $B-s-z,B-s$.

1. **$y=d$ and $s+d=x$.** Here $B=2s$, and the positives other than $x$ sum to $s$. Each of them is strictly below $s$ since the label $s$ is unavailable. Take any of them as $z$. The displayed order works because the two-label obstruction would need the unavailable $B-s=s$.
2. **$B=H$ and $d=s$.** Here the positives other than $x$ sum to $2s$. For $p\ge3$ choose $z<x$ with $z\ne 2s$. The displayed order works except possibly when $p=3$ and $x=2s$. Indeed the two remaining positives would have to be $x-z,x$, forcing $x=2s$ by the sum. For $p=2$ the other positive is $z=2s<x$. For this case and the exceptional $p=3$ case choose the larger of the positives other than $x$ (the sole one if $p=2$). Thus $s<z<x$.

   Use $z,s,-B,-s$, then all remaining positives. The two landings after the negatives are $z-x$ and $z-x-s$, strictly negative and legal because $z>s$. The last ascent avoids $0,z$ internally. It has at most two steps and the two-label obstruction would require a label $x+s>x$.

## One negative

Let its magnitude be $B$. If $B\ne H,s$, take $x,s,-B$, then all remaining positives. The landing $H-B$ is legal and unmarked, and the ascent avoids both marks by spacing. If $B=s$, there is a positive $z$ of $W$ besides $x$, since $x\ne s$. Use $x,s,z,-B$, then the rest. Here $x+z\le s$, so the peak fits, and everything after $x$ stays above it.

Finally suppose $B=H$. The other positives of $W$ sum to $s$, so there are at least two of them. Choose any such $z$ and use $z,s,-B$, then the remaining positives. The ascent from $z-x$ to $s$ can avoid $0,z$. The two-step obstruction would require the remaining positives to be $x-z,x$, which would force $x=s$ by the total. This finishes the proof.

## Finite checks

Run `node total.js`. The test enumerates minimal zero-sum $W$ in the nonzero integers of magnitude at most 11 and checks the construction for every legal $m,s$ with $s\le m\le11$ and $s\notin W$. All 17,843 instances passed. The script uses a local search for the monotone avoidance fact. These tests do not replace the proof.
