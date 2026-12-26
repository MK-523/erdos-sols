# Crossing a band while avoiding two sparse lists of heights

Use the notation $M=m+s$, $I=[-m,M]$ with $m,s>0$. All labels are distinct, nonzero, and in $[-M,m]$. This note extends some [two-label](Two.md) results to distinguished negatives of magnitude greater than $m$.

## The three-step obstruction

Let $F$ be a finite set of marked heights with **at most two in every closed interval of length $u$**, where $u>0$. Consider a monotone ascent by distinct positive steps at most $u$, with unmarked endpoints $z,H$.

Four or more steps always suffice to avoid $F$ internally. With exactly three, failure requires the following pattern for some $0<a<b\le u$ and $c=b-a$.
$$
 \text{steps }\{a,b,c\},\qquad
 z+a,\ z+b,\ z+b+c\ \in F .
$$

Indeed at most two choices of first step and two of last step are blocked. At size three failure requires both allowed sets to be the same singleton $c$. The other two steps $a<b$ give the marks $z+a,z+b$ and $H-b=z+a+c,H-a=z+b+c$. The first three of these lie in an interval of length at most $u$, so $a+c=b$.

At size four at least two first steps are available. If the remaining triple fails, the two blocked last labels $a,b$ of that triple belong to the fixed set of at most two steps $x$ with $H-x\in F$. Thus $a,b$ are determined and the third label $c=b-a$ is also fixed. At most one first step leaves this triple. At larger sizes choose an allowed first step and induct.

## Crossing lemma

Let $0<\alpha,\beta\le m$, $u\le\min(m,s)$. Suppose $F$ satisfies the preceding sparsity condition, contains $0,s$, and misses $-\alpha,s+\beta$. Suppose also that

* $F$ contains no negative height, and
* if $s/2<u$, then $s/2\notin F$.

Any set of the allowed labels with positive steps at most $u$ and sum $s+\alpha+\beta$ can be ordered from $-\alpha$ to $s+\beta$ staying in $I\setminus F$. This lemma only controls marked heights. Freeness will ensure simplicity in the application.

Induct on the number of negatives. If there are none, two positives cannot both be blocked since possible first landings are strictly below $u$ and at most one mark lies in $[0,u)$ besides zero. More precisely, if both were blocked one landing would have to be zero because $0\in F$. This step would equal $\alpha$, leaving a step $s+\beta>u$, impossible. One positive poses no problem.

In a failing triple from the preceding section, the two blocked first landings lie in $[0,u)$, so they must be $0,f$ with $a=\alpha$, $b=\alpha+f=c+\alpha$, and $0<f<u$. The third mark is $2f$ and $s+\beta=2f+\alpha$. But $s>f$ and $s-f=f+\alpha-\beta\le u$, so $f,2f,s$ lie in $[f,f+u]$. Hence $s=2f$, contrary to the midpoint hypothesis. Four or more steps were handled above.

If a negative $-B$ remains, put $v=\alpha+B-m$. For $v\le0$ use it immediately. Otherwise take positives until their cumulative sum $t$ reaches $v$ for the first time, avoiding marks greedily. Before reaching the threshold the remaining positive mass exceeds
$$
 s+\alpha+\beta+B-v=m+s+\beta>2u.
$$
Thus at least three choices remain and at most two are blocked. The height before each such step is below $B-m\le s$, so the step fits. Since $v\le t<v+m=\alpha+B$, now taking $-B$ yields a negative height in $I$, hence unmarked. Apply induction there with the new $\alpha$. The same induction works after an immediate negative step.

## Two distinguished negative labels

Suppose $U$ has total $s$ and deleting $-D,-d$ leaves a free set. Use two ordered lists $A,C$ of disjoint positive labels, with sums $a,c$ respectively. Empty lists are allowed. Write $P,Q$ for their sets of running sums including zero. Assume the following.

1. $a,c\le M$, and $\alpha=D-a,\ \beta=d-c$ belong to $(0,m]$.
2. The largest positive $u$ left outside the lists is at most $s$ and is strictly below each entry of both lists. There is always such a positive by the remaining total.
3. The sets $P$ and $s-Q$ are disjoint. Their union $F$ has no negative member and misses $s+\beta$.

**Theorem.** Under these assumptions $U$ has a bounded simple order.

Indeed $F$ contains $0,s$ and is the union of two lists of spacing strictly greater than $u$. If $s/2<u$, neither $P$ nor $Q$ can contain $s/2$, so the midpoint condition holds. The unused set after reserving both lists and both distinguished labels has sum $s+\alpha+\beta$. Use the order
$$
 A,\quad -D,\quad \text{crossing order},\quad -d,\quad C^* ,
$$
where the star denotes reversal. The crossing order goes from $-\alpha$ to $s+\beta$. Its vertices are distinct by freeness and avoid both outside sets of heights. The final step $-d$ before $C^*$ lands at $s-c$, and all heights from there are exactly $s-Q$ in increasing order. This gives the theorem.

### Two useful sufficient bounds

Let $L$ be the largest positive label.

**Both negatives have room.** The following test uses the overshoot of two greedy selections. Suppose at least one of $D,d$ exceeds $m$, and
$$
 L\le M-\max(D,d).
$$
Take positives in decreasing order for $C$ until reaching $d-m$ and then for $A$ until reaching $D-m$, using an empty list for a nonpositive threshold. Both sums are strictly less than $s$, since even a final overshoot is less than $L$ and $s>0$. They also satisfy the strict inequalities $c<d$ and $a<D$ since $L\le m$. There is enough mass because the entire positive mass is at least $s+D+d$.

Order $C^*$ from $s-c$ to $s$ avoiding $a$. The endpoints differ from $a$ unless $a+c=s$. If $a+c=s$ and $2L\le m$, first add the next largest unused positive to $A$. Here both lists are nonempty. The new $a$ is still below $s$ since the added label is smaller than $c$, and below $D$ since the original $a$ was strictly below $D-m+L$. Now $a+c>s$. With $a+c\ne s$, one mark can be avoided greedily. Now order $A$ from zero to $a$ avoiding all those heights. The gaps on the other path exceed every label of $A$, so at most one choice is blocked at a time, and the prescribed endpoint is safe. This proves the test whenever $a+c\ne s$.

In particular, the sufficient conditions
$$
 2L\le m,\qquad L\le M-\max(D,d)
$$
work without any test on $a+c$. If both negatives are ordinary use [Two.md](Two.md) directly. If just one is large, the equality $a+c=s$ cannot occur and the factor two is unnecessary.

**One arbitrarily large negative.** Suppose $m<D\le M$, $0<d\le m$ and
$$
 L\le s,\qquad 3L\le m.
$$
Use $C$ empty. Take the largest positives as $A$ until first reaching $D-m$. If its sum is $s$ or $s+d$, continue until its sum is neither. This takes at most two further labels, and the resulting sum is strictly below $D-m+3L\le D$. The positive mass exceeds $D$, so the labels are available. Order this list avoiding both $s$ and $s+d$ by the monotone fact. With two labels, choose the first different from $s$ since neither can equal $s+d$. The hypotheses of the theorem now hold, even for $D=M$.

## Removing all restrictions on the negative magnitudes for small positive steps

**Corollary.** If two negative labels meet every nonempty zero-sum subset and $3L\le m$, a bounded simple order exists for every $s$, even if both distinguished negatives have magnitude above $m$.

Use this version of the crossing argument. Let $u\le L$ be the largest positive in the remaining set. Assume all marks are at least $-L$, at most one mark is negative and at most two occur in any closed interval of length $u$. Require $\alpha>L$ and the endpoint $s+\beta$ unmarked. We may now drop both $u\le s$ and the midpoint condition. In an immediate negative step the new $\alpha$ increases. After a positive preparation the new $\alpha$ is strictly greater than $m-L$, since the overshoot of the threshold is strictly below $L$. Thus every restart is below every mark. The positive mass during preparation exceeds $M+\beta>2u$. Once no negatives are left the monotone result works for four or more positives. For two or three, all candidate first landings are negative and at most one is marked, so the two-choice or three-step obstruction cannot occur. A sole step is immediate.

If both negatives are ordinary use [Two.md](Two.md). For just one large negative use the last construction of the previous section with $C$ empty, skipping up to two forbidden sums $s,s+d$ as before. If the selected list consists of exactly $s,s+d$, include a third positive before ordering to ensure an unmarked first step is possible. In that special case the threshold was reached at the first positive, so again at most two further steps were used.

If the selected list contains a step at most $s$, every unused positive is smaller than $s$. Apply the original crossing lemma since $a<D-m+3L\le D$. Otherwise all selected steps exceed $s$. The first step already reaches the threshold and the only possible forbidden sum it can hit is $s+d$. At most one extension is needed. Hence $\alpha>m-2L\ge L$. Apply the modified crossing argument with all marks nonnegative.

Now let both labels be large. Choose $C$ from the largest positives in descending order until reaching $d-m$. If the total equals $s$, include one more. Order $C$ avoiding $s$ by the one-mark rule. Then
$$
 d-m\le c< d-m+2L,\qquad c\le s+L,\qquad
 \beta=d-c>m-2L .
$$
The bound $c\le s+L$ holds since an extra step is used only from $s$. Write $Q$ for the heights of this order of $C$. The set
$$
 G=(s-Q)\cup\{s+\beta\}
$$
misses zero, and its spacing exceeds the largest remaining positive, since $\beta>m-2L$ and all entries of $C$ are larger than the remaining positives.

Take the next largest positives as $A$ until reaching $D-m$. If the resulting total belongs to $G$, include one further positive. By spacing this new total cannot be in $G$. Thus $a<D-m+2L$ and $\alpha>m-2L$. There is always enough positive mass, since initially it is at least $s+D+d$, and at each stopping point the reserved mass for either list is strictly below the magnitude of its own distinguished negative. Order $A$ greedily avoiding $G$, possible by the same spacing.

The two outside height sets $P$ and $s-Q$ are disjoint. Their union has at most two marks per closed interval of length equal to the largest unused positive, and all marks are at least $-L$. Only the final sum of $C$ can exceed $s$, so there is at most one negative mark. It misses $s+\beta$. Apply the modified crossing argument and the same concatenation as before. This proves the corollary.

## Construction checks

Run `node crossing.js` to test the last corollary on a structured family with positive labels divisible by four and up to one extra negative of odd magnitude. The program checks every output word, using exact search for its short ordering subproblems. It tested 47,195 inputs with one large distinguished negative and 21,980 with two. The negative-mark case occurred 2,472 times. This is a finite check of the construction.
