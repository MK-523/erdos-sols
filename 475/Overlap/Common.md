# A common label in the zero-sum subsets

Let $m,s$ be positive integers, $M=m+s$, $I=[-m,M]$. Labels are distinct nonzero integers in $[-M,m]$. Call a set **free** if it has no nonempty zero-sum subset. In any order of a free set the running sums, including the initial zero, are distinct. We call these sums heights.

**Theorem.** Suppose $U$ has total $s$ and $U\setminus\{h\}$ is free for some label $h$. There is an order of $U$ with distinct heights all in $I$.

Equivalently, a single label meets every nonempty zero-sum subset. It suffices to check the inclusion-minimal ones.

## Avoiding separated heights

Let $W$ be free, with positive labels at most $u$, where $0\le u\le m$. Let $F$ be a finite set of integers at most $s$, with any two at distance greater than $u$. Suppose $0$ and $z=\sum W$ lie in $I\setminus F$.

**Lemma 1.** If $z>0$ or every label has magnitude at most $u$, there is an order staying in $I\setminus F$, with one possible exception. In that exception $W$ consists of two labels of opposite signs, both in $F$.

First take magnitudes at most $u$. Induct on size. The empty set and singletons work. For two labels put an unmarked one first, which fails only in the stated exception. For three or more labels, two deletions of the same sign leave totals in $I$. At positive total all positive deletions fit, and if there is just one positive then all negative deletions fit too since the resulting totals are bounded above by that positive. At negative total interchange the signs and use the lower bound given by a sole negative. The total cannot vanish by freeness. At least one of these two deletions leaves an unmarked total. Order the remainder inductively and append the deleted label.

The only difficulty is at size three if the two survivors are opposite and both marked. Denote them by $a,b$ and the deleted label by $c$, choosing $a$ of the same sign as $c$. Use $c,b,a$ instead. The label $c$ is unmarked by proximity to $a$, and $c+b$ is in $[-u,u]$ and unmarked by proximity to $b$.

Now suppose some $-B$ has $B>u$ and $z>0$. Induct again on size. There are at least two positives. For three or more choose a positive $a$ so that both $z-a$ and $z-a+B$ are unmarked. Each test excludes at most one choice. If $z-a>0$, delete $a$ as last step. Otherwise $-m\le z-a<0$ by freeness, and we delete $-B$ as penultimate step too. Then $0<z-a+B\le M$. Either way what remains has positive total and at least two positives, so induction works.

With just two positives $a,c$ there is only one negative of magnitude greater than $u$. If it is the sole negative, both $a-B,c-B$ are legal since $z>0$. When neither positive is marked, choose between $a,-B,c$ and $c,-B,a$ by avoiding a mark at the second height. If $a$ is marked, use $c,a,-B$. Here $c$ and $c+a$ are unmarked by spacing and $c+a\le m+s$ since $a\le s$. The other case follows by renaming.

If there are additional negatives $-d$, deleting any such label leaves
$$0<z+d\le a+c-B<\min(a,c).$$
An unmarked such total permits induction. Otherwise spacing gives exactly one additional negative. Write $f=z+d=a+c-B\in F$. Both positives are unmarked by proximity to $f$. Choose one of them, $x$, with $z-x$ unmarked, and let $y$ be the other. Use $y,-B,-d,x$. The second height is $f-x$ and thus unmarked. Both intermediate negative heights are at least $-m$ since $z-x>-m$.

## Exactly when a single mark obstructs a free set

**Lemma 2.** If $W$ is free and $z=\sum W\in I\setminus\{s\}$, a path from zero staying in $I\setminus\{s\}$ exists unless **all** the following hold.

* There is just one negative $-B$, with $B>m$.
* The sum of the positive labels is $s$.
* Every positive label exceeds $M-B$.

In that case the path is impossible. Using $-B$ before the last positive leaves a height below $-m$, and using it last requires first visiting $s$.

For sufficiency use induction on size. The empty case is immediate. Lemma 1 with $u=m$ applies for $z>0$ or when there is no large negative. Otherwise $z<0$. With at least two negatives, deleting any negative leaves a total in $I$ since $z<0$. At most one deletion hits $s$. For three or more negatives, or for positive mass different from $s$, any unmarked choice works by induction. With exactly two negatives and positive mass $s$, neither deletion hits $s$. If one deletion leaves the exception, call the surviving negative $-B$ and the deleted one $-d$. Legality of $s-B-d$ gives $d\le M-B$, so $d$ is smaller than every positive and hence at most $m$. Delete $-B$ instead.

Finally let $-B$ be the sole negative and $P$ the positive mass. We have $P<B\le M$. If $P\ne s$, order the positives avoiding $s$, then use $-B$. For distinct positive labels an unmarked final sum suffices to avoid a single nonzero mark, since while two labels remain at most one next step hits it. If $P=s$ and a positive $a\le M-B$ exists, use all other positives, then $-B,a$. The penultimate height is $s-a-B\ge-m$.

## Proof of the theorem

Write $V=U\setminus\{h\}$. If $|h|\le m$, its complement has total $s-h\in I\setminus\{s\}$. The exception in Lemma 2 would imply $s-h=s-B$ with $B>m$, impossible. Order $V$ avoiding $s$ and append $h$.

It remains to treat $h=-b$, $m<b\le M$. Choose an ordered list $A$ of positives in $V$, of sum $\alpha$, and put $W=V\setminus A$ with sum $\beta=b+s-\alpha$. We will use
$$A,\quad -b,\quad \operatorname{reverse}(w)$$
where $w$ orders $W$. If $P_i$ are the heights of $A$ including zero, ask $w$ to avoid $F=\{s-P_i\}$. Indeed the heights from just after $-b$ to the end are precisely the reflections $s-v$ of the heights $v$ of $w$, in reverse order. Reflection preserves $I$. Both parts separately have distinct heights by freeness, and avoidance separates them.

List the positives as $a_1>a_2>\cdots$. Let $k$ be the first index whose prefix sum $T$ reaches $b-m$. This exists since $V$ has sum $b+s$, and $T<b$ since each step is at most $m$.

1. **If $T\ne s$**, take the first $k$ as $A$. Earlier sums are below $b-m\le s$. We have $s<\beta\le M$, so $0,\beta$ are unmarked. The gaps of $F$ exceed the largest remaining positive. Lemma 1 gives $w$, since in a two-label opposite-sign remainder the positive exceeds $s$.
2. **If $T=s$**, the next positive $d=a_{k+1}$ exists since the remaining total is $b$. First suppose $b-d\ne s$. Use the first $k+1$ positives as $A$ with $a_k$ last. Now $\beta=b-d>0$. The sum before $a_k$ is $s+d-a_k<s$, different from $s-\beta$ since $a_k<b$. Order the earlier terms avoiding the single nonzero mark $s-\beta$ as in Lemma 2. The final sum $s+d$ lies in $I$ and exceeds $s$. Thus $0,\beta$ are unmarked in $F$. The only negative mark is $-d$. All remaining positives are smaller than $d$, so the negative in an opposite-sign two-label remainder cannot be marked. Lemma 1 applies again.
3. **If $T=s$ and $b-d=s$**, take $A=(a_1,\ldots,a_{k-1},d)$. Then $\alpha=s-a_k+d<s$ and $\beta=s+a_k\le M$. There is a further positive $e=a_{k+2}$ since the total after removing the first $k+1$ positives from $V$ is $s$. End $w$ with $a_k,e$. Its last three heights are
   $$s-e,\quad s+a_k-e,\quad s+a_k.$$
   All are legal. The first lies strictly between the two largest marks because $e<d$, and the others exceed $s$. Apply Lemma 1 to the rest, whose total $s-e$ is positive since $e<d<a_k\le s$. Its positives are smaller than $d$ and all marks are positive.

This supplies the required order in every case.
