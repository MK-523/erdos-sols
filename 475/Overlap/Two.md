# When two labels meet the zero-sum subsets

Use the integer notation of [Common.md](Common.md). Thus $M=m+s$, $I=[-m,M]$, the distinct nonzero labels of $U$ belong to $[-M,m]$ and sum to $s>0$. A set is free if it has no nonempty zero-sum subset.

**Theorem.** Let $a,b$ be distinct labels of $U$ such that $V=U\setminus\{a,b\}$ is free. The bounded integer problem has a solution in each of the following cases.

1. Both distinguished labels lie in $[-m,-1]$.
2. They are $-\alpha,h$ with $0<\alpha,h\le m$ and $h\ne s$, and $V$ contains at least four positives and three negatives.
3. They are positive, neither equals $s$, and $V$ contains at least five positives and six negatives.

No linkage of the two labels is required. Combining these cases with [Total.md](Total.md) gives a single sufficient condition. If two labels of magnitude at most $m$ meet every nonempty zero-sum subset of $U$, at least seven positives and six negatives in $U$ suffice, even if one of those two labels is $s$.

## Paths between the distinguished steps

A path through a set $F$ with **end parameters** $x,y$ begins at $x$ and ends at $s-y$. It uses each element of $F$ once, so $x+y+\sum F=s$. We want the entire path to stay in $I$ and avoid the two marks $0,s$. We may work at either end, since reversing the steps reflects the vertices by $z\mapsto s-z$ and interchanges the end parameters. Using a step $u$ at the $x$ end changes that parameter to $x+u$.

For $F=V$, $x=a$, $y=b$, put the distinguished steps first and last around such a path. All internal heights are distinct by freeness, and the two marks protect the endpoints. During the proof the sets of unused steps stay free.

We use the following elementary fact. On a monotone segment with at least three distinct step sizes, any two internal heights can be avoided, provided the endpoints are allowed. Work with magnitudes and increasing heights. Choose greedily until three steps remain. Of these at least one first step and at least one last step are allowed. Failure to pick distinct ones would mean both choices are the same singleton. If the other two sizes are $u,v$ and the remaining total is $T$, the forbidden offsets must then be both $\{u,v\}$ and $\{T-u,T-v\}$. This forces $u+v=T$, impossible. For a single mark the same greedy argument works down to the final step.

## Two negative ends

**Crossing lemma.** Take end parameters $-\alpha,-\beta$ with $0<\alpha,\beta\le m$, allowing equality. A free set $F$ of total $s+\alpha+\beta$ admits the required path with the following possible exception. Its positives are precisely $c,c+s$ and its negative magnitudes can be partitioned into two parts of sums $c-\alpha,c-\beta$.

Induct on size. If some negative magnitude $B\le m-\alpha$ occurs, use $-B$ at the first end and recurse with $\alpha+B$. An exceptional partition extends by adding $B$ to its first part. The same works at the other end. Without negatives use the monotone fact. A sole positive works immediately. Two positives fail only when their sizes are exactly $\alpha,\alpha+s$, which by the total implies $\alpha=\beta$.

Otherwise take $\alpha\le\beta$ by interchanging the ends. All remaining negative magnitudes exceed $m-\alpha$. Choose one $B$ and put
$$
u=\alpha+B-m,\qquad 0<u\le\alpha+s .
$$
Take positives until their sum $t$ first reaches $u$, avoiding the partial sums $\alpha,\alpha+s$. With three or more available, at most two choices are forbidden. With just two left either choice would raise the cumulative positive sum above $\alpha+s$. Indeed the entire positive mass is $s+\alpha+\beta+\sum N$ where $N$ denotes the negative magnitudes and $\beta+\sum N>m$. Therefore one positive always remains.

Impose one precaution. If $\beta,\beta+s$ are both present and $\alpha<\beta$, take $\beta+s$ first. This reaches $u$ and avoids both marks. When $\alpha=\beta$ these two positives cannot both be present since their complement is nonempty of sum zero.

The height before the last chosen positive is below $s$, so all these steps fit. Since $u\le t<u+m=\alpha+B$, using $-B$ now leaves the negative parameter $-(\alpha+B-t)$ in $I$. Recurse. In an exceptional partition the part on the $\beta$ side would have sum $c-\beta\le m-\beta$, whereas every remaining negative magnitude exceeds $m-\alpha\ge m-\beta$. That part would be empty, so $c=\beta$, requiring both $\beta,\beta+s$ still to be present. The precaution rules this out. This proves the lemma.

For case 1 of the theorem only the exception needs attention. The complete set now has positives $c,c+s$ and negative mass $2c$. There are at least three negatives, since with only two the exceptional partition forces the distinguished labels equal. If $c\ne s$, take $c+s$, all negatives, then $c$. The negative run goes from $c+s$ to $s-c$, both legal and different from $0,s$. Order it by the monotone fact. If $c=s$, use $2c,c$ then all negatives. We have $3c\le M$ and can avoid the height $2c$ internally on the descent. The final height $c$ is attained only at the end.

## A negative and a positive end

We prove the path assertion with parameters $-\alpha,h$ as in case 2. Write $Q$ for the negative mass in $V$ and $P=s+\alpha-h+Q$ for the positive mass. Work at the $h$ end.

Suppose $Q\le h$. Unless $h-Q$ is marked, take all negatives and then all positives, using the monotone fact on both runs. If $h-Q$ is marked, save one negative $-B$ for the end of the first run, inserting a positive $x$ immediately before it.

* If $h-Q=s$, choose the smallest $B$ and smallest $x$. We have $B\le m/3$, $x\le\alpha/4$, and the three heights $s+B,s+B+x,s+x$ are legal and above $s$.
* If $h-Q=0$, choose $B$ from the two smallest magnitudes with $B\ne s$. Then $B\le m/2$. Choose $x$ from the three smallest positives with $x\notin\{s,s-B\}$. Since $P=s+\alpha\le M$ and there are at least four positives, $x\le M/2$. Thus $B,B+x,x$ are legal and unmarked.

The earlier descent need only avoid a single internal height since its last height is positive, and the final ascent has at least three positives.

Now suppose $Q>h$. If there is a magnitude $h<B\le h+m$, take $-B$ and apply the crossing lemma. If all magnitudes are at most $h$, order them to avoid cumulative magnitudes $h,h-s$ internally and stop at the first sum above $h$. The overshoot is at most $m$, so use the crossing lemma again. In both cases there are at least four positives left.

In the remaining case take $B>h+m$. Then $h<s$. Use positives until the current height first reaches $B-m$, avoiding $s$. Before reaching that threshold the remaining positive mass exceeds $s+\alpha+Q-B+m\ge M+\alpha$, so there are at least two choices. If a positive $x\ge s$ is available, take it first and reach the threshold immediately. The resulting height is less than $B$ since the last increment is at most $m$, and hence fits in $I$. Use $-B$ and apply the crossing lemma. Either at least three positives remain or all remaining positives are smaller than $s$, precluding its exception. This proves case 2. Notice that when $Q>h$ the requirement of four positives can be dropped if all positives in the free remainder are below $s$. The two straightforward preparations still leave such a set. The large-jump preparation has sufficient mass by the displayed estimate, and the crossing exception always needs a positive greater than $s$.

## Two positive ends

Write the end parameters as $h>g>0$, neither equal to $s$. Let $p,q$ count the positives and negatives in $V$, and denote their respective masses by $P,Q$, so $P=s-h-g+Q$. Here $p\ge5$, $q\ge6$.

If $Q\le h+m$, take all negatives from the $h$ end, then all positives. The join is $h-Q$, which cannot equal $s$ since $P>0$. If $h-Q=0$, start at $g$ instead, giving a legal strictly negative join $g-h$. Both runs use the monotone fact.

Suppose $Q>h+m$. If some magnitude is in $(g,g+m]$, use it at the $g$ end and apply the mixed case already proved. Hence all magnitudes are either at most $g$ or above $g+m$. Call the latter large in this section.

If two or more are large, let $B$ be the smallest large magnitude. Then $g<s$. From $g$ use positives until first reaching $B-m$, avoiding $s$. Before the threshold is reached the remaining positive mass exceeds
$$
P-(B-m-g)=s-h+Q-B+m\ge s-h+B+m>m.
$$
Thus there are always at least two choices, and the landing is below $B$. If a positive is at least $s$, take it first, reaching the threshold immediately. Use $-B$ to get a legal negative end. The other end is $h$ and at least three negative labels remain with total magnitude greater than $h$, since another large magnitude exceeds $m$. Either at least four positives remain or all remaining positives are below $s$. Apply the mixed case with its final observation.

It remains to treat at most one large magnitude. If the largest $q-3$ of the small magnitudes have sum greater than $g$, order them to avoid cumulative sums $g,g-s$ internally and use them from $g$ up to the first sum exceeding $g$. This again leaves a negative end with at least three negatives and all positives unused. Otherwise those $q-3$ small magnitudes have sum at most $g$. There must be one large magnitude $B$, since without one we would have $Q\le qg/(q-3)\le2g\le h+m$.

If $B\le h+m$ and $B>h$, use $-B$ at $h$ and apply the mixed case. Since $B>g+m>h$, the only remaining possibility is $B>h+m$. In particular $g<h<s$. The small magnitudes have total
$$
 D\le\frac{q-1}{q-3}g\le 5g/3 < h+m.
$$
Take all small negatives at the $h$ end if $D\ne h$, avoiding zero by the monotone fact. This gives a new end $y=h-D\in[-m,s)$ different from zero, while the other end is $z=g$. If $D=h$ use the smallest small magnitude $b$ at $g$ and the rest at $h$, giving $y=b$, $z=g-b$. We have $0<b<g$ by distinctness, and both descents stay strictly between zero and $s$.

Now the only unused negative is $-B$. Use positives at the $z$ end to reach $B-m$ or higher, avoiding $s$. Before reaching it the remaining positive mass exceeds $M-y>m$, so at least two choices remain. If any positive is at least $s$, use one such step first and reach the threshold at once. As before we land below $B$, so taking $-B$ leaves a legal negative height. Finish with the remaining positives, ending at $s-y>0$. Three or more positives suffice by the monotone fact. With just two remaining they are both below $s$ by the first-step rule, so their difference is less than $s$ and the two possible intermediate heights cannot both be marked. A sole step needs no test. This finishes case 3.

## A limitation of insertion into a shorter simple order

For $s\ge1$ and $c>s$ with $c\ne2s$, put $m=\max(2s,c)$ and
$$
 U=\{s,2s,c,-s,-(s+c)\}.
$$
Up to reversal the sole bounded simple order is
$$
 2s,\ s,\ -(s+c),\ -s,\ c .
$$
Neither $s$ nor the large negative can be an endpoint. If $-s$ starts, the next step must be $c$, and the last must be $2s$. The two intervening steps then total $-c$, forcing a return to $-s$. Thus the endpoints are $2s,c$. Internally $s,-s$ cannot be adjacent, and $2s,-s$ would reach the final height early. The displayed order has distinct legal heights $0,2s,3s,2s-c,s-c,s$.

Deleting $-s$ gives a zero-sum consecutive triple, while deleting the large negative makes $s,-s$ adjacent. Hence neither negative can be inserted into an already simple order of the other four labels to obtain a bounded simple solution.
