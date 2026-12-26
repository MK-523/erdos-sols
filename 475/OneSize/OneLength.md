# One possible size of zero-sum subsets, with no restriction on that size

Let $m,s\ge1$, $M=m+s$, and let U be a set of distinct nonzero integers in $[-M,m]$ of total s. Suppose all nonempty zero-sum subsets of U have the same cardinality g. Then U has a permutation with distinct partial sums including zero and with every partial sum in $[-m,M]$.

We use the marked-height lemma in Target.md, including its proofs for subfamilies of total different from s. We also use the elementary fact that any set of unused labels can join two given heights in the band when its sum equals the required displacement. At height at most s take a positive step, and above s take a negative one. Each such move fits, and when either sign runs out the remaining steps run monotonically to the prescribed endpoint.

## Splitting one zero-sum set

If there is no nonempty zero-sum subset, apply the elementary rule to U. Otherwise fix one such set C, of size $g\ge2$, and put $T=U\setminus C$, $k=|T|$. The set T has sum s and is zero-sum-free, since any nonempty zero-sum subset of T would enlarge C. Write $n=g+k$. It suffices to avoid equality of heights $S_i=S_{i+g}$ for $0\le i\le k$.

If $g=2$ then C is the only opposite pair, since two such pairs would have a zero-sum union. Write $C=\{a,-a\}$, $a>0$, and choose any positive $x\in T$. Begin with $-a,x,a$, bounded since $a,x\le m$, then order the rest by the elementary rule. The opposite pair was separated.

Henceforth $g\ge3$. If $k<g$, choose any positive $x\in T$ and fix a bounded ordering of $T\setminus\{x\}$ from x to s. The heights $S_{g+i}$ for $1\le i\le k$ are thus fixed, including $S_{g+1}=x$. For the first $g+1$ steps, which use $C\cup\{x\}$, forbid height zero at rank g and height $S_{g+i}$ at rank i for $1\le i\le k$. These are distinct ranks. Target.md gives this ordering as $g+1\ge4$ and the endpoint x is nonnegative. All the required comparisons hold.

## The two arms for $k\ge g$

Choose $x\in T$ and $d\in C$ of the same sign with $|x|\le m$. Use the fixed prefix
$$
 (\text{bounded order of }C\setminus\{d\}),\ x,\ d .
$$
This is feasible since the last three heights are $-d,x-d,x$, all in the band. For $k=g$ we require $x\ne s+d$. This makes $S_g\ne s$ in this case. For $k=g+1$ we have $S_{g+1}=x\ne s$ since $T\setminus\{x\}$ is nonempty and zero-sum-free. The two length-g intervals entirely in this prefix have nonzero sum. Their sums are $x-d$ and x minus the first label of $C\setminus\{d\}$.

Order the remaining set $V=T\setminus\{x\}$ in reverse, using the reflected heights $R_j=s-S_{n-j}$. These start at zero, have the original labels as increments and end at $s-x\in[-m,M]$. Reflection preserves the band. For $1\le j\le k-2$ with $2\le k-j\le g+1$, prescribe the single forbidden height
$$
 f_j=s-S_{k-j}.
$$
The other ranks are unmarked. Indeed this compares the two endpoints of the length-g interval ending at $n-j$ when its left endpoint is in the prefix. The endpoint $j=0$ was addressed by $S_k\ne s$ if $k\le g+1$. All intervals contained in the suffix use only T, hence cannot have sum zero. This accounts for every possible zero interval.

It remains to choose x and d so that V is reachable in the sense of Target.md. Call $-b$ large if $b>m$, small otherwise. A useful point when $k=g$ is that all prescribed $f_j$ depend only on the order of $C\setminus\{d\}$. For fixed d this order can be chosen once independently of x.

## T contains a small negative

Take $x=-c$ small and $d=-a$ negative. The only preliminary restriction is $a\ne s+c$ when $k=g$. The endpoint $s+c$ of V is positive. For $k\ge5$ the marked-height lemma applies. For $k=3$ the set V of size two and positive total cannot contain a large negative. With no large negatives all admissible sets are reachable.

For $k=4$ the only remaining possibility is $V=\{u,v,-b\}$ with $b>m$. Each positive exceeds $s+c$ since $u+v=s+c+b$ and $u,v\le m$. The single-negative obstruction of Target.md would require $f_1$ to equal one of these positives. Yet $f_1=s-S_3$ is either $s-a$ when $g=4$, or $s+c-a$ when $g=3$. Neither equals such a positive.

If the preliminary choice was impossible, then $k=g$, C has only one negative $-a$, T has only one **small** negative $-c$, and $a=s+c$. If T has no large negatives, it has at least two positives. Choose d positive in C and x positive in T with $x\ne s+d$. The suffix V has no large negatives and works. If T has a large negative, change the split to
$$
 C'=(T\setminus\{-c\})\cup\{-a\},\qquad
 T'=(C\setminus\{-a\})\cup\{-c\}.
$$
Here $C'$ has sum zero and size g, and has at least two negatives. Choose $x=-c$ and d a negative of $C'$ different from $-a$. The preliminary restriction now holds and the suffix has only positive labels.

## All negatives in T are large

Take d positive in C and x positive in T. If T is all positive then $x<s$ and V is reachable. Otherwise write p for its positive count and q for its negative count. Then $p\ge q+1$ since T has positive total.

If $q\ge2$, V has
$$
 H=s-x+qm\ge m
$$
in the notation of Target.md. The only possible obstruction requires $q=2$, $p=3$ and $k=5$. For $k=g$, the prescribed marks are fixed independently of x. For fixed negatives the obstruction uniquely determines both surviving positives in V. Hence at most one x is obstructed, and at most one violates $x\ne s+d$. This leaves a choice among at least three positives. For $k>g$ in the exceptional case $k=5$, $f_1=s-S_4$ is either $s-x$ if $g=3$, or $s-x+d$ if $g=4$. It cannot equal a surviving positive u, since writing the two negative magnitudes as b,c gives
$$
 x+u\ge s+b+c-m>s+m .
$$

Suppose $q=1$, and write $-b$ for the negative, $r=b-m$. The positive mass of V is $P'=s+b-x$. When $p\ge4$ there are at least three positives left. For $P'>M$ reachability follows from fact 3 of the single-negative lemma. For $P'\le M$ at most one surviving positive can exceed $P'-r=M-x$, since
$$
 2(M-x)-P'=2m+s-b-x\ge0 .
$$
Thus at least two are eligible in fact 1 of that lemma. This proves the result for $p\ge4$.

For $p=3$, $k=4$, and $k=g$, keep the marks fixed independently of x. Failure with $P'\le M$ requires $f_2=P'$, singling out at most one x. Failure with $P'>M$ requires the surviving pair $\{f_1,f_2+b\}$ with $f_2<0$, also singling out at most one x. These alternatives cannot coexist. At most one more x is excluded by $x\ne s+d$. For $p=3$, $k=4$ and $g=3$, $f_2=s-S_2=s+d>0$ is fixed, so failure can only occur when $P'=f_2$, again excluding at most one x.

## The last three-by-three case

Here $p=2$, $q=1$, $k=g=3$. Write $T=\{u,v,-b\}$ with $u,v>0$, $b>m$. Both positives exceed s. The only mark on V is $f_1=s-S_2$. Its surviving positive w can be placed first provided $f_1\ne w$, since $w-b=s-x$ lies in the band.

If some positive d in C has $s+d\notin\{u,v\}$ then the original prefix works with either x since $f_1=s+d$. Otherwise the following minor variations keep x internal, keep d last and give $x-d\ne s$ and $f_1\ne w$.

* If $C=\{d,-a,-c\}$ with $d=a+c$ and $u=s+d$, take $x=v$ and prefix $-a,x,-c,d$. It is bounded, and $S_2=x-a>-d$, so $f_1<s+d=u=w$.
* If $C=\{a,c,-r\}$ with $0<a<c$ and $r=a+c$, then $\{u,v\}=\{s+a,s+c\}$. Take $x=s+a$, $d=c$ and prefix $a,x,-r,c$. Its second height $s+2a<s+r=b\le M$, its third height $x-c$ lies in the band, and $f_1<0$.

This proves the one-size assertion for arbitrary m and s.
