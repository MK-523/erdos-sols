# Two positive extras and the largest possible negative

**Theorem.** For $m\ge3$ and any $T\subseteq[1,m-1]\setminus\{2\}$, the labels
$$
 U=\{2,m,-(m+1)\}\ \cup\ \{\pm x:x\in T\}
$$
admit an order with all partial sums, including zero, distinct in $[-m,m+1]$. The total is $1$.

In particular this treats the entire interval $[-m-1,m]$ with only $0,-2,-m$ removed, as well as arbitrary deletions of opposite pairs from that input. Scaling gives total $s$ and band $[-ms,ms+s]$ for any positive integer $s$ when all steps are multiplied by $s$.

## A gap at the end of a path

Write $W$ for the elements of a residual set $R$ in descending order with alternating signs starting positive. Let $V$ be the heights of $W$ from zero, and $d$ its final height. Put $h=\max(R\cup\{0\})$. Each edge after the first lands strictly inside the preceding edge. Thus $V$ is simple in $[0,h]$ and the final edge has no vertex in its open interior.

When every element of $R$ is at least three, we will use these consequences.

* For odd length, $d\ge3$ and $d-1,d-2$ are absent from $V$.
* For even positive length, $d+2<h$ and $d+1,d+2$ are absent from $V$.
* For the empty word $V=\{0\}$ and $d=0$. The two larger heights are again absent.

Let $\bar W$ denote the reversed word with all signs changed. In a segment $W,J,\bar W$ starting at $z$, the first and last paths have height sets $z+V$ and $z+\sum J+V$. Their endpoints already count the first and last heights of $J$.

## The four orders

**If $m-1\notin T$**, take $R=T$ and use
$$
 2,\ W,\ -(m+1),\ \bar W,\ m .
$$
The two paths occupy $2+V\subseteq[2,m]$ and $1-m+V\subseteq[1-m,-1]$, leaving the endpoints $0,1$ free.

**If $m-1\in T$ and $1\notin T$**, take $R=T\setminus\{m-1\}$ and use
$$
 m,\ -(m+1),\ -(m-1),\ W,\ J,\ \bar W .
$$
The initial heights $0,m,-1$ miss the two paths $-m+V\subseteq[-m,-2]$ and $1+V\subseteq[1,m-1]$.

* For odd length use $J=(m-1,2)$. Its internal height $d-1$ lies in the upper interval and is absent since $d-2\notin V$.
* For even length use $J=(2,m-1)$. Its internal height $-m+d+2$ lies in the lower interval and is absent since $d+2\notin V$. For an empty word use $m\ge4$, forced by $m-1\in T$.

**If $m-1,1\in T$ and $m-2\notin T$**, take $R=T\setminus\{1,m-1\}$ and let $A=-W$ without reversal. Use
$$
 2,\ m-1,\ -1,\ A,\ -(m+1),\ \bar A,\ -(m-1),\ 1,\ m .
$$
Apart from $0,2,m+1$ and the final $-m,1-m,1$, the heights are $m-V$ and $-1-V$. Since $h\le m-3$ they lie respectively in $[3,m]$ and $[2-m,-1]$.

**If $m-1,m-2,1\in T$**, necessarily $m\ge5$. Take $R=T\setminus\{1,m-1,m-2\}$ and use
$$
 m-1,\ 2,\ -1,\ -(m+1),\ -(m-2),\ W,\ J,\ \bar W .
$$
The initial heights $0,m-1,m+1,m,-1$ miss both paths $1-m+V\subseteq[1-m,-2]$ and $1+V\subseteq[1,m-2]$.

* For odd length use $J=(m-2,-(m-1),m,1)$. The internal heights are $d-1,d-m,d$. Those in the upper interval miss its path because $d-2,d-1\notin V$. The lower one misses its path because $d-1\notin V$.
* For even length use $J=(1,m,-(m-1),m-2)$. The internal heights are $2-m+d,d+2,3-m+d$. They fit the two intervals since $d+2\le m-3$, also true for the empty word. They miss the paths because $d+1,d+2\notin V$.

In both orders the three internal heights are mutually distinct. Each displayed word uses exactly the required signed labels. This proves the theorem.

Run `node dense.js` for the exhaustive construction test over $3\le m\le20$. The six branches in order of their indices in the code have counts 262,144, 65,536, 65,535, 65,536, 32,768 and 32,767. Each test checks the labels, all heights and the endpoint. The proof above is independent of this finite test.
