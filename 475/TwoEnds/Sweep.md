# A descending merge for mixed integer steps

Let U be a set of distinct nonzero integers in $[-m-s,m]$ with sum $s>0$. We seek an ordering with all vertices, including zero, distinct in $[-m,m+s]$. The method allows different numbers of steps of the two signs.

## Statement

Write the positive steps as a list $a_1<\cdots<a_n$ and a nonempty set E of further positive steps. Write the negative steps as $-b_1,\ldots,-b_n$ with $b_1<\cdots<b_n$. Assume $n\ge1$ and set
$$
 \delta_i=b_i-a_i,\qquad D_i=\sum_{j=1}^i\delta_j,\qquad
 D_0=0,\quad D=D_n,\quad C=\sum E=s+D.
$$
Require
$$
 \delta_i>0\quad(1\le i\le n),\qquad D<b_1,\qquad a_n\ne s.
$$
For the extra positive steps use either of the following assumptions.

* Every member of E exceeds D.
* Some $e\in E$ satisfies $D<e<b_1$.

Put $H_i=D_{i-1}+b_i$. **An ordering exists** if either of the following conditions holds.

1. No $j<n$ with $H_j\le C$ has $b_j=a_{j+1}$.
2. Every member of E exceeds D, and $s+2D\le m$. Here arbitrary equalities $b_j=a_{j+1}$ are allowed.

There is a more general test below that can replace both numbered conditions. In the first case there is no upper bound on the spread of the paired magnitudes. The original restrictions $a_i\le m$ and $b_i\le m+s$ suffice at the upper end.

## Two increasing lists of distances

Measure a vertex of height z by its downward distance $C-z$. Begin with the steps in E in an order to be chosen. In distance coordinates this descends from C to zero. For the second part start with the provisional order
$$
 (-b_1,a_1),\ (-b_2,a_2),\ldots,\ (-b_n,a_n).
$$
Its distances alternate between two increasing lists,
$$
 0=D_0,\ H_1,\ D_1,\ H_2,\ D_2,\ldots,H_n,\ D_n.
$$
Indeed $H_{i+1}-H_i=b_{i+1}-a_i>0$ and $H_1=b_1>D$. The positive distances in the first part are to exceed D, so its only possible unintended contacts with the provisional word are the H values. Its initial distance C differs from $H_n=D+a_n$ by hypothesis.

## The merge

Read the E distances in their actual descending order starting at C. Under the second extra-step assumption reserve e for last. Under the first assumption no reservation is needed. Simultaneously read the H list in reverse, starting at $H_n$. Maintain two unequal current values. A retired value is a distance already dealt with. At every stage every retired value in these two lists is strictly larger than both current values. The unused H entries are an unchanged prefix $H_1,\ldots,H_i$, and only pairs with index greater than i can have been modified so far. We record any additional negative distances separately.

Advance the larger current value.

* If the current E distance is larger, remove an available step of E so the resulting distance avoids the current H. With at least two choices at most one is forbidden. With just one unreserved step remaining, the result is either 0 or the reserved e, both below $H_1$. If only e remains its distance is already below all H. The retired E distance exceeds both new current values.
* If the current $H_i$ is larger and $i=1$, retire it and finish the H list. If $i>1$ and $H_{i-1}$ differs from the current E distance, retire $H_i$ and move to $H_{i-1}$.
* In the remaining case $i>1$ and the current E distance is $T=H_{i-1}$. Modify pairs $j=i-1$ and i as explained below. All their resulting positive high distances lie in $(T,H_i]$, so they miss every earlier E distance, the current one and all later ones. Retire **both** of these pairs and move directly to $H_{i-2}$ if present. It is strictly below T. If $i=2$ the H list ends here.

Once one list ends the other can be completed in any permitted order. If the E distance has reached zero, it cannot conflict with any H. If the H list ends first, all its processed high distances exceed the current E distance. The last E distance zero is the intended join with the first $D_0$. Apart from this join the positive E distances exceed D, either by the first hypothesis or because e was reserved.

In particular a step retiring only $H_i$ does not use pair $i-1$. A step changing two pairs retires them both, and all future changes involve strictly smaller indices. All changes preserve the combined displacement of the two pairs, so they do not affect distances outside their own four steps.

## Resolving a contact

For a contact at $T=H_j$ with $i=j+1$, write
$$
 R=D_{j-1},\qquad a=a_j,\quad b=b_j,\quad c=a_i,\quad f=b_i.
$$
The incoming and outgoing distances are R and $D_i=R+(b-a)+(f-c)$. The two original high distances are $T=R+b$ and $H_i=R+b-a+f$.

If $b\ne c$, interchange the two whole pairs in the actual word. The new high distances are
$$
 R+f,\qquad R+f-c+b.
$$
Both are strictly between T and $H_i$ because $b<f$, $a<c$, $b>a$ and $f>c$. Their difference is nonzero since $b\ne c$. The new middle distance $R+f-c$ is strictly between R and $D_i$.

When $b=c$ the interchange would identify the new high distances. Instead use one of the following orders of the **original signed steps**.

| Order | Middle distance in $(R,D_i)$ | Positive high distance | Extra negative distance |
| --- | --- | --- | --- |
| $a,-b,-f,c$ | $D_j$ | $H_i$ | $L_j=D_j-b_j$ |
| $-f,c,a,-b$ | $R+f-c$ | $R+f$ | $L'_j=D_{j+1}-b_j$ |

The table follows by subtracting the signed steps from the incoming distance R. Both extra distances are strictly negative since $D<b_1$, and they are distinct since $D_{j+1}>D_j$. The remaining positive high distance lies in $(T,H_i]$. The new distances between R and $D_i$ ensure that the list of low distances is still strictly increasing throughout all modifications.

## Keeping extra negative distances distinct

Under condition 1 the table is never needed. In general it suffices to assign to each index
$$
 j<n,\qquad H_j\le C,\qquad b_j=a_{j+1}
$$
a different representative from $\{L_j,L'_j\}\cap[D-m,-1]$. This finite test works under either extra-step assumption because a contact requiring the table can occur only at one of these indices.

Under condition 2 no preassignment is needed. At a table contact $T=H_j$ both available distances lie in
$$
 -T+[0,2D],
$$
since $L_j+T=D_j+D_{j-1}$ and $L'_j+T=D_{j+1}+D_{j-1}$. As $T\le C=s+D\le m-D$, both are at least $D-m$. Successive table contacts occur at strictly decreasing E distances, because after a contact the next H entry, if any, is strictly below the current E distance. Since every E step is greater than D, two contacts with another contact in between differ by more than $2D$. Hence only the immediately preceding table contact can have used either of the two current candidates. Choose the other one if necessary. This proves the second assertion even if several consecutive indices satisfy $b_j=a_{j+1}$.

## Bounds

All resulting distances are distinct except where a join is counted twice. The positive distances are at most $\max(C,H_n)=D+\max(s,a_n)\le C+m$. All distances are at least $D-m$, including zero since $D<m$ by the assumption on E. Returning to heights $C-z$ therefore puts the entire path in $[-m,m+s]$. Its final distance D gives the required endpoint s.

## An example using both repairs for equality

Take $m=47$, $a=(30,31,34,36)$, $b=(31,34,36,37)$ and $E=\{9,13,18\}$. Here $D=7$, $s=33$, and $H=(31,35,40,43)$. At $T=40$ use the first row of the table on pairs 3 and 4, giving the negative distance $-30$. Removing 9 from E brings the next contact at $T=31$. The first row on pairs 1 and 2 would repeat $-30$, so use the second row, which gives $-27$. The resulting ordering
$$
 (9,13,18,-34,31,30,-31,34,-36,-37,36)
$$
has successive vertices $0,9,22,40,6,37,67,36,70,34,-3,33$.
