# A recurrence for any smaller deletion

This note uses the vertex lists and the three prefix conditions of [Arms.md](Arms.md). The input consists of all nonzero integers in $[-m-1,m]$ except $-a,-b$, where $a<b$ and $a+b=m+2$. The desired path stays in $[-m,m+1]$.

**Reduction.** For each $a\ge9$ there is a choice of $r$ such that it suffices to construct the two lists in $S_m$ for
$$
 2a-1\le m\le4a-2 .
$$
The same $r$ works at every larger $m$ by increasing $m$ by $2a$ at a time. The reduction includes a uniform formula for both parities of $a$. This is a sufficient starting-list problem. The recurrence itself does not prove existence of those lists.

With $k=a$, the joining offset in Arms.md is $2-a$. Write the prefix template as $L_1,H_1,\ldots,L_a,H_a$, with $m$ still to be added to each $H_i$. We need $L_1=a$, $H_a=a+2$, and the sets
$$
 \{H_i\}=[a+2,2a+1],\qquad
 \{L_i\}=\{-r,a+r+1\}\cup([2,a+1]\setminus\{r+1,a-r\}).
$$
The consecutive high-minus-low offsets must be precisely $[1,2a]\setminus\{a+2\}$. We verify this directly. In particular $2\le a-r\ne r+1$ for the choices below.

## Even $a=2t$

Put $r=t-1$. List the highs in decreasing order. Use the following lows, reading both intervals upwards.
$$
 a,\ a+1,\ [2,t-1],\ 3t,\ 1-t,\ [t+2,a-1].
$$
The two omitted ordinary lows are $t,t+1$. The first low gives the single offset $a+1$. Each subsequent low gives the two consecutive offsets $H_i-L_i$ and $H_i-L_i+1$. In the order of the remaining five parts their sets are
$$
 [a-1,a],\quad[a+3,2a-2],\quad[1,2],\quad
 [2a-1,2a],\quad[3,a-2].
$$
Indeed along either increasing interval the lower offset falls by two at each step. The required offsets occur exactly once.

## Odd $a=2t+1$

Here $t\ge4$. List the highs in decreasing order and exchange the first two. Let $J=\lfloor t/2\rfloor$ and $r=2J-1$. Begin the low list with $a,3,a-2$. For $i=2,\ldots,J$ append
$$
 (2i+1,2i-2),
$$
replacing $2i+1$ by $3t+1$ when $2i=t$. Then append $-r$.

The offsets from low positions 1 and 3 are $a$ and the pair $a+1,a+3$. At all other positions $i$ the offsets are
$$
 2a+2-(i+L_i),\quad 2a+3-(i+L_i).
$$
This formula also works at position 2, where the highs are in the opposite order. Thus it suffices for $i+L_i$ at these positions to run through all odd integers in
$$
 [3,2t-1]\ \cup\ [2t+5,4t+3].
$$
In the prefix above, position 2 gives 5, the appended pairs give $4i+1,4i-1$, and the negative low gives 3. This accounts for the entire first interval of odd integers. When $t$ is even the replacement gives one additional value $4t+1$ in the second interval.

### Even $t$

For $j=0,\ldots,J-1$ append $t+4+2j$ and then $t+1+2j$, omitting the second entry of the last pair. This supplies the even numbers from $t+4$ to $2t+2$ and the odd numbers from $t+1$ to $2t-3$. Together with the prefix, the ordinary omissions are $t,t+2$, and the two exceptional lows are $1-t,3t+1$, as required.

Starting at position $t+3$, the new index-plus-low values are $2t+7+4j$ and $2t+5+4j$, again dropping the last second entry. They give the remaining odd integers of the second interval, omitting precisely the already used $4t+1$.

### Odd $t$

The prefix has length $t+1$. The lows still needed are
$$
 t+\bigl(([1,t]\setminus\{3,t-1\})\cup\{t+2,2t\}\bigr).
$$
Indeed the ordinary omissions for the whole list are $t-1,t+3$ and the exceptional positive low is $3t$. At $t=5$ append $(12,15,6,7,10)$, and at $t=7$ append $(14,21,8,9,16,11,12)$. Their index-plus-low sets are respectively the odd integers in $[15,23]$ and $[19,31]$.

For $t\ge9$ define a list of $t$ adjustments $\delta_0,\dots,\delta_{t-1}$. Begin with
$$
 (3,2t-3,-3,-1),
$$
then repeat $(1,1,1,-7)$ as often as needed to leave room for the following ending.
$$
 \begin{cases}
 (3,-1,3,-7,-3)& t\equiv1\pmod4,\\
 (1,1,3,-7,3,-5,-3)& t\equiv3\pmod4 .
 \end{cases}
$$
At position $i=t+2+j$ set $L_i=i+\delta_j$. To verify the list, track the quantities
$$
 u_j=L_i-t=2+j+\delta_j,\qquad
 v_j=\frac{i+L_i-(2t+5)}2=j+\frac{\delta_j-1}2 .
$$

Let $w$ be the starting index of the ending. Thus $w=t-5$ or $t-7$ and is a positive multiple of four. The first four entries give $u$ values $5,2t,1,4$ and $v$ values $1,t-1,0,2$. Each repeated block starting at $j$ gives $u$ values $j+3,j+4,j+5,j-2$ and $v$ values $j,j+1,j+2,j-1$. Before the ending this gives the sets
$$
 u:\ ([1,w+1]\setminus\{3,w-2\})\cup\{2t\},\qquad
 v:\ [0,w-2]\cup\{t-1\}.
$$
The ending of length five supplies $u$ values $w+5,w+2,w+7,w-2,w+3$. The ending of length seven supplies $w+3,w+4,w+7,w-2,w+9,w+2,w+5$. Each fills precisely the remaining lows after adding $t$. In either case the new $v$ values give $[w-1,t-2]$. Thus all $v$ values together are $[0,t-1]$, proving that the second interval of odd integers is covered exactly once.

This verifies all prefix conditions and completes the reduction. The implementation in [arms.js](arms.js) checks the formula numerically through $a=1000$ as a separate test. The proof of the recurrence has no numerical cutoff.
