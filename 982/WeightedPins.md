# Counting early decreases in consecutive lists of distances

Let $v_0,\ldots,v_{n-1}$ be the counterclockwise vertices of a strictly convex polygon, with $n=2m$ and $m\ge5$. Use periodic indices. The two directed lists at $v_i$ are the distances to $v_{i+k}$ and to $v_{i-k}$ for $1\le k\le m$. For $s=2,3$ let $D_s$ count directed lists that fail to increase strictly through their first $m-s$ targets.

**Theorem.** If every vertex determines fewer than $m$ different positive distances, then

$$
 5D_2\ge3n,\qquad 4D_3\ge n,\qquad D_2+D_3\ge n.
$$

Thus for 22 vertices at least 14 of the 44 directed lists must have a weak decrease among the first nine entries, at least six must have one among the first eight, and the two counts must sum to at least 22.

There is also a local version. If $D_s(I)$ counts only the lists based at pins in a block $I$ of $L$ consecutive vertices, then

$$
 5D_2(I)\ge3L-9,\qquad 4D_3(I)\ge L-5,\qquad D_2(I)+D_3(I)\ge L-3.
$$

In particular four consecutive pins cannot all have both lists increasing through $m-2$, and six cannot all have both lists increasing through $m-3$. The proof uses seven consecutive targets opposite each pin and the finite check in [checkWeightedPins.py](checkWeightedPins.py). The [six-pin argument](SixPins.md) gives a shorter independent check of the latter conclusion.

## Local information at a pin

Assume every pin determines at most $m-1$ distances. For $v_i,v_{i+1},v_x,v_y$ in cyclic order, the diagonal sum of the quadrilateral strictly exceeds the sum of either pair of opposite sides. This follows by adding the strict triangle inequalities at the intersection point. Thus

$$
 |v_i-v_x|\le |v_i-v_y|\ \Longrightarrow\
 |v_{i+1}-v_x|<|v_{i+1}-v_y|.
$$

The same transfer holds in reverse cyclic order.

At $v_i$ consider the distances to the seven targets $v_{i+m-3},\ldots,v_{i+m+3}$. Record their ranks among these seven entries as a word $w_0,\ldots,w_6$, with rank 0 for the greatest distance, rank 1 for the next greatest distinct distance, and so on. The word uses every rank from 0 through its largest rank.

Put $f=1$ if the forward list increases strictly through $m-3$, and $f=0$ otherwise. Define $b$ similarly for the backward list. For $f=1$ the word must pass both tests below.

* $w_0\le2$, since the first target in the word ends a strictly increasing list of length $m-3$.
* No weakly decreasing subsequence of ranks of length five starts at position 0. Otherwise append its last four targets to that strictly increasing list. This gives $m+1$ weakly increasing distances. Discard the first target $v_{i+1}$ and transfer the remaining comparisons to $v_{i+1}$ to get $m$ strictly increasing distances.

For $b=1$ apply these tests to the reversed word. If the forward list increases strictly through $m-2$, we also have $w_0>w_1$, $w_1\le1$, and no weakly decreasing subsequence of ranks of length four starts at position 1, by the same argument. Write $g(w)=1$ if these three additional conditions hold and $g(w)=0$ otherwise.

For each allowed triple $(w,f,b)$ set

$$
 c_2=2-fg(w)-bg(\operatorname{rev}w),\qquad c_3=2-f-b.
$$

These give lower bounds on the corresponding counts at this pin. The second is exact.

## Comparing two consecutive words

For a transition from $v_i$ to $v_{i+1}$ number the eight targets $v_{i+m-3},\ldots,v_{i+m+4}$ by $0,\ldots,7$. The old word covers $0,\ldots,6$ and the new one covers $1,\ldots,7$. For every triple form two sets of pairs $(j,k)$ with $0\le j<k\le7$.

The outgoing set $O$ records forced weak increases of distance at the old pin. Include a pair if

* $k<7$ and $w_j\ge w_k$, or
* $k=7$, $b=1$ and $w_j\ge3$.

The second rule holds because target 7 ends the old backward list of length $m-4$, which increases strictly when $b=1$. At most three distinct distances are greater than its distance, so it is at least as far as any entry with rank at least 3.

The incoming set $J$ records forced weak decreases at the new pin, with $w,f,b$ now taken from the new triple. Include a pair if

* $j>0$ and $w_{j-1}\le w_{k-1}$, or
* $j=0$, $f=1$ and $w_{k-1}\ge3$.

Here target 0 ends the new forward list of length $m-4$. By the transfer inequality the old outgoing set and new incoming set must be disjoint. All eight targets are distinct from the two pins because $m\ge5$.

## Finite verification

Keep the tuples $(J,O,c_2,c_3)$ arising from the allowed triples, eliminating duplicates. The program encodes each set by its 28 membership bits. It finds 113,335 tuples, with 14,328 different incoming sets and 14,328 different outgoing sets.

For each row of the table the program finds an integer function $P$ on outgoing sets. It verifies for every tuple and **every** possible predecessor outgoing set $O'$ disjoint from $J$ that

$$
 P(O)-P(O')\le a c_2+b'c_3-t.
$$

| $a$ | $b'$ | $t$ | Minimum of $P$ | Maximum of $P$ |
|---:|---:|---:|---:|---:|
| 5 | 0 | 3 | −9 | 0 |
| 0 | 4 | 1 | −5 | 0 |
| 1 | 1 | 1 | −3 | 0 |

To find $P$, start at zero and lower each value when a transition violates the inequality. The final check is separate. It groups predecessor sets by their value of $P$ and tests every group whose value could violate the inequality for intersection with the set of allowed predecessors. A group with such an intersection would terminate the program with an error. The check uses only integer arithmetic and the Python standard library.

Summing over the whole polygon cancels the two potential terms by periodicity. Since $c_2,c_3$ are lower bounds and their coefficients are nonnegative, we get $aD_2+b'D_3\ge tn$. On a block of $L$ consecutive pins the uncancelled difference of potentials is at least the minimum minus the maximum in the table. This proves the three local inequalities as well.
