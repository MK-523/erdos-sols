# How an integer ordering yields a prime-field ordering

This is a sufficient reduction. The integer assertion for arbitrary parameters is still open here.

## Reduction to zero total

Let $A$ be a subset of the nonzero residues modulo a prime $p$. We only require the **nonempty** partial sums to be distinct. We use the zero-total reduction of [Sarvesh Kapre](https://sarveshkapre.com/papers/prime-field-orderings/), without tracking unpaired counts. If every zero-total set has such an ordering, every set does.

Indeed a good ordering of a nonempty zero-total set is a simple cycle and can be cyclically rotated. Let the total of $A$ be $t\ne0$.

* If $t\in A$, remove it. For a nonempty remainder take a good cycle. Some cycle vertex $v$ has $v+t$ outside the cycle, since translation by $t$ has one orbit and the cycle contains fewer than $p$ vertices. Cut at $v$ and append $t$. The singleton case is immediate.
* Otherwise choose $x\in A$ with $y=x-t\notin A$, using transitivity again. Then $y\ne0$. Replace $x$ by $y$ to obtain a zero-total set. Rotate a good cycle to put $y$ last, remove $y$ and prepend $x$. Its nonempty sums are translates of the cycle vertices up to but excluding the closing step.

The empty set and $p=2$ need no argument.

## Integer lift of a zero-total set

Take odd $p$ and $A$ nonempty of total zero. Multiplying by a nonzero scalar preserves the problem. If $A=-A$, take the positive representatives $T$ of the opposite pairs in $[1,(p-1)/2]$ and put $M=\max T$. List $T\setminus\{M\}$ in descending order with alternating signs starting positive, obtaining $W$. Its vertex set $V(W)$ including zero lies in $[0,M-1]$ without repetitions. Each new landing after the first lies strictly inside the preceding edge. Use
$$
 W,\quad -M,\quad -W^*,\quad M ,
$$
where the star reverses an order. The two vertex sets before closure are $V(W)$ and $V(W)-M$, disjoint even modulo $p$.

Otherwise choose $a\in A$ with $-a\notin A$. Scale $a$ to $(p-1)/2$. Write the scaled representatives in $[1,p-1]$ in increasing order, with ordinary sum $rp$. Here $1\le r<|A|$. Subtract $p$ from the largest $r$. The new list has integer sum zero. For its maximum $c$ and minimum $-d$, the cut between the two groups gives $c<p-d$. Moreover $c\ne d$. Otherwise $c=d\le(p-1)/2$, forcing all representatives to be centered, so the scaled $a$ would force $c=d=(p-1)/2$ despite its missing opposite.

Negate all entries if needed so $c<d$. Then $c\ge2$, since otherwise the total positive mass could not reach $d$. Delete $c,-d$ and set
$$
 m=c-1,\quad s=d-c.
$$
The remaining distinct nonzero labels $U$ lie in $[-m-s,m]$ with total $s$. Given a bounded simple integer order $w$ of $U$, use
$$
 c,\quad w,\quad -d .
$$
The intermediate heights are distinct and belong to $[1,c+d-1]$ since they are $c$ plus the heights of $w$ including zero. Thus this gives a simple cycle modulo $p$. Undo the scaling and any negation. Any multiplier yielding $c\ne d$ is usable, so one may try several to satisfy an integer sufficient condition.

## A test for paired magnitudes with one extra

Suppose $U=\{\pm x:x\in T\}\cup\{s\}$ for a set of positive magnitudes $T$ not containing $s$, with $M=\max T$. Let $W$ be their descending alternating order starting positive. Write $W=(M,-D)$ and $d=\sum W$.

* If $d-s\notin V(W)$, use $-W,s,M,-D^*$.
* If $|T|\ge2$ and $d+s\notin V(W)$, use $-W,M,s,-D^*$.

Both paths have the two disjoint parts $-V(W)$ and $s+V(D)$, inside the band. In the first path the extra vertex $s-d$ is below $s$ and misses $-V(W)$ by hypothesis. In the second the extra vertex $M-d$ is positive and misses $s+V(D)$ because $V(W)=\{0\}\cup(M-V(D))$. Both extra vertices fit. In particular, if $s<\min T$, one of the two tests succeeds. The point at distance $s$ from the last vertex along the final edge lies in its open interior, which contains no vertex of $W$. For a single pair the first test always works.

## Checking what the sufficient tests cover

Run `node lifts.js`. The script enumerates nonempty zero-total sets up to multiplication, tries all scalings up to negation, and checks a selection of sufficient criteria. It uses the symmetric case, the preceding zigzag, two [positive-extra](../PositiveExtras/) and [gap](../TwoEnds/HalfGaps.md) tests, freeness, [one](Common.md) or [two](Two.md) distinguished labels, [the total](Total.md), and [linked pairs](Linked.md). Independently it constructs and checks an actual simple cycle for every orbit representative, using bounded depth-first search on the first nonsymmetric lift. The last column counts orbits that needed a separate argument beyond these sufficient tests.

| Prime | Zero-total sets | Scaling orbits | Outside these tests |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 |
| 5 | 3 | 2 | 0 |
| 7 | 9 | 4 | 0 |
| 11 | 93 | 14 | 0 |
| 13 | 315 | 36 | 0 |
| 17 | 3,855 | 260 | 44 |
| 19 | 13,797 | 804 | 249 |
| 23 | 182,361 | 8,384 | 5,147 |

These counts measure coverage, with no claim of a new range of primes. For example the set $\{1,2,3,5,6,7,8,9,10\}$ modulo 17 has a verified cycle even though the selected structural tests do not settle it. An unrestricted argument would have to go beyond these tests or use a different reduction.
