# Extending a simple cycle and resetting its lowest gap

Here is a family that gives both integer paths and modular cycles. It permits unboundedly many labels without their opposites and arbitrary overlaps among zero-sum subsets. It is a sufficient construction for sets with the indicated decomposition.

## One step

Let $C$ be an integer word of distinct nonzero labels summing to zero. Suppose its vertices up to but excluding closure are all distinct in $[0,h]$, starting at zero. Let $d$ be the lowest positive vertex. Pick any nonempty set of new magnitudes
$$
 h<x_1<\cdots<x_n=m,\qquad x_{i+1}-x_i\ge d .
$$
Add both signs of these magnitudes. Also add a nonempty set $E\subseteq[1,m]$ of positive steps with $\max E>d$, total $s$. All labels being combined must be distinct. The extra steps need not exceed $h$.

**Theorem.** The combined set has a simple order $W$ from zero to $s$ in $[-m,m+s]$ that attains $-m$. Further,
$$
 C'=(m+1,W,-(m+1+s))
$$
is a simple cycle in $[0,2m+s+1]$ whose lowest positive vertex is exactly one.

In particular one can repeat the theorem using $C'$ with **no spacing restriction between the new larger magnitudes** beyond distinctness. At the final step, reduction modulo any prime $p>2m+s+2$ gives a sequence of distinct nonzero residues with distinct nonempty partial sums. In fact this works for any modulus above that bound. The difference between the extreme labels is $2m+s+2$, and the width of the cycle is smaller still. The closing zero occurs only once among the nonempty sums.

### Proof

Use $V$ for the vertices including the starting zero, and a star for reversal of a word. Write $C=(P_0,R)$, cutting at vertex $d$. Let $Q_0=-R^*$. These are two simple paths from zero to $d$ in $[0,h]$. As multisets, $P_0$ and $-Q_0$ together give all the labels of $C$. Unlike in the symmetric case, exchanging the paths at this point can change which signs occur.

Start with $(P,Q)=(P_0,Q_0)$ if $n$ is even and with $(Q_0,P_0)$ if $n$ is odd. For each new magnitude $x$ in increasing order replace
$$
 (P,Q)\longmapsto ((x,Q^*,-x),P).
$$
At every step, the signed multiset of the first word and the negation of the second changes by **negating** the old multiset and adjoining $\pm x$. Thus after all steps the signs of the original labels are correct.

The inner vertices of the new first path are $x+d-V(Q)$. They all exceed $d$ since the old second maximum is less than $x$. This follows first from $h<x_1$, and thereafter from the maximum bounds and the gap condition. The new first maximum is exactly $x+d$, and the new second maximum is at most $x$.

Finally take $W=(P^*,E,-Q^*)$ with $E$ in increasing order. The outside height sets are $d-V(P)$ and $s+V(Q)$, respectively in $[-m,d]$ and $[s,m+s]$. The internal vertices of the extra steps are strictly between $d$ and $s$ since the last extra exceeds $d$. The first set contains $-m$ since the first maximum is $m+d$. In $C'$ the translated heights $m+1+V(W)$ thus have minimum one. None equals zero and only the last step closes the cycle. This proves the theorem.

The same proof permits a weaker spacing test. For $n\ge2$ require just $x_n-x_{n-1}\ge d$ and $x_i-x_{i-2}>d$ for $3\le i\le n$. The first two insertions both use original paths. From the third on, the old second maximum is $x_{i-2}+d$. The bound on the final gap ensures the final second maximum fits. Intermediate second maxima need not be below the current magnitude.

## Starting without a supplied cycle

Let $Z$ be a minimal nonempty zero-sum set of distinct nonzero integers containing $1$ or $-1$. Put $A=\max Z$, $B=-\min Z$. One can start with
$$
 h=A+B-1,\qquad d=1.
$$
Indeed, after negation if necessary, assume $1$ occurs and use it first, renaming the two bounds after negation. From heights below $B$ use a positive if available. From heights at least $B$ use a negative. The latter exists by the remaining total. Positive landings are at most $A+B-1$ and negative landings from heights at least $B$ are nonnegative. If the positives run out, the final descent ends at zero and cannot go below it. Minimality excludes every repeated vertex except closure. If the set was negated, reverse the entire word and negate each step to recover the original labels with the same vertex set.

This gives arbitrary larger pairs above $A+B-1$ and arbitrary positive extras with maximum greater than one. For example, start with $(1,3,-4)$, take pairs $7,8,11$ and extras $2,5$. Then $m=11$, $s=7$, and adjoining $12,-19$ gives a cycle that works modulo every prime above $31$. One can repeat with larger pairs and fresh extras before reducing modulo a suitably large prime.

## Progressions starting from a cycle

One may also use the [odd blocks](Blocks.md) or the [unequal-gap construction](Variable.md) in place of the single insertions. Use one original path in the initial block and the other as the unchanged second path. The initial-block proof uses only that the nonzero heights of each original path lie in $[d,h]$, which follows from the cut. Reversing the inserted path preserves the multiset of its labels. Each subsequent odd block negates the combined old multiset, so start with the paths exchanged precisely for an odd number of those subsequent blocks. If at least one new pair was used, the final first maximum is again $m+d$, either from the initial zigzag and its translate or the last odd block. Thus these extensions also reset the lowest gap to one.

## Verification

Run `node Cycles.js`. The checker uses 71 minimal sets with a unit label among the nonzero integers of magnitude at most eight, and 23 further starting cycles with larger lowest gaps. It checks 5,922 first extensions and 17,766 further extensions, then tests the final modular cycles. It verifies signed multiset equality at each stage and includes both parities of the number of inserted pairs. The program tests the single-insertion construction.
