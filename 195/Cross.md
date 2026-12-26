# Two consecutive blocks with freely changing preferences

**Theorem.** Consider a finite prefix of the enumeration with last rank $L$, contained in $[-n,n]$. Let $M\ge9$. Assume

1. The prefix contains $[-M-1,M+1]$. All values of magnitude at most eight precede all values of magnitude at least $M$.
2. Among prefix points of magnitude at least $M$, one parity precedes the other. The two signs are compared together.
3. Among the unused points of $[-5n,5n]$, one parity precedes the other, and *within the preferred parity* one class modulo four precedes the other.

Then there is an ordered four-term progression. The preferences in conditions 2 and 3 are independent. The first block needs only the root comparison, the second needs just two comparisons in the binary tree. No assumption is made about the order within the resulting classes.

[Cross.lean](Cross.lean) verifies `obstruction` in Lean. This applies whenever successive blocks on both signs cover all unused values to at least five times the preceding bound and use binary orders, **even if the entire binary order is chosen anew in each block**. Take $M$ one larger than the preceding prefix radius after the first eight magnitudes on each side have appeared. The condition also applies on affine copies. It does not require the [alternating rule](Sublinear.md) used for the counting construction.

## Proof

Write $F$ for the parity preferred in the later window, $D$ for the other, and $i\in\{0,1,2,3\}$ for the class preferred inside $F$. Assume there is no ordered four-term progression. A pair $x,y$ appearing in that order in the prefix forces
$$
2y-x\text{ or }3y-2x\text{ to lie in the prefix}
$$
whenever $x\in F,y\in D$ or $x\equiv i,y\equiv i+2\bmod4$. Indeed, the two continuations are in the same respective classes and have magnitude at most $5n$. If both were outside, they would appear in the indicated order.

Take $b$ of maximum magnitude $B$ among prefix points of $D$, so $B\ge M$. Choose $a\equiv i\bmod4$ opposite in sign to $b$ and with $5\le|a|\le8$. The pair $a,b$ forces $c=2b-a$ into the prefix because $3b-2a$ is in $D$ with magnitude greater than $B$. Moreover $c$ must precede $b$, as otherwise that same progression would occur. Since $c\in F$ and $|c|\ge 2B+5$, condition 2 now forces $F$ to precede $D$ on the large points of the prefix.

The point $c$ lies in the residue $i+2$ modulo four. Choose a point $v$ of maximum magnitude in the prefix in that class. Then $|v|\ge2B+5$. The pair $i,v$ forces $w=2v-i$ into the prefix since $3v-2i$ is in the same class as $v$ with larger magnitude. The value $w$ lies in $F$ and has magnitude at least $2|v|-3$. It precedes $b$ by the prefix comparison just established.

Now $3b-2w$ exceeds $B$ in magnitude and belongs to $D$. The pair $w,b$ forces $2b-w$ into the prefix. But $2b-w\equiv i+2\bmod4$ and $|2b-w|\ge2|v|-3-2B>|v|$, a contradiction.

An unrestricted avoiding order, if it exists, must violate one of the stated comparisons at each such cutoff. See also the [record obstruction](Record.md) for a cutoff selected by rank, and the [two-sided obstruction](Mixed.md) where the later signs use opposite preferences.
