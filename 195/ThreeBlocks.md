# Three consecutive sign blocks cannot always be repaired by changing preferences

This obstruction applies to arbitrary choices of binary order in the blocks. There is no assumption about how the preference changes over time.

Consider an enumeration by alternating finite blocks on the two sides of the cut between $-1$ and $0$. Suppose each block covers every unused point on its side of absolute value at most five times the previous maximum magnitude, and its order is binary. Write $q=2^v$ and let $U$ be a residue modulo $q$.

**Three-block obstruction.** Suppose $U$ is empty before $B_i$ and $B_i$ contains exactly the first $n\ge5$ representatives of $U$ on its side, counted from the cut. Then $B_i,B_{i+1},B_{i+2}$ together contain an ordered four-term progression. In fact, each pair of these three blocks admits one if the two blocks prefer the same child of $U$.

The key point is that the two children alternate as we move in steps of $q$ along $U$. A pair from opposite children has step of valuation exactly $v$, and its next two terms repeat the first two child memberships. Thus a preferred-first pair in one block followed by its two continuations in a later block yields a progression whenever the two preferences agree.

Let $B$ denote the maximum magnitude attained through $B_i$. It is at least $4q$.

* **Blocks $i,i+1$.** Among the two representatives nearest the cut in $B_i$, take $b$ in the second child. Take $a$ three places farther out. The pair is in occurrence order. The continuations cross the cut, were unused, and have magnitudes at most $5B$, so they occur in $B_{i+1}$.
* **Blocks $i,i+2$.** Among the two farthest representatives in $B_i$, take $b$ in the second child. Take $a$ three places closer to the cut. The continuations now lie farther out than the last representative and are unused. They have magnitudes at most $5B$, so they occur in $B_{i+2}$.
* **Blocks $i+1,i+2$.** In $B_{i+1}$ take $b$ among the nearest two representatives of $U$ in its second child. Choose $a$ on the same side in its first child with
$$B+4q<|a|\le B+6q.$$
Such representatives are spaced by $2q$, and $B+6q\le5B$. All these points on this side are new. Since $|b|\le2q$, the continuations cross the cut and the nearer one has magnitude $|a|-2|b|>B$. Both are new on the side of $B_i$. Their magnitudes are at most twice the maximum through $B_{i+1}$, so both occur in $B_{i+2}$.

Some two of the three blocks have the same preference, which proves the claim.

## Consequence for the constructions in this directory

At a sufficiently large stage of either explicit construction, $2M<Q\le4M$. Use $q=2Q$ so at least $2Q-2M-1$ residues modulo $q$ are empty before the block. Every residue modulo $Q$ has two such subclasses (whether empty or occupied). All but a bounded number of ranks modulo $Q$ have cutoff greater than $5q$, by the geometric growth of the cutoffs and $q\le 8M$. Thus some empty class modulo $q$ receives an initial interval of at least five points on the current side. Consequently **every reassignment of binary preferences retaining these support and coverage properties** has infinitely many surviving progressions. This holds even if the choices for the two sides are coordinated in advance.

This argument does not apply when a block has holes in the relevant residue, when the order interleaves the two children there, or when the stated coverage condition is absent. It is a restriction on this construction method, not an impossibility theorem for general enumerations.
