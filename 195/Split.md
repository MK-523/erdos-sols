# One parity comparison in each of two windows suffices

Let $t$ be an injective natural rank on $\mathbb Z$. Fix $M\ge2$. Assume all values of magnitude at most one precede all values of magnitude at least $M$. Let $P=\{x:t(x)\le L\}$ be any prefix containing $[-M-1,M+1]$ and contained in $[-n,n]$.

Suppose one parity comes before the other in $P\cap\{|x|\ge M\}$, and one parity comes before the other in $[-5n,5n]\setminus P$. These choices can be made independently. Within each parity in either window the order is arbitrary. The prefix can have arbitrary holes outside the required interval.

**Then there is an ordered four-term progression with odd step.** [Split.lean](Split.lean) proves this as `Erdos195.Split.obstruction`. This removes the last modulo-four comparison from [Cross](Cross.md) and identifies the parity of the forced step.

## Proof

Call the parity preferred in the second window $F$, and the other $D$. Choose $b\in P$ of parity $D$ of largest absolute value $B$. We have $B\ge M$. Let $a$ be zero if $F$ is even, and otherwise choose $1$ or $-1$ of sign opposite to $b$.

Then $a$ precedes $b$. The value $d=3b-2a$ has parity $D$ and magnitude greater than $B$, so it lies outside $P$. If $c=2b-a$ is outside $P$, its parity $F$ puts it before $d$. This gives the required progression. If $c$ belongs to $P$ and $D$ is preferred in the first window, then $b$ precedes $c$ since $|c|\ge2B$. Again we are done.

It remains that $c\in P$ and $F$ is preferred in both windows. Choose $w$ of largest magnitude among all $F$ points of $P$, so $|w|\ge2B$. Take $y$ of parity $D$ and sign opposite to $w$, with $|y|$ equal to $M$ or $M+1$. Then $w$ precedes $y$. Now $|2y-w|>|w|$ and $|3y-2w|>B$. By extremality both continuations lie outside $P$. Both have magnitude at most $5n$. Their parities put them in order in the second window. This gives an ordered progression, again of odd step.

## Consequence

In consecutive finite blocks mixing both signs, suppose each block covers all unused values through five times the preceding maximum magnitude. As soon as the previous prefix contains $-1,0,1$, take $M$ one larger than its radius. Two more successive blocks each having a single parity split force a progression. Permuting within the two parities can never fix this model. The hypotheses can also be imposed in affine coordinates. Arbitrary interleavings between the two parities are outside this theorem.
