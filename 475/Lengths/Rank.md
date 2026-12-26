# Avoiding a different set of obstacles at each rank

**Theorem.** Let n and k be nonnegative integers with $n\ge7k$. Mark some subsets of an n-element set, leaving the empty and full sets unmarked. Suppose every subset, marked or unmarked, has at most k marked immediate successors and at most k marked immediate predecessors. Then a maximal chain from the empty set to the full set avoids all marked sets.

In particular, for any n distinct elements of any abelian group, at each proper rank j prescribe up to k forbidden values of the prefix sum. A permutation avoiding all of them exists. Indeed, mark a set when its sum is forbidden at its size. All sums at immediate successors of any fixed set are distinct, and so are those at its immediate predecessors.

This consequence controls prescribed obstacles. It does not directly exclude collisions of two unknown vertices of the same path.

## Proof

The case $k=0$ is immediate. Start with a uniformly random input permutation. On its first $\lfloor n/2\rfloor$ arrivals run the following procedure. Keep a list of processed elements and a list of waiting elements. When x arrives, try to process x followed by all waiting elements in their present order. Stop the attempt at the first element that would make the processed set marked. Keep every successful addition, and use the unprocessed suffix as the new waiting list. If all additions succeeded the waiting list is empty. All processed prefixes are unmarked.

Use the identical procedure on the last $\lceil n/2\rceil$ elements read backwards, with a set marked if its complement was originally marked. This uses the immediate predecessor hypothesis. Both procedures use the same input permutation and we will not assume they are independent.

In either procedure let D denote the waiting length at a given time. At every time
$$
 \Pr(D\ge j)\le\rho^j,\qquad \rho=4/7,\quad j=0,1,\ldots .\tag{1}
$$
This holds initially. Given the entire past with $D=d$, there are at least $n/2$ possible next arrivals, uniformly distributed. Among the first a tests in the new attempt, for $a\le d+1$, each has at most k possible arrivals causing failure. In fact the processed set and the fixed initial segment of the old waiting list are determined before x is drawn. Adjoining x gives distinct immediate successors. By the union bound the chance to process at least a elements is at least $1-2a/7$.

Take an independent variable G with probabilities $(2,2,2,1)/7$ on $0,1,2,3$. The preceding estimate says that, conditionally, the number successfully added dominates $\min(G,d+1)$ in the sense of tail probabilities. The new waiting length therefore has tail probabilities bounded by those of $\max(0,d+1-G)$. For $j\ge1$ the induction step follows from
$$
 \Pr(D_{\rm new}\ge j)\le\sum_{g=0}^3\Pr(G=g)\Pr(D\ge j-1+g)
 \le \rho^{j-1}\frac{2+2\rho+2\rho^2+\rho^3}{7}\le \rho^j.
$$

At the join the ordinary set of the first $\lfloor n/2\rfloor$ elements has probability at most $2/7$ of being marked, by exposing all but its last element. If either half finishes with exactly one waiting element, this very set is marked. Indeed the rejected addition would have completed the processed set of that half, and the reverse half uses complements. Hence the probability that at least one half fails to empty is at most
$$
 2/7+2(4/7)^2=46/49<1 .
$$
When both finish empty, concatenate the first processed order with the reverse of the second. All prefixes are unmarked. This proves the theorem.


