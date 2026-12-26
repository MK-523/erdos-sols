# Two disjoint minimal zero sets

Let \(m,s\ge 1\), \(M=m+s\) and let \(U\) be a set of \(n\) distinct nonzero integers in \([-M,m]\), of sum \(s\). Use the band \([-m,M]\) for path heights. Assume that the nonempty zero-sum subsets have sizes differing by at least \(g\) whenever those sizes are different, where \(g\) is the smallest such size. Write \(H\) for the largest size.

**Theorem.** Suppose \(U\) contains two disjoint nonempty zero-sum subsets \(C,D\) of sizes \(c,d\), and \(T=U\setminus(C\cup D)\) has no nonempty zero-sum subset. Assume each of \(C,D\) is a shortest zero-sum set after the other has been removed. Define
\[
 L=\max\{|Z|:Z\subseteq U\setminus D,\ \sum Z=0\},\qquad
 R=\max\{|Z|:Z\subseteq U\setminus C,\ \sum Z=0\}.
\]
Put \(a=\min(\lceil c/g\rceil,1+\lfloor(L-c)/g\rfloor),\ b=\min(\lceil d/g\rceil,1+\lfloor(R-d)/g\rfloor)\). An ordering with all heights in the band and pairwise distinct, including zero, exists if \(|T|\ge H+1\) and
\[
 |T|\ge L+R+\max(4b-1,4a-1-R).
\]
The roles of the two sets can be interchanged.

In particular if both cycles have size \(g\), it suffices that \(n\ge 2H+3\). Indeed \(L+d\le H\) and \(R+c\le H\), by adjoining a disjoint zero-sum set.

**Corollary.** Suppose that the only possible sizes are \(g,2g\). Then \(n\ge4g+3\) suffices with no further condition. If some shortest zero-sum set has a zero-sum-free complement, use SeparatedSizes.md. Otherwise deleting a shortest set leaves a zero-sum set, necessarily of size \(g\) by adjoining the first one. Deleting both leaves a zero-sum-free set, as three disjoint nonempty zero-sum sets would give size at least \(3g\).

More generally, suppose there is no collection of three pairwise disjoint nonempty zero-sum subsets. If a shortest set has a zero-sum-free complement use SeparatedSizes.md. Otherwise take \(d=g\) and \(C\) shortest in the complement of \(D\). The theorem then applies whenever \(n\ge 2H+\max(3,4\lceil c/g\rceil-1-g)\), because \(R\ge g\).

For \(g\ge4\) we can simplify the latter sufficient threshold to \(n\ge 2H+3\). Indeed \(b=1\) and \(4a-1\le 3+L-c\le 3+H-c\). Also \(n-c-d-L\ge H-c+3\), which gives both required lower bounds. The same simplification holds for any \(g\) when \(L=c\).

## Orders of the two ends

For a permutation of \(T\), write \(P_i\) for its partial sums including \(P_0=0\). Write \(Q_i=s-P_{|T|-i}\) for the partial sums of the reversed word. Both sets of heights are in the band together since reflection about \(s/2\) preserves it.

At the left let the first step of \(T\) be \(x\). We take some \(u\in C\) of the same sign as \(x\), and replace \(x\) by
\[
  (C\setminus\{u\}\text{ in a bounded order}),\quad x,\quad u.
\]
The first \(c-1\) steps can be ordered from zero to \(-u\) by taking a positive step at height at most \(s\), a negative one above \(s\), and proceeding monotonically to the endpoint if one sign runs out. This rule always stays in the band. The last three heights are \(-u,x-u,x\), all in the band since \(|x|\le m\) and \(u\) has the same sign. We fix one such choice and order for each sign before deciding \(x\). Write \(A_1,\ldots,A_c\) for these new proper heights, so \(A_c=x-u\).

There are no repeated heights in this part including its ends. Every nonempty zero-sum set in \(C\cup T\) has size at least \(c\). Each interval of length \(c\) has sum \(x\) minus a label of \(C\), which is nonzero. At length \(c+1\) the sum is \(x\).

Perform the corresponding operation in reverse at the right with \(D\), using the first step of the reversed \(T\). In the original height coordinates its vertices are the reflections of those constructed in reverse.

## The restrictions on the order of T

For every \(2\le i\le L\), require
\[
 P_i\ne A_j\qquad\text{if }1\le j\le c
 \quad\text{and }c+i-j\text{ is a possible zero-sum size in }C\cup T.
\]
For fixed \(i\) there are at most \(a\) tests by spacing, since the tested sizes lie in \([c,L]\) and range over at most \(c\) consecutive integers. The right end has the reflected requirements on \(Q_i\) for \(2\le i\le R\), with at most \(b\) tests per rank.

Indeed any interval using labels of both \(C\) and \(D\) contains all entries of \(T\) except possibly the first and last, hence has length at least \(|T|\). This exceeds \(H\) by hypothesis. An interval using neither contains only labels of \(T\). An interval using \(C\) but no \(D\) has length at most \(L\) if its sum is zero. The heights after the left replacement are \(P_i\) at positions \(c+i\), through \(i=|T|-1\). The comparison to zero is automatic by the zero-sum-free property of \(T\). Thus all remaining comparisons with the left part are as stated. The right end works by reflection.

## Capacity for greedily building part of T

At any stage of ordering unused steps toward an endpoint in the band, a step fits if it stays in the band. Write \(N\) for the number still available. At least one sign fits in its entirety because the positive and negative step bounds add to the width of the band. We use the following observation, with the same proof as in the capacity argument of Lengths.md.

If at least \(\lceil N/2\rceil\) steps fit now, a fitting first step either leaves at least \(\lceil(N-1)/2\rceil\) fitting steps, or it can be followed by a **fixed** step \(w\), independent of which first choice required it, that fits and restores the bound for the new count.

To prove this, suppose the counts of the two signs are \(p\ge q\ge1\), breaking a tie by designating a sign having some fitting move as the smaller sign. Take \(w\) of largest absolute value in this smaller sign. Whenever it fits, taking it leaves at least \(p\) steps fitting. In fact if \(d_0\) is the room in the other direction and \(B=|w|\), the total mass of the \(p\) labels is at most \(d_0+qB\) by the destination constraint. At most \(q-1\) can exceed \(d_0+B\). After taking \(w\), if any of those \(p\) steps do not fit, the \(q-1\) remaining steps of the designated sign all fit, as needed.

After a first step that gives too few fitting choices, the counts must be unequal and the less numerous sign fits completely. Neither sign is empty, since a single remaining sign would fit completely by the destination constraint. If the counts were unequal initially this smaller sign has not changed. If initially tied, no step of the untouched sign now fits, since one together with the other \(p-1\) would suffice. Its room only grew, so no such step fit initially either. Thus the designated sign is still the smaller one in this case too. Its largest step could not have been taken first by the preceding paragraph. This proves the observation. If one initial sign was absent all remaining steps fit.

## The two greedy segments

Order the first \(L\) steps of \(T\) forward, aiming for \(s\). At the beginning at least half fit. Only negative magnitudes above \(m\) can fail, and there are at most as many as the positives by the total mass. Take turns of one step, adding the fixed second step above only if needed to restore the capacity bound for another turn. At a turn other than the first, at most \(a\) fitting first candidates violate the tests at the next rank. At most \(a\) more violate the tests at the following rank when forced to take \(w\), since this second height is the old one plus the first choice plus \(w\).

For the first turn, there is no test at the first rank. For each sign the second rank has at most \(a\) tests. All the forbidden \(A_j\) are fixed once the sign is fixed, except \(A_c=x-u\). This last test could apply only if 2 is a possible zero-sum size in \(C\cup T\), forcing \(c=2\). In this case \(-u\) is in \(C\), so \(x+w\ne x-u\) automatically. At most \(2a\) candidates are excluded in total even on the first turn.

When two or more ranks of this segment remain, \(N\ge4a+1\), and the capacity is at least \(2a+1\). For the last single rank we need only \(a+1\) fitting steps and have at least \(2a\). Stop without taking any further step.

Now order the last \(R\) steps of \(T\) from the other end in the reflected coordinates, with endpoint \(s-P_L\) in the band. At the new start zero the sum of the remaining steps is at least \(-m\), so again at most as many negative magnitudes exceed \(m\) as there are positives. Otherwise the sum would be strictly below \(-m\). This restores the initial capacity bound without needing any alternation of the two ends. Apply the same argument with \(b\) in place of \(a\), then fill the middle using the elementary bounded sign rule. This constructs all required vertices.

The proof leaves open the regime where the zero-sum-free remainder is too short and the case of more than two disjoint zero-sum sets.
