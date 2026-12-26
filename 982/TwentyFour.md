# Eleven distances at order 24

**Proposed proposition.** In every strictly convex planar 24-gon some vertex sees at least eleven distinct positive distances. The conjecture asks for twelve. The general estimate alone gives ten.

We combine the [integer count](Orders.md) with one more restriction on the ordering of distances. This note justifies the additional test in [checkOrders.py](checkOrders.py) at order 24. It calls a separate [rank enumeration](checkRanks.cjs), using Node.js with no external packages. The geometric reductions are written arguments.

## 1. Adjacent rows

Assume the maximum pinned count is at most ten. Fix one of the three supports. Its near path has two arms of lengths $t,s$ and $B=23-t-s$ outside targets. Suppose the outside distances in a near row take exactly $a$ values. Rank the distances from smallest to largest, starting at one, using the same rank for a tie. Call $a$ the width. If the multiplicities are $d_1,\ldots,d_a$, this row charges $\sum_i\binom{d_i}2$ bisectors. Its minimum charge is

$$
 C(B,a)=\sum_{j\ge1}(B-ja)_+ .
$$

An open edge between rows of widths $a,c$ charges all strict order reversals. Its baseline is $E(B,a,c)=(B+1-a-c)_+$.

Order the near rows along the polygon and then the outside targets in the same direction, so every near row precedes every target. For two rows $p,p'$ and two targets $i,j$ occurring as $p,p',i,j$, strict convexity gives

$$
 d(p,i)-d(p,j)>d(p',i)-d(p',j).
$$

Indeed the two diagonals have greater total length than the other opposite pair by strict triangle inequalities at their intersection. Thus for targets $i$ before $j$, the comparison signs across the rows have the form of a run of positive signs, at most one zero and a run of negative signs, with either run possibly empty. For the other target order reverse all signs. In particular a pair cannot be tied in two rows.

We can test any consecutive chain with its widths set to their specified upper bounds. To see the necessary implication, split a tied group at any row into two nonempty groups in order of the outside targets or in reverse order. Each newly separated pair had a zero at this row, so placing either sign there preserves the comparison rule. Relations with the other ranks do not change. Each removed tie creates at most one strict reversal on the neighboring edges taken together. Hence the total charge on the chain does not increase. Repeat until all its widths equal their upper bounds. This construction is used solely to obtain necessary combinatorial tests. It need not preserve any additional length relations. All width bounds in the chains below are at most $B$.

## 2. Enumerating rank matrices

For two consecutive rows form a matrix with $a$ rows and $c$ columns, placing a one at the pair of ranks of each target. Its $B$ occupied cells are distinct, and every matrix row and column is occupied. The two marginal degree vectors give the exact tie charges. The edge charge is the number of pairs of cells $(i,j),(k,l)$ with $i<k$ and $j>l$. These are precisely the pairs of targets with reversed strict order. Removing one cell per inversion leaves a chain in the coordinatewise order, of size at most $a+c-1$. This also proves the baseline $E$.

Define excess as the sum of the vertex and edge charges above their respective baselines, always using the specified width bounds. For a chain with these widths, every individual excess is nonnegative. The enumerator visits successive matrix rows, choosing every possible nonempty subset of columns. It discards a partial choice only using the following necessary tests.

* There must be enough cells left to fill the remaining rows and hit every missing column, with at most $c$ cells per remaining row.
* For $m$ remaining rows and $L$ remaining cells, their tie cost is at least $C(L,m)$ if $m>0$. Column charges already incurred cannot decrease, and the final column charge is at least $C(B,c)$.
* Every unoccupied column $j$ needs a later cell. Each existing cell in a column strictly greater than $j$ forces an inversion with that future cell. Sum over missing columns and use the larger of this bound including incurred inversions and the original edge baseline.

When extending a chain, require the multiplicities in the shared row to agree. Within each shared tie, the preceding row had distinct ranks and the following row must reverse their order. Hence there is just one way to match the labels within the tie. The first matrix names targets by its cells, which is sufficient up to relabeling. The same rule applies in the reverse direction for prepending a row.

Test each pair of labels for the comparison rule in §1. Each change in sign forces one of the two possible orders of these labels among the outside targets. Reject inconsistent sign changes and reject cycles of the resulting precedence relations. Each shared vertex charge is counted once when adding up the excesses. The checker uses bit masks only for matrices and target sets of size at most fifteen.

## 3. A support of arm length five

Take $t\ge s$. Both arms have length at most nine. The center has width at most $10-t$, and row $i$ on the arm of length $t$ has width at most $10-t+i$. Use the corresponding formula on the other arm. Substitute these baselines in (1) of [the integer proof](Orders.md). Of the possibilities with $t\ge5$, only $(5,3),(5,4),(5,5)$ can have nonnegative slack. Direct substitution and the rank enumeration give the following results.

| Arms | Outside targets | Slack | Consecutive widths tested | Chains within slack |
| --- | ---: | ---: | --- | ---: |
| $(5,3)$ | 15 | 1 | $5,6$ | 0 |
| $(5,5)$ | 13 | 1 | $5,6,7,8$ on either arm | 28 per arm |
| $(5,4)$ | 14 | 3 | $8,7,5,6,7,8$ | 2 |

Here slack is what remains from the full budget after all baseline charges, including the outside observers. Thus every subchain has excess at most that slack. For $(5,4)$ we start at the center with widths $5,6,7,8$, then prepend 7 and 8 on the other side. The numbers of surviving chains after these three stages are $20,6,2$. The matrix cutoff for every step is the full slack.

* For $(5,3)$ the first matrix is already impossible.
* For $(5,5)$ refine the entire near path at once. Each of the 28 chains has excess at least one even **excluding** its central vertex charge. Therefore the two arms together cost at least two excess units. The total slack is only one.
* For $(5,4)$ both surviving chains use the full three units of excess. Their vertex excess vectors are $(0,1,0,1,1,0)$, and all edge excesses are zero. Thus in the refined path no excess is available outside the chain or for any additional outside-observer charge.

There is a subtle point in the last case. To use a surcharge of three together with the other tests, we need to know that no actual width can be below its baseline upper bound. Suppose one is. Begin the refinement by splitting a tied class at that row so as to create a strict reversal on a chosen adjacent near edge. This is possible because the neighbor strictly orders every pair in the tie. The old number of inversions on the edge was already at least the baseline for the width bounds. All later refinements preserve strict comparisons. The fully refined path would therefore have positive edge excess. This is impossible since all three units of available excess are used by vertex charges in the six-row chain.

Consequently an increase in any protected count above its baseline is impossible in this profile. If the assignment calculation forces such an increase, that too is impossible. Thus we can reject $(5,3),(5,5)$ and add three to (1) for $(5,4)$ or its reflection, keeping every other test. This charges each excess only once.

## 4. Completing the calculation

With these restrictions, [checkOrders.py](checkOrders.py) applies the three-contact enumeration and the outside suffix tests as in [Orders.md](Orders.md). No tuple survives when $n=24$ and $K=10$. Hence the largest pinned count is at least eleven. The rank calculation is a finite necessary-condition test. The reduction from planar geometry is a written proof. Neither it nor the full 24-vertex result is formalized in Lean.

## 5. Extension to a restricted class at order 26

For a 26-gon assume the maximum pinned count is at most eleven. Direct substitution with $B=25-t-s$ and $K=11$ gives exactly the three possible profiles below when $t\ge6$ and $s\le t$.

| Arms | Outside targets | Slack | Consecutive widths tested |
| --- | ---: | ---: | --- |
| $(6,4)$ | 15 | 1 | $5,6$ |
| $(6,6)$ | 13 | 1 | $5,6,7,8$ on either arm |
| $(6,5)$ | 14 | 3 | $8,7,5,6,7,8$ |

For example at $(6,5)$ the central width is $11-6=5$, the widths on the longer arm start at 6 and those on the shorter arm start at 7. The same chain calculations therefore exclude the first two profiles and force the last to use all three units on the indicated vertex charges. As in §3 the original path in that case has the full specified widths.

There is another restriction in the last profile. In each of the two remaining six-row chains, **every** target of minimum rank in the central row has both a predecessor and a successor in the outside order. The final loop in [checkRanks.cjs](checkRanks.cjs) verifies this directly. For each such target $i$ there is a comparison with some $j$ that strictly increases between consecutive rows and another comparison that strictly decreases. The former forces $j$ before $i$, the latter forces the compared target after $i$. Consequently neither end of the outside list has central rank 1.

For each adjacent contact arc the portion after the near arm, through the next contact inclusive, is an initial or terminal piece of the outside list. Its distances from the current contact strictly increase toward the next contact. Only ranks 2 through 5 can occur there, so each such piece has at most four vertices. For adjacent arc lengths $L,M$ and corresponding near arms $t,s$ this says

$$
 L-t\le4,\qquad M-s\le4 .
$$

Now restrict attention to cases with **at least two contact arcs of at least ten edges**. Since the lengths sum to 26 and each is at most eleven, the sorted triples are $(4,11,11),(5,10,11),(6,10,10)$. The order-26 part of [checkOrders.py](checkOrders.py) applies the preceding rank and endpoint restrictions with [the integer tests](Orders.md). No tuple survives in this subcase, giving at least twelve distances there.

This leaves the other five sorted triples $(6,9,11),(7,8,11),(7,9,10),(8,8,10),(8,9,9)$ untreated by this conclusion. The full target at order 26 is thirteen.
