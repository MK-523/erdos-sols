# A three-block obstruction with arbitrary order in the first block

Suppose an enumeration alternates finite blocks on the two sides of the cut between $-1$ and $0$. Each block covers every unused point on its side of magnitude at most five times the previous maximum magnitude. Fix any residue class $U$ modulo $q>0$. Suppose $U$ is empty before block $B_i$, and $B_i$ contains exactly the first $n$ representatives of $U$ on its side, counted from the cut.

**Theorem.** The three successive blocks $B_i,B_{i+1},B_{i+2}$ contain an ordered four-term arithmetic progression in either of the following cases.

1. $n\ge5$, and each of the two later blocks places one of the two subclasses of $U$ modulo $2q$ before the other. Their choices may differ.
2. $n\ge9$, and neither later block contains an ordered three-term arithmetic progression in $U$. In fact only five step sizes in two short windows need to be checked.

The first block can be ordered **arbitrarily** in both cases. The second assertion makes no binary ordering assumption anywhere.

## Normalizing the windows

Let $x_0$ be the nearest representative on the first side. Write the points as $x_0+\sigma qz$, where $\sigma=1$ on the nonnegative side and $-1$ on the negative side. The coordinate $z$ increases outward from the cut on the first side. We have $|x_0|\le q$, and the maximum magnitude through $B_i$ is at least $(n-1)q$.

In these coordinates the first block contains $A=[0,n-1]$. The next block contains $[-5(n-1),-1]$ since these are new points on the other side. Its maximum magnitude reaches at least $5(n-1)q$ by coverage of all integers on its side, including previously used points. The third block thus contains $[n,25(n-1)-1]$. Denote the occurrence rank at coordinate $z$ by $t(z)$.

## Two parity splits suffice

Use $B=[-n-5,-1]$ and $C=[n,2n+5]$ in the two later blocks. Each prefers one parity of $z$.

If both prefer $i\in\{0,1\}$, take $b=-1-i$ and $s=n+3-(n\bmod 2)$. The step is odd. The progression $b-s,b,b+s,b+2s$ has its first pair in $B$ and second in $C$. In each pair the first term has parity $i$, so the progression is ordered.

Otherwise write $j$ for the parity preferred by $C$. Choose the odd step
$$s=2\left\lfloor\frac{n+1}{4}\right\rfloor+1,$$
so $n\le2s\le n+3$. Both $j$ and $j+s$ belong to $A$. Whichever occurs first, there is an ordered continuation.

* If $j+s$ precedes $j$, continue with $j-s,j-2s$ in $B$.
* If $j$ precedes $j+s$, continue with $j+2s,j+3s$ in $C$.

The first continuation starts in the parity preferred by $B$, the second in that preferred by $C$. The rank comparison of this single pair in $A$ is the only information used about its order.

## Removing the parity assumption

Set $k=\lceil n/6\rceil$. For $n\ge9$, we have $4k<n\le6k$. Restrict to coordinates $z=kw$ and use the following windows in $w$.

| Block | Window |
| --- | --- |
| First | $0,\ldots,4$ |
| Second | $-20,\ldots,-1$ |
| Third | $6,\ldots,26$ |

The estimates $20k\le5(n-1)$ and $26k+1\le25(n-1)$ put these windows in the indicated blocks. Only the last two windows have internal requirements. In each we forbid ordered triples in both directions with absolute step in $\{1,2,3,6,9\}$ in $w$ coordinates, or equivalently $qk$ times those steps in the original enumeration.

**Seven-point lemma.** On a seven-point progression let $r_0,\ldots,r_6$ be the distinct ranks. Suppose no triple with index step $1,2$ or $3$ is monotone. Then
$$r_0<r_1\quad\Longleftrightarrow\quad r_0<r_3.$$

To see this, suppose $r_0<r_1$ and $r_3<r_0$. Avoiding monotone triples of step one forces
$$r_1>r_2<r_3>r_4.$$
The triple $0,3,6$ forces $r_3<r_6$. Since $r_2<r_3<r_0$, the triple $0,2,4$ forces $r_2<r_4$. But now $r_2<r_4<r_3<r_6$ makes $2,4,6$ monotone. Reversing ranks proves the other implication.

Apply this lemma first at unit spacing and then at spacing three. In each later window write the ranks starting at its near end, moving away from the cut. These lists are $u(x)=t(k(-1-x))$ and $v(x)=t(k(6+x))$. For $x=0,1,2$, the comparisons of $x$ with $x+1$ and $x+3$ agree. They also agree with that of $x$ with $x+9$ whenever $x+18$ lies in the list. Consecutive comparisons alternate by triple avoidance. Thus on these tested pairs each list behaves as if it preferred one parity of **local** index $x$. The second window reverses the parity of $w$, while the third preserves it.

Let $j$ be the local parity preferred by $v$.

* If $u$ also prefers $j$, the two windows prefer opposite parities of $w$. Use the first-block pair $j,j+3$. In one order it continues to $j+6,j+9$ in the third window. In the reverse order it continues to $j-3,j-6$ in the second window, whose local indices are $2-j,5-j$.
* If $u$ prefers $1-j$, use the ordered progression $-10-j,-1-j,8-j,17-j$ of step nine. The local indices in $u$ are $j+9,j$, and those in $v$ are $2-j,11-j$.

This proves the second assertion. A possible repair by interleaving parity classes must therefore permit an ordered triple in at least one of these small windows.

## Consequences for the explicit constructions

At a sufficiently large stage of either [explicit construction](Explicit.md) or the [aligned variant](Direction.md), $2M<Q\le4M$. Use $q=2Q$, so at least $2Q-2M-1$ residues modulo $q$ are empty before this block. All but a bounded number of the ranks modulo $Q$ have cutoff greater than $9q$, by geometric growth of the cutoffs and $q\le8M$. Each exceptional rank rules out only two residues modulo $q$. Thus some empty residue receives an initial interval of at least nine points on the current side.

Consequently there are infinitely many ordered four-term progressions for any reordering retaining these supports and avoiding ordered triples within every block. Even if triple avoidance is abandoned, changing only the order at a residue's first appearance cannot work when both later blocks still separate its two children. The theorem leaves open constructions that allow suitable ordered triples, omit required points, or change the coverage rule.

## Verification

Run `lean ThreeBlocks.lean` with Lean 4.33.1. [ThreeBlocks.lean](ThreeBlocks.lean) checks the two normalized obstructions (`arbitrary_first` and `nonbinary`), the seven-point argument, the stride estimates and affine transport of a witness. It also checks the original three-binary-block argument. The application of the coverage hypotheses and the count of empty residues are given above.
