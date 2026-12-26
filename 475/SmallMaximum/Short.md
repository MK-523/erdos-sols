# Reducing the linear threshold to 28

**Theorem.** In the notation of [Linear.md](Linear.md), $n\ge28H$ suffices for the complete bounded integer path, including distinctness from the initial zero.

Use the same decomposition of a largest zero-sum set into minimal cycles. Put each cycle $C$ of size $q$ into a window of $27q$ steps of the zero-sum-free remainder $T$, using the original bounded sign rule. This is possible because $|T|=n-H\ge27H$. The block inserted in a window again contains $C$ and one or two labels of $T$. The remaining parts of the window will each have at least $4q$ labels. The localization argument in Section 1 of Linear.md therefore still applies. We describe all changes to the construction.

## 1. Smaller pools

Set
$$
 K=2q-2,\qquad F=K+3q+1=5q-1.
$$
For a successful insertion it suffices that on each side at least $K$ of the unused window labels fit outwards from the block.

In fact at distance $d=1,\ldots,q-1$ into one side we only need to exclude the $q-d$ nearest proper block vertices on that side. An interval containing just this cycle's labels and some labels from $T$, and no other cycle, would have to have length at most $q$ to sum to zero. The block endpoints are safe by the zero-sum-free property of $T$. After the protected ranks no further tests are needed.

Apply the fixed second-step rule from Section 4 of Linear.md. The next two ranks at any turn starting at distance $d$ together exclude at most $2(q-d)-1$ candidates, with one test if $d=q-1$. The first turn thus excludes at most $2q-3<K$. At subsequent turns at least half the remaining labels fit and there are at least $4q-d+1$ labels left. This is again enough. Complete each side by the bounded sign rule.

## 2. Test on the initial order

Keep the notation $M=m+s$, $W=m+M$ with heights in $[0,W]$. Take $u\in C$ of least magnitude $a=|u|\le m<W/2$. In addition fix any positive $u_+\in C$ and negative $u_-\in C$. For $w$ among these three labels and $p,p-w$ legal, fix a bounded order $P_w(p)$ of $C\setminus\{w\}$ from $p$ to $p-w$. Its $q$ vertices are distinct by minimality.

As in Linear.md, take the first $K$ steps of each sign in a window by smallest available magnitude. Thereafter take the largest available magnitude of that sign passing this test, or any available one if necessary. For a candidate $x$ of sign $\sigma$, exclude $x=-u_{-\sigma}$. Let $y$ be the preceding step, $p$ its starting height and $w=u_\sigma$. If $p-w$ is legal, exclude choices for which any of
$$
 p-w+x,\qquad p-w+x+y,\qquad p+x+y
$$
is a vertex of $P_w(p)$. At most $3q+1$ choices fail.

A step is good when its occurrence number among steps of its sign in the window exceeds $K$ and it has at least $F$ later steps of that sign there. A good step passed its test and has at least $K$ smaller magnitudes of the same sign on either side in the window, as in the original proof.

## 3. Usable steps

Only consider the central $18q+1$ positions, omitting the first $4q$ and last $F$. Thus choosing one or two consecutive central steps leaves at least $4q$ steps on either side. Call an edge translatable when both its endpoints can be shifted by $-u$ or both by $+u$ inside the band. Other edges cross between the regions below $a$ and above $W-a$.

For a translatable good edge $p\to p+x$, use the single-edge insertion of Linear.md. In the case of translation by $-u$, choose a later smaller step $x'$ of the same sign and use
$$
 P_u(p),\quad x',\quad u.
$$
Of the $2q$ possible equations comparing $p+x'-u$ and $p+x'$ to the vertices of $P_u(p)$, at least three have impossible solutions. Comparing $p+x'-u$ to $p,p-u$ gives $x'=u,0$, respectively, and comparing $p+x'$ to $p$ gives $x'=0$. Thus at most $2q-3<K$ candidates fail. Translation by $+u$ works backwards in reflected coordinates with earlier smaller labels. All displacements and bounds work as in Linear.md.

Here are two ways to ensure the required capacity on a given side of such an edge.

1. At least $K$ labels opposite in sign to the edge lie on that side in the window. There are already $K$ of its own sign there. The exchange preserves the two counts. One entire sign fits.
2. The adjacent edge on that side is also good and has the same sign. On the right, that neighbor and $K$ later smaller labels of the same sign fit from the original terminal height. Reselecting the step moves that height towards its starting height, or leaves it fixed. This can only increase the room for the given sign. We lose at most one of the $K+1$ choices. The left side follows by reverse reflection.

In particular two adjacent good steps of opposite signs suffice if either edge is translatable. On both sides of either edge there are $K$ labels of each sign, using the two sets of smaller labels guaranteed by goodness.

If both edges of that opposite-sign pair cross, take them as $y,x$ and use the two-edge insertion
$$
 P_w(p),\quad x,\quad y,\quad w,\qquad w=u_{\operatorname{sgn}x}.
$$
The outside pools still have $K$ labels of each sign, since the edges have opposite signs. For a trough write $y=-b$, $z=p-b$, $v=z+x$, $\alpha=w>0$. Then $p,v>W-a\ge M\ge\alpha$, and $z<a\le\alpha$. Thus $p-\alpha$ and $v-\alpha$ are legal, and
$$
 0<p-\alpha+x\le z+W-\alpha<W.
$$
The three new landings $p-\alpha+x,v-\alpha,v$ avoid the fixed initial path by the test on $x$. They are distinct because $y$ passed the test $y\ne-u_+$. A peak follows by reflecting and negating, using $\alpha=|u_-|\le M$ in the reflected calculation. The bound $b+x\le W$ used in the trough estimate holds in either orientation because the two sign bounds add to $W$.

## 4. Why the center always works

In the whole window at most $2(K+F)$ positions are bad, meaning not good. The first $K$ positions and last $F$ positions are all bad. The center therefore has at most $B=K+F$ bad positions.

Suppose no usable configuration occurs. Every maximal consecutive run of good positions in the center has a constant sign by the opposite-sign case in Section 3. For such a run let $I_L$ be 1 if there are fewer than $K$ steps of the other sign earlier in the **window**, and 0 otherwise. Define $I_R$ similarly for later steps.

The run has length at most $1+I_L+I_R$. To see this, discard its first edge if $I_L=1$ and its last if $I_R=1$. Each remaining edge has on each side either a same-sign good neighbor in the original run or at least $K$ opposite steps. Thus each remaining edge must cross, or we could use its single-edge insertion. Two consecutive steps of the same sign cannot both cross, proving the bound.

Over all the runs, $\sum I_L\le K$. Indeed all runs with $I_L=1$ have the same sign, because the first good step of any such run has already seen $K$ steps of that sign. A later run of the opposite sign cannot be deficient on the left. Between any two runs of the same sign there is at least one step of the opposite sign, since the good occurrences of a given sign are consecutive within the subsequence of that sign. Thus their opposite-sign prefix counts are distinct integers in $[0,K-1]$. Likewise $\sum I_R\le K$ by reading from the right, since a good step has at least $F\ge K$ steps of its sign later in the window.

There are at most $B+1$ good runs in the center. Its length is consequently at most
$$
 B+(B+1)+2K=18q-9,
$$
contradicting its length $18q+1$. This proves the existence of an insertion with adequate capacity. Section 1 now completes the construction in every window.

