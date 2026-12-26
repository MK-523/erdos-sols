# A linear bound in the largest zero-sum subset size

Let $m,s$ be positive integers and $U$ a set of $n$ distinct nonzero integers in $[-m-s,m]$ with sum $s$. Let
$$
 H=\max\{|Z|: Z\subseteq U,\ \sum Z=0\},
$$
where the empty set is allowed.

**Theorem.** If $n\ge200H$, the elements of $U$ have a permutation whose partial sums including zero are distinct and lie in $[-m,m+s]$.

There is no spacing assumption on zero-sum sizes. No sublinear bound on the number of such sizes is required. The constant 200 is a convenient sufficient value.

## 1. Localizing possible collisions

Translate heights up by $m$, giving the band $[0,W]$ with $M=m+s$, $W=m+M$, start $m$ and destination $M$. At any height at most $M$, all positives fit. Above $M$, all negatives fit. This gives a bounded path between any prescribed legal endpoints when the available steps sum to the required displacement. If the desired sign is exhausted, proceed monotonically to the endpoint. To traverse a word backwards, reflect the heights by $z\mapsto W-z$ and use the same signed labels in reverse order.

Choose a zero-sum set of largest size and partition it into inclusion-minimal nonempty zero-sum sets $C_1,\ldots,C_r$, of sizes $q_i$. Thus $\sum_i q_i=H$. The remaining labels $T$ contain no nonempty zero-sum subset. When $H=0$ the bounded sign rule is enough. Otherwise all $q_i\ge2$.

Assign disjoint consecutive windows of $199q_i$ labels in an initial bounded ordering of $T$, one window per $C_i$ in order. The size hypothesis leaves enough labels. Place any surplus after the windows. We will reorder each window and insert $C_i$ within it while keeping its two boundary heights fixed. A single block in that window will contain all of $C_i$ and one or two $T$ labels. On both sides of this block there will be at least $q_i$ steps of $T$ in the window.

A zero interval cannot use labels from two different cycles. Indeed, let $C_i,C_j$ be the first and last cycles it meets, $i<j$. Delete the wholly included intervening cycles. The resulting zero-sum set contains nonempty portions of $C_i,C_j$ and at least $q_i+q_j$ labels from $T$ by the spacing. Adjoining every cycle except $C_i,C_j$ produces a zero-sum set larger than $H$.

A zero interval meeting just one cycle $C_i$ has size at most $q_i$ by the same adjoining argument. An interval meeting none is impossible by the choice of $T$. So it suffices to make every inserted block simple and keep its proper internal vertices distinct from the first $q_i$ vertices reached by moving outwards on each side. The block endpoints cause no problem. Any interval between vertices outside block interiors, including endpoints, consists of complete cycles and a nonempty set of $T$ labels, since each block includes a $T$ label.

## 2. Finding room within a window

Fix a window and abbreviate $C=C_i$, $q=q_i$, $K=8q$. Choose $u\in C$ of smallest magnitude and put $a=|u|$. Because $C$ has a positive label, $a\le m<W/2$. For every $p$ with $p,p-u$ in the band fix a bounded word $P(p)$ on $C\setminus\{u\}$ from $p$ to $p-u$ by the sign rule. Its $q$ vertices, including the start, are distinct by minimality of $C$.

Build the initial order of $T$ by the bounded sign rule. In each window, handle the two signs separately as follows.

* At the first $K$ occurrences of a sign take its smallest available magnitude.
* Thereafter take the largest available magnitude of the required sign passing the following test. If none passes, take any available label of the sign.

For candidate $x$, exclude $|x|=a$. Let $y$ be the immediately preceding step and $p$ its starting height. When $p-u$ is legal also exclude the choices for which any of
$$
 p-u+x,\qquad p-u+x+y,\qquad p+x+y
$$
belongs to the vertex set of $P(p)$. At most $3q+1$ candidates of the required sign are excluded.

Call a step good if its occurrence number within its sign in this window exceeds $K$ and at least $K+3q+1$ later steps of its sign occur in the window. Each good step passed the test. It has at least $K$ smaller labels in magnitude of the same sign earlier in its window by the initial choices. It also has at least $K$ such labels later, since every later larger available label of that sign must have failed its test at selection time.

At most $4K+6q+2\le39q$ steps are not good. If there were no five consecutive good steps the window would have length at most $5(39q)+4<199q$. Choose a run of five. At each of the four cuts bounding its middle three edges, at least $K$ labels of this window on the left fit backwards, and at least $K$ on the right fit forwards. This follows by taking the smaller same-sign labels of the preceding and following good steps respectively.

## 3. Inserting the cycle

### A single edge

Suppose there is a middle edge from $p$ to $p+x$ whose endpoints both stay legal on translation by $-u$. Choose $x'$ from the $K$ smaller same-sign labels later in this window. Replace the edge by
$$
 P(p),\quad x',\quad u.
$$
Its last two vertices $p+x'-u,p+x'$ lie in the band by interpolation. Each varies injectively with $x'$, so at most $2q$ choices collide with $P(p)$, and the two vertices are distinct. Choose a successful $x'$. Put the old $x$ into the right-hand pool in place of $x'$. This exactly compensates for the change of endpoint, preserving the required total displacement in the window.

At both $p$ and $p+x$, the unused right-hand pool still has at least $K-2$ fitting labels, since we have removed at most $x,x'$ from the common candidates. At every intermediate height it has at least $(K-2)/2=4q-1$ fitting labels. Indeed, if each sign has that many, one entire sign fits. Otherwise the more numerous sign has at least that many fitting at both endpoints, and hence throughout by monotonicity of the room for that sign. The left pool is unchanged.

If the endpoints both stay legal on translation by $+u$, apply the same construction in reverse reflected coordinates, using the earlier smaller labels. The terminal height is then fixed and the same capacity bound holds on the left. The reversed ordering of the cycle may use a new bounded word on $C\setminus\{u\}$. The test on consecutive steps in Section 2 is only needed below.

### Two crossing edges

Otherwise each of the three edges has one endpoint below $a$ and one above $W-a$. The four vertices alternate between the two regions. There is a trough and a peak. If $u=a>0$, take the trough, writing
$$
 p\ \xrightarrow{y=-b}\ z\ \xrightarrow{x}\ v,\qquad
 z<a,\quad p,v>W-a,\quad b,x>0.
$$
Use those same two labels in the opposite order in the block
$$
 P(p),\quad x,\quad y,\quad u.
$$
The three new vertices are $p-a+x,v-a,v$. All fit, since $p,v>a$ and
$$
 p+x=z+b+x\le z+W<W+a.
$$
They avoid $P(p)$ by the test passed by $x$. They are mutually distinct, since $b>0$, $a>0$ and $b\ne a$ by the test passed by $y$. Both outside endpoints and pools are unchanged.

For $u<0$ use the peak and reflect the entire picture by $v\mapsto W-v$, negating all labels without reversing the word. The opposite-sign bounds still add to $W$ and $a$ is at most both bounds. Reflect the previously fixed $P(p)$ as well. The three landing tests become exactly those imposed on the original labels.

In every case each side of the block has at least $K$ labels in the window and at least $4q-1$ of them fit in the direction leading away from the block. The number of labels on each side is unchanged from the cuts used in the initial ordering.

## 4. Protecting the two sides

Build each side separately from its block endpoint towards the fixed window boundary, using reverse reflected coordinates for the left. At the first $q$ ranks exclude the at most $q+1$ proper internal vertices of the block, reflected when appropriate. No other exclusions are needed by Section 1.

We recall the capacity argument from Section 2 of [Lengths.md](../Lengths/Lengths.md). The part we use does not assume that half the labels fit initially. For $N$ available steps leading to a legal destination, after a fitting first move either at least $\lceil(N-1)/2\rceil$ steps fit, or a **fixed** second step independent of the first candidate fits and restores the half-count bound.

Indeed, if both signs remain initially, take the largest magnitude $b$ of the less numerous sign, breaking a tie by designating a sign having some fitting move. With sign counts $P\ge Q$ and room $d$ for the more numerous sign, its mass is at most $d+Qb$ by the legal destination. Thus at most $Q-1$ magnitudes exceed $d+b$. When the designated step fits, taking it leaves at least $P$ fitting steps. If any opposite step fails to fit afterwards, all $Q-1$ remaining steps of its own sign fit, which compensates for the losses.

If a first move leaves fewer than half fitting, the two new sign counts must be unequal, and the smaller sign must fit in full. This sign is nonempty, since a single remaining sign would fit in full by the destination. It is the designated sign. For initially unequal counts one move cannot reverse their strict order. For initially equal counts the untouched sign can have no fitting label after the move, since one such label together with the whole other sign would suffice. Its room only increased, so it had no fitting move initially either. The first move cannot have been the designated largest step by the preceding paragraph. Thus that fixed step remains available and restores the bound as claimed. The case of a single initial sign is immediate.

At each turn take one step, adding the fixed second one only if another protected rank remains and the first move failed to leave half fitting. At most $2(q+1)$ first candidates are excluded, since each possible new height is an injective function of the first step. Initially $4q-1>2(q+1)$ labels fit. At every subsequent turn with a protected rank still to fill there are at least $8q-(q-1)=7q+1$ labels left and at least half fit. This suffices since $q\ge2$.

Complete each side to its prescribed boundary by the bounded sign rule. The repaired windows and any surplus labels now concatenate to the required simple path by Section 1.

This proof concerns inputs whose largest zero-sum subset is sufficiently small. It leaves open cases where that subset can contain most of the given labels.

