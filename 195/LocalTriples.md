# The exact local gap threshold for ordered triples

Let $H:\mathbb N_0\to\mathbb N$ be nondecreasing with $H(0)\ge1$. In an enumeration of the integers write $t(x)$ for the position of $x$. A triple
$$
a,\qquad a+h,\qquad a+2h,\qquad h>0
$$
is **ordered** if the three ranks strictly increase or strictly decrease. Call it **local** if
$$
h\le H\!\left(\min_{0\le j\le2}|a+jh|\right).
$$

**Theorem.** There exists a one-sided enumeration of all integers with no ordered local triple if and only if
$$
\sum_{m=0}^\infty \frac{1}{H(m)^2}=\infty.
$$
When the series converges, every injective natural-valued rank on the nonnegative integers already has ordered local triples with arbitrarily large smallest term. On the negative ray the corresponding triples occur arbitrarily far from zero.

For example, after rounding up, $H(m)=\sqrt{(m+2)\log(m+2)}$ permits avoidance. Multiplying this function by $(\log(m+2))^\varepsilon$ for any fixed $\varepsilon>0$ forces triples arbitrarily far out. These claims follow by the integral test. In particular there is no fixed constant factor at the square-root scale that forces ordered triples.

This is a **written proof**. The [odd comparison lemma](Padded.md) used below appears as `oddSpan` in [Padded.lean](Padded.lean). The series criterion and the construction are separate from that formalization. The theorem concerns triples. It does not decide whether every enumeration has an ordered four-term progression.

## Binary comparisons

At each residue class modulo a power of two, choose which of its two children comes first. This orders residues modulo every $Q=2^k$ by their first separating node. Write $R_Q(x)$ for the zero-based position of $x\bmod Q$ in that order. On refinement, the descendants of each residue form a consecutive interval. Thus for $Q'$ a larger power of two,
$$
\frac{R_Q(x)}Q \le \frac{R_{Q'}(x)}{Q'} <
\frac{R_Q(x)+1}Q.
$$
In particular $F(x)=\lim_Q R_Q(x)/Q$ exists in $[0,1]$ and lies in the closed interval with the displayed endpoints. Every strict descent in the binary order makes $F$ nonincreasing. We allow ties in $F$.

A nonconstant three-term progression alternates between the two children at the node of modulus $2^{\nu_2(h)}$. The binary comparisons therefore place its middle point before both endpoints or after both.

For the estimates put
$$
I_k=\{m:2^k\le H(m)<2^{k+1}\},\qquad L_k=|I_k|,\qquad k\ge0.
$$
The $I_k$ are consecutive intervals, possibly empty. For unbounded $H$ all are finite, and the series in the theorem converges exactly when $\sum_k L_k/4^k$ converges.

## Convergence forces triples

Suppose the series converges and $t$ is an injective natural-valued rank with no ordered local triple starting at any $a\ge A$ on the nonnegative ray. Then $H$ is unbounded.

We first show that one binary order agrees with every comparison between $x$ and $x+h$ for $x\ge A$ and $1\le h\le H(x)$. For each dyadic $q$, along any residue class modulo $q$ the comparisons of successive points at distance $q$ alternate from the moment $x\ge A$ and $q\le H(x)$. Indeed, the triple starting at each such $x$ with step $q$ has its middle rank a strict extremum. This determines the preferred child in that residue class, consistently throughout the tail.

Now take $q=2^{\nu_2(h)}$. The interval $[x,x+2h]$ contains no ordered triple, since every triple in it has step at most $h$ and starts at a point at least $x$. Restrict it to the progression of spacing $q$ starting at $x$. The odd comparison lemma applied at lag $h/q$ shows that the comparison of $x$ with $x+h$ agrees with its comparison with $x+q$. This proves the claim.

For $x\in I_k$ with $k\ge1$, put $Q=2^{k-1}$. Whenever $R_Q(x)>0$, choose the unique $y$ in
$$
[x+Q,x+2Q)
$$
whose residue has rank $R_Q(x)-1$. The comparison just proved gives $t(y)<t(x)$, because $y-x<2Q\le H(x)$. The normalized binary rank at modulus $Q$ loses exactly $1/Q$. When we move to the modulus for $y$, refinement can only increase its normalized rank.

Since each such step in $I_k$ advances by at least $Q$, any finite iteration makes at most $1+L_k/Q$ steps starting there. Consequently the total possible decrease of normalized rank over all steps starting in bands $k\ge K$ is at most
$$
\sum_{k\ge K}\left(\frac{1}{2^{k-1}}+\frac{L_k}{4^{k-1}}\right).
$$
Choose $K\ge2$ making this less than $1/4$. Start at any sufficiently large $x\ge A$ in the second child of the root with $H(x)\ge2^K$. Its normalized rank is at least $1/2$. At each finite stage it remains above $1/4$, so another step is possible. This would yield an infinite strictly decreasing sequence of natural ranks, a contradiction.

In fact the forced triples can be required to lie in any fixed arithmetic subprogression of the ray. For $x=r+dm$ with $r\ge0$ and $d\ge1$, use the bound $\lfloor H(r+dm)/d\rfloor$ in the index $m$, replacing any initial zeros by ones. The reciprocal-square series still converges since the bound is eventually at least $H(r+dm)/(2d)$. Only sufficiently large indices are needed. In particular the forced steps can be required to be multiples of any given positive integer.

## Divergence permits avoidance

Fix any binary order, for instance with the zero child first at every node. For each pair of distinct integers $x,y$ with
$$
|x-y|\le H(\min(|x|,|y|)),
$$
require the point earlier in the binary order to precede the other. There are no directed cycles, and every point has only finitely many immediate requirements because each neighbor of $x$ lies within distance $H(|x|)$.

We show there is no infinite sequence $x_0,x_1,\ldots$ in which $x_{j+1}$ is required to precede $x_j$. If $H$ is bounded, take a fixed dyadic $Q>\sup H$. Every step strictly decreases $R_Q$, which is impossible. Assume now that $H$ is unbounded. In a hypothetical infinite sequence all points are distinct, so $|x_j|\to\infty$.

Write $a_k=\min\{m:H(m)\ge2^k\}$. Then $I_k=[a_k,a_{k+1})$ in integer coordinates. Take $k$ large enough that $a_k>|x_0|$ and let $j_k$ be the first index with $|x_{j_k}|\ge a_k$. Put $Q=2^{k+1}$. The step entering this range starts below $a_k$, so $|x_{j_k}|<a_k+Q$. Each of the $M_k=j_{k+1}-j_k$ steps from $j_k$ up to $j_{k+1}$ has length less than $Q$, because its start has magnitude below $a_{k+1}$. Hence
$$
M_k\ge L_k/Q-1.
$$
The estimate also holds if the band was skipped.

During this whole segment, each step strictly decreases $R_Q$ because it connects distinct residues modulo $Q$. Using the bounds for $F$ at the two ends gives
$$
F(x_{j_k})-F(x_{j_{k+1}})
\ \ge\ \frac{M_k-1}{Q}
\ \ge\ \frac{L_k}{4^{k+1}}-\frac{2}{2^{k+1}}.
$$
Summing over $k$, the left side telescopes and is at most one, while the right side diverges. This rules out the infinite sequence.

It follows that each integer has only finitely many predecessors even after taking the transitive closure of the requirements. Otherwise one of its finitely many immediate predecessors would itself have infinitely many predecessors, and repeating would give the excluded infinite sequence.

Finally, run through $0,1,-1,2,-2,\ldots$. At each point append its still unlisted predecessors and the point itself if needed, in their binary order. Every append is finite and respects all requirements. This gives a one-sided enumeration of the integers. Both adjacent comparisons of every local triple are among the requirements, so its middle rank is a strict extremum as claimed.
