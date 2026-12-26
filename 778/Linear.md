# A linear lower bound on changes of pairing in Erdős's clique game

Alice and Bob alternately color an edge of the complete graph on $n$ vertices, Alice red and Bob blue. Alice starts. She wins exactly when her final largest red clique is larger than Bob's final largest blue clique. Consider strategies in which Bob initially declares a pairing of all free edges except at most one, before Alice moves. Alice knows the pairing. After each pairing reply the played pair is removed. The rest of the pairing stays fixed until Bob responds to a paired edge with something other than its mate. Such a **departure** lets Bob declare any new pairing. A reply to the possible unpaired edge may also reset the pairing, but we do not count it as a departure.

**Theorem.** There is an absolute constant $b>0$ such that for all sufficiently large $n$, Alice has a strategy guaranteeing either a win or at least $\lfloor bn\rfloor$ departures on a single play. Thus any strategy guaranteeing Bob at least a tie in the declared pairing model must allow $\Omega(n)$ departures.

The main observation is that if the pairing behaves like a vertex involution, it needs many already blue edges joining transposed vertices. Nearly every previously red edge also needs a separate blue image. The two demands together exceed Bob's budget. To make this reasoning valid in the presence of previously colored edges we use a random extension of a triangle and a potential that protects Alice after interrupted attacks. A second potential keeps the colored edges sufficiently spread out.

## 1. Parameters and defensive moves

All estimates below hold for sufficiently large $n$, uniformly over the histories considered. Put

$$
L=\log_2 n,\qquad k=\lceil4096L\rceil,\qquad
\delta=2^{-300000},\qquad b=\delta^6 .
$$

These constants are chosen for asymptotic estimates. We will play up to $m=\lfloor bn\rfloor$ cycles. A round consists of one move by Alice and Bob's reply. A cycle consists of one defensive round, an attack lasting at most $\binom k2$ rounds, and a cleanup round.

For a vertex set $T$, let $E(T)$ denote all edges spanned by $T$. Our targets are sets $T$ of $k$ vertices. A target is live if $E(T)$ contains no red edge. Give a live target weight $2^{-f/6}$ where $f$ is its number of free edges. Give other targets weight zero. Write $\Phi$ for the sum of the weights. A blue clique on $k$ vertices contributes one.

For her defensive move Alice claims a free edge maximizing the sum of the weights at targets containing that edge. If this maximum is $M_0$, her move removes weight $M_0$. In the absence of other blue moves this pays for up to six arbitrary blue moves. In fact each blue move multiplies the weights at its edge by $a=2^{1/6}$. On the $i$th move its gain is at most $(a-1)a^{i-1}M_0$, as the edge was initially free. The sum of these six bounds is $M_0$. Additional red moves only kill targets. In particular if Alice reaches her turn with $\Phi<1$ she can keep it below one for the rest of play by using the defensive rule on every turn.

## 2. The board at the start of an attack

Write $V$ for the vertex set of the board. Consider the position after the defensive move and Bob's reply in any of the first $m$ cycles. Write $R,B$ for the red and blue edge sets and $F$ for the current pairing, a fixed-point-free involution on the paired edges. We have $|R|=|B|\le bnk^2$, since a cycle uses at most $\binom k2+2\le k^2$ rounds. The attack will use a seed triangle and $k-3$ additional vertices.

Maintain two subgraphs $R_0\subseteq R$ and $B_0\subseteq B$, initially empty. Include in $R_0$ the red attack edges other than the three seed edges. Include in $B_0$ the prescribed replies to these moves, excluding any departure. Thus at most five red moves per cycle and six blue moves per cycle are omitted. Write $r(x)$ and $d(x)$ for the degrees in $R_0$ and $B_0$ respectively. The second potential is

$$
M=\sum_x (r(x)^2+d(x)^2).
$$

At the start of an attack we will have $M\le n^{4/3}$. We verify this inductively in Section 7. Thus each of $R,B$ has maximum degree at most $6bn+n^{2/3}\le 7bn$, including the omitted moves.

We want to avoid choosing seed vertices that would concentrate many more edges at vertices of large degree. Define

$$
g(x)=\frac{1}{2n}\sum_{\substack{e\ni x\\ e\text{ paired}}}\ \sum_{y\in F(e)} d(y),
\qquad
D_0=128(M/n+k^4).
$$

Here we regard $F(e)$ as the set of its two endpoints. The matrix taking $d$ to $g$ has nonnegative entries and all row and column sums at most one. For rows this follows from the at most $n-1$ edges at $x$. For columns, at most $n-1$ paired edges have mates meeting $y$, and each contributes twice, once at each endpoint. By Cauchy–Schwarz in each row and summation over columns, $\sum_x g(x)^2\le\sum_y d(y)^2$.

Let $\Phi_1$ be the potential just before the attack, and $w_1(T)$ the target weights there. Put $q(T)=w_1(T)/\Phi_1$ if $\Phi_1>0$ and $q(T)=0$ otherwise. For a target $T$ let $P_T$ be the graph consisting of the paired edges whose mates belong to $E(T)$. It has at most $\binom k2$ edges. Define

$$
s(x)=\sum_T q(T)\deg_{P_T}(x).
$$

The sum of $s(x)$ over all vertices is at most $k^2$. Let $U$ be the vertices with $s(x)\le1$, $r(x)\le D_0$ and $g(x)\le D_0$, omitting also both endpoints of any unpaired edge. Then

$$
|V\setminus U|\le k^2+2+M/D_0^2=o(n),
$$

since $M/(M/n+k^4)^2\le n/(4k^4)$. The small complement matters for two reasons. Almost all vertices are available for the triangle argument, and few red edges meet the excluded vertices. More precisely, for every $Q$ with $|Q|\le 2|V\setminus U|$ we have

$$
|\{e\in R:e\cap Q\ne\varnothing\}|
\le5bn+\sqrt{|Q|M}
\le5bn+\sqrt{2}\,M/D_0+O(kn^{2/3})<n/8.
$$

The first inequality counts the omitted red moves separately and applies Cauchy–Schwarz to the other red degrees.

For each vertex $y$, let $G_y$ consist of all paired edges whose mate is incident with $y$. It has at most $n-1$ edges. Define a set of labels for each vertex by

$$
\Lambda(x)=\{y:\deg_{G_y}(x)>\delta n\}.
$$

Each vertex has at most $2/\delta$ labels, since each paired edge contributes to two graphs $G_y$. Each label occurs at most $2/\delta$ times, by the degree sum in $G_y$. These sets describe the possible centers of large stars in the prescribed replies.

## 3. Extending a seed

A triangle is bad if it contains a whole pair of $F$. At most $n-1$ bad triangles contain any given vertex, since an offending pair uses at least one edge incident with that vertex, and the mate of any such edge determines at most one triangle. Call an edge $uv$ inside $U$ good if

* it is free and belongs to at most $\sqrt n$ bad triangles,
* $\Lambda(u)$ and $\Lambda(v)$ are disjoint, and
* no blue edge joins $\Lambda(u)$ to $\Lambda(v)$.

Each vertex in $U$ has at most $\Delta=\delta n/100$ neighbors in $U$ joined to it by edges that are not good. Indeed, at most $14bn+2\sqrt n$ vertices fail the first condition. At most $(2/\delta)^2(1+7bn)$ fail one of the other conditions.

A seed is a triple $D\subset U$ of vertices satisfying the following requirements.

1. Its three edges are free, with the possible exception of one old red edge. It contains no whole pair.
2. Its label sets are pairwise disjoint and there are no old blue edges between distinct label sets in the triple.
3. Each of its edges belongs to at most $3\Delta+5$ bad triangles in $U$.

Consider any extension of a seed to a $k$-set $S=D\cup W\subset U$, with $D$ and $W$ disjoint. Let $A$ be the mates of the free edges in $E(S)$ and $A_0$ the mates of those free edges in $E(S)\setminus E(D)$. For any such extension put

$$
J=\{y:\deg_A(y)\ge 4k/5\},\qquad
P=\bigcup_{x\in S}\Lambda(x).
$$

**Extension lemma.** Every seed has two extensions with intersection exactly the seed, each satisfying the following conclusions.

1. Every edge of $E(S)\setminus E(D)$ is free, and $E(S)$ contains no whole pair.
2. The maximum degree of $A$ is at most $2k$. Each $y\in J$ is a label of a unique vertex of $S$, and these vertices of $S$ are distinct for distinct $y\in J$. In particular $|J|\le k$. There are no old blue edges within $J$.
3. Every vertex has at most $L/4$ old blue neighbors in $P$. Every vertex outside $P$ has degree at most $L/4096$ in $A$.
4. For $h(T)=|A_0\cap E(T)|$, the following bound holds.

$$
\sum_{\substack{T:\ |T\cap P|\le 8L\\h(T)>0}}
 q(T)2^{h(T)/6}\le 100k/n .
$$

The extensions also satisfy

$$
\sum_{e\in E(S)\setminus E(D)}
\left(\sum_{x\in e}r(x)+\sum_{y\in F(e)}d(y)\right)
\le400 kD_0.
\tag{1}
$$

**Proof.** It suffices to find one extension avoiding any further set of at most $k$ vertices disjoint from the seed. Apply this twice, forbidding the first extension outside the seed when choosing the second.

Take the candidates in $U$ outside the seed and the further forbidden set. Exclude all vertices joined to a seed vertex by a red or blue edge. Exclude also vertices whose label sets intersect a seed label set or have a blue edge to one. Finally exclude any choice of a fourth vertex creating a whole pair. Such a pair either forms a bad triangle on a seed edge, or uses a seed edge and its disjoint mate. This last exclusion costs at most $3(3\Delta+5)+3$ choices. With the earlier exclusions, at most

$$
|V\setminus U|+k+3+42bn+
3(2/\delta)^2(1+7bn)+9\Delta+18
$$

vertices have been excluded in total. At least $0.97n$ candidates remain.

Select each candidate independently with probability $p=2k/n$, giving a sample $W_0$. With probability $1-o(1)$ the sample has at least $k$ vertices by Chebyshev's inequality. With the same high probability there is no whole pair inside $D\cup W_0$. At most $3n$ pairs meet the seed, each requiring at least two sampled vertices by the exclusions. All others require at least three. Thus the expected number is at most $3np^2+n^2p^3/4=o(1)$. There are $O(nk^2)$ pairs joined by an old red or blue edge. There are also $O(nk^2)$ pairs with overlapping label sets or with a blue edge between their label sets, since each label occurs at most $2/\delta$ times and there are at most $bnk^2$ blue edges. The expected number of all these conflicts within the sample is $O(nk^2p^2)=o(1)$.

We give two further bounds for the random sample. First, except with probability $o(1)$, for all $y$ and all vertices $x$ with $y\notin\Lambda(x)$ the number of $G_y$-neighbors of $x$ in the sample is at most $L/32768$. The mean is at most $2k\delta$, so the elementary binomial tail bound $(e\mu/r)^r$ at $r=L/32768$ gives probability below $n^{-8}$ for each failure. Also with probability $1-o(1)$ no graph $G_y[W_0]$ has two disjoint edges, by the union bound $n^3 p^4=o(1)$. For any fixed $y$, consider the edges inside $D\cup W_0$ of $G_y$ with both endpoints lacking label $y$. The three seed vertices and the at most two endpoints of a maximal matching among the sampled vertices lacking this label meet every such edge. The number of edges in question is therefore at most

$$
5(L/32768+3)\le L/4096.
$$

Second, for each vertex $z$, at most $(2/\delta)\deg_B(z)$ candidates have even one label joined to $z$ by blue. Let $\mu_z$ be the expected number of these selected. Then

$$
\max_z\mu_z\le28bk/\delta,\qquad
\sum_z\mu_z\le 8bk^3/\delta.
$$

With $\tau=\delta L/16$, the ratio $e\mu_z/\tau$ is below $1/2$. Summing the binomial tail bound using the small total mean, we obtain

$$
\sum_z(e\mu_z/\tau)^\tau
\le 2^{1-\tau}(e/\tau)\sum_z\mu_z=o(1).
$$

Indeed $\tau$ grows linearly in $L$ while $(e/\tau)\sum_z\mu_z$ grows at most polynomially in $L$. Thus with probability $1-o(1)$ no vertex $z$ has more than $\tau$ sampled vertices with a label in its blue neighborhood. Counting also all seed labels gives at most $(2/\delta)(\tau+3)\le L/4$ old blue neighbors in $P$ after trimming.

On these events, after trimming to any $k-3$ sampled vertices, each label $y$ occurs on at most one source vertex in $S$. If there is no such source, at most $L/4096$ edges of $G_y$ lie in $S$. Otherwise all but at most $L/4096$ such edges must meet the source. This gives the degree bound $k-1+L/4096\le2k$. For $y\in J$ the source exists and accounts for more than $3k/4$ edges. Two such labels cannot have the same source, since among edges at that source the two graphs $G_y,G_{y'}$ overlap in at most one edge, the preimage of $yy'$. Thus the assignment of labels in $J$ to sources is injective. The restrictions on label sets now imply that $J$ contains no old blue edge. This proves conclusions 1 through 3.

For conclusion 4, if $|T\cap P|\le8L$ then on these events

$$
h(T)\le k L/4096+\binom{\lfloor8L\rfloor}{2}\le34L^2.
$$

Indeed edges meeting the complement of $P$ contribute at most $kL/4096$, and the remaining edges lie in $T\cap P$.

Before trimming or conditioning, define $h_0(T)$ as the number of edges of $P_T$ in $D\cup W_0$ with at least one sampled endpoint. We bound the expected value of the weighted sum in conclusion 4 over **all** targets, with $h(T)>0$ replaced by $h_0(T)>0$ and the exponent's numerator replaced by $\min\{h_0(T),34L^2\}$. Let $r$ be the number of sampled vertices among the at most $k^2$ endpoints of $P_T$. If $r=0$ there is no contribution. If $r=1$ then $h_0(T)\le3$ and one sampled vertex must be a neighbor of a seed vertex in $P_T$ for a contribution to occur. Summing the expected contributions over targets gives at most

$$
2^{3/6}p\sum_{x\in D}s(x)\le 9k/n.
$$

For $r\ge2$, we have $h_0(T)\le (r+3)^2/2$, and the probability of at least $r$ such vertices is at most $(2k^3/n)^r$. Since $\sum_T q(T)\le1$, the expected contribution from this case is bounded by

$$
\sum_{r\ge2}(2k^3/n)^r
\,2^{\min\{(r+3)^2/12,34L^2/6\}}=o(k/n).
$$

Indeed up to $10L$ one may drop the truncation and use convexity of the logarithm of the summand. At $r=2$ the summand is $O(k^6/n^2)$, and at the real endpoint $10L$ its base-two logarithm is $-5L^2/3+O(L\log L)$. Beyond $10L$ use the truncation and a geometric series.

Finally consider the random sum in (1) before trimming. If any sampled edges are unpaired or already colored, count only paired edges in this sum. The expected contribution from edges within the sample is bounded by

$$
p^2 n\sum_x(r(x)+d(x))\le16bk^4,
$$

since $F$ is injective. Edges joining the seed and the sample contribute in expectation at most

$$
p\sum_{x\in D}\left(nr(x)+\sum_z r(z)+2ng(x)\right)
\le18 k D_0+12bk^3.
$$

The total mean is at most $19kD_0$. By Markov's inequality the probability of a truncated sum exceeding $100k/n$ is below $1/10$, and the probability that (1) fails before trimming is below $1/20$. We can therefore achieve both bounds and all the high probability events simultaneously. Trim to exactly $k-3$ sampled vertices. Both sums can only decrease, and the truncation has no effect on the targets with $|T\cap P|\le8L$. This proves the extension lemma. $\square$

## 4. A seed with an incomplete image

We claim that a seed and extension as above exist for which $A$ does not contain a $k$-clique. Suppose otherwise. Since $|A|\le\binom k2$, every such extension has $A$ exactly the edge set of a $k$-clique, and no seed can contain an old red edge. Intersecting the two images of the extensions of a seed shows that $F$ sends every seed of free edges to a triangle. Indeed the image intersection consists of exactly three edges by injectivity, and is the intersection of two complete graphs.

In particular every triangle of good edges containing no pair is sent to a triangle. For two good edges $uv,uw$, at least $|U|-3-3\Delta-2\sqrt n>4$ vertices $z$ make $uvz,uwz$ triangles of good edges containing no pair. It follows that $F(uv)$ and $F(uw)$ meet, since each of the distinct edges $F(uz)$ meets both and disjoint edges admit at most four common transversals.

The images of all good edges at $u$ form a star centered at some $\pi(u)$, since a pairwise intersecting family of more than three edges in a simple graph has a common vertex. Distinct good stars have at most one edge in common and each has size greater than $n/2+1$, so $\pi$ is injective. Thus $F(uv)=\pi(u)\pi(v)$ on good edges. Moreover

$$
\Lambda(u)=\{\pi(u)\}\qquad (u\in U).
$$

Indeed all good edges at $u$ count toward $\pi(u)$ and at most one of them counts toward any other label. Fewer than $\delta n-1$ incident edges are outside this good star.

Let $U'=\{u\in U:\pi(u)\in U\}$. Then $|V\setminus U'|\le2|V\setminus U|=o(n)$. For every $u\in U'$ there are two distinct $v\in U'$ with both $uv$ and $\pi(u)\pi(v)$ good, as at most $2\Delta+1$ choices fail. Applying $F$ twice to both edges shows that $\pi^2(u)=u$. Thus $\pi$ restricts to an involution on $U'$. At most $\Delta+1$ of its vertices are fixed since no edge between fixed vertices is good.

Consider a pair $u,v\in U'$ which either is a transposition of $\pi$ and is not blue, or is red and has $\pi(u)\pi(v)$ not blue. In either case $uv$ is free or red, and the two distinct singleton labels are not joined by blue. There are at most $3\Delta+5$ bad triangles in $U$ containing $uv$. In fact at most $2\Delta$ third vertices have $uz$ or $vz$ nongood and at most one triangle has $uv$ itself in the offending pair. For all other bad triangles $F(uz)=vz$ gives either $\pi(z)=z$ or $z=\pi(u)$. There are at most $\Delta+1$ fixed vertices in all of $U$ since edges between them cannot be good.

Choose $z$ with $uz,vz$ good and $uvz$ free of pairs. These three vertices are a seed. If $uv$ is red this is the desired contradiction. Otherwise $u,v$ are transposed, and the two image edges $v\pi(z)$ and $u\pi(z)$ force the third edge of the image triangle to be $uv$. This contradicts $F(uv)\ne uv$.

Consequently every transposition in $U'$ must be blue and every red edge inside $U'$ must map to a blue edge. These images are distinct and none is a transposition, since each transposition is its own unique preimage. There are more than $n/3$ transpositions, while fewer than $n/8$ red edges meet $V\setminus U'$ by Section 2. Hence

$$
|B|\ge |R|-n/8+n/3>|R|,
$$

contradicting equal move counts. This proves the claim. $\square$

## 5. Playing an attack

Use the extension just obtained. Alice tries to claim all the free edges in $E(S)$, stopping at the first departure. These moves are legal in any order until a departure because $E(S)$ contains no whole pair. If Bob always follows the pairing, Alice completes a red $k$-clique.

We need only one precaution in choosing the order. If $|J|=k$, the set $J$ contains no old blue edge, and $A$ omits at least one edge of $E(J)$. If it omits just one, Alice chooses her last planned move so that the corresponding prescribed reply belongs to $E(J)$. This is possible since $\binom k2-1>0$. Then Bob cannot complete $E(J)$ even by departing on the last move. At any departure the prescribed replies actually made omit that last planned reply, so that at least two edges of $E(J)$ were missing just before the departure. If $A$ already omits at least two, any ordering works.

In the cleanup round Alice kills $J$ by claiming any free edge in it if $|J|=k$ and $J$ is live. The preceding argument ensures this is possible. Otherwise she chooses any free edge. Bob replies. Over the entire cycle, all blue moves except the following belong to $A_0$.

1. The reply to the defensive move.
2. At most three prescribed replies to seed edges.
3. At most one departure during the attack.
4. The reply to the cleanup move.

The chosen extension controls both potentials as we now show.

## 6. Cost of one cycle

Let $\Phi_0,\Phi_1,\Phi_2$ denote respectively the potential at the start of a cycle, just after its defensive round, and after cleanup. By Section 1, $\Phi_1\le\Phi_0$. Targets using no edge of $A_0$ contribute at most $\Phi_0$ in total at the end, since one may omit the blue moves in $A_0$ and apply the six-move bound.

For targets using an edge of $A_0$, start with the position of potential $\Phi_1$ and give all edges of $A_0$ to blue. Ignore subsequent red moves except for removing $J$ if it has size $k$. Multiply the resulting sum by two to bound their actual final contribution. This suffices since at most five additional blue moves after the defensive round can increase any weight, and $a^5<2$. We now bound this sum before the factor of two.

For $t=|T\cap P|\le 8L$ the sum is at most $(100k/n)\Phi_1$ by conclusion 4 of the extension lemma. For all other cases, we count free edges in a live target in the enlarged position.

**Case 1.** If $8L<t\le0.95k$, there are at least

$$
(k-t)(t-L/4-L/4096)
$$

free edges between $T\cap P$ and $T\setminus P$. Indeed each vertex outside $P$ has at most $L/4$ old blue neighbors in $P$ and at most $L/4096$ incident edges in $A$. The displayed quantity exceeds $7kL$ for large $n$, by concavity and substitution of the endpoints $8L$ and $0.95k$. Thus the total weight here is at most $n^k 2^{-7kL/6}=o(n^{-4})$.

**Case 2.** If $t>0.95k$ and $|T\cap J|\le0.9k$, then more than $0.05k$ vertices of $T$ lie in $P\setminus J$. Each has fewer than $L/4+4k/5$ blue neighbors in $P$, hence more than $k/8$ free incident edges to $T\cap P$. Counting each such edge at most twice gives more than $k^2/320$ free edges. The total weight is at most $n^k2^{-k^2/1920}=o(n^{-4})$.

**Case 3.** If $|T\cap J|>0.9k$, write $h=|T\setminus J|$. We may assume $h\ge1$, since the only possible target with $h=0$ is $J$ itself when $|J|=k$, and cleanup removes it. Each of these $h$ vertices outside $J$ has fewer than $4k/5$ incident edges of $A$ and at most $L/4<k/100$ old blue neighbors in $J\subseteq P$. Hence more than $k/12$ of its edges to $T\cap J$ are free. Since $|J|\le k$, there are at most $\binom{k}{h}n^h\le(kn)^h$ such targets for each $h$. Their total weight is at most

$$
\sum_{h\ge1}(kn\,2^{-k/72})^h=o(n^{-4}).
$$

Together the bounds imply

$$
\Phi_2\le (1+200 k/n)\Phi_0+o(n^{-4}).
$$

## 7. Iteration and scope

We first check the degree bound used at attack starts. In the cycle the new edges in $R_0$ belong to $E(S)\setminus E(D)$ and those in $B_0$ belong to $A_0$. Let $M'$ be the new sum of squared degrees. The terms in $M'-M$ linear in the degree increments are at most $800kD_0$ by (1). Each degree increment is at most $2k$ and their sum across the two graphs is at most $2k^2$, so their squares sum to at most $4k^3$. Thus

$$
M'+nk^4\le(1+200000k/n)(M+nk^4).
$$

Starting with $M=0$, after at most $m$ applications of this estimate we have

$$
M\le nk^4 e^{200000bk}<n^{4/3}.
$$

This proves the required induction since $R_0,B_0$ do not change during defensive or cleanup moves.

Initially $\Phi\le n^k2^{-\binom k2/6}=o(n^{-4})$. Throughout $m$ cycles, the total amplification in the recurrence is at most

$$
(1+200 k/n)^m\le e^{200bk}\le n .
$$

Since $m<n$, the potential is $o(1)$ at the end of every cycle. A blue $k$-clique cannot disappear once formed, so it cannot have appeared at any intermediate point either. The cycles cost at most $2bnk^2=o(n^2)$ moves, so the necessary defensive and cleanup moves exist.

If an attack finishes with no departure during that attack, Alice has a red $k$-clique, and after cleanup she can prevent all blue $k$-cliques by the defensive rule. Otherwise at least one departure occurs in each of the $m$ cycles. This proves the theorem. $\square$

## 8. Applying the result to arbitrary deterministic strategies

Use the definition of changed replies from [Section 4 of the group argument](Departures.md). No announcements are required in this version. At a history $p$ write $F_p(e)$ for Bob's reply to Alice's possible next edge $e$. Count a change in the round if, at the next Alice turn with at least two edges free, the reply to some still-free edge differs from the one at $p$. This includes the case where that former reply has just been taken.

**Corollary.** If a deterministic Bob strategy wins, there is a play in which $\Omega(n)$ rounds change a reply.

**Proof.** Perform the defensive move of each cycle and then inspect the strategy at the resulting history $p$. If $F_p$ is an involution, it is a pairing. Launch the attack with this pairing and stop at the first round changing any reply. Up to and including that round Bob has used the prescribed mates, since all surviving replies were unchanged at the start of each round. If no such change occurs before the attack has finished, Alice can win by the potential argument. The cleanup and potential bounds still apply if the attack was interrupted by a change of a different reply. The controlled red moves and their blue replies are subsets of the planned ones, so (1) and the degree bounds apply unchanged.

Otherwise, take $e$ with $F_p^2(e)\ne e$ and play $F_p(e)$. Then $e$ survives with its former reply already taken, so a reply must change. The next Alice turn still has at least two free edges since the cycles use $o(n^2)$ edges. End this cycle immediately and leave both $R_0$ and $B_0$ unchanged. Including the preliminary defensive move there have been only two moves of each color, within the allowance for omitted moves. The six-move bound keeps $\Phi$ at most its starting value, and $M$ is unchanged. Each cycle therefore either enables Alice to win or produces a distinct change. $\square$

This is a necessary property of a winning defense. It does not imply such a defense exists.


## References

This argument develops the triangle construction in [Pairing.md](Pairing.md) and strengthens the departure bound in [ReplyChanges.md](ReplyChanges.md). The defensive rule is a version of the Erdős–Selfridge potential method.

* T. F. Bloom, [Erdős Problem 778](https://www.erdosproblems.com/778), part (i).
* P. Erdős and J. L. Selfridge, [On a combinatorial game](https://doi.org/10.1016/0097-3165(73)90005-8), Journal of Combinatorial Theory, Series A 14 (1973), 298–301.
