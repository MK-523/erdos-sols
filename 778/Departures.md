# How frequently must Bob change a pairing?

This note strengthens the logarithmic lower bound in [Pairing.md](Pairing.md). It uses the triangle extension argument there, but keeps track of vertices that have already acquired large blue degree.

## Statement

Use the declared pairings of Section 5 of that note. At the start of a phase Bob specifies a pairing of the free edges, leaving at most one unpaired. Alice sees it. The pairing stays fixed until Bob responds to a paired edge with something other than its partner. Such a reply ends the phase and counts as one departure. Bob is then free to specify another pairing.

**Theorem.** For all sufficiently large $n$, Alice can win or force at least $\lfloor K/64\rfloor$ departures on a single play, where $K=\lfloor n^{1/3}/1024\rfloor$. In particular, any winning strategy for Bob in this model must allow $\Omega(n^{1/3})$ departures.

Throughout the proof put $s=\sqrt n$. We use only the range $K\le k\le 2K$. For sufficiently large $n$ this lies in the interval $[128\log_2 n,s/16]$ from the earlier note.

## 1. Attacking around previously used vertices

Let $X$ contain the endpoints of every claimed edge and of the possible unpaired edge, with $|X|\le K^3$. Let $H\subseteq X$ have size at most $32K^2$. For this phase write $F$ for the pairing and $E(S)$ for all edges induced by $S$.

**Lemma.** There is a $k$-set $S$ outside $X$ such that

* $E(S)$ contains no paired edges that are mates of one another,
* $A=F(E(S))$ is not the edge set of a $k$-clique,
* the degree in $A$ of every $x\in X$ is at most $k/4$, and
* at most one edge of $A$ touches $H$.

**Proof.** We detail the modifications to Sections 3 and 4 of [Pairing.md](Pairing.md). Call a paired edge forbidden if its image touches $H$. There are at most $32nK^2$ forbidden edges. Start with the set $U$ in Section 3, and delete vertices of forbidden degree greater than $8192K^2$. This extra deletion costs at most $n/128$ vertices. In fact
$$
|U|\ \ge\ n-8193K^3-n/128\ >\ 0.99n
$$
for the resulting set, since $K^3\le n/1024^3$. A good edge of $U$ is now a nonforbidden edge contained in at most $s$ bad triangles. As in the earlier note, a bad triangle is one containing a pair. Each vertex has at most $\Delta=8192K^2+2s=o(n)$ nongood neighbors in $U$.

We first extend an admissible seed triangle of good edges, or a seed with one nongood edge that lies in at most $3\Delta+2$ bad triangles on $U$. In either case forbid any additional set of at most $k$ vertices outside the seed. Exclude choices of a fourth vertex that would create a pair or form a forbidden edge with the seed. At most
$$
3(3\Delta+2)+3+3\cdot8192K^2=o(n)
$$
vertices are lost this way. Indeed a new pair either gives a bad triangle on an old edge or uses the mate of an old edge disjoint from it. At least $0.97n$ candidates remain for large $n$.

Choose the random set $W$ exactly as in Lemma 2 of that note, with probability $p=2k/n$ at each candidate. The estimates there still give, with total failure probability below $0.07$, size at least $3k/2$, at most $k/4$ whole pairs in the extension, and image degrees at $X$ at most $k/4$. Those estimates only require enough candidates, no inadmissible one-vertex extension, $|X|\le n$ and the degree cutoff on each $H_x$ from that proof. The expected number of forbidden edges inside $W$ is at most
$$
32nK^2p^2=128K^2 k^2/n\le 256k/1024^3.
$$
By Markov's inequality we can also require at most $k/8$ such edges. Delete a sampled vertex for each conflict and each forbidden edge inside $W$. More than $k$ sampled vertices survive. We may trim to size $k$ including the seed. Applying this construction twice, each time excluding the vertices previously used outside the seed, gives two extensions meeting exactly in the seed. Both have all the desired properties except possibly the nonclique condition.

Suppose every such extension has a complete image. Intersect the two images to see that the image of each allowed seed is a triangle. For good edges $uv,uw$ there are at least $|U|-3-3\Delta-2s>4$ choices of $z$ making $uvz,uwz$ admissible triangles of good edges. The common-transversal and star arguments of Section 4 now give an injection $\pi:U\to V$ with $F(uv)=\pi(u)\pi(v)$ on good edges. For clarity, the two image edges must meet because they have more than four common transversals. Hence each good star maps into one star. The stars have size at least $|U|-1-\Delta>(n+1)/2$ and pairwise overlap at most one, so the centers are distinct.

At least $2|U|-n$ vertices $u$ have $\pi(u)\in U$. For each such $u$ at most $2\Delta+1$ vertices in that set fail the requirement that both $uv$ and $\pi(u)\pi(v)$ be good edges. Using two different valid $v$ and $F^2=\mathrm{id}$ yields $\pi^2(u)=u$. There are at most $\Delta+1$ fixed vertices since edges between them cannot be good. Choose a transposition $u,v$. At most $2\Delta$ third vertices $z$ have a nongood edge to one of $u,v$, at most one gives the mate of $uv$, and otherwise the triangle can contain a pair only if $\pi(z)=z$. Consequently $uv$ lies in at most $3\Delta+2$ bad triangles on $U$. Choose an admissible $uvz$ with the other two edges good. Its image must be a triangle with edges $v\pi(z),u\pi(z)$, forcing $F(uv)=uv$, a contradiction. $\square$

## 2. Organizing the blue graph

Number phases from $i=0$ and use $k_i=K+i$ in phase $i$. We need only phases $0\le i<\lfloor K/64\rfloor$. At each start take $X$ to consist of all endpoints of earlier colored edges and of the possible unpaired edge. Let $H$ consist of vertices of current blue degree at least $K/32$. Apply the lemma and play the edges of its set $S$ in any order until a departure or completion.

Assume earlier phases ended in departures. Each phase uses at most $\binom{2K}{2}$ rounds. Thus at any start $|X|\le 4(K/64)\binom{2K}{2}+2\le K^3$ and the degree sum gives $|H|\le 2(K/64)\binom{2K}{2}(32/K)\le 32K^2$. There are enough remaining moves since the entire attack sequence uses $O(K^3)=O(n)$ edges of the board.

Suppose phase $j$ runs to completion with all pairing replies. Put $k=k_j$. Alice has a red $k$-clique and moves next. Write $G_i$ for the blue edges taken in phase $i$, including any departing reply. Thus $|G_i|\le\binom{k_i}{2}$, and $G_j$ is not a $k$-clique. Write $G$ for their union. We keep the possible unpaired edge free from here on.

For each $i$, let $V_i$ consist of vertices with **zero** blue degree before phase $i$ and degree at least $K/32$ at its end. These sets are disjoint. The following facts keep earlier phases from helping too much.

1. A vertex outside all $V_i$ has degree less than $k/2$ in $G$. Indeed, if it ever reaches $K/32$, it must do so in a phase in which it already had positive degree at the start. It belongs to that phase's $X$ and gains at most $k/4+1$ edges, counting the departure. In later phases it belongs to $H$ and gains at most two edges per phase. The total is below $K/32+k/4+1+2K/64<k/2$ for large $K$.
2. There are at most $e=2(j+1)\le k/32$ edges in all phases combined that touch a vertex already in $H$ at the start of their phase. In particular, all edges between distinct groups $V_i$ are among these exceptions. Edges inside $V_i$ come from $G_i$ or are exceptions. Inside $V_j$ all edges come from $G_j$.

## 3. Bounding the defensive potential

Let $T$ have size $k$ and put $D(T)=\binom k2-|G\cap E(T)|$. Write $r$ for the number of vertices outside the groups and $h=\max_i|T\cap V_i|$. Write $D=D(T)$.

If $h\le k/2$ and $r\ge k/4$, the low degree bound gives $D\ge r(k/2-1)/2$. If $h\le k/2$ and $r<k/4$, the number of missing cross-group edges is at least $(k-r)(k-r-h)/2-e$. Thus $D\ge k^2/24$ in either case for large $k$.

If $h> k/2$, let $V_i$ be the unique largest group on $T$ and $t=k-h$. Put $d_i(T)=\binom k2-|G_i\cap E(T)|$. For $t\ge1$, count missing incidences at low-degree vertices and missing edges between the largest group and other groups. Then
$$
2D\ge r(k/2-1)+h(t-r)-e,\qquad D\ge kt/6.
$$
Also $d_i(T)\le D+kt+e$, since all edges not in $G_i$ meet the $t$ outside vertices or are exceptions. Consequently $D\ge d_i(T)/8$. The latter bound holds for $t=0$ as well. Indeed for $i<j$ we have $d_i(T)\ge k-1$ since $k_i<k$, and $D\ge d_i(T)-e$. For $i=j$ and $t=0$ we have equality $D=d_j(T)\ge1$ by the nonclique condition.

For each $i$ choose a $k$-set $T_i$ minimizing $d_i$. The same count as in Section 2 of the earlier note, using $|G_i|\le\binom k2$, gives $d_i(T)\ge |T\setminus T_i|(k-1)/4$. There are at most $(kn)^u$ sets at distance $u=|T\setminus T_i|$. The only possibly large term with $u=0$ comes from $i=j$, and it is at most $1/2$ since $D$ is a positive integer there. We obtain
$$
\sum_{|T|=k}2^{-D(T)}
\le n^k 2^{-k^2/24}
+\frac12+j\,2^{-(k-1)/8}
+(j+1)\sum_{u=1}^{k}(kn\,2^{-(k-1)/32})^u
<1
$$
for all sufficiently large $n$, since $k\ge K$ grows faster than $\log n$ and $j<k$. This upper bounds the actual potential, which ignores targets already hit by Alice. By the blocking lemma Alice can now prevent every blue $k$-clique. Therefore Bob must depart in every one of the proposed phases or lose. $\square$

## 4. Consequence for unrestricted deterministic strategies

Fix a deterministic strategy for Bob. At a history $p$ immediately before an Alice move with at least two free edges, let $F_p(e)$ be Bob's legal response to $e$. Say that a round from $p$ to $p'$ **changes a reply** if some still free edge $g$ satisfies $F_{p'}(g)\ne F_p(g)$. This includes an old response that has just become unavailable. We count rounds in which at least one reply changes. Only rounds with at least two edges still free are counted.

**Corollary.** Against every deterministic winning strategy for Bob, some single play has $\Omega(n^{1/3})$ rounds in which a reply changes. This statement puts no restriction on how Bob computes his replies.

**Proof.** At each phase start inspect $F_p$, which has no fixed points. If $F_p^2(e)\ne e$ for some $e$, play $F_p(e)$. Bob replies $F_p^2(e)$. The edge $e$ survives, but its former reply has been used, so this round changes a reply. End the phase. Its single blue edge is treated as an exceptional reply.

Otherwise $F_p$ is a pairing. Play the attack from Section 2 until the first round that changes a reply. As long as no reply has changed, the response to every surviving edge remains its initial mate. Thus all rounds through the first change follow the prescribed pairing. If the attack finishes, the proof in Sections 2 and 3 gives Alice a win. A winning Bob strategy must therefore incur a change before the attack finishes.

The one-round phases satisfy all bounds used in the proof. They add at most one blue edge, touch each vertex at most once and contribute at most one exception to the high-degree estimate. We can consequently run the same number of phases, each accounting for a distinct round with a changed reply. The argument chooses a play after the strategy has been fixed. It gives no strategy for Alice to win against an arbitrary Bob. $\square$
