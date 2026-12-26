# A limitation of pairing strategies in Erdős's clique game

## Abstract

In the unbiased game on $K_n$, Alice and Bob alternately take one edge, Alice going first. Alice wins exactly when her largest clique is larger than Bob's. For $n\ge 2^{48}$ we show that Alice can force a winning strategy for Bob to depart from any fixed pairing of the board within $O((\log n)^2)$ replies. She can force $\Omega(\log n)$ such departures even when Bob chooses a new pairing after each one. The argument leaves the unrestricted game open.

## 1. Statement

Write $E(S)$ for the edges spanned by a vertex set $S$. Alice takes red edges and Bob takes blue edges. A pairing of an edge set is a fixed-point-free involution $F$ on its edges. For a set $D$ of paired edges, write $F(D)$ for its image. A pairing reply to a move $e$ is the move $F(e)$.

**Theorem.** Let $n\ge 2^{48}$ and let $k$ be an integer with

$$
128\log_2 n\le k\le \sqrt n/16.
$$

Let $B$ be any set of at most $\min\{n/10^6,k^2/32\}$ edges of $K_n$ and let $F$ be a pairing of all remaining edges. Give $B$ to Bob and let Alice start on the remaining board. There is a $k$-set $S$ whose edges Alice can take in succession if Bob uses pairing replies for the first $\binom k2$ rounds. After these rounds, Alice can prevent every blue $k$-clique even if Bob plays without restriction.

**Game consequence.** At an Alice-to-move position, include all previously colored edges and any unpaired leftover edge in $B$. Treating previously red edges as blue only strengthens Bob. Alice never needs to use the leftover edge during her attack. In the subsequent defense we already count this edge as blue, so a move there by Bob has zero cost. At the start of the game one may take $k=\lceil128\log_2 n\rceil$. For a later position with up to $n/10^6$ exceptional edges one can always use $k=\lfloor\sqrt n/16\rfloor$.

**Proof idea.** If the attack fails for all suitably chosen $k$-sets, forcing red on any of them must produce a complete graph on the paired edges. Otherwise a potential argument lets Alice block every blue $k$-clique. By intersecting two such $k$-sets we show that $F$ sends many triangles to triangles. This forces $F$ to agree locally with an involution on the vertices. A transposition of that involution then forces a fixed edge, a contradiction.

Put $s=\sqrt n$, $q=n^{1/8}$ and $L=\log_2 n$, so that $s=q^4$, $q\ge64$ and $48\le L=8\log_2 q\le q$. Let $X$ be the set of all endpoints of the edges in $B$. A vertex set is **admissible** if it avoids $X$ and its induced edges contain no whole pair of $F$. Call an admissible $k$-set $S$ **suitable** if every $x\in X$ has degree at most $k/4$ in the graph with edges $F(E(S))$.

## 2. Forcing complete images

**Defense by potential.** When Alice is to play, call a target live if it contains no red edge. A live target with $h$ free edges has weight $2^{-h}$. The total weight of live targets is the potential. If the potential is below one, Alice can prevent Bob from completing any target. Indeed, she takes a free edge maximizing the total weight of live targets containing it. She removes that much weight from play. On Bob's reply the weights of live targets containing his edge double. His gain is at most Alice's preceding removal, since her move could only delete targets containing his edge and he could have chosen only an edge that was free before her move. The potential stays below one throughout. A completed target would have weight one.

**Lemma 1.** If the theorem fails, then $F(E(S))$ is the edge set of a $k$-clique for every suitable $S$.

**Proof.** Set $A=F(E(S))$. By admissibility Alice can claim the edges in $E(S)$ in any order while Bob claims $A$ by pairing replies. For any $k$-set $T$, put

$$
d(T)=\binom k2-|A\cap E(T)|,\qquad
d'(T)=\binom k2-|(A\cup B)\cap E(T)|.
$$

The target $E(T)$ contributes at most $2^{-d'(T)}$ to the potential. Its contribution is zero if it contains a red edge, and otherwise $d'(T)$ of its edges remain free.

We first show $d'(T)\ge d(T)/2$. Write $a=|T\cap X|$. Each of these $a$ vertices is missing at least $k-1-k/4\ge k/2$ incident edges of $A$ inside $T$. Counting missing edges at most twice gives $d(T)\ge ak/4$. Since $|B|\le k^2/32$ by hypothesis, we have

$$
d(T)-d'(T)\le\min\{|B|,a^2/2\}
\le a\sqrt{|B|/2}\le ak/8.
$$

Suppose $A$ is not a clique. Select $T_0$ minimizing $d(T)$ and write $d_0=d(T_0)\ge1$. Since $|A|=\binom k2$, exactly $d_0$ edges of $A$ lie outside $E(T_0)$. If $t=|T\setminus T_0|$, then $E(T)\setminus E(T_0)$ has $t(2k-t-1)/2$ edges. Hence

$$
d(T)\ge\max\{d_0,t(k-1)/2-d_0\}\ge t(k-1)/4.
$$

The integer $d'(T_0)$ is positive. For each $t\ge1$ there are at most $(kn)^t$ choices of $T$. Thus the potential satisfies

$$
\Phi\le
\frac12+\sum_{t=1}^k\bigl(kn\,2^{-(k-1)/8}\bigr)^t<1.
$$

Indeed $(k-1)/8>2L+2$, so the ratio is below $1/4$. Alice moves next and can defend by the potential argument. This proves the lemma by contradiction. $\square$

## 3. Extending triangles

A triangle is **bad** if two of its edges are paired with one another. At most $n-1$ bad triangles contain any given vertex $u$. Each uses at least one edge at $u$ belonging to the offending pair, and each such edge has just one mate and determines at most one such triangle.

For each $x\in X$, form the graph $H_x$ whose edges are the paired edges $e$ for which $F(e)$ is incident with $x$. It has at most $n-1$ edges, and for an admissible $S$, the degree of $x$ in $F(E(S))$ equals the number of edges of $H_x$ inside $S$.

Delete $X$ from the vertex set and also delete all vertices of degree greater than $n/4096$ in any $H_x$. Each $H_x$ costs at most $8192$ vertices by the degree sum. The remaining set $U$ satisfies

$$
|U|\ge n-8193|X|\ge n-16386n/10^6>0.98n.
$$

**Lemma 2.** Let $T\subset U$ be an admissible triangle. Suppose at most $10s$ vertices $w\in U\setminus T$ make $T\cup\{w\}$ inadmissible. There are two suitable sets whose intersection is exactly $T$.

**Proof.** It suffices to extend $T$ to one suitable set while avoiding an arbitrary additional forbidden set of at most $k$ vertices disjoint from $T$. Invoke this twice, forbidding the first extension outside $T$ on the second invocation.

Remove from $U$ the three seed vertices, all vertices making the seed inadmissible and the additional forbidden set. At least $0.97n$ vertices remain. Select each of them independently with probability $p=2k/n\le1/(8s)$ to obtain a set $W$. We verify three properties simultaneously.

**Size.** The mean of $|W|$ lies between $1.94k$ and $2k$, and its variance is at most $2k$. By Chebyshev's inequality, $\Pr(|W|<3k/2)\le 2/(0.44^2 k)<1/100$.

**Whole pairs.** Let $Z$ count pairs whose two edges lie in $E(T\cup W)$. Each such pair meeting the seed needs at least two sampled vertices, by the exclusions above. There are at most $3n$ pairs meeting the seed. Each of the other pairs uses at least three sampled vertices. Thus

$$
\mathbb E Z\le 3np^2+\frac{n^2}4p^3
=\frac{12k^2}n+\frac{2k^3}n\le\frac3{64}+\frac{k}{128}.
$$

By Markov's inequality, $\Pr(Z>k/4)\le 3/(16k)+1/32<1/20$.

**Degrees in the image.** We show that, except with probability below $1/100$, each $H_x$ has fewer than $k/4$ edges inside $T\cup W$. The following estimates use the elementary binomial tail bound $\Pr(Y\ge r)\le(e\mathbb EY/r)^r$ for $r\ge\mathbb EY$, obtained by a union bound over sets of $\lceil r\rceil$ successes.

* For each $x$, call a vertex high if its degree in $H_x$ exceeds $q^6$. There are at most $2q^2$ such vertices. The probability that some $H_x$ has eight or more high vertices in $W$ is at most $n(2q^2p)^8\le1/(4^8n)$.
* For $y\in U$, the expected number of its $H_x$-neighbors in $W$ is at most $k/2048$. Except with probability at most $n^2(e/16)^{k/128}\le n^{-1/2}$, all such counts are at most $k/128$. Here $e/16<2^{-5/2}$. If $y$ is not high its mean is at most $2k/q^2$. Define $b=\max\{k/(4q),2L\}$. This is at least eight times the latter mean. Except with probability at most $n^2(e/8)^b\le n^{-1}$, every vertex that is not high has at most $b$ sampled neighbors in its corresponding graph. We used $e/8<2^{-3/2}$.
* Put $a=\min\{q/4,k/(32L)\}$ and $r=\lceil a\rceil$. The probability that some $H_x[W]$ has a matching of size $r$ is at most $n(np^2)^r$. There are at most $n^r$ candidate matchings in each $H_x$ and each requires $2r$ distinct sampled vertices. When $a=q/4$, the bound is at most $n\,64^{-q/4}\le2^{-q/2}$. Otherwise $k<8qL\le8q^2$ and $r\ge4$, so the bound is at most $n(256/q^4)^4=2^{32}/n$.

These failure bounds sum to less than $1/100$. On the complementary event, in each $H_x$ the three seed vertices and at most seven high sampled vertices account for at most $10(k/128+3)$ edges inside $T\cup W$. The remaining edges lie in the graph on sampled vertices that are not high. The endpoints of a maximal matching in this graph meet every edge and number fewer than $2a$. Each has at most $b$ sampled neighbors. Since $ab=k/16$, we obtain

$$
|E(H_x[T\cup W])|\le10(k/128+3)+k/8<k/4.
$$

The total failure probability for size, whole pairs and image degrees is below one. Fix an outcome satisfying all three conditions. For each whole pair remove one sampled vertex from its support, never removing a seed vertex. The number of surviving sampled vertices is at least $3k/2-k/4>k$. Keep any $k-3$ of them together with $T$. Deletion cannot create a whole pair or increase the image degrees, proving the lemma. $\square$

## 4. Recovering a vertex map

Assume towards a contradiction that the theorem fails. Every triangle $T$ satisfying Lemma 2 is sent by $F$ to a triangle. Indeed, for the two suitable extensions $S_1,S_2$, injectivity gives

$$
F(E(T))=F(E(S_1))\cap F(E(S_2)).
$$

By Lemma 1 this is the intersection of two complete graphs. It has exactly three edges, so it is a triangle.

Call $uv$ **good** for $u,v\in U$ if it lies in at most $s$ bad triangles. Every vertex has at most $2s$ other vertices in $U$ joined to it by edges that are not good. This follows by counting the at most $n-1$ bad triangles at that vertex twice. Any admissible triangle of good edges satisfies Lemma 2. Indeed, a new conflict either forms a bad triangle with one old edge, or pairs one old edge with a disjoint new edge. There are at most $3s$ choices of the new vertex in the first case and at most three in the second.

Fix $u\in U$. For any two good edges $uv,uw$, there are more than four vertices $z$ such that $uvz$ and $uwz$ are both admissible triangles of good edges. At most $6s$ vertices fail a required goodness test, at most $2s$ make a bad triangle, and three are already specified. The distinct images $F(uz)$ each meet both $F(uv)$ and $F(uw)$. Two disjoint edges admit only four edges meeting both, so $F(uv)$ and $F(uw)$ must meet.

Thus the images of the good edges at $u$ are pairwise intersecting. More than three pairwise intersecting edges in a simple graph have a common endpoint, since the only alternative for three edges with no common endpoint is a triangle and no fourth edge meets all three. Denote this center by $\pi(u)$. The map $\pi$ is injective. Two different good stars have at most one edge in common and each has at least $|U|-1-2s$ edges, so their images cannot both fit in one star of size $n-1$. It follows that

$$
F(uv)=\pi(u)\pi(v)\qquad\text{for every good edge }uv.
$$

Let $U'=\{u\in U:\pi(u)\in U\}$. Injectivity gives $|U'|\ge2|U|-n>0.96n$. For each $u\in U'$ there are at least two distinct $v\in U'$ for which both $uv$ and $\pi(u)\pi(v)$ are good, since at most $4s+1$ vertices are excluded. Applying $F$ twice shows that $\pi^2$ fixes the unordered pair $\{u,v\}$ for each such $v$. Intersecting two of these pairs gives $\pi^2(u)=u$.

At most $2s+1$ vertices of $U$ can be fixed by $\pi$, since any edge between two fixed vertices cannot be good. Choose a nonfixed $u\in U'$ and put $v=\pi(u)$. Then $\pi(v)=u$. The pair $uv$ lies in at most $6s+2$ bad triangles on $U$. In fact at most $4s$ third vertices $z$ fail the goodness test for $uz$ or $vz$, and at most one more yields a triangle in which $uv$ is itself paired with another edge of the triangle. For the remaining vertices, $F(uz)=v\pi(z)$ can equal $vz$ only if $\pi(z)=z$.

Choose $z\in U$ with $uz,vz$ good and $uvz$ admissible, possible since at most $10s+4$ vertices are excluded. As before, the number of vertices in $U$ that spoil admissibility when added to this triangle is at most $(6s+2)+s+s+3\le10s$. Lemma 2 applies even though $uv$ is not good. Thus $F$ sends this triangle to a triangle. Two of its image edges are $v\pi(z)$ and $u\pi(z)$, so the third must be $uv$. This contradicts $F(uv)\ne uv$ and proves the theorem. $\square$

## 5. Repeated changes of pairing

At the start of each phase Bob declares a pairing of the free edges, leaving at most one edge unpaired. Alice knows the declared pairing before she moves. The pairing stays fixed until Bob makes an off-pair reply, called a departure. After a departure he may declare any new pairing. Alice never selects the unpaired edge during an attack. The argument concerns these declared pairings and does not count pairings inferred retrospectively from a finished play.

**Corollary.** Against any strategy for Bob equipped with these phase-by-phase pairings, Alice can either win or force $\Omega(\log n)$ departures along a single play.

**Proof.** At the start of a phase after $t$ complete rounds put $m=2t+1$. If $m\le n/10^6$, apply the theorem with

$$
k=\left\lceil\max\{128L,\sqrt{32m}\}\right\rceil.
$$

The upper limit $k\le s/16$ follows from $128L\le128q$, $q\ge64$ and $\sqrt{32m}<s/100$. All earlier moves and the possible unpaired edge together occupy at most $m$ edges. Alice plays the prescribed attack. A departure must occur within $\binom k2$ rounds or Alice wins even against unrestricted replies. In case of a departure start a new phase.

Let $t_j$ be the number of completed rounds after $j$ departures, with $t_0=0$. Since $(u+1)^2/2\le u^2+1$, the phase bound gives

$$
t_{j+1}\le65t_j+D,\qquad D=(128L)^2+33.
$$

Induction gives $t_j\le D(65^j-1)/64$. As long as $65^j\le 1+32(n/10^6-1)/D$, the next phase can therefore be launched. This gives the claimed logarithmic bound. $\square$

## 6. Scope and references

The argument uses a fixed pairing during each attack. Frequent departures can invalidate the forced image of a red clique. The proof therefore excludes a family of strategies for Bob and does not establish a winning strategy for either player in the unrestricted game. The defensive potential is the standard Erdős–Selfridge method, used here with the blocking player to move.

* T. F. Bloom, [Erdős Problem 778](https://www.erdosproblems.com/778), part (i).
* P. Erdős and J. L. Selfridge, [On a combinatorial game](https://doi.org/10.1016/0097-3165(73)90005-8), Journal of Combinatorial Theory, Series A 14 (1973), 298–301.
* A. Malekshahian and S. Spiro, [On a clique-building game of Erdős](https://arxiv.org/abs/2410.18304), Theorem 1 on the density of board sizes for which Bob wins.
* S. Cambie and M. Provoost, [On edge-colouring-games by Erdős, and Bensmail and Mc Inerney](https://arxiv.org/abs/2505.03497), Proposition 9 on small boards and transfer by three vertices.
