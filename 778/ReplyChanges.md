# How often must a winning strategy change its replies?

## Result

In the one-edge clique game on $K_n$, fix any deterministic strategy for Bob. At a history $p$ immediately before an Alice turn, write $F_p(e)$ for Bob's response if Alice chooses the free edge $e$. We use only histories with at least two free edges. Count a **change** in a round from $p$ to $p'$ if for some still-free edge $g$ one has $F_{p'}(g)\ne F_p(g)$. This includes the case when the former reply has become occupied.

**Theorem.** For every sufficiently large $n$, if Bob's strategy wins, some single play requires at least
$$
\left\lfloor\frac{n}{10^{11}k^2}\right\rfloor
\quad\text{changes},\qquad k=\lceil1024\log_2 n\rceil.
$$
Thus the number of such rounds in the worst case is $\Omega(n/(\log n)^2)$. We also prove the same lower bound on the number of departures from declared pairings, with the rules below. The proof gives a necessary condition on a winning strategy. Existence of such a strategy for all $n\ge3$ is unresolved here.

First consider a defense by declared pairings. Bob specifies a pairing of the free edges except at most one, and Alice knows the pairing. This pairing stays fixed until Bob plays something other than a prescribed mate, at which point he may declare a new pairing. A response to the single unpaired edge can also reset the pairing. We count only departures on moves for which a mate is prescribed. Section 6 removes the declaration hypothesis for the result about changes.

Write $L=\log_2 n$, $K=\binom{k}{2}$ and $E(S)$ for the edges spanned by $S$. We use an attack of at most $K$ rounds, with one protective move before each attack and one cleanup move after it. The protective move controls up to four blue replies. The other replies are confined to a set of edges on which they can increase the defensive potential by only a small amount after cleanup.

## 1. Finding an attack

Suppose at most $n/10^{10}$ edges have been claimed or set aside as unpaired. Let $X$ be the set of all their endpoints, and $H$ the set of vertices of current blue degree at least $L/4$. We have $|X|\le 2n/10^{10}$ and $|H|\le 8n/(10^{10}L)\le n/(10^6k)$ for large $n$. Write $F$ for the pairing.

**Lemma.** There is a $k$-set $S$ outside $X$ such that $E(S)$ contains no whole pair, $A=F(E(S))$ is not a $k$-clique, at most one edge of $A$ meets $H$, and each $x\in X$ has degree at most $k/4$ in $A$.

**Proof.** Use Sections 3 and 4 of [Pairing.md](Pairing.md), with the following modifications. Call a paired edge forbidden if its mate touches $H$. There are at most $n|H|$ such edges. From the set $U$ there, delete vertices of forbidden degree greater than $n/(1000k)$. This costs at most $2000k|H|\le 0.002n$ vertices, leaving more than $0.99n$, since the original deletion cost at most $8193|X|$.

A good edge must additionally be nonforbidden. The number of nongood neighbors per vertex in $U$ is at most $\Delta=n/(1000k)+2\sqrt n=o(n)$. In the extension argument allow one seed edge that is nongood but lies in at most $3\Delta+2$ bad triangles inside $U$. Exclude vertices forming a forbidden edge with the seed. Together with the exclusions for pairs, used vertices and the earlier extension, the total exclusions in $U$ are at most
$$
3n/(1000k)+3(3\Delta+2)+3+2k=o(n).
$$

Choose the sample as in Section 3 of the earlier note with probability $2k/n$. The estimates there give, with total failure probability below $0.07$, at least $3k/2$ sampled vertices, at most $k/4$ whole pairs, and image degrees at $X$ at most $k/4$. Their hypotheses still hold because at least $0.97n$ candidates remain, individual additions to the seed are admissible and all the previous degree restrictions are retained. The expected number of forbidden edges inside the sample is at most
$$
n|H|(2k/n)^2\le4k/10^6.
$$
By Markov's inequality we may also require at most $k/8$ such edges. Delete a sampled vertex for each whole pair or forbidden edge and trim to size $k$ including the seed. Only the exceptional seed edge may have a mate touching $H$.

If every extension had complete image, intersecting two extensions with exactly their seed in common would force the seed to have a triangular image. Section 4 of the earlier note then gives a contradiction. More explicitly, for any two incident good edges there are at least $|U|-3-3\Delta-2\sqrt n>4$ common choices of a fourth vertex completing both to admissible good triangles. The images of good stars must therefore be stars with distinct centers $\pi(u)$. For $u,\pi(u)\in U$ there are at least $2|U|-n-2\Delta-1$ choices of $v$ with $\pi(v)\in U$ and both $uv,\pi(u)\pi(v)$ good, so $\pi^2(u)=u$. At most $\Delta+1$ vertices are fixed. For a transposition $u,v$, at most $2\Delta$ third vertices $z$ fail a goodness test on $uz,vz$, at most one produces the mate of $uv$ and otherwise a bad triangle requires $\pi(z)=z$. Thus at most $3\Delta+2$ triangles on $uv$ in $U$ are bad. The exceptional seed allowance applies to an admissible $uvz$ with $uz,vz$ good. Its image must complete $u\pi(z),v\pi(z)$ to a triangle, implying $F(uv)=uv$, impossible. $\square$

## 2. Protecting earlier positions

A target is any $k$-set of vertices. It is live if it contains no red edge. Its weight is zero when it is dead, and otherwise $2^{-h/4}$ where $h$ is its number of free edges. Let $\Phi$ be the sum of the weights. A blue $k$-clique would contribute one.

At the start of each cycle Alice takes an edge of maximum exposure, the sum of the weights of the live targets containing it. This defensive move offsets **four** arbitrary blue moves if all other moves are omitted. Indeed, if the maximum exposure was $M$, the move subtracts $M$. Each blue move multiplies weights at its edge by $c=2^{1/4}$. The total gain from four blue moves is at most

$$
(c-1)(1+c+c^2+c^3)M=M .
$$

Even if other red moves are retained the bound still holds, since they only delete targets. The bound applies to each prefix of the four moves. In particular if $\Phi<1$, Alice can use the defensive rule alone to keep it below one as long as she likes.

## 3. A cycle of play

After Alice's defensive move and Bob's reply use $X,H,S,A$ from the lemma for the current pairing. Let $Y=V\setminus X$ consist of fresh vertices, and put $A_0=A\cap E(V\setminus H)$. The set $A_0$ has at most $K$ edges and contains no $K_k$. Choose a $k$-set $T_0\subset Y$ maximizing $|A_0\cap E(T_0)|$.

Alice tries to take every edge of $E(S)$, stopping at the first departure. If $|E(T_0)\setminus A_0|=1$, she orders her moves so that the **last** prescribed reply lies in $E(T_0)$. This is possible because $K-1>0$. In every other case use any order.

No blue $k$-clique in $Y$ can appear on or before the departure. No earlier colored edge meets $Y$. The prescribed replies in $Y$ all belong to $A_0$. A departure can add just one more edge, while the chosen last reply is absent from the prescribed replies actually made up to that moment. Thus even $T_0$ is safe. Every other $k$-set in $Y$ is missing at least two edges of $A_0$ if $T_0$ is missing just one, because two distinct $k$-sets together span at least $K+k-1$ edges in the union of their edge sets. If $T_0$ is already missing two or more, every other set is as well.

Whether the attack stops early or runs to completion, Alice now kills $T_0$ by taking a free edge in it if it is live. If it is already dead she plays any free edge. Bob replies. A whole cycle lasts at most $K+2$ rounds. The four-move bound accounts for at most one blue move of each of these types.

1. the reply to the opening defensive move,
2. the possible prescribed reply meeting $H$,
3. the possible departure in the attack, and
4. the reply to the move killing $T_0$ or its substitute.

All other blue moves belong to $A_0$. If Bob never departs during the attack, Alice has completed a red $k$-clique. The estimates below allow her to defend against a blue one for the rest of play.

## 4. The increase in potential

Write $\Phi_0$ for the potential at the start of a cycle and $\Phi_1$ for its value just after the first defensive move and reply. Thus $\Phi_1\le\Phi_0$. The targets using no edge of $A_0$ contribute in total at most $\Phi_0$ after the cycle, by the four-move bound.

For the remaining targets, start instead at the position with potential $\Phi_1$. Give all edges of $A_0$ to blue, disregard subsequent red moves except for the removal of $T_0$, and multiply the resulting bound by two. This suffices because at most three additional blue moves are counted separately and $c^3<2$. It remains to estimate the sum in this enlarged position before the factor of two.

### Targets entirely in $Y$

For $T\ne T_0$ put $j=|T\setminus T_0|$. The deficit $K-|A_0\cap E(T)|$ is at least $j(k-1)/4$ by the argument of Lemma 1 in the companion note, which only uses $|A_0|\le K$. The sum over these targets is at most

$$
\sum_{j\ge1}(kn\,2^{-(k-1)/16})^j=o(n^{-3}).
$$

### Targets using few vertices outside $H$

Put $t=|T\setminus H|$. We need only consider targets using some edge of $A_0$, so $t\ge2$. Suppose $t\le6L$. Write $D$ for the endpoints of $A_0$ and $r=|D\cap T|$. Then $r\ge2$ and $|D|\le k^2$.

For each such live $T$ replace the $r$ vertices of $D\cap T$ by any $r$ vertices of $Y\setminus (D\cup T)$, producing a live target $T'$. There are at least $\binom{\lfloor n/2\rfloor}{r}$ choices. Each removed vertex has blue degree less than $L/4$, hence the weight of $T$ at the stage with potential $\Phi_1$ is at most $2^{rL/16}$ times that of $T'$. Giving $A_0$ to blue increases it by a further factor at most $2^{r(r-1)/8}$. Each $T'$ arises from at most $\binom kr\binom{k^2}r$ choices of the two replaced sets. The ratio of the two counts is at most $(4k^4/n)^r$ for large $n$. Summing by $r$ therefore bounds the affected weight by
$$
\Phi_1\sum_{r=2}^{\lfloor6L\rfloor}(4k^4/n)^r 2^{rL/16+r(r-1)/8}
=o(1/n)\,\Phi_1 .
$$
Indeed the logarithm of the summand is convex, with base-two values $-15L/8+O(\log L)$ at 2 and $-9L^2/8+O(L\log L)$ at $6L$.

### Many vertices outside $H$, few fresh vertices

If $6L<t\le 3k/4$, the number of missing blue edges between $T\setminus H$ and $T\cap H$ is at least $t(k-t-L/4)$, since $A_0$ misses $H$. By concavity and the two endpoint estimates this exceeds $5kL$ for large $n$. The total weight is at most $n^k2^{-5kL/4}=o(n^{-3})$.

If $t>3k/4$ but $|T\cap Y|\le k/2$, more than $k/4$ vertices belong to $X\setminus H$. Each has blue degree at most $L/4+k/4$ even after adding $A_0$. Each thus misses at least $k/2$ neighbors inside $T$. Counting twice gives at least $k^2/16$ missing edges. These targets contribute at most $n^k2^{-k^2/64}=o(n^{-3})$.

### More than half the vertices fresh

Let $u=|T\cap Y|$ with $k/2<u<k$ and $h=k-u$. Each old vertex is missing at least $u-k/4$ edges to the fresh part after adding $A_0$, by the image degree bound. Choose a $u$-set $W_0\subset Y$ minimizing $d(W)=\binom u2-|A_0\cap E(W)|$. At most $kh+d(W_0)$ edges of $A_0$ lie outside $E(W_0)$. If $j=|W\setminus W_0|$, then
$$
d(W)\ge\max\{d(W_0),j(u-1)/2-kh-d(W_0)\}
\ge j(u-1)/4-kh/2.
$$

For $j\ge16h$, this is at least $jk/16$ for large $n$. The sum of $2^{-d(W)/4}$ over such $W$ is at most $\sum_{j\ge1}(kn2^{-k/64})^j<1$. For $j<16h$, at most $(kn)^{16h}$ choices of $W$ are possible. Accounting also for the $h$ old vertices and the missing cross edges gives at most
$$
2 n^h (kn)^{16h} 2^{-hk/16}\le 2n^{-31h}
$$
for each $h$, hence $o(n^{-3})$ in all.

## 5. Iteration

Including the factor of two from the exceptional replies, the uniform recurrence is
$$
\Phi_{\rm next}\le (1+o(1/n))\Phi_0+o(n^{-3}).
$$

Initially $\Phi\le n^k2^{-K/4}=o(n^{-3})$. Even $n$ applications of this recurrence keep the potential $o(1)$. A blue clique, once completed, cannot disappear, so the end-of-cycle bound excludes one at every earlier point of a completed cycle as well.

During the first $\lfloor n/(10^{11}k^2)\rfloor$ cycles at most $2(K+2)n/(10^{11}k^2)+1<n/10^{10}$ edges have been colored or set aside. The lemma always applies, and free edges remain for the defensive and cleanup moves. In any cycle without a departure during the attack, Alice has a red $k$-clique and can defend for the rest of the game by the potential rule. Otherwise there has been at least one departure per cycle. $\square$

## 6. Applying the result to arbitrary deterministic strategies

Use the definition of changed replies from [Section 4 of the group argument](Departures.md). No announcements are required in this version. At a history $p$ write $F_p(e)$ for Bob's reply to Alice's possible next edge $e$. Count a change in the round if, at the next Alice turn, the reply to some still-free edge differs from the one at $p$.

**Corollary.** If a deterministic Bob strategy wins, there is a play in which $\Omega(n/(\log n)^2)$ rounds change a reply.

**Proof.** Perform the defensive move of each cycle and then inspect the strategy at the resulting history $p$. If $F_p$ is an involution, it is a pairing. Launch the attack with this pairing and stop at the first round changing any reply. Up to and including that round Bob has used the prescribed mates, since all surviving replies were unchanged at the start of each round. If no such change occurs before the attack has finished, Alice can win by the potential argument. The cleanup and potential bounds still apply if the attack was interrupted by a change of a different reply.

Otherwise, take $e$ with $F_p^2(e)\ne e$ and play $F_p(e)$. Then $e$ survives with its former reply already taken, so a reply must change. End this cycle immediately. Including the preliminary defensive move there have been only two blue moves, and the four-move bound keeps the potential at most its starting value. Each cycle therefore either enables Alice to win or produces a distinct change. $\square$

This is a necessary property of a winning defense. It does not imply such a defense exists.
