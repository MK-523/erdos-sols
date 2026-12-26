# Many separated graphs at every sufficiently large loss

[Erdős problem 552(ii)](https://www.erdosproblems.com/552) asks if the savings $n+\sqrt n-R(C_4,K_{1,n})$ are unbounded. This question remains open. Here is an obstruction to a potential proof strategy, together with a counting criterion for the problem itself. Both results below have Lean proofs.

## A fixed number of missing classes

Set $N=k^2$. A loss-$c$ graph has $N$ vertices, has no loops, multiple edges or four-cycles, and is regular of degree $d=k-c$. Its defect graph joins distinct vertices whose neighborhoods are disjoint. A class consists of $d$ pairwise disjoint defect cliques of size at least $d+1$. Across classes, any two cliques meet in at most one vertex.

**Theorem.** Fix integers $a\ge1$, $c>4a+13$, $W,t\ge0$. Put $B=4a+13$, $b=c-(4a+8)$. There are arbitrarily large $k$ with no prime power in $[k-W,k+c-B]$ and at least

$$k^{aN}$$

loss-$c$ graphs on those same vertices with all the following properties.

* All the graphs are spanning subgraphs of one loss-$b$ graph. Each has $2(c-B)$ classes in its defect graph.
* After **every** relabeling, more than $aN$ undirected edges of either graph are absent in the other, for each distinct pair. Their symmetric difference is greater than $2aN$. In particular they are pairwise nonisomorphic.
* Write $Z_t(x)$ for the number of destinations of at most $t$ length-three walks starting at $x$, including repeated vertices. At every $x$, at least $c-b$ destinations other than $x$ have zero walks, and $Z_t(x)\le c+b+1$. Outside an exceptional set of at most $\min(4b^2k,2N/209)$ vertices, $Z_t(x)\le c-b+11$.
* For every $p\ge0$ with $16a+55+2p\le c$, turning any member into **any** simple four-cycle-free graph of minimum degree at least $k-p$ requires deleting at least $cN/14$ undirected edges, even with unrestricted additions. This last assertion is conditional on a target graph being given.

See [Fixed11.lean](lean/Fixed11.lean), the definitions of Fixed and Within, and the theorem E552.Ball.abundant. The graph list is indexed by $0\le i<k^{aN}$. The parameter $B$ is independent of $c$.

**Example.** Setting $a=1$ works for every $c\ge18$. There are $k^{k^2}$ separated examples with $2(c-17)$ classes. The deletion conclusion in this specialization applies for $c\ge71+2p$. Taking $c=6p+3$ works for every $p\ge17$.

**A second choice of parameters.** [Apart11.lean](lean/Apart11.lean) gives a polynomial threshold for the packing step when $b=20a+41$ and $c=26a+47$. Given a suitable loss-$b$ host at $k$ above that threshold, it produces $k^{aN}$ members with $2(c-6a-11)$ classes and applies the deletion bound at $p=a$. Such hosts exist unconditionally at arbitrarily large roots with no prime powers in $[k-W,k+20a+36]$. The polynomial bound concerns the counting step, not the first occurrence of a prime-power gap.

## Why a uniform exclusion fails

[Counter11.lean](lean/Counter11.lean) first supplies one example with **$2(c-5)$ classes for every $c>5$**. Given any finite range $6\le c\le C$, choose a progression of tower exponents via [ExactWindows.lean](../lean/ExactWindows.lean) so that $q=2^{2^{r+tn}}$ has an arbitrarily long interval free of prime powers immediately below it. The progression is common to the losses. The roots $k=q-c+4$ depend on the loss.

At the root $q-1$, [the interval construction](lean/Layers11Ramsey.lean) supplies a regular graph of degree $q-2$. Project it down by $j=c-5$ using [Net11Frame.lean](lean/Net11Frame.lean). The degree $k-c=q-2c+4$ is even. For $418c^2\le k$ this gives the required graph with $2j$ classes. The gap reaches $k+c-5=q-1$. In particular, for every $p\ge5$ the [repair condition](Robust.md) at $c=6p+3$ fails at arbitrarily large roots even with no prime powers through $k+6p-2$.

The proof of the theorem above starts with this construction at loss $b$, then passes to a lower degree. After shortening the lists of cliques in each class, [Trim11.lean](lean/Trim11.lean) preserves $2(b-5)=2(c-B)$ classes. The [deletion obstruction](Robust.md) applies at the new loss.

There is an important distinction between **arbitrarily large** roots and **every sufficiently large admissible** root. Existence at every sufficiently large root for even one fixed odd loss would give bounded savings. The [uniform class formulation](lean/Net11Equiv.lean) is equivalent to bounded savings. To prove unbounded savings, an exclusion at suitably selected roots would suffice.

## How the count works

Let $G$ be a loss-$b$ parent with $2(b-B_0)$ classes and let $b>B_0$. Fix $c>b$ with even $N(k-c)$. Write $g=k-b$, $d=k-c$. The estimates below assume $k\ge\mathrm{floorK}(b,c,t)$, the explicit expression in [Band11.lean](lean/Band11.lean). We first count labeled graphs and then account for all relabelings and small changes of edges.

1. **Keep one set of edges throughout.** [WindowPins11.lean](lean/WindowPins11.lean) chooses a single subgraph $K$ of maximum degree at most $z$. Every regular degree-$d$ factor of $G$ containing $K$ satisfies the required walk bounds. Outside the exceptional set the general upper bound is $c-b+2B_0+1$, giving $c-b+11$ when $B_0=5$. In particular $32c^2z\le k$ by [Finish11.lean](lean/Finish11.lean). The prescribed-degree theorem guarantees a factor containing $K$ in every remaining subgraph $R$ with $K\subseteq R\subseteq G$ and minimum degree at least $d+1$.
2. **Find many edges available for deletion.** For any integer $m\ge0$ with $2m+b+2\le c$, perform $mN$ deletions. After $i<mN$ deletions, the sum of degrees in $R$ is $Ng-2i\ge N(d+2)$. Let $A$ contain the vertices still above degree $d+1$. Then $c|A|\ge N$. By [Dense11.lean](lean/Dense11.lean), at least $Nk/(32c^2)$ ordered edges of $R$ lie inside $A$ and outside $K$. The key second moment, with $s=|A|$ and $E$ the ordered edges of $G$ inside $A$, is
   $$sg^2+s^2\le N(s+g)+2Eg.$$
   It follows from the at-most-one-common-neighbor condition. Passing from $G$ to $R$ loses at most $cs$ such incidences. Excluding $K$ costs at most $zN$ more.
3. **Shorten any proposed list.** Start with a list of labeled degree-$d$ factors covering all the pinned factors. Retain only candidates contained in the current $R$. Each survivor omits at most $cN$ ordered edges of $R$. Consequently some available edge is omitted by at most a $32c^3/k$ fraction of the survivors. Delete this edge and its reverse, and keep only that fraction. Both endpoints remain above or at degree $d+1$. [Prune11.lean](lean/Prune11.lean) and [Chain11.lean](lean/Chain11.lean) implement this induction. At the end a pinned factor exists, so at least one candidate survives. The original list length $D$ satisfies
   $$k^{mN}\le(32c^3)^{mN}D.$$
   This is the [supply theorem](lean/Supply11.lean). It uses no permanent estimate.
4. **Allow edit errors and arbitrary labels.** Suppose $l$ centers suffice to cover the family with at most $r$ undirected deletions and at most $r$ additions after relabeling. There are at most $N^N$ maps per center. For a fixed labeled center $F$ with a nonempty ball, at most $Nc+r$ edges of $G$ are outside $F$. For $H$ in the ball, describe the deleted edges $G\setminus H$ by an arbitrary subset of those $Nc+r$ edges and at most $r$ more edges of $G$. Among at most $kN$ edges there are at most $(2k)^r2^N$ subsets of size at most $r$. This follows by weighting each subset by $(2k)^{-|S|}$ and using $(1+1/(2k))^k\le2$. [BallSub11.lean](lean/BallSub11.lean) clears denominators. [BallOne11.lean](lean/BallOne11.lean) and [BallLabel11.lean](lean/BallLabel11.lean) prove that this gives a covering list.
5. **Extract a separated family.** Put $r=aN$. If $v\ge0$ is integral and $(32c^3)^m2^{c+2a+1}\le k^v$, combining the estimates gives
   $$l\ge k^{(m-a-2-v)N}\qquad(m\ge a+2+v).$$
   See [NetBound11.lean](lean/NetBound11.lean). While fewer centers have been selected, some allowed factor lies outside every ball already selected. This is [BallPack11.lean](lean/BallPack11.lean). The first theorem takes $m=2a+3$, $v=1$, $B_0=5$, and the polynomial version takes $m=3a+2$, $v=a$.

## An equivalent fixed-loss counting test

Let $U(k,c)$ count all isomorphism classes of loss-$c$ graphs on $k^2$ vertices. For **every integer $q\ge2$** the following are equivalent.

* The Ramsey savings are unbounded.
* For arbitrarily large fixed odd $c$, arbitrarily large $k$ satisfy
  $$U(k,c)^{2q}<k^{(q-1)c k^2}.$$

At $q=2$ the threshold is $k^{ck^2/4}$. The exponent coefficient approaches $1/2$ as $q$ increases.

[Criterion11.lean](lean/Criterion11.lean) formulates the upper bound by a finite list covering all graphs up to isomorphism. The list can contain repetitions. If the savings are unbounded, there are arbitrarily late roots with no graph at the designated loss, and the empty list suffices. If savings are bounded, [Net11Equiv.lean](lean/Net11Equiv.lean) supplies $B_0$ and a parent at loss $b=2B_0+1$ for every sufficiently large $k$. For $q(b+9)\le c$, take $m=\lfloor(c-b-2)/2\rfloor$. Accounting only for relabelings in the supply theorem gives at least $k^{(m-3)N}$ types for all sufficiently large $k$. Since $2q(m-3)\ge(q-1)c$, the proposed small list is impossible.

**Remaining gap.** No upper bound of this strength is known from the argument. In particular a count of factors of one parent is not a count across all possible parents. The [separate written argument](Counting.md) targets sharper asymptotics inside a parent. Those sharper estimates are outside the Lean claims here.
