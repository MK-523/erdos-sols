# Regular four-cycle-free graphs at consecutive orders

**Lean proof and independent finite checker.** [Star11Rows.lean](lean/Star11Rows.lean) proves the interval for the characteristic-two field inputs. [Stars11.lean](lean/Stars11.lean) gives the Ramsey consequence, including arbitrarily late square star examples at every positive loss. The general numerical statement uses the classical existence of fields at powers of two. The self-contained Lean tower supplies orders $2^{2^r}$. The [Lean obstructions](README.md) concern a different question, including how close the entire incidence matrix can be to the adjacency matrix. Here deletion of incidences is allowed.

## Theorem

Let q be a power of two and let d be even with $4\le d\le q-2$. At **each integer order**

$$(q-1)(d+1)\ \le N\le\ qd+2q-2$$

there exists a simple d-regular graph without a four-cycle. In particular

$$R(C_4,K_{1,N-d})\ge N+1.$$

Indeed the complement has degree $N-1-d$. Throughout, the star parameter counts leaves.

## The ambient graph

Work over $\mathbb F_q$. Take affine vertices $(u,b)$ and extra vertices $I_u$ for nonzero u. Join distinct affine vertices $(u,b),(v,h)$ if $b+h=uv$. Join $I_u$ to the affine vertices with first coordinate u. There are no other edges.

Two distinct affine vertices with different first coordinates have at most one common neighbor. Its first coordinate is fixed by subtraction, then its second coordinate is fixed. Those with equal first coordinate have no common affine neighbor and at most one common extra vertex. For an affine vertex and $I_u$ the first coordinate of any common neighbor is prescribed, so at most one works. Distinct extra vertices have disjoint neighborhoods. This proves four-cycle-freeness and applies to every subgraph below.

## The regular starting graph

On $\mathbb F_q\setminus\{0,1\}$ the map $V(b)=b/(b+1)$ is an involution without fixed points. Take d elements A in whole V-pairs. Choose another perfect matching $\pi$ of A with no edge in common with V. To do this write the V-pairs as $(a_i,b_i)$, and match $a_i$ with $b_{i+1}$ cyclically. There are at least two pairs.

Keep $(u,b)$ for $u\ne0$ and $b\in A$, as well as all $q-1$ extra vertices. Each affine vertex has exactly one affine neighbor for each other label $h\in A$, and one extra neighbor. Each extra vertex has d neighbors. The initial order is $(q-1)(d+1)$.

## Two independent additions

**Any number j from zero through q−1.** Choose a set T of j nonzero field elements closed under inversion. Only 1 is fixed, so use j/2 inverse pairs if j is even, and include 1 and use $(j-1)/2$ pairs otherwise. For every $t\in T$, add $(t,0)$ with its d neighbors

$$x(t,b)=(b/t,b),\quad b\in A.$$

All displayed old vertices are distinct as $(t,b)$ varies. Delete the edges matching $x(t,b)$ with $x(1/t,V(b))$. This prescription is an involution with no fixed point. The required edges exist because $bV(b)=b+V(b)$. Each affected old vertex gains and loses one edge.

**Either zero or d more vertices.** To add d, insert $(0,b)$ for every $b\in A$. For each unordered pair $\{b,h\}$ of $\pi$, order its labels once and choose any d distinct nonzero u. For each chosen u put $v=(b+h)/u$. Replace the old edge from $(u,b)$ to $(v,h)$ by the two edges

$$(u,b)\sim(0,b),\qquad (v,h)\sim(0,h).$$

The v are distinct and nonzero. Each inserted vertex gets degree d and every old degree is preserved. No deleted edge was deleted in the first operation, since its label pair belongs to $\pi$ instead of V. All added edges are in the ambient graph. This verifies both operations even when the sets of affected old vertices overlap.

The possible increments $[0,q-1]$ and $[d,d+q-1]$ cover all integers from zero through $d+q-1$, proving the claim.

## Square parameters

Set $c\ge1$, $q\ge 2c+4$, $k=q-c$, $d=q-2c=k-c$. The starting order is $qd+2c-1$. To obtain $k^2$ add $(c-1)^2$ vertices. To obtain $k^2+d$ add $(c-1)^2+d$ vertices. Both choices work whenever $(c-1)^2\le q-1$. The latter gives

$$R(C_4,K_{1,k^2})\ge k^2+k-c+1.$$

This supplies examples at arbitrarily large roots **for every fixed positive c**. These roots have the special form $2^m-c$. This condition leaves open the question of existence at all sufficiently large admissible roots.

## Checks and scope

Run `node check-interval.mjs` in this folder. The checker constructs the actual adjacency sets. It checks simplicity, symmetry, degree, and all two-step walks between distinct endpoints. The last test fails if an endpoint is reached twice from one start. It tests every allowed (d,N) for q=8,16,32 and selected cases at q=64. The field moduli are found by checking multiplicative inverses. The 878 cases below passed.

| q | Graphs checked | Cases with N−d a square of the specified form | Largest N |
| ---: | ---: | ---: | ---: |
| 8 | 26 | 2 | 62 |
| 16 | 150 | 4 | 254 |
| 32 | 686 | 6 | 1022 |
| 64 | 16 | 1 | 4094 |

The ambient field graph is a standard polarity construction. This note makes no priority claim for the numerical Ramsey bounds or the regularization. Compare [Polarity graphs and Ramsey numbers for C4 versus stars](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X) and the [regular-factor reduction](https://aixiv.online/abs/2612.01475).
