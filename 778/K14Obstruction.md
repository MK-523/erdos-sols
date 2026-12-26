# A shared winning edge after distinct openings on a partially colored $K_{14}$

In the clique game, each player claims one free edge per turn until the board is full. A **strict win** means having the larger final clique number. We ask which moves force a strict win for each color, considering each color as the next player in a separate analysis of the same position. In [Erdős problem 778(i)](https://www.erdosproblems.com/778) Bob can also win by tying.

One possible strategy argument starts from a balanced position where either color can win strictly if given the next move. If their winning moves are distinct, we can put both on the board. Either color can still win strictly if given the next move, since each can interpret the other move as the reply to its own opening. The following example shows where this argument can stop.

**Proposition.** There is a position on $K_{14}$ with 40 edges of each color and an involution of the vertices interchanging the colors. Red's unique strict-winning move is $01$ and Blue's is $23$. After coloring $01$ red and $23$ blue, the same involution still interchanges the colors. Each color now has the **same** unique strict-winning move, $89$.

## The position

Use vertices $0,1,\ldots,9,A,B,C,D$. A string of vertex names denotes the set of those vertices. In particular, $03$ is an edge. The red edges are

```text
03 08 09 0A 0C 18 19 1A 1C 24 25 26 27 2A 2C
34 35 36 37 3A 3C 47 48 49 4C 4D 58 5C 5D
6A 6B 78 7A 7B 8A 8C 9A 9C AD BD
```

The blue edges are their images under

$$
\pi=(0\ 2)(1\ 3)(4\ 6)(5\ 7)(8\ 9)(A\ B)(C\ D).
$$

The two lists are disjoint. The eleven free edges consist of

$$
p=01,\quad q=23,\quad r=45,\quad s=67,\quad t=89
$$

and $02,13,46,57,AB,CD$. The involution exchanges $p,q$ and $r,s$, and fixes $t$ as an unordered edge.

## Computing the possible cliques by hand

A potential red clique is a set containing no already blue edge. There are exactly six potential red five-cliques.

| Vertex set | Free edges needed in red |
| --- | --- |
| $23457$ | $q,r,57$ |
| $23467$ | $q,s,46$ |
| $2367A$ | $q,s$ |
| $0189A$ | $p,t$ |
| $2345C$ | $q,r$ |
| $0189C$ | $p,t$ |

To check exhaustiveness, consider the graph of red and free edges. Vertex $B$ has only four neighbors, $6,7,A,D$, with $6D$ absent. After deleting $B$, vertex $D$ has only four neighbors, $4,5,A,C$, with $AC$ absent. Neither vertex can occur in a five-clique.

Put $U=0189$ and $V=234567$. The graph on $U$ is complete, and that on $V$ lacks only $56$. This gives the first two rows of the table from $V$ alone. The remaining vertices $A,C$ are nonadjacent. Both see all of $U$, and their neighborhoods in $V$ are $2367$ and $2345$, respectively. This accounts for the last four rows.

It remains to exclude a five-clique meeting both $U$ and $V$. The neighborhoods in $V$ of $0,1,8,9$ are respectively $23,3,457,4$. Two vertices of $U$ have at most one common neighbor in $V$, and three have none. Hence the only four-clique meeting both sets inside $U\cup V$ is $8457$. No fifth vertex can join it, including $A$ or $C$.

There is no potential red six-clique. Its six distinct five-subsets would exhaust the table, but their union has more than six vertices. The same bound holds for Blue by symmetry.

## The four winning-move claims

By the table and the involution, a color reaches five exactly when it claims both edges of at least one pair in its row.

| Color | Pairs |
| --- | --- |
| Red | $\{q,r\},\{q,s\},\{p,t\}$ |
| Blue | $\{p,r\},\{p,s\},\{q,t\}$ |

Each of $p,q,r,s,t$ by itself gives its owner at least a four-clique. Indeed, take a five-clique needing just two free edges and omit one endpoint of the other edge. Thus if neither color reaches five, both reach four, since a color owning none of these five edges would leave all of them to the other player. A color wins strictly exactly when it reaches five while denying five to the opponent. The other six moves affect neither condition.

**Red moving first.** Red takes $p$. Unless Blue takes $t$, Red takes $t$ and wins. If Blue takes $t$, Red takes $q$ and then one of $r,s$ that is still available. In both cases every blue pair is blocked.

To see uniqueness, suppose Red opens anywhere else. Blue takes $p$. If neither $r$ nor $s$ was Red's opening, Blue can next take at least one of them and reach five. If Red opened at $r$ or $s$, Red must next take the other to prevent Blue from reaching five. Then Blue takes $q$, denying every red pair. These arguments cover openings among the six other edges as well. By the involution, Blue's unique strict-winning opening when moving first is $q$.

**After both openings.** With $p$ red and $q$ blue, only $\{p,t\}$ remains for Red and only $\{q,t\}$ for Blue. Whichever color takes $t$ wins strictly. Any other move hands this opportunity to the opponent. This proves the proposition.

The example concerns a partially colored board. A proof for the empty board could exploit further restrictions on the positions reached by the strategies under consideration. The example alone gives no winner from the empty $K_{14}$.

## Independent check

Run `node check-k14-obstruction.js` from this directory. The [dependency-free checker](check-k14-obstruction.js) enumerates all $2^{11}=2048$ assignments of the free edges, including those with unequal move counts. It computes the actual clique numbers, checks the pair criteria, and uses the actual scores in minimax over all legal moves for both choices of next player. No pruning based on the pair criteria is used.
