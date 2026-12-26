# Three smaller games after seven blue spokes

Here is an eleven-vertex position in which Bob can guarantee a tie or better. Alice already has a four-clique. This is a result from a **partially played** board, with 40 free edges. Whether Bob can handle every variation from the empty board is a separate question.

* Write $Y=\{0,1,2,3,4,5,6\}$, $C=\{7,8,9\}$ and $W=Y\setminus\{2,3\}$.
* Blue has all seven edges from vertex $10$ to $Y$.
* Red has the six edges on $\{0,1,2,3\}$, plus $08$ and the edge between $7$ and $10$. Bob moves next.

## Inside the seven neighbors

Bob will form a blue triangle in $Y$, so with $10$ he gets a four-clique. At the same time every red four-clique in $Y$ must contain **both** $2$ and $3$.

To see this, put $U=\{4,5,6\}$. Pair $0i$ with $1i$ for each $i\in U$. Whenever Alice first touches a pair, Bob takes its mate. On the remaining edges within $Y$, Bob opens $45$ and takes another edge of $U$ on his next turn there. He takes the third edge if it is still free on his following turn there.

If Alice has taken an edge of $U$, Bob has a two-edge path in $U$ with center $c$ and leaves $p,q$. Use the three pairs

$$
\{c2,c3\},\quad \{p2,q2\},\quad \{p3,q3\}.
$$

At most one earlier Alice move on these six edges needs an answer. Take its mate first and then use the pairing as usual. Bob gets $cj$ for some $j\in\{2,3\}$, and also one of $pj,qj$, making a triangle with the path. Any red four-clique with three of the original four vertices and just one from $U$ must contain both $2,3$, by the first pairing. One with two vertices in $U$ must use $pq$, so it cannot use $2$ or $3$ by the last two pairs. It also cannot use both $0,1$. There is no red triangle in $U$.

## Between the two sets

For each $x\in C$, pair $x2$ with $x3$. This leaves at most one red neighbor of $x$ in $\{2,3\}$.

On the edges of $C$ and those between $C$ and $W$, Bob plays second. His aim is that $C$ is not a red triangle and that every red edge within $C$ has at most one common red neighbor in $W$. Remember that $08$ is already red. Bob's first move here is $78$ unless Alice took it, in which case he plays $89$.

* If Alice's first two moves here were not both within $C$, Bob takes a second internal edge. If neither was internal he takes $89$, leaving $79$. Otherwise take the only free internal edge. The only possible red edge $xy$ of $C$ now has at most two red edges in total from $x,y$ to $W$. For each untouched $w\in W$, pair $xw$ with $yw$. If two different columns each had one red edge, also pair the two missing partners. This leaves at most one common red neighbor in $W$.
* If Alice took two internal edges, they have the form $xy,xz$ with $y=8$ and $x\ne8$, since Bob's internal edge touches $8$. Bob takes $x0$. Split $\{1,4,5,6\}=P\sqcup Q$ into two pairs. For $p\in P$ pair $xp$ with $yp$, and for $q\in Q$ pair $xq$ with $zq$. Pair the two edges from $y$ to $Q$ with one another, and the two from $z$ to $P$ with one another. Each of $xy,xz$ has at most one common red neighbor in $W$.

## Why the three games suffice

A red five-clique cannot contain $10$, which has only three possible red neighbors. It cannot be contained in $Y$, since then it would have a four-subset omitting $2$. With exactly one vertex of $C$ it would have to use both $2$ and $3$, violating a pair. Two vertices of $C$ would require three common red neighbors in $Y$, and there are at most two. All three vertices of $C$ would require a red triangle there.

[Combine.lean](../Erdos778/Combine.lean) proves the strategy combination rule on arbitrary disjoint finite boards. If a board is exhausted, an extra turn on another board can be handled by strategy stealing. This also lets Bob ignore the last two spokes at $10$.

## Lean verification

[LocalNative.lean](../LocalNative.lean) proves `Erdos778.Local.seven_spokes`. The finite proof uses [independently generated strategies](factor.js) for the same three objectives. It does not require the particular move order of the hand proof. For example, the inside table opens $04$. [Local.lean](../Erdos778/Local.lean) verifies the replies. [Assemble.lean](../Erdos778/Assemble.lean) combines the strategies and checks coverage of every possible red five-clique.

| Edges used by the strategy | Positions | Reply links |
|---|---:|---:|
| Inside $Y$ | 2,638 | 5,377 |
| Inside $C$ and between $C,W$ | 6,485 | 19,173 |
| Between $C$ and $\{2,3\}$ | 27 | 54 |
| Total | 9,150 | 24,604 |

[Successful verification](https://github.com/MK-523/erdos-sols/actions/runs/51912070055) used native evaluation for the finite decisions, so those decisions trust the Lean compiler. To replay from the parent directory after the library build, run

```sh
node K11/factor.js
lake env lean -s 65536 -j2 "$PWD/LocalNative.lean"
```
