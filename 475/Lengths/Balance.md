# Centering and concentration for dense permutation tables

Let the $h$ rows be positions and the $h$ columns be labels. At most $\delta h$ cells in each row and column are forbidden. A legal permutation occupies no forbidden cell. Use probability proportional to the product of the weights of its cells. Allowed weights lie in $[1,e]$. Assume $h$ is sufficiently large and $\delta$ is smaller than an absolute positive constant. A legal permutation exists by choosing a permutation minimizing violations and swapping a violating position with one of the at least $h-2\delta h$ compatible positions.

## Centering

Assign a number $z_x\in[0,1]$ to each label $x$, with at least $h/10$ values in $[0,1/4]$ and at least $h/10$ in $[3/4,1]$. Write $\mu$ for their average. There are allowed weights in $[1,e]$ under which the value at each position has expectation exactly $\mu$.

For a vector $\beta\in[0,1]^h$ choose allowed weights $\exp(\beta_i z_x)$ in row $i$. Minimize the continuous function
$$
 F(\beta)=\log\sum_{\pi\ \mathrm{legal}}
 \exp\left(\sum_i\beta_i(z_{\pi(i)}-\mu)\right)
$$
on that cube. Its $i$-th derivative is $\mathbb E Z_i-\mu$, where $Z_i=z_{\pi(i)}$ with the weighted law. Adding a constant to all coordinates preserves $F$. If the range of a minimizer is less than one, translate it to the interior and we are done.

For two distinct rows $i,j$ the probability of a legal swap with $|Z_i-Z_j|\ge1/2$ is bounded below by an absolute $\eta>0$, uniformly over $\beta$. From any legal permutation, bring a low value into $i$ and a high value into $j$ by two disjoint transpositions. For each donor require its label to be allowed in both $i,j$, its row to accept the displaced label, and the row to differ from $i,j$. There are at least $h/10-3\delta h-2\ge h/20$ choices per donor. Low and high labels come from disjoint sets. At most $h^2$ choices reverse the operation at any output, and weights change by at most a factor $e^4$. Take $\eta=e^{-4}/400$.

Suppose the range of a minimizer is one. If its average coordinate is at most $1/2$, choose $i$ with $\beta_i=1$. For every other row $j$, pair permutations related by swapping the two rows whenever the swap is legal. On each pair the conditional expectation of $Z_i-Z_j$ is
$$
 d\,\tanh((\beta_i-\beta_j)d/2)\ge (\beta_i-\beta_j)d^2/4,\qquad d=|Z_i-Z_j|.
$$
This follows from the ratio of the two weights and $\tanh u\ge u/2$ for $0\le u\le1/2$. At each permutation at most $2\delta h$ rows cannot swap with $i$. Summing gives
$$
 h(\mathbb E Z_i-\mu)\ \ge\
 \frac{\eta}{16}\sum_j(\beta_i-\beta_j)-2\delta h
 \ \ge\ h(\eta/32-2\delta)>0
$$
when $\delta<\eta/64$. Decreasing this coordinate would reduce $F$. If the average is larger than $1/2$, choose $i$ with $\beta_i=0$ and apply the same calculation to $Z_j-Z_i$ and $\beta_j-\beta_i$. Increasing this coordinate would reduce $F$. Both are impossible, proving centering.

## Prefix concentration

For any allowed weights in $[1,e]$ and values in $[0,1]$, let $P_j$ denote the sum of the first $j$ values in the random permutation. With probability tending to one,
$$
 \max_j |P_j-\mathbb E P_j|\le\sqrt h\log h .
$$
We give the coupling details since the permutation is sampled subject to restrictions.

In any square subtable of size $N\ge h/4$, the probability that a given row takes a particular allowed column is at least $1/(4e^4 N)$. Indeed, for an allowed target $(i,x)$ let $j$ currently hold $x$ and let $y$ be in row $i$. If $j\ne i$, move $x$ to $i$, move the label of a third row $k$ to $j$, and put $y$ in row $k$. At least $N-2\delta h-2\ge N/2$ choices work and the weight ratio is at most $e^3$ in either direction. Given the output and $j,k$ the operation can be undone. Thus the probability of missing $x$ is at most $2e^3 N$ times the probability of holding it. This proves the stated bound. The transposed version holds as well.

Expose a fixed set of at most $h/2$ positions one by one. Compare two possible choices in the next row, conditional on the same history. After these choices, the two remaining matching problems have the same row set and differ in exactly one column each. Couple the rows receiving the two exceptional columns. While $N\ge h/4$, there are at least $N-2\delta h\ge N/2$ common possible rows, each with probability at least $1/(4e^4 N)$ on both sides. By assigning the common probability mass first, the rows can be made equal with probability at least $\gamma=1/(8e^4)$.

If the two rows agree, the residual tables coincide and the rest can be matched identically. Otherwise the tables now have identical columns and differ by one row each. Repeat with the roles of rows and columns exchanged. At each stage the conditional residual law is again a product-weighted matching on the remaining subtable. This procedure constructs a coupling of the two original conditional laws by using a coupling of the relevant marginals at each step, then recursing on the corresponding residual problems.

Each round removes one cell on each side. Its contribution to the difference of the two sums on the chosen set of rows is at most one in absolute value. The expected number of rounds above the cutoff is at most $1/\gamma$. Reaching the cutoff before agreement has probability at most $(1-\gamma)^{\lfloor h/4\rfloor}$, in which case the remaining difference is at most $h$. Including the initially exposed row, the possible next conditional expectations therefore differ by an absolute constant at most $C=2+1/\gamma$ for all sufficiently large $h$.

Apply the Azuma–Hoeffding inequality to the martingale of conditional expectations of the chosen sum. For $j\le h/2$ choose the first $j$ rows. For larger $j$ choose the complementary suffix and use the deterministic total. At any one rank the probability of a deviation greater than $\sqrt h\log h$ is at most $2\exp(-(\log h)^2/(2C^2))$. A union bound proves the assertion.

## Selecting the labels

In an interval of length $d$ containing at least $10h\lceil\log(2h)\rceil$ distinct labels, we can select $h$ in an interval of length $d'\le d$ with one of two properties.

* $d'\le d/h$.
* After rescaling that interval to $[0,1]$, each extreme quarter contains at least $h/10$ selected labels.

If one extreme quarter has fewer than $h/10$ labels, delete that quarter, reducing the length by a factor $3/4$. Within $4\lceil\log(2h)\rceil$ such deletions the first alternative holds, with more than enough labels remaining. If both extremes are populated earlier, keep $\lceil h/10\rceil$ labels from each and fill to $h$ arbitrarily.

In the first case any permutation has every prefix within $d$ of the prefix length times the mean. In the second case, for any sufficiently sparse table of bans as above, centering and concentration give allowed weights for which with probability tending to one every prefix is within $d\sqrt h\log h$ of that reference value.
