# Prescribed lengths with a polylogarithmic factor

Use the setup of [NearQuadratic.md](NearQuadratic.md). For distinct nonzero integers in $[-m-s,m]$ of total $s$ with $m,s\ge1$, fix at most $t$ positive interval lengths, $t\ge1$.

**Theorem.** There is an absolute $C$ such that
$$
 n\ge C(t+2)^2\log^{20}(t+2)
$$
suffices to keep all heights in $[-m,m+s]$ and exclude every zero-sum interval of a prescribed length. This includes intervals starting at the initial height zero. If the lengths include every possible nonempty zero-subset size, the resulting path has distinct heights.

The improvement comes from restricting the possible orders used in the repair step of [Local.md](Local.md). We give the modified argument below. The other ingredients are the original sweep and [Balance.md](Balance.md). The argument is a written proof.

## 1. A list of orders for each block length

Let $r\ge3$, $b=128r^2$, $B=4b$ and $b\le l\le B$. There is a list of at most $2Br$ permutations of $l$ positions such that for **every** rational vector space $V\subseteq\mathbb Q^l$ of dimension at most $r$ containing the constants, one listed order meets the following two conditions.

* No nonempty proper linear interval of length at least two has its indicator in $V$.
* A singleton whose indicator is in $V$ never occurs at an end.

Indeed take a uniform random permutation. There are at most $r$ singleton indicators in $V$, so the probability of a forbidden endpoint is at most $2r/l$. Complements preserve membership. It therefore remains to exclude cyclic intervals of lengths $2$ through $\lfloor l/2\rfloor$.

Choose at most $r$ coordinates on which restriction is injective on $V$. For $2\le k\le r$, at most $\sum_{i\le k}\binom ri\le\binom{r+k}k$ indicators of size $k$ are possible, by padding with a fixed initial segment of $k$ extra coordinates. Each specific cyclic interval of length $k$ has probability at most
$$
 \binom{r+k}k/\binom lk\le (2r/l)^k
$$
of giving one of these indicators.

The sum over those lengths and all starts is at most $4r^2/[l(1-2r/l)]$. For the remaining lengths use at most $2^r$ indicators of any size. The union bound contributes at most
$$
 l^2 2^r/\binom l{r+1}
 \le l^2 2^r (2r/l)^{r+1}
 =128r^4 l^{-2}(4r/l)^{r-3}.
$$
The total failure probability is below $1/2$. Membership of all Boolean vectors is determined by a basis of their span inside $V$ chosen among them. Pad this basis with zeros to $r$ entries. There are at most $2^{lr}$ possible descriptions. Taking $2Br$ independent permutations and applying the union bound gives the desired list. Fix a list for each length.

## 2. Restricted block operations

Take $h\ge 100rB$. Partition the $h$ positions into nominal blocks of lengths between $2b$ and $3b$. For example use $\lfloor h/(2b)\rfloor$ blocks as equal as possible. Allow each internal boundary to shift right independently by any distance from zero to $2r-2$. The new lengths belong to $[b,B]$.

An allowed operation uses such a shifted partition and a listed permutation in each block. Include the unchanged permutation as an additional operation on the entire sequence. For a fixed prefix cut, the set of positions supplying that prefix after an operation has at most
$$
 J=1+3(2r+1)^2\,2Br
$$
possibilities. Indeed a changed prefix has a shifted block straddling its cut. Only the nominal block at that cut or an immediate neighbor can give this block. There are at most $(2r+1)^2$ choices of shifted boundaries and $2Br$ listed permutations. Thus a test on any fixed interval has at most $J^2$ possible supports in the original positions by taking the difference of its two prefix sets.

## 3. Modified weighted permutation lemma

Use the test and weight hypotheses of [Local.md](Local.md) with the new $B$. Keep the incident-test bound $D$ for all orders obtained by at most $r$ transpositions followed by an arbitrary block operation of width at most $B$. It is enough to assume that bound with just the restricted operations. Require the following in place of the size and sparsity conditions of that lemma.
$$
 P=h/(64r),\qquad (2B+1)D_0\le P,\qquad
 h\ge100rB,\qquad h^{r-1}\ge (128 r B J^2 D)^r .
$$
In particular the cell weights are in $[0,\mathrm e]$, zero on the enlarged bans, and there are at most $P$ cells with weight below one in any row or column. The same conclusion holds with the final permutation passing the union of tests arising from **restricted** operations on the initial permutation. This suffices since the final order is one of them.

Here are the counting details. Sample an initial order $\sigma$ by product weight. The existence of a positive-weight order follows from the same two-cell exchange as in Local.md since $h>2P+1$. Form the union of all tests from restricted operations on $\sigma$. For each test include the supports of its interval from every restricted operation, whether or not that operation supplied the test. Mark a potential failure if the sum on that support in $\sigma$ equals the forbidden target. Use the original test cuts for incidence.

A record consists of the initial positive-weight order, one window of $B$ consecutive interior cuts, and an ordered tuple of $r$ potential failures incident with the window, with supports independent modulo constants. For each position form its vector of membership in these supports. Outside the $B$ positions on either side of each of the $2r$ interval endpoints, the membership vectors equal those for the original intervals. Thus at most $4rB$ positions are exceptional and the others have at most $2r+1$ distinct vectors. The largest class has size at least
$$
 (h-4rB)/(2r+1)\ge h/(4r).
$$

The vectors affinely span $\mathbb Q^r$ by the independence modulo constants. Choose $r$ positions whose differences from the largest class vector form a basis. Make these choices and all ties deterministic from the supports. Exchange their labels with distinct labels at positions in the largest class, insisting that both new cells have weight at least one. Each exchange has at least $h/(4r)-2P-r\ge h/(8r)$ choices and the output weight is at least $\mathrm e^{-2r}$ times the input weight.

Given the output, there are at most $h$ windows, $BD$ possible tests for each tuple entry and at most $J^2$ supports per test. Indeed the initial order is reachable by $r$ transpositions from the output, so the enlarged union in the incident-test hypothesis covers all those tests, even if supplied by different operations. The lists in Section 1 were fixed on positions independently of all labels. For fixed choices, the output sums on the supports minus the forbidden sums give a linear combination of the basis differences. Its coefficients are the changes at the chosen positions. This recovers their original labels, and their unique locations in the output identify every exchange.

Summing weights therefore bounds the probability of any record by
$$
 \mathrm e^{2r}h(BDJ^2)^r(8r/h)^r
 \le (\mathrm e^2/16)^r<1/2.
$$
Fix an order in the ambient event of probability at least $0.9$ with no record. Thus the potential failure rows incident with any window have rank less than $r$ modulo constants.

Mark all interior endpoints of tests that fail on their original intervals, using the unchanged operation for the support. In each window there are at most $2(r-1)$ marked cuts. Indeed choose a basis modulo constants from the failed original intervals incident there. Every marked cut is a change in at least one basis indicator. Choose each shifted boundary from its $2r-1$ options to miss the marks.

For each block take a window containing all its interior cuts. Restrict the span of that window's potential failures and the constants to this block. Its dimension is at most $r$. Choose a listed order by Section 1 on this space. The resulting order respects the original cell bans by the enlargement. If a test in the union fails and both cuts are block boundaries, the failure was already present on its original interval. At least one endpoint would be a marked internal boundary. Otherwise take a block with an endpoint strictly inside. Its nonempty proper portion of the interval has indicator in the restricted space by the definition of potential failures. This contradicts Section 1 for portions of length at least two. A singleton portion would have to be at a block end since the test length is at least two, also excluded. This finishes the modified lemma.

## 4. Application to the sweep

In [NearQuadratic.md](NearQuadratic.md) keep
$$
 H=32(t+1),\quad D=1024tH,\quad W=100(r+B+1),\quad
 \lambda=4\sqrt h\log h.
$$
Use the new parameters
$$
 r=\max(3,\lceil\log(t+2)\rceil),\quad b=128r^2,\quad B=4b,\quad
 h=\lceil K(t+2)^2r^{13}\rceil .
$$
Here $K$ is a sufficiently large absolute constant. The symbols $B,b$ in this application refer to block sizes. We check the changes to Sections 1 and 6 there.

* We have $J=O(r^5)$ and $128rBJ^2D=O(r^{13}(t+2)^2)$. Raising the latter bound to the power $1/(r-1)$ costs a bounded factor. Thus $h$ satisfies the record count and $h\ge100rB$.
* The enlarged table from Section 5 there has density
  $$
  O\left((2B+1)\frac{tH+(t+H)\lambda}{h}\right).
  $$
  Multiplying this by $r$ gives $O(1/(Kr^{10})+\log h/(\sqrt K r^{7/2}))$, uniformly small as $K$ increases since $\log h=O(r+\log K)$. Hence the new bound on $P$ and the sparsity threshold of Balance.md both hold.
* With $K$ fixed, $h\log(2h)(W\log(2H))^2=O((t+2)^2 r^{20})$. This covers the pool sizes in Section 1 and the linear threshold $H+8t+10$ of [Lengths.md](Lengths.md) by increasing $C$.

In particular $h$ dominates $tH+(t+H)\lambda$ by an arbitrarily large factor, as needed for the exception placement and the two preparations. Sections 2 through 5 of NearQuadratic.md now apply unchanged. The displacement estimate still holds since $(r+B)\Delta<a/10$ in the notation there. The incident-test bound is valid for the larger family of arbitrary block operations and hence for the restricted ones.

Use Balance.md exactly as in Section 6 there to supply the weighted ambient event and the enlarged cell bans. Apply the modified lemma. The final order is admissible because each prefix changes by at most $B\Delta<a/10$. It passes the test collection for its own walk. Together with the early sweep, the exception placement and the singleton table this excludes all collisions at the prescribed lengths, proving the theorem.
