# A power saving for fourfold sums of thin sets

The finite estimate is proved in [Saving.lean](Saving.lean). The deduction for lists of fixed positive density is explained at the end.

## 1. Prediction with a finite exceptional set

Let $G=\mathbb Z/N\mathbb Z$. A set is thin if every nonzero directed difference has at most one representation. Define $\widehat A(r)=\sum_{a\in A}e^{2\pi ira/N}$. Take any four thin sets $A,B,C,D$ of size at most $n$ and set
$$
 R(t)=\#\{(a,b,c,d)\in A\times B\times C\times D:a-b-c+d=t\}.
$$
For $0<\varepsilon\le1$ define
$$
 H=\{r:|\widehat A(r)|>\varepsilon n/16\},\quad
 R_*(t)=\frac1N\Re\sum_{r\in H}\widehat A(r)\overline{\widehat B(r)}
       \overline{\widehat C(r)}\widehat D(r)e^{-2\pi irt/N}.
$$
The kept frequencies depend on $A$ alone. One exceptional set works for every shift for this quadruple of sets.

**Theorem (Echo357.power_saving).** Let $M,J$ be positive integers with $M\varepsilon\ge640$ and $J\varepsilon^4\ge1966080$. Assume $n^2\le N\le5n^2$ and
$$
 n\ge \max\{1024^J,\ M(6400/\varepsilon^2)^{2M}\}.
$$
Then $|H|\le J$ and there is an exceptional set $E\subseteq G$ with
$$
 \boxed{|E|\le 12800\,\varepsilon^{-2} M^{1/(2M)} n^{1-1/(2M)}}
$$
such that $|R(t)-R_*(t)|\le\varepsilon n^2$ for all $t\notin E$. The proof uses only standard Lean axioms. The thresholds are very large. Taking $M=\lceil640/\varepsilon\rceil$ gives a fixed power saving for each fixed accuracy.

## 2. Proof of the power bound

Put $K=N/n^2$ and $u_X=\widehat X/n$. For a thin $X$ and any set $T$, expanding the products via orthogonality gives
$$
 \sum_r|\widehat X(r)\widehat T(r)|^2\le N|T|(|X|+|T|).
$$
The zero difference contributes $|X||T|$ to the unscaled count, and each ordered pair of distinct elements of $T$ contributes at most one. In particular $\sum_r |u_X|^4\le2K$ for $|X|\le n$. For any $L$ with $1024^{|L|}|X|\le N$ the estimate $\sum_{r\in L}|\widehat X(r)|^2\le8N$ follows by taking a largest phase cell as $T$. See [Correlation.lean](../Correlation.lean) and [Mass.lean](../Mass.lean).

Take $k=\lceil128K/\varepsilon\rceil$ and a positive cutoff $y$ with
$$
 320 y^2\le\varepsilon^2,\qquad k(2K/y^2+2K)^{2k}\le n. \tag{1}
$$
There are three contributions to the omitted sum, normalized by $n^4$. First set aside every frequency with $|u_A|\le y$ for the small-factor estimate. The large and intermediate estimates apply on $y<|u_A|\le\varepsilon/16$.

**Large factors.** On the union of the high-frequency sets of $B,C,D$ we already have $|u_A|\le\varepsilon/16$ on omitted modes. Each high set has size at most $655360/\varepsilon^4$ by the fourth moment, so their union has size at most $J$. Use $|u_D|\le1$, Cauchy–Schwarz on $B,C$, and the phase cell estimate to bound this contribution by $\varepsilon K/2$.

**Intermediate factors.** Take $S$ to consist of the remaining omitted modes with $|u_A|>y$. For each $X$ among $A,B,C,D$, put $b_r=1_S(r)|u_X(r)|^2$. All four choices satisfy
$$
 \sum b_r\le y^{-2}\sum|u_A u_X|^2\le2K/y^2,\qquad 0\le b_r\le(\varepsilon/16)^2.
$$
In particular the cutoff only needs to apply to $A$. Let $h(x)=\sum b_r e^{2\pi irx/N}$. Symmetry gives a real function. Its powers have nonnegative Fourier coefficients and hence nonnegative averages, even for odd powers.

For every nonnegative polynomial test $P$ with nonnegative Fourier coefficients, orthogonality and $b_r\le |u_X(r)|^2$ give
$$
 \mathbb E hP\le n^{-2}\sum_{a,b\in X}P(a-b)\le K\mathbb E P+P(0)/n .
$$
Take $P=(h^j+2Kh^{j-1})^2$ for $1\le j\le k$. Write $m_j=\mathbb E h^{2j}$. The odd moments give $\mathbb E hP\ge4K m_j$, and $\mathbb E P\le2m_j+8K^2m_{j-1}$. Thus
$$
 m_j\le4K^2 m_{j-1}+(h(0)+2K)^{2k}/n,\qquad
 m_k\le2(4K^2)^k
$$
by (1). This uses the zero-difference contribution explicitly.

Suppose $B_0=\sum b_r^2>\varepsilon K/4$. Since $k\varepsilon\le129K$, $k\max b_r^2\le \varepsilon K/8<B_0/2$. In the expansion of $m_k$ as the squared norm of the $k$-fold convolution of $b$, take a tuple of distinct frequencies and any permutation of the same tuple on the other side. At each choice there is weight at least $B_0/2$ still available. All weights are nonnegative. Consequently
$$
 m_k\ge k!(B_0/2)^k>k!(\varepsilon K/8)^k>2(4K^2)^k,
$$
a contradiction. The last step uses $k!\ge(k/3)^k$ and $k\ge128$. The comparison is in Compare.lean, the permutation lower bound in Distinct.lean, and the intermediate-band bound in Band.lean. By the arithmetic–geometric mean inequality the four factors now contribute at most $\varepsilon K/4$ on $S$.

**Small first factor.** Consider the modes set aside at the start. For a set $T$ of shifts where the real error in this small part has one sign and magnitude greater than $\varepsilon K/4$, sum over $T$, take absolute values and use Cauchy–Schwarz. In unnormalized units this gives
$$
 |T|(\varepsilon N n^2/4)^2
 \le (yn)^2 (2Nn^2)N(n+|T|).
$$
Here we used the mixed estimate on $(B,C)$ and $(D,T)$. The two signs together give at most $640ny^2/\varepsilon^2$ exceptions under (1), with slack. This is the step in Approx.lean and Power.lean. The three errors combined give the stated tolerance after multiplication by $n^4/N$.

Finally take $m=(n/M)^{1/(2M)}/20$ and $y=m^{-1/2}$. The hypotheses give $m\ge320/\varepsilon^2$ and $k\le M$, so $k(2Km+2K)^{2k}\le M(20m)^{2M}=n$. Substitution gives the asserted bound. Uniform.lean and Saving.lean verify these steps.

## 3. What this forces in an arbitrary dense valid list

The following finite statement is Echo357.list_shifts in ListShift.lean. Put $N=4n^2+1$ and take a valid list of length at least $2v$ with $v=qd$ for positive integers $q,d$. Let $P$ consist of the first $v$ prefix marks starting with $S_0$, and $C$ of the next $v$. Their union is thin modulo $N$. If the size hypotheses from Section 1 hold and
$$
 \varepsilon n/16<v,\qquad
 32N q d^2\le v^4,\qquad
 4(q+1)\varepsilon Nn^2\le v^4,
$$
there is a labeling $b:P\to\{1,\ldots,q\}$, a set $H=\{r:|\widehat C(r)|>\varepsilon n/16\}$ of at most $J$ modes, and a set $E$ with
$$
 |E|\le(q+1)12800\,\varepsilon^{-2} M^{1/(2M)}n^{1-1/(2M)}
$$
with the following properties. Write $W(t)$ for the number of
$$
 c-p-c'+p'=t,\quad c,c'\in C,\quad p,p'\in P,\quad b(p)\ne b(p').
$$
Then
$$
 \boxed{0\in E,\quad W(0)=0,\qquad
  W(t)\ge v^4/(2N)\quad
  \text{if }t\notin E\text{ and }\Re e^{2\pi irt/N}\ge0\ \forall r\in H.}
$$
This equality is in $G$. For representatives $|t|\le 2n^2$ congruence is ordinary equality since $c-p$ and $c'-p'$ are positive sums at most $n^2$. They are distinct intervals because their starting labels differ. The finite bound for $W(t)$ is positive whenever it applies.

To prove it, partition $P$ into $q$ groups $P_i$ of size $d$. Apply the prediction theorem to $(C,P,C,P)$ and to $(C,P_i,C,P_i)$ for every $i$. The same modes are kept in all these predictions. Subtract the latter counts from the former to give $W$. On the indicated shifts, every term of the first prediction has nonnegative real part, with the zero term contributing $v^4/N$. The subtracted predictions together cost at most $8\sum_i |P_i|^2$ by the phase cell estimate. Outside the union of exceptional sets the prediction errors cost at most $(q+1)\varepsilon n^2$. The two numerical inequalities give the result. At zero the difference is unique, which forces $p=p'$ and $W(0)=0$. Thus the approximation must fail for at least one of the counts at zero.

For any fixed density $0<\delta\le1$ choose $q\ge2560/\delta^2$, $d=\lfloor\delta n/(2q)\rfloor$ and $0<\varepsilon\le\delta^4/(5120(q+1))$. Then $v\ge\delta n/4$ for all sufficiently large $n$ and the inequalities follow from $N\le5n^2$. The phase condition contains at least $N/1024^J$ shifts by taking differences from a fixed point of a largest phase cell. Hence a positive proportion of the shifts have quadratically many witnesses. This substitution is a hand corollary of the exact finite statement.

There is also a simultaneous version. For any thin set $T\subseteq G$, remove the first endpoint of each ordered pair of distinct members whose difference is in $E$. This costs at most $|E|$ members. A largest phase cell in what remains contains a subset $Q$ with
$$
 |T|\le |E|+1024^J|Q|
$$
such that every nonzero difference from $Q$ has the displayed lower bound on $W$. The finite selection argument is verified in Clique.lean. One can take $T$ to consist of a further block of prefix marks. The resulting identities relate three blocks and still do not force the required equality between two original blocks.
