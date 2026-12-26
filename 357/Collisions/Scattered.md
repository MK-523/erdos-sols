# Many equal block sums from scattered quadratic fits

Let $1\le a_1<\cdots<a_m\le n$ be integers. Write $S_i=\sum_{j=1}^i a_j$, with $S_0=0$, and let
$$
 r(v)=\#\{(i,j):0\le i<j\le m,\ S_j-S_i=v\},\qquad
 T=\sum_{v>0}r(v)(r(v)-1).
$$
Thus $T$ counts ordered pairs of distinct nonempty blocks with equal sum. We do **not** assume that the list has distinct block sums.

## Result

Fix $0<\delta\le1$ and $C\ge0$. Suppose a real polynomial $F$ of degree at most two satisfies
$$
 \#\{0\le i\le m:|S_i-F(i)|\le C\}\ge\delta n.
$$
The polynomial and the fitted indices may change with $n$. Put
$$
 B=\lfloor4C\rfloor+1,\qquad
 d=\max\{2,\lfloor B/\delta^2\rfloor\},\qquad
 b=4d-1,\qquad t=d+1.
$$
For all sufficiently large $n$, uniformly in the list and the polynomial,
$$
 \boxed{\displaystyle
 T\gg_{\delta,C}\frac{n^{1+1/b}}{(\log n)^{t+(2d+4)/b}}.} \tag{1}
$$
In particular $T>(m+1)/2$ for this class. The count comes from pairs whose four endpoints are fitted indices. The two block lengths are $2\ell p$ and $2\ell q$ for distinct primes $p,q$ in a single interval $(H,2H]$ and a common integer $\ell=O_{\delta,C}(1)$.

This is a written proof. It strengthens the earlier scattered-mark argument by counting many different common values of an auxiliary integer. A determinant estimate also improves the length scale. All ingredients are proved below. The proof does not show that every dense list has a positive fraction of its marks close to a quadratic.

## 1. Reduction to a family of prime lengths

All constants in the proof may depend on $\delta,C$. Let $f$ be the indicator of the fitted indices, extended by zero on the other integers. Write $\rho=n^{-1}\sum_i f(i)$, so $\delta\le\rho\le 1+1/n$.

For large $n$ we can write
$$
 F(i)=\alpha(i+\theta)^2+\gamma,\qquad
 \frac14\le\alpha\le A_0:=10/\delta,\qquad |\theta|\le10n.
$$
Indeed choose three fitted indices $x<y<z$ separated by at least $\delta n/4$, using the first, middle and last fitted indices. Since $S_i-i(i+1)/2$ has nondecreasing increments, the chord slope of $S$ on $[y,z]$ exceeds that on $[x,y]$ by at least $(z-x)/2$. The difference of slopes is also at most $n$. Replacing $S$ by $F$ changes the difference by at most $16C/(\delta n)$ and gives $\alpha(z-x)$, where $\alpha$ is the quadratic coefficient. This gives the claimed bounds on $\alpha$. The first chord slope of $F$ equals $\alpha(x+y+2\theta)$ and has absolute value at most $n+8C/(\delta n)$, giving the bound on $\theta$.

Take
$$
 H=\left\lfloor\left(\frac{n}{(\log n)^{2d+4}}\right)^{1/b}\right\rfloor,
 \qquad \varepsilon=\frac{t\delta^2-B}{10t}>0,\qquad
 M=\lceil 8/\varepsilon\rceil,\qquad \eta=\varepsilon/100.
$$
In particular $n\ge H^{4d-1}(\log H)^{2d+4}$. Select a set $P$ of primes in $(H,2H]$, all in a subinterval $[p_0,p_0+\eta H]$ with $p_0\ge H$, such that all fractional parts $\{p\theta\}$ belong to one interval of length at most $(B-4C)/(8MA_0)$. We can ensure
$$
 K:=|P|\gg_{\delta,C} H/\log H. \tag{2}
$$
This follows by two finite partitions and the elementary estimate in Section 5. We also use $K\ll H/\log H$ from that section. Set $r_p=\lfloor p\theta\rfloor$.

For each $p\in P$, the function $\sum_{j=0}^M f(x+2jp)$ is supported on at most $n+4MH+1$ integers. Apply Cauchy–Schwarz to this sum and expand its square. With
$$
 D_{\ell,p}=\frac1n\sum_i f(i-\ell p)f(i+\ell p)
$$
this gives
$$
 2\sum_{\ell=1}^M (M+1-\ell)D_{\ell,p}
 \ge \frac{(M+1)^2\rho^2}{1+(4MH+1)/n}-(M+1)\rho .
$$
Average in $p$ and divide by $M(M+1)$, the sum of the weights on the left. For large $n$, $(4MH+1)/n\le\varepsilon/4$ and $\rho/M\le\varepsilon/4$. Some common $1\le\ell\le M$ satisfies
$$
 \frac1K\sum_{p\in P}D_{\ell,p}\ge\delta^2-\varepsilon/2. \tag{3}
$$
Fix this $\ell$ throughout the proof.

## 2. Congruences at the two endpoints

For distinct primes $p,q\in P$, put
$$
 w_q(p)=(r_q-r_p)p^{-1}\pmod q .
$$
For any fixed $1\le s\le d$, use $\mathbb E^*_{p,Q}$ to denote uniform averaging over ordered tuples of distinct primes in $P$, the first prime $p$ followed by the ordered list $Q$ of $s$ primes. The needed estimate is
$$
 \mathbb E^*_{p,Q}\frac1n\sum_i
 f(i-\ell p)f(i+\ell p)
 \prod_{q\in Q} q\,\mathbf1_{i\equiv w_q(p)\pmod q}
 =\frac1K\sum_p D_{\ell,p}+o(1). \tag{4}
$$
The error is uniform in $\theta,f,\ell$ as above. Here and below $n$ tends to infinity with $\delta,C$ fixed.

Write $Z_{q,a}(x)=q\,\mathbf1_{x\equiv a\pmod q}-1$. Expand each factor of the product as $1+Z$. After marginalizing the unused primes, it suffices to show for each $1\le s\le d$ that
$$
 \mathbb E^*_{p,Q}\frac1n\sum_x f(x)f(x+2\ell p)V_{p,Q}(x)=o(1),\qquad
 V_{p,Q}(x)=\prod_{q\in Q}Z_{q,w_q(p)-\ell p}(x).
$$
This uses the change of variable $x=i-\ell p$. By Cauchy–Schwarz in $x$ and $n^{-1}\sum_x f(x)^2\le2$, the square of the absolute value is at most twice
$$
 \mathbb E^*_{p,Q}\mathbb E^*_{p',Q'}\frac1n\sum_x
 f(x+2\ell p)f(x+2\ell p')V_{p,Q}(x)V_{p',Q'}(x). \tag{5}
$$
The two tuples are independent, so primes may recur between them.

### 2.1. Overlapping lists

For a fixed $q$ and either sign, any value of $w_q(p)\pm\ell p$ occurs $O(\sqrt H)$ times. In fact a fixed value $R$ requires
$$
 r_p+pR\mp \ell p^2\equiv r_q\pmod q.
$$
If $p$ and $p+u$ both solve this with $1\le u<H$, subtract the congruences. There are only two possibilities for $r_{p+u}-r_p$. Each gives a linear congruence for $p$ with coefficient $\mp2\ell u$, a unit modulo $q$ for large $H$. The interval $(H,2H]$ has length less than $q$, so there are at most two such pairs for each $u$. Counting pairs proves the multiplicity bound.

Suppose $|Q\cap Q'|=j\ge1$. Discard the $f$ factors after restricting to an interval of length at most $n+1$ containing the support of $f(x+2\ell p)$. The absolute product of the $V$ factors has period at most $(2H)^{2s}\le n$. Its normalized sum on this interval is at most three times its full-period mean. By the Chinese remainder theorem that mean is at most a constant depending on $s$ times
$$
 \prod_{q\in Q\cap Q'}
 \left(1+2H\mathbf1_{w_q(p)-\ell p\equiv w_q(p')-\ell p'\pmod q}\right).
$$
Indeed the mean of $|Z|$ is at most two. The mean of $|Z_{q,a}Z_{q,a'}|$ is at most three for different residues and at most $q$ for equal ones.

Fix $Q,Q'$ and average over $p,p'$ subject to the individual exclusions. The probability of even one equality at a shared prime is $O_s(\sqrt H/K)$ by the multiplicity bound. The probability of $j$ common primes is $O_s(K^{-j})$. The total absolute contribution of this case to (5) is therefore
$$
 O_s\left(K^{-j}\left(1+H^j\sqrt H/K\right)\right)=o(1). \tag{6}
$$

### 2.2. Disjoint lists and simultaneous multiplicity

Fix the integer $h=p'-p$ and put $y=x+2\ell p$. The two $f$ factors become $g_h(y)=f(y)f(y+2\ell h)$, supported on $[0,n]$. For disjoint $Q,Q'$ the remaining product has one centered factor per prime of $U=Q\cup Q'$. Its residue vector has entries
$$
 w_q(p)+\ell p\quad(q\in Q),\qquad
 w_q(p+h)+\ell p-\ell h\quad(q\in Q').
$$
For fixed $h,Q,Q'$ a particular vector arises from at most
$$
 \mu_s=\begin{cases}O(\sqrt H),&s=1,\\ O(1),&s\ge2\end{cases} \tag{7}
$$
choices of $p$. The first bound follows from Section 2.1. For the second, partition the choices according to the at most two values of $c=r_{p+h}-r_p$. Write $R_q$ for the fixed residue at $q$. For $q\in Q$ the constraint is
$$
 r_p-\ell p^2+pR_q\equiv r_q\pmod q.
$$
For $q\in Q'$ it is
$$
 r_p-\ell p^2+pR_q\equiv r_q-c-hR_q-\ell h^2\pmod q.
$$
By the Chinese remainder theorem, in each part all the points $(p,r_p-\ell p^2)$ lie on one affine line modulo $L_U=\prod_{q\in U}q$. Three such points have an integer determinant, with a column of ones, divisible by $L_U$. Its absolute value is at most $\ell H^3+2H$, by writing $r_p=p\theta-\{p\theta\}$ and using the Vandermonde determinant. It is nonzero because the integer sequence $\ell i^2-\lfloor i\theta\rfloor$ has second differences at least $2\ell-1>0$. For $s\ge2$ and large $H$ this contradicts $L_U>H^{2s}$. Thus there are at most two points in each part, proving (7).

### 2.3. A sampling inequality and the disjoint contribution

For a function $g$ supported in $[0,n]$ with $|g|\le1$ write
$$
 P_g(\xi)=\frac1n\sum_{y=0}^n g(y)e^{2\pi i y\xi}.
$$
For all distinct reduced fractions modulo one with denominator at most $D$,
$$
 \sum_{\xi}|P_g(\xi)|^2\ll 1+D^2/n. \tag{8}
$$
Indeed these points have circular spacing at least $D^{-2}$. Take disjoint arcs $I_\xi$ of that length centered at the points, allowing shared endpoints. The fundamental theorem of calculus gives
$$
 |P_g(\xi)|^2\le D^2\int_{I_\xi}|P_g|^2+
                     \int_{I_\xi}|(|P_g|^2)'|.
$$
After summation, the second term is at most $2\|P_g\|_2\|P_g'\|_2$. Orthogonality of exponentials gives $\|P_g\|_2^2\le2/n$ and $\|P_g'\|_2\le2\pi n\|P_g\|_2$, as required.

For fixed $U$ write
$$
 C_U(a)=\frac1n\sum_y g_h(y)\prod_{q\in U}Z_{q,a_q}(y).
$$
Expanding each $Z_{q,a_q}$ as the sum of the nonconstant characters $e^{2\pi i j(y-a_q)/q}$ for $1\le j<q$, then using orthogonality in the residues $a_q$, gives
$$
 \sum_a |C_U(a)|^2
 =L_U\sum_{\xi:\,\operatorname{den}(\xi)=L_U}|P_{g_h}(\xi)|^2 .
$$
Every frequency has denominator exactly $L_U$ because each coordinate is nonzero modulo its prime. The frequency sets for different $U$ are disjoint. The inner averages in (5) with $p'=p+h$ are values of $C_U$ as in Section 2.2. By (7), each such value indexed by a residue vector is used at most $(2s)!\mu_s$ times, counting the possible divisions and orderings of $U$. Thus for fixed $h$ the sum of squares of the absolute inner averages over the admissible $p,Q,Q'$ is
$$
 \ll_s\mu_s H^{2s}(1+H^{4s}/n)
$$
by (8) with $D=(2H)^{2s}$. There are at most $K^{2s+1}$ summands. Apply Cauchy–Schwarz, sum over fewer than $2H$ choices of $h$, and divide by the total number of pairs of tuples, which is $\gg_s K^{2s+2}$. This bounds the absolute contribution of the disjoint case to (5) by
$$
 \ll_s\frac{H^{s+1}\sqrt{\mu_s}}{K^{s+3/2}}
      (1+H^{4s}/n)^{1/2}
 \ll_{\delta,C}H^{-1/2}(\log H)^{s+3/2}
       \sqrt{\mu_s}(1+H^{4s}/n)^{1/2}. \tag{9}
$$
For $s=1$ the bound tends to zero since $d\ge2$ and $\sqrt{\mu_1}\ll H^{1/4}$. For $2\le s\le d$, use $\mu_s\ll1$ and $H^{4s}/n\le H/(\log H)^{2d+4}$. The bound is then $O_{\delta,C}(H^{-1/2}(\log H)^{d+3/2}+(\log H)^{-1/2})$. Together with (6) this proves (4).

## 3. A positive fraction of successful tuples

Take ordered $t$-tuples of distinct primes from $P$. Given a tuple, let $L$ be the product of its primes and choose $y$ uniformly among integers satisfying $y\equiv r_p\pmod p$ at each prime in that tuple within the real interval
$$
 I=[p_0\theta-10\eta Hn-1,\ p_0(\theta+n)+11\eta Hn].
$$
This interval contains every $pi+r_p$ with $p\in P$ and $0\le i\le n$. Its length $W$ satisfies $p_0n\le W\le p_0n+21\eta Hn+1$. The number of allowable $y$ lies between $W/L-1$ and $W/L+1$. These are comparable to $nH/H^t$ since $L\le(2H)^t=o(nH)$.

Call $p$ in this tuple successful if $i_p=(y-r_p)/p$ satisfies $f(i_p-\ell p)f(i_p+\ell p)=1$. Conditional on the tuple, its probability of success is at least
$$
 \frac{np}{W+L}
 \left(\frac1n\sum_i f(i-\ell p)f(i+\ell p)
 \prod_{q\ne p\text{ in tuple}} q\mathbf1_{i\equiv w_q(p)\pmod q}\right).
$$
Indeed each successful center in the sum gives exactly one $y=pi+r_p$ in $I$, and the congruences impose precisely the required conditions at the other primes. The prefactor is at least $1-\varepsilon$ for large $n$ by the choices of $I,\eta$.

Take the tuple uniformly and use symmetry among its entries. By (3) and (4) with $s=d$, the expected number $J$ of successes is at least
$$
 t(1-\varepsilon)(\delta^2-\varepsilon)\ge t(\delta^2-2\varepsilon)
 = B+8t\varepsilon
$$
for large $n$. As $J\le t$, the probability of $J>B$ is at least $8\varepsilon$. Each tuple has $\gg nH/H^t$ allowable $y$. Consequently there are
$$
 \gg_{\delta,C} K^t nH/H^t \gg_{\delta,C} nH/(\log H)^t \tag{10}
$$
ordered tuple–integer pairs with $J>B$.

For a successful prime the actual block sum differs by at most $2C$ from
$$
 F(i_p+\ell p)-F(i_p-\ell p)=4\ell\alpha(y+\{p\theta\}).
$$
For the same $y$, all these actual sums therefore lie in an interval of length at most
$$
 4C+4MA_0\frac{B-4C}{8MA_0}<B.
$$
There are at most $B$ integers in such an interval. Thus $J>B$ gives a pair of equal sums from distinct primes. The lengths $2\ell p$ differ, so these blocks are distinct.

## 4. Counting distinct collisions

It remains to rule out overcounting from the unused primes. Let $k(y)$ be the number of primes in the **entire** set $P$ for which $y\equiv r_p\pmod p$. Use $(k)_j=k(k-1)\cdots(k-j+1)$. The Chinese remainder theorem at $t+1$ primes yields
$$
 \sum_{y\in I\cap\mathbb Z}(k(y))_{t+1}
 \le K^{t+1}\left(W/H^{t+1}+1\right)
 \ll_{\delta,C}\frac{nH}{(\log H)^{t+1}},
$$
since $H^{t+1}=O(nH)$ and $K\ll H/\log H$. On $k(y)>t$ we have $(k(y))_t\le(k(y))_{t+1}$. Such $y$ therefore account for a vanishing fraction of the pairs in (10). For all the remaining pairs, $k(y)=t$, so each $y$ occurs at most $t!$ times. There are $\gg_{\delta,C} nH/(\log H)^t$ distinct integers $y$ giving collisions.

Each successful block determines $p$ from its length and the fixed $\ell$, determines its center $i_p$ from its endpoints, and hence determines $y=pi_p+r_p$. Thus different $y$ give pairs that share **no block**. This proves (1) upon substituting $H$. In particular, even the number of different blocks participating in a collision is at least twice the number of distinct $y$ just obtained.

## 5. Elementary prime-count estimate

For completeness, put $\vartheta(x)=\sum_{p\le x}\log p$ over primes. For each positive integer $k$, the product of the primes in $(k,2k]$ divides $\binom{2k}{k}\le4^k$. For odd $N=2k+1$ we may add at most $\log N$ for one extra prime. Thus
$$
 \vartheta(N)\le\vartheta(\lfloor N/2\rfloor)+N\log2+\log N,
 \qquad
 \vartheta(N)\le 2N\log2+O((\log(2N))^2)
$$
by iteration. The central binomial coefficient satisfies $\binom{2H}{H}\ge4^H/(2H+1)$ because it is the largest term in the binomial expansion. In its prime factorization each prime power $p^j\le2H$ contributes either zero or $\log p$ to the logarithm, by the difference of the floor counts of multiples in the factorials. All contributions with $j\ge2$ together are at most $\sqrt{2H}\log(2H)$. Primes $2H/3<p\le H$ have zero first-power contribution. Therefore
$$
 \vartheta(2H)-\vartheta(H)
 \ge 2H\log2-\log(2H+1)-\vartheta(2H/3)-\sqrt{2H}\log(2H)
 \ge \tfrac23 H\log2-o(H).
$$
The first divisibility bound also gives $\vartheta(2H)-\vartheta(H)\le 2H\log2$. Dividing by the appropriate endpoint logarithms gives the two-sided estimate $\#\{H<p\le2H\}\asymp H/\log H$ used above.
