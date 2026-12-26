# Waiting times for three-mark representations

This note gives a finite lower bound on collisions in an arbitrary increasing list in terms of a statistic of its prefix marks. It also bounds the mean of a family of waiting times under the hypothesis of at most $(m+1)/2$ collisions. The waiting times can have different lengths at every mark. The argument is by hand. It does not establish the desired collision bound for all lists of positive density.

## 1. Setup and main consequence

Take integers $1\le a_1<\cdots<a_m\le n$, with $m\ge1$, and write
$$
 S_i=\sum_{j=1}^i a_j,\qquad A=\{S_0,\ldots,S_m\},\qquad M=m+1,\qquad D=S_m .
$$
For $v>0$ let $r(v)$ count ordered pairs of marks with difference $v$. The number of ordered pairs of distinct nonempty blocks with the same sum is
$$
 T=\sum_{v>0}r(v)(r(v)-1).
$$
We count only nontrivial three-mark representations, over the integers, by
$$
 U(z)=\#\{(x,y,w)\in A^3:x-y+w=z,\ x\ne y,\ w\ne y\}.
$$
In particular
$$
 \sum_{a\in A}U(a)=2T. \tag{1}
$$
Indeed $x-y=a-w$ is a nonzero signed difference and $w\ne y$ excludes the identical representation. Both signs contribute $T$.

Fix $\lambda\ge0$ and start a clock at each mark. Stop the clock as soon as the strictly subsequent integers have accumulated more than $\lambda m$ nontrivial representations in total. More precisely, put
$$
 \tau_i=\min\left\{h\ge1:\sum_{u=1}^h U(S_i+u)>\lambda m\right\},
 \qquad H_i=\min(\tau_i,a_{i+1})\quad(0\le i<m),
 \qquad H_m=\tau_m,
$$
with minimum of the empty set taken as infinity. For fixed positive density, all these times are finite once $n$ is large enough.

**Theorem.** Fix $\delta>0$ and $\lambda\ge0$. Suppose $m\ge\delta n$ and $T\le M/2$. For every fixed integer $k>\lambda$,
$$
 \boxed{\ \sum_{i=0}^m H_i\ \le\
 \frac{k(k+1)}{k-\lambda}\frac{D}{m}
 +O_{\delta,\lambda,k}(n^{2/3}) .\ } \tag{2}
$$
In particular the mean of the stopped times $H_i$ is bounded independently of $n$. At most $O_{\delta,\lambda}(\sqrt n)$ clocks hit the next mark strictly before reaching the target. Removing just these clocks gives the same bound for the original times $\tau_i$ on the remaining indices. The proof also gives $\max_i\tau_i\ll_{\delta,\lambda} n^{2/3}$ without any restriction on $T$.

For $\lambda=0$ no clocks need be removed, at the cost of the error term in (2). Thus under $T\le M/2$ the **sum of all first positive waiting times** is at most $2D/m+O_\delta(n^{2/3})$. More generally this leading constant $2$ still works with a common target of $o(n^{1/3})$ representations, with error $o_\delta(n)$. The target can be a constant multiple of $n^{1/3}$ if only a bounded mean is required.

## 2. A packing inequality with variable intervals

The following finite estimate is independent of any positive-density assumption. Choose arbitrary positive integers $H_0,\ldots,H_m$ with $H_i\le a_{i+1}$ for $i<m$ and no upper restriction on $H_m$. Write
$$
 W=\sum_i H_i,\quad H_*=\max_i H_i,\quad
 B=\sum_i\sum_{u=1}^{H_i-1}(H_i-u)U(S_i+u).
$$
For every integer $k\ge1$,
$$
 \boxed{\ 2H_*T\ \ge\ 2kmW-k(k+1)(2D+H_*)-2B .\ } \tag{3}
$$
In particular, a right side exceeding $M H_*$ forces the requested $T>M/2$. The proof gives the sharper left side $\sum_i H_i U(S_i)$ in (3) as well.

**Proof.** Form the multiset
$$
 S_i-w+t,\qquad w\in A,\quad w\ne S_i,\quad 0\le t<H_i .
$$
Let $f(z)$ denote its multiplicities. Its size is $mW$ and it lies in the interval of $2D+H_*$ integers from $-D$ to $D+H_*-1$. The inequality $(f-k)(f-k-1)\ge0$ for integer $f$ gives
$$
 \sum_z f(z)^2\ \ge\ (2k+1)mW-k(k+1)(2D+H_*).
$$
Count the same sum using pairs $(i,w,t),(j,w',t')$ with equal displayed value. When $t=t'$, the identical pairs contribute $mW$. All other equal-shift pairs contribute at most $\sum_i H_i U(S_i)$. Indeed for a fixed $i$ they satisfy $S_j-w'+w=S_i$, with $w\ne w'$ since otherwise the two pairs are identical.

When $t>t'$, put $u=t-t'$. The identity becomes
$$
 S_j-w'+w=S_i+u.
$$
The right side is strictly between two consecutive marks, or beyond the last mark. Thus $w\ne w'$, and $S_j\ne w'$ by construction. Each triple counted by $U(S_i+u)$ allows at most $H_i-u$ values of $t'$ even before imposing the upper bound from $H_j$. This gives at most $B$ pairs. The opposite order costs the same. Altogether
$$
 \sum_z f(z)^2\le mW+\sum_i H_i U(S_i)+2B\le mW+2H_*T+2B.
$$
Combining the inequalities proves (3).

For the clocks in section 1, $B\le\lambda m W$ by the stopping rule. Consequently
$$
 2(k-\lambda)mW\le k(k+1)(2D+H_*)+2H_*T . \tag{4}
$$
The simultaneous use of all the $H_i$ avoids a logarithmic loss from summing separate estimates for the number of long waits at each scale.

**Optimizing all lengths separately.** Put $C_i(j)=\sum_{u=1}^j U(S_i+u)$, including $C_i(0)=0$. For a positive integer $Q$, put $q_i=\min(Q,a_{i+1})$ for $i<m$ and $q_m=Q$. The following finite inequality measures every shortfall from $km$ at once, where $x_+=\max(x,0)$:
$$
 \boxed{\ \sum_i\sum_{j=0}^{q_i-1}(km-C_i(j))_+
 \le \frac{k(k+1)}2(2D+Q)+QT.\ } \tag{5}
$$
Indeed $kmW-B=\sum_i\sum_{j=0}^{H_i-1}(km-C_i(j))$. On $0\le j<q_i$ the summands are nonincreasing and the first is positive. Choose $H_i$ to retain precisely the positive ones and use (3). This also gives a finite collision certificate by solving (5) for $T$. It requires just the three-mark counts away from the original marks.

## 3. A finite version that needs no Fourier analysis

One can stop every clock at $n$ as well as at the next gap. Then $H_*\le n$, and (4) immediately gives $W=O_{\delta,\lambda}(n)$ for $m\ge\delta n$ and $T\le M/2$, regardless of whether any uncapped clocks might be infinite. Here and below a clock counts integer steps starting at one.

There is also a direct bound for the **uncapped first positive wait**. For $i\ge1$ and every $1\le j\le i$ the representation
$$
 S_i+a_j=S_i-S_{j-1}+S_j
$$
is nontrivial. Interchanging the two positive terms gives another when $j<i$. These account for at least $2i-1$ representations at shifts $1\le u\le a_i$. Hence the first positive wait at $i\ge1$ is at most $a_i$ and satisfies the packing restriction. At $i=0$ the representation $2S_1=S_1-S_0+S_1$ gives $\tau_0\le2a_1$. Take $H_0=\min(a_1,\tau_0)$ and $H_i=\tau_i$ otherwise in (3), with $k=1$ and $B=0$. This proves
$$
 \sum_i\tau_i\le \frac{2D}{m}+\frac{(1+T)n}{m}+a_1\qquad(\lambda=0).
$$
No density hypothesis is needed here.

## 4. A uniform upper bound on the longest wait

We give the analytic detail needed for the error in (2). Fix $\delta>0$ and suppose $m\ge\delta n$. For some $C_\delta,c_\delta>0$, put $H=\lceil C_\delta n^{2/3}\rceil$. For all sufficiently large $n$ and every integer $z\in[0,D]$,
$$
 \sum_{u=1}^H U(z+u)\ge c_\delta nH . \tag{6}
$$
This uses strict increase, with no assumption on equal differences.

Take $s=\lfloor\delta^2 n/16\rfloor$ and use only the marks $S_{s+1},\ldots,S_m$, of counting measure $\mu$. For large $n$ their gaps and the preceding gap $a_{s+1}$ lie in $[c_\delta n,n]$. We have $D\ge m(m+1)/2$ and $S_s\le D/8$. Let $\nu$ be the sum of the uniform probability measures on $[S_{j-1},S_j]$ for $s<j\le m$. Its density on $[S_s,D]$ is at least $1/n$ almost everywhere.

Write $\widetilde\nu$ for reflection in zero. The density of $\nu*\widetilde\nu*\nu$ is $\gg_\delta n$ on $[0,D+H]$. In fact, given $v$ in that interval take $y$ within $D/32$ of $D/2$ and $x$ within $D/32$ of $(v+D/2)/2$. Then $w=v+y-x$ and the chosen $x,y$ all lie in $[S_s,D]$ for sufficiently large $n$. The area of choices is $\gg D^2$ and the product density is at least $n^{-3}$.

Fix a smooth nonnegative function $\phi$ supported in $(0,1)$, bounded by one, with positive integral. The continuous triple integral against $\phi((v-z)/H)$ is therefore $\gg_\delta nH$. We now estimate its difference from the corresponding integral with $\mu$ replacing $\nu$.

Use $e(t)=\exp(2\pi\mathrm i t)$, $F(\theta)=\widehat\mu(\theta)=\int e(\theta v)\,d\mu(v)$ and $G=\widehat\nu$. For $0<\theta\le1/(2n)$,
$$
 |F|+|G|\ll_\delta\min(n,1/(n\theta)),\qquad
 |F-G|\ll n^2\theta.
$$
The difference estimate follows by moving each point by at most $n$. For $F$ telescope
$$
 e(\theta S_j)=
 \frac{e(\theta S_j)-e(\theta S_{j-1})}{1-e(-\theta a_j)}.
$$
The reciprocal denominator has constant real part and monotone imaginary part on $0<\theta a_j\le1/2$, with absolute value and total variation $O_\delta(1/(n\theta))$. For $G$ integration on each gap and summation by parts use the decreasing density bounded by $O_\delta(1/n)$, giving $|G|\ll_\delta1/(n\theta)$ for every $\theta>0$.

For $1/(2n)\le\theta\le1/4$,
$$
 |F(\theta)|\ll n\sqrt\theta.
$$
The increments $\theta a_j$ are increasing with spacing at least $\theta$. There are $O((1+n\theta)(1+\theta^{-1/2}))$ increments within $\sqrt\theta$ of an integer. For the others, apply the same telescoping formula separately on each interval $[b+\sqrt\theta,b+1-\sqrt\theta]$ with $b$ integral, at cost $O(\theta^{-1/2})$ per interval. These two bounds give the claim. Also
$$
 \int_h^{2h}|F(\theta)|^2\,d\theta\ll_\delta nh+\log(2n)
$$
for every $h>0$. Expand the square and use $|S_j-S_i|\gg_\delta n|j-i|$ for the retained marks to sum the off-diagonal bounds $1/(\pi |S_j-S_i|)$.

Fourier inversion bounds the comparison error by a constant times
$$
 H\int_0^\infty (1+H\theta)^{-4}
 \left|F^2\overline F-G^2\overline G\right|\,d\theta .
$$
At $\theta\le1/(2n)$ factor the difference of products, using the small-angle bounds above. The resulting contribution is $O_\delta(H\log(2n))$, splitting at $1/n^2$. Above $1/(2n)$ the $G$ term costs $O_\delta(H/n)$. On dyadic intervals $[h,2h]$ between $1/(2n)$ and $1/4$ the $F$ term costs in total
$$
 \ll_\delta Hn\sum_h
 \frac{\sqrt h(nh+\log(2n))}{(1+Hh)^4}
 \ll_\delta n^2 H^{-1/2}+n\sqrt H\log(2n).
$$
For the last interval one can truncate at $1/4$. Above $1/4$ use the trivial bound $|F|\le n$ at cost $O(n^3/H^3)$. With $H=\lceil C_\delta n^{2/3}\rceil$, the term $n^2 H^{-1/2}$ divided by $nH$ is at most $C_\delta^{-3/2}$ and all other ratios tend to zero. Choose $C_\delta$ large enough. Finally the trivial triples $x=y$ or $w=y$ contribute at most $2M$ because the retained marks have spacing exceeding $H$. This proves (6).

## 5. Consequences and limitation

For fixed $\lambda$, (6) gives $H_*\le\max_i\tau_i\ll_\delta n^{2/3}$ once $n$ is sufficiently large in terms of $\delta,\lambda$. Insert this into (4) and use $T\le M/2$ to obtain (2). If the clipping at the next mark shortens $b$ clocks, their contributions to $W$ are $b$ distinct positive integers, so $b(b+1)/2\le W=O_{\delta,\lambda}(n)$.

Writing $H_i(\lambda)$ for the clipped times at the indicated level, the optimized inequality (5) gives
$$
 \int_0^k\sum_i H_i(\lambda)\,d\lambda
 \le k(k+1)D/m+O_{\delta,k}(n^{2/3}).
$$
Indeed choose $Q=H$ from (6) so every clock reaches the target by $Q$ for $\lambda\le k$. The left side times $m$ equals the left side of (5) by integration of the indicator $C_i(j)\le\lambda m$ over $0\le\lambda\le k$. Monotonicity of the clocks gives (2) as a corollary as well.

More generally let the target $\lambda m$ be replaced by any $V\ge0$ with $V=O(n^{1/3})$. By the $2i-1$ representations in section 3, clipping can shorten at most $O(1+V)$ clocks. Taking $k=1$ in (4) with $\lambda=V/m$ and adding the largest possible loss from (6) gives
$$
 \sum_i\tau_i\le 2D/m+O_\delta\big((1+V)n^{2/3}\big).
$$
In particular a low-energy list of positive density must accumulate a growing number of representations in bounded mean time even when every clock is retained.

These bounds are one-sided. The statistic uses the values of $U$ immediately after the marks. The desired collision count uses its values at the marks themselves. The estimates do not show that any clock must wait long enough to contradict (3), and they leave the arbitrary positive-density question unresolved.
