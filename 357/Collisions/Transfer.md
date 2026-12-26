# From few collisions to a sequence with no collisions

**Status.** This is a hand proof. The adaptive random perturbation and its estimates have not been verified in Lean. This gives a reduction of the arbitrary-density problem. An upper bound strong enough to complete that reduction is still missing.

Let $1\le a_1<\cdots<a_m\le n$ be integers, with $m\ge1$. Set $S_0=0$ and $S_i=\sum_{j=1}^i a_j$. Let $r(v)$ count pairs $i<j$ with $S_j-S_i=v$, and put
$$
T=\sum_{v>0}r(v)(r(v)-1).
$$
Write $f(N)$ for the maximum length of a strictly increasing sequence of positive integers at most $N$ whose nonempty consecutive sums are all distinct.

**Transfer theorem.** There is an absolute constant $C$ such that
$$
\boxed{\quad \lceil m/2\rceil \le f\!\left(\left\lceil Cn(1+T)^{4/7}\right\rceil\right).\quad} \tag{1}
$$
All implicit constants below are absolute. The output keeps the number of gaps in the last half of the input. Its gaps may have different values.

For example, suppose $m\ge\delta n$ and $T\le(m+1)/2$ along an unbounded sequence of $n$ for a fixed $\delta>0$. Then $f(N)\gg_\delta N^{7/11}$ along an unbounded sequence of $N$, since we can take $N=\lceil C' n^{11/7}\rceil$ in (1). Consequently
$$
f(N)=o(N^{7/11})\quad\Longrightarrow\quad
\text{for every fixed }\delta>0,\ \ m\ge\delta n\ \Longrightarrow\ T>(m+1)/2
$$
for all sufficiently large $n$. The same argument would even force $T/n\to\infty$ uniformly at each fixed positive density. The hypothesis $f(N)=o(N^{7/11})$ is stronger than the original sublinearity conjecture.

## 1. Equations on the marks

Keep the index interval $I=\{\lfloor m/2\rfloor,\ldots,m\}$. The gaps between successive $S_i$ on $I$ are at least $m/2$ and at most $n$, and their successive differences are at least one.

For any strictly increasing integer marks $P_i$ indexed by $I$, an edge is a tuple
$$
i<j\le k<l,\qquad P_i+P_l=P_j+P_k.
$$
The vertices of this edge are its distinct indices. An equality of two different positive differences is equivalent to such an equation, by ordering the four indices with repetitions. In particular, the number of edges of $S$ is at most $T/2$, since each edge gives the two ordered comparisons of the blocks $(i,j]$ and $(k,l]$, and these comparisons determine the edge.

Write $e_P(X)$ for the number of edges inside $X\subseteq I$ and
$$
E_P(X)=\#\{(u,v,w,z)\in X^4:P_u+P_v=P_w+P_z\}.
$$
If $x=|X|$, then
$$
E_P(X)\le 2x^2+8 e_P(X). \tag{2}
$$
Indeed the trivial equalities have the same unordered pair on both sides, and each edge gives at most eight ordered quadruples. Let $d_i$ count the edges of $S$ containing $i$, counted once even for a repeated middle index. Then $\sum_{i\in I}d_i\le2T$.

We will construct integer marks $Q_i$ on $I$ with strictly increasing positive gaps of size $O(n)$ and
$$
e_Q(X)\ll K |X|\quad (X\subseteq I),\qquad H=1+T,\quad K=H^{4/7}. \tag{3}
$$
Here is why this suffices. Every nonempty induced collection of edges then has a vertex incident to at most $D=\lceil C_0 K\rceil$ edges for some absolute $C_0$, by averaging the vertex degrees. Repeatedly remove such a vertex and all edges incident to it. Restore the vertices in reverse order, giving each a label $\lambda_i\in\{0,\ldots,D\}$. When restoring $i$, avoid completing any equation
$$
\lambda_u+\lambda_z=\lambda_v+\lambda_w
$$
on a $Q$-edge $(u,v,w,z)$. At most $D$ edges are completed at this step, and each forbids at most one label, including when the coefficient of the current label is $-2$.

Set $Z_i=(2D+1)Q_i+\lambda_i$. The gaps are positive and strictly increasing since a change in a first difference of the labels has magnitude at most $D$ and a second difference has magnitude at most $2D$. No equation of the $Z_i$ can arise from a nonzero integer difference of the two $Q$-sums, since the difference of the label sums has magnitude at most $2D$. All original equations were broken by the labeling. The gaps of $Z$ now give (1).

For bounded $m$ we may use $Q=S$ in (3), enlarging the absolute constant. Henceforth suppose $m$ exceeds a sufficiently large absolute constant. Let $L$ be the largest power of two at most $H^{1/7}$. Since $r(v)\le m$ and $\sum_v r(v)=m(m+1)/2$, we have $T\le m^3$ and $L^2\ll m^{6/7}$. In particular we assume $m/2>2L^2$.

## 2. Varying the size of the perturbation

For each dyadic integer $s=1,2,4,\ldots,L$, set
$$
K_s=K\sqrt{s/L}.
$$
Give each $h\in I$ the largest such radius $r_h$ for which $d_h\ge K_{r_h}$, or radius zero if there is none. The function
$$
R(x)=\max\bigl(\{0\}\cup\{r_h-|x-h|:h\in I\}\bigr)
$$
is 1-Lipschitz and takes integer values on integer arguments. Define
$$
B_s=\{i\in I:s\le R(i)<2s\},\quad B=\bigcup_s B_s,\quad Y_0=I\setminus B.
$$
Each $i\in B_s$ lies in one of the shells $s\le r_h-|i-h|<2s$ for $h$ with $r_h\ge s$. Each such shell contains at most $2s$ integer indices. The degree sum bounds the number of such $h$ by $2T/K_s$. Therefore
$$
|B_s|\le 4sT/K_s\ll K_s,\qquad |B|\ll K, \tag{4}
$$
where we used $HL\le K^2$ and summed a geometric progression. For $s<L$, all $i\in B_s$ satisfy $d_i<K_{2s}$, since $r_i\le R(i)$. On $Y_0$ we have $d_i<K_1$.

In each $B_s$ take a maximal set $C_s$ of centers whose distinct points have distance at least $s/8$ from one another. For every $c\in C_s$ define a real function
$$
\phi_c(x)=s^2\left(\max\{1-16(x-c)^2/s^2,0\}\right)^2.
$$
Assign the centers independent random variables $\xi_c$ uniform on $[0,1]$, and put
$$
U(x)=\sum_c \xi_c\phi_c(x),\qquad
Q_i=10000 S_i+5\lfloor U(i)\rfloor+\mathbf 1_B(i). \tag{5}
$$

We record the deterministic bounds needed below.

* If $\phi_c(x)>0$ for $c\in C_s$, then $3s/4<R(x)<9s/4$ by the Lipschitz bound. At most two dyadic scales can be active at a given point, with at most five centers at each scale by separation. In particular $U(i)=0$ on $Y_0$.
* For $i\in B_s$, every active scale is less than $8s/3$, so $0\le U(i)\le72s^2$. Maximality in $B_s$ gives a center $c$ at distance at most $s/8$, with $\phi_c(i)\ge9s^2/16$.
* Each bump is continuously differentiable and piecewise twice differentiable with $|\phi_c''|\le128$ wherever its second derivative exists. Thus $U'$ is Lipschitz with constant at most $1280$, by integrating on the finitely many smooth pieces. The discrete second differences $U(i+1)-2U(i)+U(i-1)$ have magnitude at most $1280$ by integrating the change in $U'$ over a unit interval. Taking the floor adds at most two to this bound. Hence the second differences of $Q$ are at least $10000-5(1280+2)-2>0$. The first differences are positive and $O(n)$ by $0\le U(i)\le72L^2$ and the gap bounds on $S$.

The small tag $\mathbf 1_B$ in (5) will allow us to combine $B$ with its much larger complement in Section 5.

## 3. Assigning candidate equations inside each layer

Fix a layer $B_s$. Call $i<j\le k<l$ in this layer a candidate if
$$
|S_i+S_l-S_j-S_k|\le s^2. \tag{6}
$$
Every $Q$-edge here is a candidate by (5) and the bound $U(i)\le72s^2$. Any three of the four indexed positions determine at most one choice for the fourth, since consecutive $S$-marks differ by more than $2L^2$. This also works for positions that happen to have the same index.

For $X\subseteq B_s$ of size $x>0$, the number of candidates in $X$ is at most
$$
\min\{x^3,(2s^2+1)E_S(X)\}. \tag{7}
$$
For the second bound let $b(u)$ count ordered pairs in $X$ of $S$-sum $u$. For each shift $a$ with $|a|\le s^2$, the count is at most $\sum_u b(u)b(u+a)\le\sum_u b(u)^2=E_S(X)$ by Cauchy–Schwarz.

If $s<L$ then $E_S(X)\ll x^2+K_s x\ll K_s x$ by (2), (4) and the degree bound. If $s=L$, we have $E_S(X)\ll x^2+H$. In the latter case dividing (7) by $L^2x$ gives an upper bound
$$
\ll x+\min\{x^2/L^2,H/x\}\le x+(H/L)^{2/3}\ll K,
$$
where the last step uses $L>H^{1/7}/2$. Thus every induced candidate collection has at most $C_1 s^2 K_s x$ edges. Repeatedly remove a vertex of at most the current average degree, assigning to it all remaining candidates that contain it. Each vertex receives at most $4C_1 s^2 K_s$ candidates. Fix this assignment before choosing the random variables.

## 4. Surviving candidates

We show that some realization of (5) gives
$$
E_Q(X)\ll K_s |X|\quad\text{for every }s\text{ and every }X\subseteq B_s. \tag{8}
$$
For an edge write $p=j-i$, $q=l-k$, and $g=k-j$. Since the gaps of $Q$ strictly increase, a surviving equation has $p>q$. Indeed the first block uses smaller terms than every term of the second block.

Two types of edges can be counted deterministically in any $X\subseteq B_s$.

* If $p\le4L$ then $q\le4L$ as well. For a given $i,p,q$, there is at most one surviving $k$, since a block sum of fixed length strictly increases with its starting index. This gives at most $16L^2|X|$ edges.
* If $q\le4L$ and $g\le4L$, fix $k,q,g$. Then $j,l$ are known and the equation determines $i$ uniquely, giving at most $4L(4L+1)|X|$ edges.

Discard these types from the assignment, as well as all candidates with $p\le q$. The remaining candidates are of two forms.

1. Both $p,q>4L$.
2. $q\le4L$, $p>4L$ and $g>4L$.

Fix a vertex $w\in B_s$. Let $W$ be the number of remaining candidates assigned to $w$ that survive as $Q$-edges. We prove
$$
\mathbb E W^a\le (C_2 K_s)^a\qquad
(1\le a\le b),\qquad b=\lceil\log(2+H)\rceil, \tag{9}
$$
with the natural logarithm and an absolute $C_2$.

Fix any ordered tuple of at most $b-1$ previously selected candidates assigned to $w$, allowing repetitions. Expose all random variables whose bumps are nonzero at $w$ or at an index of this tuple. Say that an index is **near** if it is within $4L$ of any of those indices, including $w$, and **fresh** otherwise. There are $O(bL)$ near indices. Every bump active at a fresh index has its random variable unexposed, since its support has diameter at most $L/2$.

For a candidate of form 1, if $i$ or $l$ is fresh, choose a bump with coefficient at least $9s^2/16$ at this index. It is zero at the other three positions by separation. Conditional on all variables except the chosen one, the equality requires a specified floor value, with probability at most $16/(9s^2)$. If neither outer index is fresh but both $j,k$ are fresh, choose the large bump at $j$. It cannot affect either outer index. The two middle terms have the same sign, so increasing the chosen variable by $16/(9s^2)$ increases the sum of the two floors by at least one whenever both variable values lie in $[0,1]$. Thus the same probability bound holds, including when $j=k$. These bounds still hold conditional on just the exposed variables.

The remaining candidates of form 1 have $i,l$ and at least one middle index near. At most $O((bL)^2)$ such candidates are assigned to $w$. If $w$ is an outer index, choose the other outer index and one near middle index. If $w$ is a middle index, choose both outer indices. There are only constantly many choices of roles, and the three known positions determine at most one fourth by (6).

For form 2, the indices $i,j$ are each separated by more than $4L$ from the other three positions. If either is fresh, the same single-bump probability bound applies. When both are near, in every realization there are at most $O((bL)^2 L)$ **survivors** of this form. Indeed fix the two near indices $i,j$ and $q\le4L$. There can be at most one $k$ giving the required $Q$-sum, by strict increase of the gaps. This bound is deterministic even conditional on the exposed variables.

Summing over all candidates assigned to $w$, the conditional expectation of $W$ is therefore at most
$$
4C_1 s^2 K_s\cdot\frac{16}{9s^2}+O(b^2 L^3)\ \le\ C_2 K_s .
$$
Here $K_s\ge K/\sqrt L\ge H^{1/2}$ while $b^2 L^3\ll H^{1/2}$. The bound is uniform in the chosen tuple. To prove (9), expand $W^{a-1}$ as a sum over ordered tuples of $a-1$ candidates of the product of their survival indicators. For each tuple that product is measurable with respect to its exposed variables. Multiplying the conditional expectation bound by the product and taking expectations gives $\mathbb E W^a\le C_2 K_s\,\mathbb E W^{a-1}$. This proves (9) by induction, starting with the empty tuple.

By (9) and Markov's inequality the probability that a given vertex has $W>A C_2K_s$ is at most $A^{-b}$. Since $|B|\ll H^{4/7}$, an absolute $A$ sufficiently large makes the sum of these probabilities less than one. Fix a realization that succeeds for every vertex. All remaining surviving edges in any $X\subseteq B_s$ were assigned to vertices of $X$, giving $O(K_s|X|)$ of them. The two deterministic counts also fit this bound since $L^2\le K_s$. Equations (2) and (4) give (8).

## 5. Combining the layers and the complement

For $X\subseteq B$ put $X_s=X\cap B_s$ and
$$
F_s(t)=\sum_{i\in X_s}\exp(2\pi\mathrm i Q_i t).
$$
Integrating the expansion of $|F_s|^4$ on $[0,1]$ gives $E_Q(X_s)$ by orthogonality. The triangle inequality in $L^4$, followed by (8) and Hölder's inequality, gives
$$
\begin{aligned}
E_Q(X)^{1/4}
&\le \sum_s E_Q(X_s)^{1/4}\\
&\ll \sum_s K_s^{1/4}|X_s|^{1/4}
\le \left(\sum_s K_s^{1/3}\right)^{3/4}|X|^{1/4}
\ll K^{1/4}|X|^{1/4}.
\end{aligned}
$$
The geometric progression in $K_s$ avoids a logarithmic loss.

For $Y\subseteq Y_0$, equation (5) gives $Q_i=10000S_i$ on $Y$, so $e_Q(Y)\le K_1|Y|$. Put $x=|X|$, $y=|Y|$. By (2) we have $E_Q(Y)\ll y^2+Ky$. In any mixed equation between the marks of $X$ and $Y$, reduction modulo five forces exactly one term from $X$ on each side. If $D_X(v)$ counts ordered differences of $Q$-marks in $X$ of value $v$, including zero, and $D_Y$ is defined likewise, the number of mixed ordered quadruples is
$$
4\sum_v D_X(v)D_Y(v)
\le 4\sqrt{E_Q(X)E_Q(Y)}
\ll \sqrt{Kx(y^2+Ky)}
\ll K(x+y).
$$
Here $\sum_v D_X(v)^2=E_Q(X)$ by rearrangement, and the last bound uses $x\le |B|\ll K$ and $2\sqrt{xy}\le x+y$. Counting internal edges in $X$ and $Y$ separately and adding this mixed bound proves (3). The labeling from Section 1 finishes the proof of (1).

The construction uses the extra factor $(1+T)^{4/7}$ in the largest gap. Even for linear $T$ this factor may grow without bound. Thus (1) alone gives neither an arbitrary positive-density collision theorem nor a sublinear upper bound for $f$.
