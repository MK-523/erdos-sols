# A smaller exponential upper bound for Erdős 357

Let $V(N)$ count increasing lists of integers in $[1,N]$, including the empty list, with all nonempty consecutive sums distinct. Write $S_i$ for the prefix marks, with $S_0=0$. The new bound for arbitrary lists is

$$
\boxed{\limsup_{N\to\infty}\frac{\log V(N)}N\le 0.152170566320,\qquad
\limsup_{N\to\infty}V(N)^{1/N}<1.164359.}
$$

The preceding bound in *distribution/Growth.md* was $1.165561$. This is a computer-assisted hand proof. It leaves the target $V(N)^{1/N}\to1$ open.

The main improvement comes from a transfer matrix for strict convexity of four consecutive marks. In one transition, the two inner positions constrain the allowed choices more strongly than the two outer positions. We use this asymmetry by keeping one inner menu of size four intact, even when all other menus are sampled down to at most three. A correction to the transition weights cancels when consecutive transitions are multiplied. It lets us use the extra saving at inner positions to pay for sampling at outer positions.

## 1. Inputs and the new estimate

We use the following parts of the earlier arguments.

* The cover in *distribution/old/TwoEndpoints.md*, Theorem 1, and *distribution/Previous.md*, section on covering the prefix choices. Fix a finite partition of $(0,1]$ into bins $J$ and record the counts of terms in $NJ$. In each bin discard $O(\rho N+1)$ positions at the ends, or the entire bin if too short, leaving an even consecutive string of marks. There are $\exp(o(N))$ tuples of menus of polylogarithmic diameter covering all valid lists. Write $m_i$ for a menu size and $w(m)=2m-1$. With $W_J$ the sum of $w(m_i)$ over each retained string and $x_J$ the upper endpoint of its bin, the tuples satisfy $\sum_J W_J/x_J\le N+o(N)$. Unequal fixed bin widths work by using each upper endpoint in the lag bound and taking the auxiliary lag scale sufficiently small compared with the minimum upper endpoint times $\rho$.
* Sections 2–4 of *distribution/Growth.md* give the additional entropy saving obtained by comparing five-term sums in one bin to four-term sums in its $5/4$ dilate. Section 5 below gives the substitutions and certificates for that argument.

For a retained string let $Z_J$ be the number of menu fillings whose internal gaps increase strictly and stay in $NJ$, and put $L_J=N|J|$. We prove the inequalities

$$
 \log Z_J\le \alpha W_J+\mu L_J+o(N). \tag{1}
$$

The new pairs $(\mu,\alpha)$ are the first two entries in each row of `nodes.json`, divided by $10^6$. The pair $(0,r)$, $r=0.23105$, also works since $\log m\le r(2m-1)$ for every positive integer $m$. This follows at $m=2,3$ by the checks in `bound.py` and then by bounding successive increments by $\log(4/3)$. Convex combinations of valid pairs preserve (1).

## 2. A rank correction

Use a pair of successive chosen marks as the state. The four menus at a transition have sizes $a,b,c,d$ and chosen values $u,x,y,z$. For an antisymmetric function $G$ of two menu choices, including their menus, set

$$
 T(G)_{ux,yz}=\mathbf 1_{u+y>2x,\ x+z>2y}
 \exp[-\mu(u+z-x-y)+G(u,x)+G(z,y)] .
$$

For each node we construct bounded $G$ for which the Euclidean operator norm satisfies

$$
 \log\|T(G)\|\le \frac\alpha2\sum_{m\in(a,b,c,d)} w(m)
   =\alpha(a+b+c+d-2). \tag{2}
$$

A zero matrix satisfies all the norm bounds here. Multiply the transitions between disjoint successive pairs in a string, starting and ending with all-ones vectors. By antisymmetry the $G$ terms cancel at intermediate pairs. Each interior menu is charged twice at half price. The endpoint vector norms are polylogarithmic. Along a counted path the sum of the two second differences per transition telescopes to the last internal gap minus the first, at most $L_J$. The finitely many endpoint corrections cost $O(1)$. Positivity and the operator norm bound prove (1), also for strings of just one pair.

For a menu of size $m$ and rank $0\le i<m$, put $\rho_i=i-(m-1)/2$. When both menu sizes are at most three define

$$
 G_0(u,x)=\mu(\rho_u-\rho_x)+C(u,x).
$$

Labels are $m(m-1)/2+i$ in $\{0,\ldots,5\}$. The remaining 15 entries in the row of `nodes.json`, divided by $10^6$, give the upper triangle of a skew-symmetric matrix $C$. For labels $p<q$ use zero-based entry $q(q-1)/2+p$ of that 15-element list.

Extend $G_0$ to sizes at most four by reducing each four-element menu independently to a uniform three-element subset and taking the conditional mean of $G_0$ given survival of the two specified choices. For a surviving rank $j$ in a four-element menu the new rank is $j$ with probability $(3-j)/3$ and $j-1$ with probability $j/3$. Its mean centered rank is $2\rho_j/3$.

Define

$$
 \delta=\max(0,0.111572-\alpha),\qquad
 \tau=\max(0,0.143842-\alpha+\delta).
$$

For sizes at most four set

$$
 G(u,x)=G_0(u,x)-\tau(\mathbf1_{a=4}-\mathbf1_{b=4}).
$$

Extend $G$ to larger menus by conditional means after independently truncating each to a uniform subset of size four whenever necessary. All these definitions depend only on the two menus and the chosen ranks. They preserve antisymmetry.

## 3. Why a single unsampled inner menu suffices

The finite test uses $a,d\le3$, $b,c\le4$ with at most one of $b,c$ equal to four. For these sizes it proves

$$
 \log\|T(G_0)\|\le \alpha(a+b+c+d-2)-E, \tag{3}
$$

where $E=0$ without an inner four. With one inner four, $E=\delta+3\tau$ if the other inner size is three and $E=\delta+\tau$ otherwise.

Here is the sampling inequality used to extend (3). Suppose each menu is restricted independently to a uniform subset of fixed size and $\pi$ is the product of the four survival probabilities. If the full potential is the conditional mean of the restricted potential, Jensen's inequality gives $\pi T_{\rm full}\le\mathbb E T_{\rm restricted}$ entrywise, embedding the latter by zeros. Test against nonnegative unit vectors on rows and columns. The expected product of their restricted norms is at most $\sqrt\pi$ by Cauchy–Schwarz. Thus a uniform log norm bound on the restrictions extends at cost $-\tfrac12\log\pi$. For $G_0$ the same argument works if only some of the four-element menus are restricted. This follows from independent sampling and conditional expectation over the remaining menus.

First take all sizes at most four. We claim (2) with an extra saving $\delta$ per position of size four. Restrict all outer fours to three, and if both inner sizes are four restrict just one of them to three. Use the sampling inequality for $G_0$ and then add the constant terms of $G$ in the original transition. Write $q=\tfrac12\log(4/3)$. Each restricted position costs $q$, and the increase in the permitted price per four over a three is $\alpha-\delta$. The checker verifies $q\le\alpha-\delta+\tau$.

* A restricted outer four costs $q-\tau\le\alpha-\delta$ after the correction.
* A restricted inner four costs $q+\tau\le\alpha-\delta+2\tau$.
* A retained inner four has its full price in (3). Reducing that price by $\delta$ and adding the correction costs $\delta+\tau$.

If an inner four was restricted, the other one is retained and sees a three opposite it. The saving $E=\delta+3\tau$ pays both excesses. Otherwise $E$ covers the retained four whenever there is one. This proves the strengthened claim.

Finally reduce each larger menu to four and use the sampling inequality for $G$. At size $m\ge5$ we need $\frac12\log(m/4)\le\alpha(m-4)+\delta$. The checker verifies the case $m=5$ and the increment bound $\frac12\log(6/5)\le\alpha$. This proves (2) for arbitrary finite menus.

## 4. Exact finite verification of (3)

We give the reduction explicitly to specify which integer configurations the verifier covers. It uses the upper sets from the rank calculation in *distribution/Previous.md*. For the triple $u,x,y$ use ranks $v=(i,j,k)$, increasing on the outside and decreasing in the middle. Put $t(v)=i+2j+k$ and $H=(a+c)/2+b-1$. Then

$$
 F(v)=u+y-2x=1-b_0+t(v)+E_0(v)
$$

for some integer $b_0$, with $E_0$ a sum of three nondecreasing functions of separate coordinates, each zero at zero. This follows by subtracting the minimum integer increments on the three axes. The allowed set $F\ge1$ is an upper set. On an allowed point let $p(v)$ be the smallest $t$ at any allowed predecessor, including $v$ itself. Use infinity at forbidden points. Then $b_0-E_0(v)\le p(v)$.

Take $h=1+\max t$ on the forbidden set, so $b_0\ge h$ when the set is nonempty. Then $p(v)\le h+1$ at each allowed point by following a coordinate path and taking its first allowed point. For each $H_0=h,h+1$ and each of the three axis projections $v_i$, let $e_i=\max(0,H_0-p(v_i))$. On allowed points take the minimum $P(v)$ of

$$
 p(v),\qquad p(v-v_i)-e_i\quad(1\le i\le3),\qquad H_0-\sum_i e_i .
$$

If $b_0=h$ use the first pass, otherwise use the second. The face bounds follow from additivity and $E_0(v_i)\ge e_i$. For the last bound use $E_0(v_i)\ge\max(0,b_0-p(v_i))$. If some $p(v_i)\le H_0$, the function $s-\sum_i\max(0,s-p(v_i))$ is nonincreasing for $s\ge H_0$. If none is, $p(v)\le h+1$ suffices in the second pass, while $b_0=H_0$ suffices in the first. If every point is allowed, take $h=0$ and the first pass gives the bound zero.

The contribution from the first triple vanishes on forbidden points. On allowed points it is bounded by

$$
 \exp\left(\mu(P(v)-H)+G_0(u,x)-\mu(\rho_u-\rho_x)\right).
$$

Indeed $-F(v)+\rho_u-2\rho_x+\rho_y=b_0-E_0(v)-H$. Multiplying by the analogous bound for $z,y,x$ gives the required majorant for $T(G_0)$. When the middle menu has size four, the correction after subtracting the centered ranks is the conditional mean of $C$ plus $\mu\rho_x/3$ for the first triple, and likewise for the second.

The function `patterns` in `Rank.js` enumerates every upper set by traversing the grid in coordinate order. An allowed immediate predecessor makes membership mandatory. Otherwise it branches. The minimum of predecessor values propagates $p$. The sentinel 99 for infinity exceeds all possible finite values even after the subtractions used in the face bounds. A forbidden point has weight zero. A whole array of bounds may be removed when another dominates it entrywise. The two triple arrays can be chosen independently, enlarging the family to be tested. Reversing the four sizes corresponds to transposition and row and column permutations.

All stored coefficients are integers in millionths. The exponential routine uses arguments in units of $1/(6\cdot10^6)$ to account for halves and thirds. With $D=10^{15}$ the degree-40 Taylor sum times $D$ differs from $D\exp(x)$ by less than one for $|x|\le5$, by $2D\,5^{41}/41!<1$. The range is checked. The verifier uses integer division and a two-unit margin in each direction. It rounds the two triple factors up at scale $D$, giving a matrix $M$ dominating $D^2 T(G_0)$.

If $B$ is the right side of (3), a lower bound for $D^4\exp(2B)$ is used as the threshold. The first test compares the sum of squared entries of $M$ with the threshold, factoring the sum over the end choices. If needed the second test exhibits a strictly positive integer vector $v$ with $M^\mathsf{T}Mv$ bounded by the threshold times $v$. Conjugating by the diagonal matrix of $v$ bounds the spectral radius by the largest row sum. No convergence assumption enters this check. For each node there are 72 size quadruples after symmetry and 2,169,210 pairs of retained upper bounds in total.

## 5. Integration and the pairing discount

Fix $\lambda=0.108504$. For each upper endpoint $x$ choose $\alpha(x)=\min(r,\lambda/x)$ and linearly interpolate the partner $\mu(x)$ along the nodes. By the menu budget and (1), the limiting log count per unit $N$ before comparing two strings is at most

$$
 s=\lambda+\int_0^1\mu(x)\,dx\le 0.152207040807.
$$

For adjacent nodes $(u,a),(v,b)$ with $a>\lambda$ set $t=\max(\lambda,b)$ and $g=(v-u)/(a-b)$. The contribution is
$(u+ag)(\lambda/t-\lambda/a)-\lambda g\log(a/t)$.
For an upper bound `bound.py` replaces the logarithm by the lower sum of the odd series through degree 39 at $(a-t)/(a+t)$.

For the pairing step in *distribution/Growth.md*, take $\mu_0=0.085685$, so our first nonzero node has $\alpha=r-\mu_0$. Put $s_0=\lambda/0.11070$. For $j=4800,\ldots,5999$ set $a=s_0 j/10000$ and $b=s_0(j+1)/10000$. As in that proof pair each fine interval $A\subset(a,b]$ with $B=5A/4$. The lower and upper regions are disjoint and within $(0,1]$. The packing argument there uses only the ratio of the widths, the common interval of the block sums, and disjointness. Scaling both regions by $s_0$ preserves all three.

For clarity, the terminal inequality from Section 2 of that proof is
$L_A/4\le5\Delta_A+2\Delta_B+4S_A+8S_B+o(N)$,
where $S_J$ here denotes the number of singleton menus, $n_J$ the number of marks, and $\Delta_J=L_J-3n_J+2S_J$. The entropy calculation of Section 3 applies with

$$
 P_A=(\lambda/b-r+\mu_0)/\mu_0,\qquad
 P_B=(4\lambda/(5b)-r+\mu_0)/\mu_0.
$$

The checker verifies $0<P_B\le P_A<1$ and chooses a nonnegative rational $c_j$ satisfying
$5c_j\le r-\lambda/a$ and $2c_j\le r-4\lambda/(5a)$.
These tests keep the entire paired range on the first interpolation segment. In the binary reduction and forbidden-pattern calculation it checks equations (5) and (6) there with the same coefficients, using $0.6931<\log 2$ at the last slot. All candidate tests are repeated exactly with fractions. This yields the discount

$$
 \sum_j c_j(b-a)/4=\frac{373863496721}{10250000000000000}.
$$

As in Section 4 of that proof, take the uniform distribution on the valid lists of each tuple, apply subadditivity to the pairs and the remaining strings, and count excluded terms as an increasing subsequence. For a fixed partition its cost per $N$ vanishes as $\rho$ decreases after taking $N$ large. The covering overhead is subexponential. Refine the partition while preserving the pairs. This gives the bound $s-\sum_j c_j(b-a)/4$ for the limiting upper logarithmic rate. The checker uses the unrounded value of the upper sum for $s$ and rounds the exponential upwards using twice the first omitted term after degree 20.

## Reproduction and scope

Run `sh replay.sh` from this folder with Node.js supporting BigInt and ordinary Python 3.9 or later. The scripts need no external packages. The matrix data in `nodes.json` are explicit witnesses. The checks of the transfer inequalities, the pairing constants and the final arithmetic are independent of any optimization procedure used to find them. The recorded output is in `verify.log`.

The numerical verifiers check finite inequalities. The reduction, the sampling argument, and the entropy and covering proofs are mathematical arguments outside Lean. The resulting upper bound is strictly greater than one.
