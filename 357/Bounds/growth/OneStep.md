# Counting by a quadratic form for each pair of menu sizes

Write $V(n)$ for the number of strictly increasing lists of positive integers at most $n$ whose nonempty consecutive sums are pairwise distinct. Include the empty list. This argument gives
$$
 \limsup_{n\to\infty}\frac{\log V(n)}n\le 0.151745284589,\qquad
 \limsup_{n\to\infty}V(n)^{1/n}<1.163863744641 .
$$
This is a computer-assisted upper bound. It leaves the conjectured growth rate one unresolved. The arithmetic checks below do not use Lean.

## 1. What changes

A menu is a finite set of choices for one prefix sum. Put $w(m)=2m-1$ for its size $m$. In the covering argument used in entropy/Growth.md, it suffices to bound the number $Z$ of fillings of one string of menus whose consecutive gaps increase strictly and stay in an interval of length $L$. For the retained strings we prove additional inequalities
$$
 \log Z\le \alpha\sum_j w(m_j)+\mu L+o(n).                    \tag{1}
$$
Each pair of parameters is printed by the checker in millionths. The menus have polylogarithmic size. The bounds for different parameter pairs interpolate by taking convex combinations.

A transition now tests just **one** inequality $u+y>2x$ between neighboring marks. The state is a pair of marks. Each pair of menu sizes $(a,b)$ gets its own positive-definite quadratic form on the $ab$ possible choices. The resulting norm can capture correlations between the ranks of two neighboring marks. A second change allows two adjacent four-element menus. We reduce only every third one in a run of four-element menus.

## 2. Small menus and the state norms

First suppose all menu sizes are at most four and no three consecutive sizes are four. For an integer whose increasing rank in its menu is $i$, starting at zero, put $\rho=i-(m-1)/2$. Take
$$
 \delta=\max(0,0.111572-\alpha),\qquad
 p=\max(0,0.143842-\alpha+3\delta).
$$
For consecutive menus of sizes $a,b,c$ introduce a matrix from the last pair to the first, with rows $(u,x)$ and columns $(x',y)$. Its value is zero unless $x=x'$ and $F=u+y-2x\ge1$. Otherwise the entry equals
$$
 \exp\big[\mu(-F+\rho_u-2\rho_x+\rho_y)
           -\alpha(2b-1)+p\,\mathbf1_{b=4}\big].              \tag{2}
$$
The next section produces a nonnegative entrywise majorant $T$ from a finite list for this triple. The verifier checks
$$
 Q_{ab}\succ0,\qquad Q_{bc}-T^{\mathsf T}Q_{ab}T\succ0          \tag{3}
$$
for symmetric rational matrices $Q_{ab}$. Thus each majorant is a contraction from the norm associated to $Q_{bc}$ to that associated to $Q_{ab}$. Multiplying the majorants along a string telescopes the norms. The sum of entries of the product is bounded by a constant, since the finitely many norms and their duals are bounded on the vectors of ones. The product of the original matrices is bounded entrywise by the majorant product by nonnegativity. This order of operations avoids any need for monotonicity of a quadratic form on the positive orthant.

Any counted assignment contributes to that original product. Its sum of $F$ terms telescopes to the last gap minus the first, at most $L$. Its rank terms telescope to a bounded boundary term. The two endpoint charges are also bounded. Consequently
$$
 \log Z\le \alpha\sum_j w(m_j)+\mu L-p\,\#\{j:m_j=4\}+O(1).
                                                               \tag{4}
$$
The same bound applies to strings of length at most two by enlarging the constant. All $Q$ matrices, packed by lower triangles, are in forms.txt.

## 3. Finite rank bounds

Here are the details of the rank argument from entropy/Growth.md adapted to (2). Use increasing ranks on the outside and **decreasing** rank on the inside. Thus $v=(i,j,k)$ gives $t(v)=i+2j+k$, and $H=(a+c)/2+b-1$. Integrality implies
$$
 F(v)=1-b_0+t(v)+E(v),
$$
where $b_0$ is an integer and $E$ is a sum of three nonnegative nondecreasing functions of individual coordinates, each zero at zero. Indeed, subtract the smallest possible increment at each step on each axis. The rank exponent before multiplication by $\mu$ is then $b_0-E(v)-H$.

The set $F\ge1$ is an upper set. Let $q(v)$ be the smallest $t$ at any allowed point coordinatewise at most $v$, with infinity if no such point exists. Then $b_0-E(v)\le q(v)$. Let $h$ be one plus the largest forbidden $t$, or zero when all points are allowed. At an allowed point $q(v)\le h+1$, because along a coordinate path the first allowed point increases $t$ by at most two from a forbidden point, or is the origin.

For each $D=h,h+1$ and the three axis projections $v_s$ of $v$, put $e_s=\max(0,D-q(v_s))$. Take the minimum $P(v)$ of
$$
 q(v),\quad q(v-v_s)-e_s\ \ (1\le s\le3),\quad D-\sum_s e_s.
$$
One of the two passes bounds $b_0-E(v)$ above by $P(v)$ simultaneously on all allowed cells. If the forbidden set is nonempty then $b_0\ge h$. Choose $D=h$ when equality holds and $D=h+1$ otherwise. Each $E(v_s)\ge\max(0,b_0-q(v_s))\ge e_s$, proving the face bounds. For the final bound, if any $q(v_s)\le D$, the function $z-\sum_s\max(0,z-q(v_s))$ is nonincreasing for $z\ge D$. Otherwise $D=b_0$ suffices in the first pass and $q(v)\le h+1$ suffices in the second. If every cell is allowed then $b_0\le0$ and the first pass gives zero.

Use $P(v)-H$ in place of $-F+\rho_u-2\rho_x+\rho_y$ in (2), with the same zero cells, to get $T$. Enumerating the 63 size triples gives 97,344 upper sets. The code visits cells after their immediate predecessors and branches when both membership choices are possible. The value 99 stands for infinity and does not affect any finite minimum. It uses $-999$ for a forbidden cell. Any bound array dominated entrywise by another for this triple can be dropped because $\mu>0$. This leaves 23,524 arrays for each parameter pair.

## 4. Sampling large menus

In a string of arbitrary positive menu sizes, reduce every size $m\ge4$ to four. In each maximal run of these positions reduce every third one further to three. Write $\ell$ for the number reduced to three and $t$ for the number left at four. Then $t\ge2\ell$. Choose the surviving subsets independently and uniformly at each position. A filling survives with probability the product of the size ratios, so the log cost for changing $m$ to $d$ is $\log(m/d)$ by linearity of expectation.

The integer checker proves $\log(5/4)\le2(\alpha+\delta)$ and $\log(6/5)\le2\alpha$. By summing decreasing increments we have $\log(m/4)\le2\alpha(m-4)+2\delta$ for $m\ge4$. It also proves $\log(4/3)\le2(\alpha+p-3\delta)$. After applying (4) to the reduced menus the excess over the right side of (1), up to a bounded endpoint term, is therefore at most
$$
 2\delta(t+\ell)+\ell(\log(4/3)-2\alpha)-pt
 \ \le\ (2\delta-p)(t-2\ell)\ \le\ 0,
$$
since the definitions give $p\ge2\delta$. This proves (1) with the original size budget.

## 5. Checking the matrices

In forms.txt each pair $(10^6\mu,10^6\alpha)$ is followed by the sixteen forms in lexicographic size order. They use increasing ranks, second coordinate varying fastest, and lower triangles in row order at scale $S=10^{13}$. The checker OneStep.cpp uses integer interval arithmetic, with signed 128-bit products and checked conversion to 64-bit entries. It evaluates $\exp(z)$ for $|z|\le4$ by degree-60 Taylor expansion in Horner form, widening each divided interval by one integer on both sides after truncation toward zero. The absolute tail is at most $2\cdot4^{61}/61!<1/S$.

For the second inequality in (3) calculate intervals for the entries of $S T^{\mathsf T}Q_{ab}T$. Subtract the upper endpoints from $S Q_{bc}$. For each off-diagonal entry also subtract its interval width on both corresponding diagonals. This yields a lower bound in quadratic form order by $2|xy|\le x^2+y^2$. To prove positivity recursively, require a positive pivot and compute its Schur complement by integer division. At each step subtract the original dimension from every remaining diagonal. This absorbs all rounding errors since each has magnitude below one, again by $2|xy|\le x^2+y^2$. The resulting positive pivots prove both inequalities. No numerical optimization code or floating-point eigenvalue tests are needed to verify the witnesses.

## 6. Combining with the earlier cover and paired-bin saving

We use the cover of distribution/old/TwoEndpoints.md and distribution/Previous.md as summarized in Section 1 of entropy/Growth.md. For fixed bins $J\subset(0,1]$ with upper endpoints $x_J$, the subexponentially many menu tuples have $\sum_J W_J/x_J\le n+o(n)$ for $W_J=\sum_i w(m_i)$ on the retained strings, and $L_J=n|J|$. The discarded ends cost a vanishing rate as their relative size tends to zero after taking the large-$n$ limit.

Add the eight new pairs to the old nodes in entropy/nodes.json and $(0,r)$ where $r=0.23105$. Keep the lower convex hull as printed in Verified.log. For $\lambda=0.104790$ and $\alpha(x)=\min(r,\lambda/x)$ use the corresponding interpolated $\mu(x)$. By (1), summing over bins and refining gives the undiscounted upper rate
$$
 \lambda+\int_0^1\mu(x)\,dx\le 0.151803102741.
$$
Indeed the size costs sum to at most $\lambda n+o(n)$. For consecutive nodes $(u,a),(v,b)$ with $a>\lambda$, put $g=(v-u)/(a-b)$ and $d=\max(\lambda,b)$. The integral on their segment is
$(u+ag)(\lambda/d-\lambda/a)-\lambda g\log(a/d)$.
The odd series for twice the inverse hyperbolic tangent at $(a-d)/(a+d)$ through degree 39 gives a lower bound for this logarithm.

The first segment from $(0,r)$ to $(0.085685,r-0.085685)$ is unchanged. We can therefore apply the paired-bin saving in entropy/Refund.md, using Sections 3–4 of distribution/Growth.md, with both bins rescaled as in Section 5 of entropy/Growth.md. Each lower interval has endpoints $j/10000,(j+1)/10000$ multiplied by $\lambda/0.11070$, for $4800\le j<6000$. Its upper partner is its $5/4$ dilate. This keeps the interpolation weights fixed because $\lambda/x$ does not change under simultaneous rescaling. The checker repeats the interval and entropy inequalities by rational arithmetic. As in the earlier argument, refine bins preserving the pairs. The discount to subtract once from the unrounded upper rate is
$$
 \frac{426697967353}{7380000000000000}.
$$
Integrate.py calls the integral and discount routines of entropy/refund.py with the new hull and price. It rounds the exponential upwards using the degree-20 sum plus twice the first omitted term, giving the bounds stated above.

## Reproduction

Keep this directory alongside entropy and distribution. Verify the earlier nodes with Node.js supporting BigInt. Then check the new forms and the combination with a C++17 compiler supporting signed 128-bit integers and Python 3.9 or later. From this directory run

~~~sh
(cd ../entropy && node Rank.js)
sh replay.sh
~~~

Verified.log records the second command. The finite checks support the hand reductions, including the earlier cover and entropy arguments. No unrestricted subexponential estimate follows from the bound proved here.

