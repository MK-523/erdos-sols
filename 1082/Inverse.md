# A strict power saving beyond the rich-circle exponent 6/7

We show that for some absolute $\sigma>0$ every counterexample has at most $O(n^{6/7-\sigma})$ points on any circle. Assume the contrary. The $6/7+\varepsilon$ bound in [the weighted incidence argument](RichCircle.md), applied successively for fixed positive $\varepsilon$, gives a sequence of counterexamples with $n\to\infty$ and a centre about which
$$
m=\max_r |B_r|=n^{6/7+o(1)},\qquad t=m^2/n=n^{5/7+o(1)}.
$$
Here $B_r$ is the angular set on the circle of positive radius $r$. Indeed, failure of a strict saving gives arbitrarily large counterexamples with $m\ge n^{6/7-1/j}$ for every positive integer $j$. All angular operations below are modulo a full turn.

## Active pairs and exceptional triples

Use the largest circle as a target. Include the second largest as a second target if it has at least $0.7m$ points. Sources are all noncentral points outside the target circles. For each target $B_c$ form all ordered pairs $(p,b)$ with $p\in B_c$, $b\in B_r$ a source. Their label is $\{c,r\}$ and their value is the squared distance. At a fixed value there are at most $2|B_r|$ pairs per label. Call a pair active if at least $0.1m$ pairs with other labels have its value. For any one value all its inactive pairs together number at most $2\max_{r\text{ source}}|B_r|+0.1m$, by considering any one inactive pair. With one target there are at most $0.75nm$ inactive pairs among $(1-o(1))nm$ pairs. With two targets there are at most $1.05nm$ inactive pairs among at least $(1.7-o(1))nm$ pairs. Thus some target $B_c$ has $\gg nm$ active pairs. Fix $A\subseteq B_c$ of size $\gg m$ with every $p\in A$ having at least $\gamma n$ active sources, for some absolute $\gamma>0$. This follows by averaging since each point has at most $n$ sources.

For the first side of the incidence count use only $p,q\in A$, and let the second side use either of the full target sets. The active partners on the second side remain available. Define
$$
 i=(r,u),\quad u=q-b,\quad h=p-q,\quad T_i=A\cap(B_r+u),\quad U_h=A\cap(A-h),
$$
$$
 R_i=|T_i|,\qquad D_h=|U_h|,\qquad C_{i,h}=|T_i\cap U_h|.
$$
Here $i$ ranges over all source radii and shifts with $T_i$ nonempty. Each $(i,h)$ has exactly $C_{i,h}$ representing triples $(p,b,q)$. In particular
$$
 \sum_i R_i\le nm,\quad \sum_hD_h\le m^2,\quad \sum_i |T_i\cap U_h|\le n|U_h|.
$$
For the last inequality each $q\in A$ belongs to at most $n$ sets $T_i$, one index per source point.

For a parameter $H\ge1$, call a triple typical at $H$ if
$$
 C_{i,h}\ge t/H,\qquad R_i,D_h\le tH.
$$
The weighted incidence bound gives, uniformly in $H$, at most
$$
 nm^4\big(n^{o(1)}H^{-1/8}+n^{-1/7+o(1)}\big) \tag{I}
$$
ordered equalities of shifted triples with distinct labels and first triple atypical at $H$. Here are the details of the saving. Split $R_i,D_h,C_{i,h}$ dyadically on each side of the incidence count. Write $R,D,C$ for the lower endpoints of a block and $r_*=R/t,d_*=D/t,w_*=C/t$. A side has at most $nm/R$ indices and $\min(n,m^2/D)$ grid coordinates. Dividing its contribution to the leading Sharir–Zahl term by
$$
 F=t n^{1/2}(nm/t)^{7/8}
$$
gives up to a constant and $n^{o(1)}$ the factor
$$
 w_*\max(1,d_*)^{-1/2}r_*^{-7/8}.
$$
The factor is $O(1)$ since $w_*\le\min(r_*,d_*)$. If $w_*<1/H$ it is at most $H^{-1/8}$. If either $d_*$ or $r_*$ exceeds $H/2$ it is $O(H^{-3/8})$, by optimizing with $r_*=d_*$ for the given larger variable. Thus the leading product saves $H^{-1/8}$ on the atypical side, with $F^2=nm^4 n^{o(1)}$. For the second term the per-side bound is
$$
 O\big(t n^{2/3}(nm/t)^{2/3}\big)
$$
by the same optimization with both exponents $2/3$. Its square is $n^{30/7+o(1)}$. The per-side linear terms are $O(m^2)$ and $O(nm)$, whose squares are smaller still. This proves (I), since $nm^4=n^{31/7+o(1)}$. The factor $n^{o(1)}$ is uniform. There are polylogarithmically many blocks, and the fixed-$\varepsilon$ incidence estimate holds for every $\varepsilon>0$ with only polynomially many parameters and points, so a common upper factor with logarithm $o(\log n)$ exists.

Every atypical triple with active $(p,b)$ gives at least a constant times $m^2$ equalities counted in (I), using at least $0.1m$ partners and at least $0.7m$ choices for their shifts. Call an ordered pair $(p,q)\in A^2$ good at $H$ if at least $\gamma n/2$ active sources give typical triples. Each pair failing this test accounts for at least $\gamma n/2$ atypical active triples. Thus the fraction of bad pairs among $m^2$ is at most
$$
 E_n H^{-1/8}+ n^{-1/7+o(1)}
$$
for some $E_n\ge1$ with $E_n=n^{o(1)}$, independent of $H$. Choose $L=(E_n\log n)^{16}$ and $L'=L^{100}$. Then $L,L'=n^{o(1)}$, $L\to\infty$, and all but $o(m^2)$ pairs are good at $L$. At $L'$ at most $m^2/L^5$ pairs are bad.

## Finding two highly correlated subsets

There are $\gg m^2/(tL)$ distinct differences $h=p-q$ of pairs good at $L$, because each such difference has $D_h\le tL$. Discard differences for which more than $t/(2L)$ of the reverse pairs $(q',q'+h)$ with $q'\in U_h$ are bad at $L'$. At most $2m^2/(tL^4)$ differences are discarded. Let $\mathcal H$ be the retained set, and put
$$
 \mathcal I_H=\{i:t/H\le |T_i|\le tH\}.
$$
Then $|\mathcal I_H|\le Hnm/t$.

For each retained $h$ choose a witnessing forward pair $(p,q)$ good at $L$. Its $\gg n$ typical sources give distinct $i\in\mathcal I_L$ with $|T_i\cap U_h|\ge t/L$, because $i=(r,q-b)$ identifies $b$ when $q$ is fixed. For each such $i$ at least $t/(2L)$ points $q'\in T_i\cap U_h$ give good reverse pairs at $L'$. Each such reverse pair contributes $\gg n$ distinct $j\in\mathcal I_{L'}$ with
$$
 q'+h\in T_j,\qquad |T_j\cap U_{-h}|\ge t/L'.
$$
There are at most $nLL'$ possible $j$ satisfying the second condition, since $|U_{-h}|=|U_h|\le tL$ and $\sum_j|T_j\cap U_{-h}|\le n|U_{-h}|$. Across these indices the sum of $|T_i\cap(T_j-h)|$ is $\gg nt/L$, with every summand at most $tL$. Discarding terms smaller than $c_0t/(L^2L')$ for a sufficiently small absolute $c_0>0$ leaves $\gg n/L^2$ indices $j$.

Consequently $\gg m^2 n^2/(tL^3)$ triples $(h,i,j)$ satisfy
$$
 |T_i\cap(T_j-h)|\ge c_0t/(L^2L'),\qquad (i,j)\in\mathcal I_L\times\mathcal I_{L'}.
$$
There are at most $LL'(nm/t)^2$ possible $(i,j)$. Some fixed pair therefore has $\gg t/(L^4L')$ distinct such $h$. Set $V=T_i\cup T_j\subseteq A$. Its additive energy, in the angular group, satisfies
$$
 E(V)=\sum_h |V\cap(V-h)|^2\gg t^3/(L^8(L')^3),
 \qquad t/L\le |V|\le 2tL'.
$$
Thus $|V|=n^{5/7+o(1)}$ and $E(V)\ge |V|^3 n^{-o(1)}$. Restricting the first target to $A$ before counting ensures every reverse pair used above also has both points in $A$.

## From high energy to a low-rank group

By the polynomial Balog–Szemerédi–Gowers theorem for a single set (e.g. [Green, *Additive Combinatorics*, Theorem 6.2.1(ii)](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf)), there exists $W\subseteq V$ with $|W|=n^{5/7+o(1)}$ and $|W+W|\le n^{o(1)}|W|$. Take representatives of $W$ in $[0,2\pi)$. This at most doubles the size of the sumset because each residue has at most two lifts in $[0,4\pi)$. The additive subgroup of $\mathbb R$ generated by these representatives is finitely generated and torsion-free, so it is isomorphic to $\mathbb Z^D$ for some $D$.

Apply [Gowers–Green–Manners–Tao, *On a conjecture of Marton*, Theorem 1.3](https://arxiv.org/pdf/2311.05762) to the lifted set in $\mathbb Z^D$. Its doubling constant $K$ is $n^{o(1)}$, so at least $K^{-O(1)}|W|=n^{5/7+o(1)}$ points lie in an affine subspace of real dimension $O(\log(2K))=o(\log n)$. The differences of these integer vectors generate a group of rank at most that dimension, since real and rational ranks agree for integer matrices. Mapping back and exponentiating shows that on the target circle at least $n^{5/7+o(1)}$ points have directions in a single coset of a subgroup $\Gamma\le S^1$ of rank $d=o(\log n)$.

For any two distinct unordered positive radius pairs and any two cosets of $\Gamma$, the equation for equality of squared distances takes the form
$$
 a+bX+c/X+eY+f/Y=0,\qquad X,Y\in\Gamma,
$$
where $b,c,e,f$ are nonzero and either $a\ne0$ or $bc\ne ef$. Indeed $a$ is the difference of the sums of squared radii and the two products are the squared products of the radii. By [Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Theorem 1.1](https://arxiv.org/pdf/math/0409604), the number of solutions without a vanishing proper nonempty subsum is at most $\exp(O(1+d))$. Divide by one nonzero term to obtain a unit equation with at most four variables in a monomial image of $\Gamma^2$, of rank at most $2d$. If $a\ne0$ divide by the constant so the monomial map is injective. If $a=0$ divide by $bX$, in which case $X^{-2}$ and $Y/X$ give at most two preimages per tuple.

For the remaining solutions a vanishing pair of terms is necessary, since there are at most five nonzero terms in total. A vanishing pair involving the constant or a single variable fixes one variable up to two choices and the other then has at most two choices. A mixed vanishing pair gives $Y=\lambda X$ or $Y=\lambda/X$ with fixed nonzero $\lambda$. If $a\ne0$, the remaining three terms fix $X$ uniquely if there is a solution. If $a=0$, cancellation of the other pair would force $bc=ef$, excluded here. Thus the total number is $\exp(O(1+d))=n^{o(1)}$.

This verifies hypothesis (1) of [Zhou, *Distinct Distances in the Plane and Subsets of Regular Polygons*, Theorem 3.1](https://aixiv.online/pdf/2612.07813) with $C=\exp(O(1+d))\ge2$. That theorem applies to arbitrary subgroups meeting the hypothesis. It bounds the size of each coset on one radius in a counterexample by $\tfrac54\sqrt{C(2D(P)+1)}\le n^{1/2+o(1)}$, contradicting $n^{5/7+o(1)}$. This excludes the hypothesized sequence and proves the existence of a fixed power saving.
