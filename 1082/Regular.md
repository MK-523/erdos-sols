# A square-root threshold for subsets of regular polygons

**Proposition.** Let $P$ be any set of $n\ge 2$ distinct points in the plane. If at least
$$
\frac{33}{5}\sqrt n
$$
of them are vertices of a single regular polygon, of any order, then $P$ determines at least $\lfloor n/2\rfloor$ positive distances. Collinear triples are allowed.

This is a proposed refinement of [Zhou, Theorem 1.1](https://aixiv.online/pdf/2612.07813), whose constant is $5\sqrt{11}/2$. The changes are a bound of 36 in place of 44 for intersections of two angular lists and a weighted count using all pairs of radii. The argument concerns a sufficient condition for Erdős #1082(i). It leaves the general problem open. The proof below is mathematical and has not undergone peer review or formal verification.

## 1. Intersections of angular lists

Let $\mu$ be the group of complex roots of unity. Fix nonzero complex coefficients $B,B',D,D'$ and a constant $H$. Assume $H\ne0$ or $BB'\ne DD'$. Then
$$
 F(X,Y)=H+BX+B'X^{-1}+DY+D'Y^{-1}
$$
has at most **36** zeros in $\mu^2$.

### Reduction to odd conductor

When $H=0$, put $U=XY$ and $V=X/Y$. Multiplication by $X$ gives
$$
 BUV+DU+D'V+B'=0.
$$
This expresses $V$ as a Möbius function of $U$ since $BB'\ne DD'$. Its four matrix entries are nonzero, so it is neither a scaling nor a scaled inversion. By [Fu, Theorem 3](https://arxiv.org/pdf/1905.01510), at most fourteen roots of unity map to roots of unity. Each pair has at most two preimages, giving at most 28 solutions.

Suppose henceforth that $H=1$ after rescaling. The polynomial $YF$ is a quadratic in $Y$ with discriminant
$$
 (1+BX+B'/X)^2-4DD'.
$$
The two factors corresponding to $\pm2\sqrt{DD'}$ have disjoint zeros in $\mathbb C^*$. After multiplication by $X$, at most one of the factors can have a double root, since $(1+2\sqrt{DD'})^2\ne(1-2\sqrt{DD'})^2$. Thus the discriminant has a simple zero. The quadratic is irreducible over $\mathbb C(X)$, hence $F$ is irreducible in the Laurent polynomial ring.

We use the intersection bound of [Beukers and Smyth, Lemma 2 and §§3.5, 4.4](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf). The Newton polygon is a diamond of area 2. A second Laurent polynomial with the same polygon, or its dilation by 2, has at most 4 or 8 common torus zeros respectively, provided there is no common component.

If some coefficient is outside the union of the cyclotomic fields, an automorphism of $\mathbb C$ fixing this union moves a coefficient. Indeed one can conjugate an algebraic element over the union, or include a transcendental element in a transcendence basis and translate it. The resulting polynomial agrees on the zero condition for torsion points and is distinct, since its constant is 1. Irreducibility and the identical support rule out a common component. Thus at most four solutions occur.

Otherwise choose the smallest $L$ for which a substitution $(X,Y)\mapsto(\xi X,\eta Y)$, with $\xi,\eta\in\mu$, makes all coefficients belong to $K=\mathbb Q(\zeta_L)$. Use this transformed polynomial from now on. Either $L$ is odd or $4\mid L$, since adjoining roots of order twice an odd number gives the same field as adjoining those of the odd order.

For completeness, if $4\mid L$, let $m$ be the least common multiple of the orders of a solution's coordinates, and let $l=\operatorname{lcm}(m,L)$. The exponent $1+l/2$ induces an automorphism of $\mathbb Q(\zeta_l)$, sending each coordinate to itself or its negative. On $K$ it acts by the identity or by $\tau:\zeta_L\mapsto-\zeta_L$. At least one of the three signs changes, because one of the orders of the two coordinates or $\zeta_L$ has the full power of 2 dividing $l$. Thus each point lies on one of the three nonidentity sign translates of $F$ or the four sign translates of $F^\tau$. None is equal to $F$. Indeed, an identity $F^\tau(\epsilon X,\delta Y)=F(X,Y)$ would make the coefficients of $F(\zeta_L^i X,\zeta_L^j Y)$ fixed by $\tau$ for $(-1)^i=\epsilon,(-1)^j=\delta$, lowering the conductor to $L/2$. All seven intersections are therefore proper and give at most 28 points.

### Odd conductor and the sign translates

Suppose $L$ is odd. Split the solutions according to whether $4\mid m$.

* If $4\mid m$, the exponent $1+\operatorname{lcm}(m,L)/2$ fixes $K$ and negates at least one coordinate. Both cannot change since $F(-X,-Y)=2-F(X,Y)$. Each single sign change gives at most four points.
* If $4\nmid m$, apply the squaring automorphism on roots of odd order, retaining signs on their negatives. Its restriction to $K$ is $\sigma:\zeta_L\mapsto\zeta_L^2$. The solution lies on one of the four curves $F^\sigma(\pm X^2,\pm Y^2)=0$. Each intersection gives at most eight points. Indeed, if $F$ divided one of these Laurent polynomials so would all four distinct irreducible sign translates of $F$, by invariance under changing the signs of $X,Y$. Their product has width 8 in $X$, exceeding the available width 4. Width is additive under multiplication.

Thus the bound is already $4+32=36$ unless both single sign changes occur in the first class.

Assume both occur. At a point where only $X$ changes sign, $X^2=-B'/B$ and the order of $X$ is divisible by 4. Roots of unity in $K$ have order dividing $2L$, so the exact power of 2 in the order of $X$ is 4. Consequently $B'/B$ has odd order. The same holds for $D'/D$. Rescale each variable by an odd-order square root of the corresponding ratio, which equalizes the two coefficients in each pair. Odd-order rescaling preserves the sign pattern. Write the new equation as
$$
 \frac{X+X^{-1}}a+\frac{Y+Y^{-1}}b=1.
$$
The sign-$X$ point now has $X=\pm i$, and its other coordinate has order dividing twice an odd number because only $X$ changes sign. Hence $b=Y+Y^{-1}$ is, up to sign, the trace of an odd-order root of unity. The sign-$Y$ point gives the same assertion for $a$. In particular $a,b$ are real, nonzero, and neither has square 2.

### The four square transforms lose at least four points

Put
$$
 t=\frac{X+X^{-1}}a,\qquad A=\frac{a^2}{a^2-2},\qquad E=\frac{b^2}{b^2-2}.
$$
For points with $4\nmid m$, squaring on the odd-order roots sends $a,b$ to $\pm(a^2-2),\pm(b^2-2)$. The four equations for $t$, with signs absorbed, are
$$
 e\big[A(t^2-1)+1\big]+f\big[E(t^2-2t)+1\big]=1,
 \qquad e,f\in\{1,-1\}.
 \tag{1}
$$
Each is at most quadratic with nonzero linear coefficient. Each root supplies at most four pairs $(X,Y)$. We show that at most seven roots, counted across the four equations, can supply any pairs.

We may conjugate all roots of unity and coefficients simultaneously. Unless the two absolute trace values are the two different ones arising from primitive fifth roots, there is a conjugation with $|a|,|b|\ge1$. To see this, sample uniformly from the Galois group of a common odd cyclotomic field for the two traces. For any primitive root of odd order $s$, its conjugate is uniform among primitive roots of order $s$. Squaring permutes them and takes any trace of absolute value less than 1 to one of absolute value greater than 1. Thus at most half are bad. The proportion is strictly less than half if some good trace squares to another good trace, where squaring refers to the underlying roots. This holds for $s\ge13$ by taking $\exp(2\pi i/s)$, and for $s=1,3,7,9,11$ by taking the exponents $0,1,3,4,5$, respectively, in $\exp(2\pi i j/s)$. At order 5 exactly half are good. If both have order 5 and their absolute traces agree, the good choices coincide. This proves the assertion.

After such a conjugation, swap the roles of the variables if needed to get $|A|\ge |E|$. Then $|E|\ge1$ since $1\le b^2\le4$ and $b^2\ne2$. Choose $e=\operatorname{sgn}A$ and $f=-\operatorname{sgn}E$ in (1). If the quadratic term vanishes, there is at most one root. Otherwise the left side minus the right side has positive leading coefficient, and at $t=-1$ it is $e+f-1-3|E|<0$. One root is therefore strictly below $-1$. This is impossible for a solution since $|b(1-t)|=|Y+Y^{-1}|\le2$.

In the exceptional order-5 case $a^2+b^2=3$, $a^2b^2=1$, and $A+E=4$, $AE=-1$. The numbers $a,b$ are algebraic units, and so are $A,E$ because $(a^2-2)(b^2-2)=-1$. Thus a permissible $t$ is an algebraic integer. For $e=f=1$, the two roots sum to $2E/(A+E)=E/2$, which is not an algebraic integer since $E$ is a unit. Both roots cannot occur. This completes the bound of seven candidate roots, giving $8+7\cdot4=36$ points in total.

## 2. Counting directions on concentric circles

Fix a center $O$, remove it from $P$ if present and write $N$ for the remaining population. Suppose, for a contradiction, that $k$, the number of distinct positive distances in the original set, satisfies $k<\lfloor n/2\rfloor$. Then $2k\le N-1$.

Let $R$ be the number of positive radii about $O$. We have $R\ge2$. Indeed, on one circle the $N-1$ nonidentity direction ratios from a fixed point give at least $(N-1)/2$ distances. Equality would require the center to be present, $N$ odd, and the entire set of nonidentity ratios over all pins to have exactly $N-1$ members. The circle directions would thus form a coset of a finite subgroup of order $N$, since dividing them by any one of them always gives the same set. The radius is then a new distance because a chord equal to the radius requires a ratio of order 6, impossible when $N$ is odd.

On circle $i$, partition the directions into $b_i$ cosets modulo $\mu$, meaning that directions are equivalent when their quotient is a root of unity. Write $B=\sum_i b_i$ for the number of occupied classes and $M$ for the largest class size. Each class lies in the vertex set of a regular polygon by taking a common multiple of the finitely many orders. Conversely, vertices of any one regular polygon centered at $O$ lie in one class.

A list consists of distinct direction ratios $z$ from a single coset of $\mu$, realized between circles of a specified unordered radius pair $\rho=\{r,s\}$, including the case $r=s$. Omit zero distances. Each ratio contributes the squared distance
$$
 f_\rho(z)=r^2+s^2-rs(z+z^{-1}).
$$
Two lists with different radius pairs have at most $C=36$ ordered pairs of entries of equal squared distance. Indeed, write the two ratios as $uX,vY$ with $X,Y\in\mu$, and use Section 1 on the difference of the two functions. The sum of the squared radii and their product together determine the unordered pair, so the hypothesis there holds.

Give lists nonnegative weights. Write $L_\rho$ for the sum of their weights at radius pair $\rho$, and $h_\rho(d)$ for the weighted number of occurrences of a squared distance $d$ at that pair. All constructions below have $0\le h_\rho(d)\le2$. Put $h=\sum_\rho h_\rho$ and $S=\sum_d h(d)$. Cauchy–Schwarz and the list intersection bound give
$$
 S^2\le k\sum_d h(d)^2
 \le k\left(2S+C\left[\left(\sum_\rho L_\rho\right)^2-\sum_\rho L_\rho^2\right]\right).
 \tag{2}
$$
For unit weights we also use Zhou's inequality
$$
 S-2k\le\frac C2\sum_{\rho<\sigma}L_\rho L_\sigma .
 \tag{3}
$$
Indeed for integer multiplicities $h-2\le \tfrac12\sum_{\rho<\sigma}h_\rho h_\sigma$ at each distance. This follows directly for $h\le3$, and for $h\ge4$ the pair sum is at least $h(h-2)/2$.

### A bound from the largest class

Take one pin from each of $\ell$ distinct classes and form one list from each pin to all targets of the largest class. The list entries are ratios of target direction to pin direction. At a common radius pair the lists have disjoint cosets since their pins come from distinct classes on the same circle. Each distance is attained by at most two direction ratios at that pair, since a quadratic determines the ratio. As $S\ge \ell M-1$, (3) gives
$$
 M\le\frac{N}{\ell}+\frac C4(\ell-1).
 \tag{4}
$$
When $\ell=B$, the list counts at the different radius pairs are precisely the $b_i$. Keeping this information in (3) and using $\sum b_i^2\ge B^2/R$ gives
$$
 M\le\frac N B+\frac C4(1-1/R)B.
 \tag{5}
$$
Put $x=B\sqrt{C/N}$ and $y=M/\sqrt{CN}$. If $x\ge2$, choose $\ell=\lceil2\sqrt{N/C}\rceil\le B$ in (4), obtaining $y\le1$. Otherwise (5) gives
$$
 y\le g_b(1/x^2),\qquad g_b(u)=\sqrt u+b/\sqrt u,\quad b=(1-1/R)/4 .
 \tag{6}
$$
This function increases for $u\ge1/4$.

### A bound from every radius pair

First suppose $R\ge3$. Choose one pin on each circle and direct it to all points on every circle, separating the targets by class into lists. Give weight 1 to the lists on the pin's own circle, omitting the pin itself, and weight $1/2$ to the other lists. For one ordered pair of circles a single pin contributes at most two occurrences of any distance. At a pair of different radii the two orientations each have weight $1/2$, so $h_\rho\le2$ holds. Empty lists may be counted in upper bounds. With $q=(R+1)/2$,
$$
 S=qN-R,\qquad L_{ii}=b_i,\qquad L_{ij}=(b_i+b_j)/2\quad(i<j).
$$
Thus $\sum L_\rho=qB$, and there are $qR$ pairs, giving $\sum L_\rho^2\ge qB^2/R$. Using $2k\le N-1$ in (2) yields
$$
 2S(S-(N-1))\le C(N-1)(q^2-q/R)B^2.
$$
Since $S=q(N-1)-(q-1)$ and $S-(N-1)=(q-1)(N-2)$, we obtain
$$
 CB^2\ge\frac{2R}{R+2}\left(1-\frac{q-1}{q(N-1)}\right)(N-2)
 \ge\frac{2R}{R+2}(N-3).
$$
Consequently
$$
 \frac1{x^2}\le a+\frac{3}{CB^2}\le a+\frac1{108},
 \qquad a=\frac{R+2}{2R},
$$
because $B\ge R\ge3$ and $C=36$. As $b\ge1/6$, the derivative $g_b'(u)=(u-b)/(2u^{3/2})$ is bounded above by $1/(3\sqrt{3b})\le\sqrt2/3$, attained at $u=3b$ for each fixed $b$. Therefore
$$
 y\le g_b(a)+\frac{\sqrt2}{324}
 =\frac{3(R+1)}{2\sqrt{2R(R+2)}}+\frac{\sqrt2}{324}
 \le\sqrt{6/5}+\frac{\sqrt2}{324}<\frac{11}{10}.
$$
The last strict comparison follows, for instance, by $\sqrt{6/5}<1.0955$ and $\sqrt2<1.415$.

For $R=2$, let the circle sizes be $s,t$ and the two class counts $u,v$. Use one pin on each circle to its own circle, and add the second pin to the entire first circle, with all weights 1. Then $S=N-2+s$, with list counts $u,v,u$. By (3), $s-1\le C(uv+Bu)/2$. Reversing the extra orientation gives $t-1\le C(uv+Bv)/2$. Adding gives $N-2\le 3CB^2/4$, hence
$$
 1/x^2\le 3/4+2/(CB^2)\le 55/72.
$$
Equation (6) now gives $y\le g_{1/8}(55/72)<11/10$.

In every case $M<(11/10)\sqrt{36N}\le (33/5)\sqrt n$. Taking $O$ to be the center of the regular polygon in the proposition proves the result.
