# Distinct distances from a large concyclic subset

**Claim (research draft).** Some absolute $K$ suffices for the following.
If a set of $n\ge2$ distinct planar points has at least $K n^{6/7}$ points
on one circle, it determines at least $\lfloor n/2\rfloor$ distinct
positive distances. Collinear triples are allowed.

Here we prove the bound with exponent $6/7+\varepsilon$ for every
fixed $\varepsilon>0$. The [inverse argument](Inverse.md) then gives
$6/7-\sigma$ for some absolute $\sigma>0$. Neither constant is evaluated.
This is a partial result on [Erdős 1082(i)](https://www.erdosproblems.com/1082).
[Yi Yu](https://doi.org/10.5281/zenodo.24730456) reports a sufficient
threshold $K n^{7/8}$. We use angular lists in the spirit of
[Zhou](https://aixiv.online/pdf/2612.07813). The main device here is to
count coincidences after shifting each angular difference, keeping two
separate bounds on the weight of each incidence. This written argument
awaits external review.

## 1. Setup

Suppose $k<\lfloor n/2\rfloor$ positive distances occur. Fix a centre
$O$. On each occupied circle of positive radius $r$ let $B_r$ be the
set of directions, in the additive circle $\mathbb R/2\pi\mathbb Z$.
Put $N=\sum_r|B_r|\in\{n-1,n\}$, $m=\max_r|B_r|$. Then $2k\le N-1$.

There are at least two radii. Otherwise the nonzero angular differences
on the only circle number at least $N-1$ by fixing one pin, and at most
$2k$ by the cosine formula. Equality forces the centre to be present,
$N$ odd and the angular set to be a coset of a subgroup of order $N$.
Indeed all its translates by negatives of its members coincide with the
whole difference set. The radius cannot be a chord length, since that
would require a difference of order six. It adds another distance,
a contradiction.

For $P$ points and $Q$ distinct plane curves in a four-dimensional
algebraic family of bounded complexity, no two sharing a component,
[Sharir and Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877) gives
for every $\eta>0$

$$
 I\ll_\eta P^{1/2}Q^{7/8+\eta}+(PQ)^{2/3}+P+Q. \tag{1}
$$

We use $n^{o(1)}$ for a loss bounded by $O_\varepsilon(n^\varepsilon)$
for every fixed $\varepsilon>0$. All sizes in (1) are polynomially bounded in $n$.

## 2. The family of curves

Fix positive target radii $c,d$, possibly equal. For source radii $r,s$
and angles $u,v$ use the curve

$$
 r^2+c^2-s^2-d^2-2rc\cos(h+u)+2sd\cos(j+v)=0 \tag{2}
$$

in variables $h,j$, only when the unordered pairs with repetitions
$\{r,c\}$ and $\{s,d\}$ differ.

On the complex torus the equation has Laurent form

$$
 H+BX+B'X^{-1}+DY+D'Y^{-1}=0,
$$

where $X=e^{ih},Y=e^{ij}$ and $BB'=r^2c^2$, $DD'=s^2d^2$.
Either $H\ne0$ or $BB'\ne DD'$, because the sum of squares and
product determine an unordered pair of positive numbers. After
multiplication by $Y$ this is a quadratic in $Y$. Its discriminant
$(H+BX+B'/X)^2-4DD'$ has a simple zero. In fact the two factors
$H+BX+B'/X\pm 2\sqrt{DD'}$ have disjoint roots in $\mathbb C^*$.
Both having double roots would require
$(H\pm2\sqrt{DD'})^2=4BB'$ for both signs, which is excluded.
The quadratic is primitive with nonsquare discriminant, proving
absolute irreducibility on the torus.

Choose tangent half-angle coordinates on both circles, rotating the
cuts to miss the finite point set. Clearing denominators gives the
linear span of the five polynomials obtained from
$1,\cos h,\sin h,\cos j,\sin j$ by multiplying by
$(1+x^2)(1+y^2)$ in these coordinates. Their projectivization has
dimension four and fixed degree and complexity. The substitution in
each coordinate is an invertible fractional linear transformation of
$X$ or $Y$ over $\mathbb C$ away from the omitted points. No extra
line at $x=\pm i$ or $y=\pm i$ is a component, since both Laurent
coefficients in each variable are nonzero. Thus distinct
nonproportional equations share no component.

Normalize the vector of coefficients by the positive length $2rc$ of
its first harmonic in $h$. For either choice of overall sign the
normalized vector determines the phases and $sd/(rc)$, hence
$\lambda=s/r$, and the normalized constant $H/(2rc)=z$. The equation

$$
 (1-\lambda^2)r^2-2czr+c^2-d^2=0
$$

is not identically zero, since that would require $r=s,c=d$.
There are at most two positive roots per sign, giving multiplicity
at most four. This completes the justification of (1).

## 3. A preliminary exclusion of very large circles

Suppose $m>3n/5$. Take one pin on a largest circle and one on
another positive radius. From each pin measure to all $m$ targets on
the largest circle, omitting the zero distance. Each list realizes at
least $(m-1)/2$ positive distances. They share at least $m-1-k\gg n$
values for large $n$. For each such value choose a target on each
side, with angles $p,p'$. Let $b,b'$ be the fixed pin angles.

Choose two further target angles $q,q'$ independently. Then
$(h,j)=(p-q,p'-q')$ lies on (2) with $u=q-b,v=q'-b'$.
There are at most $(2k+1)^2\le n^2$ grid points, since the angular
difference set of one circle has size at most $2k+1$. There are at
most $m^2$ curve parameters. Given the parameters and the grid point
one recovers the four angles because the pins are fixed. Consequently
$\gg nm^2$ incidences, counting the bounded multiplicity, are required.
Equation (1) gives $O(n^{11/4+o(1)})$, impossible for large $n$.
Hence we may assume $m\le 3n/5$.

## 4. Many collisions between different radius pairs

Choose the largest circle as the first target. If the second largest
has size $l\ge 0.7m$, use that as a second target as well. Include all
ordered pairs from noncentral sources to these targets except pairs
of a point with itself. When there are two targets, omit sources on
the first circle going to the second, so each unordered pair of radii
is used in only one orientation. A label is an unordered pair of radii.
Write $S$ for the total number of pairs, $a_{\rho,z}$ for the number
with label $\rho$ and squared distance $z$. At fixed $z$ each source
has at most two targets on a specified circle, so
$a_{\rho,z}\le 2|B_r|$ at source radius $r$. The number $E$ of
ordered equal-distance pairs of pairs with different labels satisfies

$$
 E\ge S^2/k-\sum_{\rho,z}a_{\rho,z}^2.
$$

With two targets $S=(N-1)m+(N-1-m)l\ge 1.25nm$ for large $n$.
Thus $E\ge S(S/k-2m)\gg nm^2$.
With one target $S=(N-1)m$, and

$$
 \sum_{\rho,z}a_{\rho,z}^2
 \le 2m\sum_r |B_r|^2
 \le 2m^2(m+0.7(N-m))\le 1.76nm^2.
$$

Again $E\gg nm^2$. Fix one ordered choice $c,d$ of target radii
retaining at least a quarter of these collisions.

## 5. Weighted shifts

Write $A=B_c$ on the first side. We allow restriction to a subset
of these targets and to any subset of the source circles throughout
the upper bound. Write $p\in A,b\in B_r$ for target and source angles.
For each ordered pair choose a further angle $q\in A$ independently.
Set

$$
 i=(r,u),\quad u=q-b,\quad h=p-q,
 \quad T_i=A\cap(B_r+u),\quad U_h=A\cap(A-h).
$$

The number of triples mapping to $(i,h)$ is bounded by
$C_{i,h}=|T_i\cap U_h|$, since each choice of $q$ determines
$p,b$. Put $R_i=|T_i|,D_h=|U_h|$. We have

$$
 C_{i,h}\le\min(R_i,D_h),\qquad
 \sum_i R_i\le nm,\quad \sum_h D_h\le m^2,\quad
 |\{h:D_h>0\}|\le n .
$$

Use the analogous construction independently on the second side,
obtaining $(s,v),j$. The distance equality becomes (2), because
$p-b=h+u$. With the full targets the number of shifted equalities is
at least a constant times $nm^4$, by Section 4 and the two free shifts.
We bound it above by weighted point-curve incidences.

Split $R_i,D_h$ into dyadic ranges $[R,2R),[D,2D)$ independently
on each side. For one side the number of indices is bounded by
$Y=nm/R$, the number of grid coordinates by $X=\min(n,m^2/D)$,
and the weight by $2w=2\min(R,D)$. Multiply the two sides' bounds
to obtain point count, curve count and weight in (1). The loss for
all dyadic summations and $Q^\eta$ can be absorbed into $n^{o(1)}$.

Put $t=m^2/n$. For either $(\alpha,\beta)=(1/2,7/8)$ or
$(2/3,2/3)$, a single side contributes at most a constant times

$$
 w X^\alpha Y^\beta
 \le t n^\alpha (nm/t)^\beta.
$$

Indeed replacing $R,D$ by $w$ only increases the upper bound, which
then grows as $w^{1-\beta}$ up to $t$ and decreases as
$w^{1-\alpha-\beta}$ afterwards. This works also if $t<1$.
For the two linear terms use $wX\le m^2$ and $wY\le nm$.
Combining the two sides gives

$$
 nm^4\ll n^{o(1)}
 \left(n^{5/2} m^{9/4}+ n^2m^{8/3}
                 +m^4+n^2m^2\right). \tag{3}
$$

The first term gives $m\le n^{6/7+o(1)}$, the second
$m\le n^{3/4+o(1)}$, and the linear terms cannot allow a larger
exponent. This proves the preliminary result. The
[inverse step](Inverse.md) rules out attaining exponent $6/7$
even along a sequence, using the concentration forced by (3).
