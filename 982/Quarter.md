# A quarter-offset bound for pinned distances in convex polygons

**Proposed theorem.** Let $K$ be the maximum number of distinct positive distances determined from a vertex of a strictly convex planar $n$-gon, $n\ge3$. Then

$$
 K\ \ge\ \left\lceil\frac{83101}{200000}n-\frac14\right\rceil .
$$

This is a partial result on [Erdős 982](https://www.erdosproblems.com/982). The proof uses the contact-triangle and bisector arguments of [Doruk Yüksel](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), denoted by P. This note is a supplement to [the 831/2000 argument](Uniform4155.md), denoted by U. Equation numbers without a prefix are from U. We also use the endpoint accounting explained in [the additive note](Additive.md). The new estimates below retain a contribution from the open edges in (2) and part of the rounding gain in (6). In Case 3 the three inequalities are combined before dropping the finite terms.

This is a written proof with an [exact arithmetic checker](checkSharp.py). It has not been formally verified or independently refereed.

## 1. Constants and near sets

Use throughout U the substitutions

$$
 c=.415505,\qquad x=.417071,\qquad w_{\max}=.242433
$$

where $w_{\max}$ replaces every occurrence of $.24241$. In particular the $.72723$ in the radius-block calculation becomes $3w_{\max}=.727299$. Recompute $m=1-2x$, $g=1/2-c$, $A=c^2-2c+1/2$, $B=2-3c$, $D,F$ with the new $c,x$. Write $a_0=c-x/2$ and $\nu=1/n$. All decimals here are rational numbers. In particular

$$
 D'(H)=c-H/2,\qquad D(x)-D(H)=F(x-H)=a_0(x-H)+(x-H)^2/4 .
$$

Assume $K<cn-1/4$. The triangle is immediate, and the elementary $2n/5$ bound and rounding settle $4\le n\le19$. Thus $\nu\le1/20$. Use the three contacts and the near sets of U. Whenever $H>1/5$ for a near set, the outside count $n(1-H)$ is less than $2K$, as needed in P §2.1.

Take $c'=c+\nu/4$. More generally let $\kappa\le c'$ satisfy $K\le \kappa n-1/2$. In (1), use P(4) with $\kappa$. The weak hypothesis suffices by taking a limit from larger parameters. The level-one bases remain positive since $1-2\kappa>0$. We can add the central level-two charge
$n(1-H)-2K+2\max(nt_1,nt_2)\ge n(1-2\kappa+|a|)$ before normalization. Here $a=t_1-t_2$. The charge is available by the first paragraph under *Two finite contributions* in the additive note. In particular level two on the arms uses noncentral vertices and open edges only. We obtain

$$
 0\ge D_\kappa(H)+\nu[(1-H)/2+1-2\kappa+|a|]+3a^2/4 ,
$$

with $5a^2/4$ in place of $3a^2/4$ if $|a|\le1-2\kappa$. The subscript on $D$ means to substitute $\kappa$ for $c$. At $c'$ the part independent of $a$ is exactly

$$
 D(H)+\frac{\nu}{2}(c-H/2)-3\nu^2/16 .
$$

We have $H\le2c'\le.857$. The last expression is positive throughout $[x,.857]\times[0,1/20]$ in $(H,\nu)$ by separate concavity and the four corner checks. Thus $H<x$.

Use the positive gap $\zeta_n$ between $cn-1/4$ and the largest integer strictly below it. We may take $\kappa=c'-\min(\zeta_n,.05)\nu$. For $H<x$, the derivative of $D_\kappa(H)$ with respect to $\kappa$ is $-(6-10\kappa-H)<-1.30$. Consequently the new contribution after $D(H)$, besides the imbalance terms, is at least

$$
 \nu\left[\frac{c-H/2}{2}+1.30\min(\zeta_n,.05)-\frac{3\nu}{16}\right].
$$

For $20\le n\le55$ the last two terms inside brackets sum to at least $.032$. They sum to at least zero for all larger $n$. For $20\le n<29000$ this is checked with the positive residue of $83101n-50000$ modulo $200000$, divided by $200000$. A zero residue uses the full modulus. For $n\ge29000$, $1.30/200000>3/(16n)$ suffices.

Take $(\epsilon,e_0)=(1/20,.032)$ in the first range, and $(1/56,0)$ thereafter. Set $G_0=a_0/2+e_0$. We have $\nu\le\epsilon$ and the replacement for (1) is

$$
 0\ge D(H)+\nu\left[G_0+(x-H)/4+|a|\right]+3a^2/4 . \tag{12}
$$

The $5/4$ upgrade is valid for $|a|\le 1-2c'$. Since $D(x)>0$, (12) gives $F(x-H)>\nu(G_0+(x-H)/4)$ and hence $x-H>\nu/2$. This last conclusion is immediate for $H\le1/5$ as well. In particular

$$
 P=H_X-\nu<x-1.5\nu,\qquad u>m,\qquad 1-H>c' .
$$

The middle assertion follows from coverage $u+\nu=1-H_Y-H_Z+\rho$.

## 2. A strengthened gain on each arm

In (2) we may use

$$
 V_+^2+\nu V_+ + 2W^2+2\nu W,\qquad W=\min(V,J)_+. \tag{13}
$$

At level one, the trapezoid bound for the convex function $(2s-nw)_+$ gives

$$
 \sum_{i=1}^{nv}(2i-nw)_+\ge n^2V_+^2+nV_+ .
$$

For level two let $b_0$ be the integer outside count. Up to $nv$ use the integer protected counts $M_i=\max(nt-i,nt-nw+i)$, and set $f_i=(b_0-2K+2M_i)_+$. On the interval ending at $i$, the right vertex and open edge supply at least

$$
 f_i+(b_0+1-2K+M_i+M_{i-1})_+ .
$$

The second term is at least $f_{i-1}$. The sum $f_i+f_{i-1}$ pays twice the integral used in U, by convexity on this interval. Whenever $M_i-M_{i-1}=1$, the edge gives $f_i$, leaving the additional amount $f_i-f_{i-1}$. If $nw$ is odd, the interval across the minimum of the two-piece graph has equal endpoint counts. Its extra edge contribution is $(d+1)_+-d_+$ with $d=b_0-2K+2M_i$, which is at least $d_+-(d-1)_+$. This covers the increase from the true minimum at the half-integer to that right endpoint. Hence, when $V>0$, the spare terms telescope to at least

$$
 2n\big[J_+-(J-V)_+\big]=2n W .
$$

For $V\le0$ no additional term is claimed. After $nv$ use only the original lower bounds, also at the left end of the next interval. These are legitimate one-sided estimates on open edges. They require no second use of a vertex charge. Combining with the integral in U gives (13).

There is also an entirely discrete proof of (13). In [Arm.lean](Arm.lean), substitute the integers $d=b_0-2K+2nt$, $w_{\rm int}=nw$, $v_{\rm int}=nv$ into `arm_gain`. In that notation `plain` is the sum of the two endpoint values of the unmodified level-two function on one unit interval. The lemma `sum_plain` bounds these baseline sums by telescoping the squares, including after the upgrade ends. The first ramp at the final row equals $2nV_+$, and `ramp_min` gives $2nW$ for the second ramp. Their potentials are $y^2+2y$, with multiplicities one and two. Dividing by $4n^2$ proves the asserted gain over the baseline. The geometric origin of the integer row counts is an input to this calculation.

Write $f(y)=y_+^2+\nu y_+$ and $T(y,p)=2py-p^2$. We will use the following consequences for $p\ge0$ and $\kappa_0\ge0$.

* If $y\ge R-\kappa_0\nu$, then
  $f(y)\ge T(R,p)-2p(\kappa_0-1/2)\nu-\nu^2/4$
  by completing the square in $y_++\nu/2$.
* For $y\ge R-.75\nu$ and $R\ge0$,
  $f(y)\ge R^2-R\nu/2-3\nu^2/16$. For $R\le.75\nu$ the right side is nonpositive. Otherwise substitute the lower bound for $y$.
* For $y\ge R-.25\nu$, we have $f(y)\ge R_+^2-\nu^2/16$ since $R_+\le y_++\nu/4$.

## 3. The block calculation

The end counts in the additive note have sum at least $n-K-nP>n(1-x-c)+1.75$. Thus use the same four lines there with $K_0=c-\nu/4$ and endpoint term $\nu(1-x-c+1.75\nu)$ in the reversal line. The resulting version of (3) is

$$
 \begin{aligned}
 0\ge {}& A+Bs+(c-3s)d-d^2/4+r^2/4+5G\\
        &+[b(s,d)+5d]\nu+1.3125\nu^2,\\
 b(s,d)={}&B+4s-1/2-5d+1-x-c-(2-2c+3s-d)/4 .
 \end{aligned}
$$

The quadratic coefficient here is $9/4-.25+.25^2-3(.25)=1.3125$. The checker reconstructs this identity. With the same cut as in U, (4) now holds **with $b(s,d)\nu$ added to its right-hand expression**, that is, to the expression bounded above by zero. Here $b$ increases in $s$ and decreases in $d$.

* At $s\ge w_{\max}$, $b(s,d)\ge b(w_{\max},x-w_{\max})>0$. Hence $w<w_{\max}$ by the argument in U.
* For the direct use of (3) at $s=u$ in Case 1, $b(u,d)+5d\ge b(m,0)>5w_{\max}/2$, covering the rounding loss.
* At $u>.2305$ in Case 3, $b(u,d)\ge b(.2305,x-.2305)>-.009$.

## 4. Long Y end

Retain the notation of Case 1 in U. In the arm penalty set $q_i=q+1.25\nu-\Delta_S$, where $\Delta_S=x-H_S$. The count giving $k_i$ now satisfies

$$
 k_i-n(v_i-q_i)-1/2=nx-K-.25>n(x-c)>0.
$$

Since $\Delta_Y+\Delta_Z+\rho=q+\nu$ and each $\Delta_S>\nu/2$, we have $0\le q_i\le q+.75\nu$ and $q_1+q_2=q+1.5\nu+\rho$. The penalty is thus at most $(q+.75\nu)(q+1.5\nu+\rho)/2$.

In the suffix optimization keep at least $h\nu-\nu^2/4$ in addition to $h^2+E$, where $h=u-w/2$. Indeed, rounding $ns_i$ to adjacent integers with unchanged expectation costs at most $\nu^2/4$ per nonintegral variable in normalized units. The original expression includes $\nu(s_1+s_2)$. In the balanced choice $s_1=s_2=h$ this leaves $2h\nu-\nu^2/2\ge h\nu-\nu^2/4$ since $h\ge m-w_{\max}/2>\nu/4$. All other choices used to prove the bounds for $h^2$ and $h^2+E$ have one integral count and the other suffix length at least $h$. Independent rounding preserves the mixed term.

Adding (12) at $Y,Z$ with the outside gains therefore gives

$$
 \begin{aligned}
 F(q+\nu-\rho)>{}&[2G_0+(q+\nu-\rho)/4]\nu+h^2+E\\
   &+h\nu-\nu^2/4-(q+.75\nu)(q+1.5\nu+\rho)/2 .
 \end{aligned}
$$

Use $F(q+\nu-\rho)-F(q)\le(a_0+q/2+\nu/4)\nu-a_0\rho$ and $h\ge m-w_{\max}/2+q$. To recover (6) it suffices that

$$
 2G_0+m-w_{\max}/2>a_0+.375 q+.8125\nu,\qquad
 a_0>(q+.75\nu)/2+\nu/4 .
$$

Both follow at $q=w_{\max}-m$, $\nu=\epsilon$ in each range. Thus $w>.211$ and (8) are unchanged.

For (7) one now has $L+b(w,\ell)\nu\le-z^2/4$. On a rectangle $[w_0,W]\times[l,t]$ with $w_0+l<x$, use the lower bound $L_0$ of U and add the correction below.

$$
 \min(0,b(w_0,t))\frac{x-w_0-l}{1.5}.
$$

Indeed $\nu<(x-w-\ell)/1.5$ and $b(w,\ell)\ge b(w_0,t)$. The script rounds this correction down in the scale $16\cdot10^{12}$. All remaining rectangle tests are those of U. There are 522 terminal rectangles. Three fail the domain test, 191 have positive corrected lower bound, 11 violate $V_0\le t^2$, and 317 fail the joint comparison. This excludes Case 1.

## 5. Short Y end

Put $H_0=1-x-w_{\max}$. Coverage gives $H>H_0-\nu/2$. In (12) the part $D(H)+(c-H/2)\nu/2$ equals $D(H+\nu/2)+\nu^2/16>D(H_0)$. If $|b|\ge1-2c'=1-2c-\nu/2$, the two imbalance terms alone are at least

$$
 3(1-2c)^2/4+(1-2c)\nu/4-5\nu^2/16>-D(H_0).
$$

Thus the coefficient upgrades to $5/4$ and $|b|<.12$. For $H>.41$ we again have $|b|<.05$. The same proof as in U gives $R>0$.

For $\rho$ use $\rho\le u+H+x-1+\nu/2$. The two gain arguments for the $YZ$ arm are now at least $R-.75\nu$ and $S-.75\nu$. Indeed its near fraction is $(H-\nu-b)/2$ and at most $\rho$ is lost from the initial segment. Write $u_0=.2305$. For $u'=u_0$ when $u\le u_0$, and for $u'=u$ when $u>u_0$, we have

$$
 R\le 1-x-u_0+.03-3H/4.
$$

By (13) and the square estimate after it, the loss in obtaining $R^2$, **after subtracting** the available $(x-H)\nu/4$ from (12), is at most $\nu J_0'$ with

$$
 J_0'=(1-x-u_0+.03)/2-x/4-(H_0-\epsilon/2)/8+3\epsilon/16.
$$

The second term of (13) with $p=.035$ pays $2T(\min(R,S),p)$ up to a loss of at most $p\nu+\nu^2/2$. In both parameter ranges $G_0>J_0'+.035+\epsilon/2$. The two strictly positive quadratic minima computed with $u'=u_0$ exclude $u\le u_0$.

### Case 2

Here $H_*\ge(1-w_{\max}-\nu)/2>.353$. The two arguments on the shared arm are at least $R-1.25\nu,S-1.25\nu$ with $R,S$ as in Case 2 of U, since $\rho\le w_{\max}+2H_*-1+\nu$. By (13) and the tangent bound with $p=.04,q=.012$, the loss to the two tangents is at most

$$
 .75(.08+.048)\nu+3\nu^2/4=.096\nu+3\nu^2/4.
$$

Thus after minimizing over $b_*$ we need only check positivity of

$$
 D(H_*)+T(R_0,p)+2T(U_0,q)-(p/2+iq)^2/3
 +\nu(G_0-.096-3\nu/4),
$$

where $R_0=1-w_{\max}-7H_*/4$, $S_0=1-w_{\max}+g-2H_*$ and $(U_0,i)$ is either $(R_0,1)$ or $(S_0,2)$. This is concave in $H_*$, and at $H_*=.353$ and $H_*=x-\nu/2$ it is concave in $\nu$. The checker verifies the endpoints $0,\epsilon$ for each range, giving a contradiction.

### Case 3

Use the left sides $C,X_0,Y_0$ of (9)–(11) in U with the new constants. The same cut gives $J\le7r^2/400$, as the script verifies with $u_0$ and $x$. The finite block correction gives $C\le .009\nu$.

At $X$, the second argument of each gain may lose $\nu/4$. This costs at most $(l+e)\nu$ in the two double tangents, where $l,e$ are the corresponding table parameters. Since $H_X=P+\nu$ and $D'\ge a_0$ on $[P,H_X]$, we get

$$
 X_0\le-\nu X_g,\qquad X_g=a_0+G_0-.061-.045>0.
$$

At $Y$ the $YZ$ argument just given applies to $R_1,R_2$. For $YX$ the shifts in $Q_1,Q_2$ are at most $\nu/4$. Use $f(V)\ge Q_{1,+}^2-\nu^2/16\ge T(Q_1,q)-\nu^2/16$ and allow a loss of $t\nu$ for the double tangent. The outside argument for $I_2$ loses at most $.75\nu$, by substituting $K/n<c-\nu/4$ in $k'$ from U. Thus

$$
 Y_0\le\nu(Y_l-G_0),\qquad
 Y_l=J_0'+.0409+\epsilon/2+\epsilon/16+.02+.75(.048).
$$

Here $p\le.0409,t\le.02,s\le.048$ in all five rows of the table. We have $\lambda/\mu\ge.30$ and $\mu>5$ for those rows. The checker verifies $G_0+.30X_g>Y_l+.009/5$. In particular

$$
 C+\lambda X_0+\mu Y_0<0 .
$$

The 32 quadratic certificates with the same five parameter lists and the updated $c,x,w_{\max}$ give an unrestricted lower bound greater than $1/6250$ on this combination throughout $u_0\le u\le w_{\max}$. This contradiction finishes Case 3.

## Verification

Run `python3 -B checkSharp.py` with Python 3.9 or newer and assertions enabled. The proof uses the exact finite tests in U with the modifications above. The checker also verifies the polynomial identities for the support and block corrections on a determining grid. The program does not verify the geometry.

The earlier [checkQuarter.py](checkQuarter.py) uses the same proof with $c=.4155$, $x=.417037$, $w_{\max}=.24241$, and an integer gap test modulo 2000. The Lean proofs in this directory address (13) at the level of integer counts and portions of the earlier arguments. They do not establish the displayed theorem.
