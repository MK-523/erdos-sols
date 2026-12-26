# A lower bound for the largest pinned distance count in a convex polygon

**Proposed theorem.** In a strictly convex planar polygon with $n\ge3$ vertices, some vertex determines at least

$$
\boxed{\left\lceil\frac{4157}{10000}n-\frac14\right\rceil}
$$

distinct positive distances to the other vertices.

This is a partial result on [Erdős problem 982](https://www.erdosproblems.com/982), whose target is $\lfloor n/2\rfloor$. All decimals are exact. This consolidated argument uses only the [current checker](checkPiecewise.py) for arithmetic. It does not require the preceding numerical bounds in this directory.

### Inputs and proof strategy

We build on Doruk Yüksel's [bisector proof](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), abbreviated P. We invoke its §§1–3, the observation at the end of §5.2, and the [elementary base bound](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/BASE.md). His [formalized result](https://github.com/dorukyksl/erdos-982-lean) gives the coefficient $.41525$. This proposed extension is a written proof with exact finite checks. It requires independent review.

We use the three contacts of the enclosing disk to count bisectors separately. Relative to each contact, a vertex with many short lengths available is forced to have more equal distances among its far targets. In the first case we use a common assignment of short chords at the largest contact to strengthen the two other counts simultaneously. On the two pieces of the near set past the exclusive block, we keep both levels of the vertex count and the edge reversals. The resulting quadratic estimates share the same arm imbalances. We eliminate these jointly. In the other two cases a count of reversals on open edges and a piecewise estimate for a convex integral give enough slack for the finite terms.

## 1. Setup

Let $K$ be the largest pinned count. Suppose $K<cn-1/4$. Put

$$
\begin{gathered}
c=.4157,\quad x=.418417,\quad w_{\max}=.243633,\quad u_0=.2275,\quad
\nu=1/n,\quad g=1/2-c,\\
m=1-2x,\quad a_0=c-x/2,\quad \xi=x-c,\quad A=c^2-2c+1/2,\quad B=2-3c,\\
D(H)=(1-c-H/2)^2+4g^2-(1-H)^2/2,\quad D_*(H)=D(H)-10^{-7},\\
F(q)=a_0 q+q^2/4=D(x)-D(x-q),\qquad y_+=\max(0,y).
\end{gathered}
$$

A triangle is immediate. The bound $K\ge2n/5$ and integrality settle $4\le n\le19$. For the rest of the proof let $n\ge20$.

As in P §1, take the acute contact triangle of the smallest enclosing circle, with angles $X\ge Y\ge Z$ (the antipodal case is immediate). Each of its three arcs has monotone distances from each vertex along the arc in either fixed direction. At each contact $S$ the vertices at distance less than its triangle altitude $b_S$ are called near. All others are outside. Write $H_S$ for the near fraction, including $S$. Each vertex is near one or two supports, and exclusive means near just one. Each near and exclusive set consists of two initial arm segments and their common support. Counts of vertices are usually divided by $n$. Row indices and individual numbers of distances are integers.

A protected length in a row means a distance known to be absent from its outside targets. A row on an arm of near length $nt$, at index $i$ starting at 1, has at least $nt-i$ distinct protected lengths by P(2), using its forward near vertices. At a contact with near arms $nt_1,nt_2$ we have at least $n\max(t_1,t_2)$ by monotonicity.

## 2. Counting at one contact

We recall the counting rule of P §2. For a support $S$, take $H=H_S$ and the $b=n(1-H)$ outside vertices in order. The total budget of intersections is $\binom b2$. Each outside pair has just one bisector intersection on its boundary path containing the near block. The basic count P §2 charges ties in near rows, strict order reversals between consecutive near rows, and ties among later or earlier targets at each outside observer. The final type uses $(b-i-K)_+$ later ties where $i$ is the outside list index starting at 1. Extra ties of this type add directly after division by $n^2$.

For outside count $b$ and $a_p$ distinct distances to them from a near vertex $p$, the two levels of vertex charges are $(b-a_p)_+$ and $(b-2a_p)_+$. Both fit in the sum of $\binom{j}{2}$ over distance classes of size $j$. An open edge $pp'$ supplies at least $(b+1-a_p-a_{p'})_+$ strict reversals by P §2. These edge charges are separate from the vertex charges. In each row $a_p$ is at most $K$ minus its protected count.

### The support and the finite terms

Write $a=t_1-t_2$, $t_1+t_2=H-\nu$, $c'=c+\nu/4$. For $H>1/5$ we have $b<2K$ by the base bound.
Let $\kappa\le c'$ satisfy $K\le \kappa n-1/2$. Use P(4) with $\kappa$. The weak hypothesis follows directly by substituting the upper bound for $K$ in P(3). At the boundary $|a|=1-2\kappa$, one of the two level-two bases is zero, so averaging the squares of the positive parts still gives exactly $(1-2\kappa)^2+a^2$ before including level one. The level-one bases remain positive since $1-2\kappa>0$. We can add the central level-two charge
$n(1-H)-2K+2\max(nt_1,nt_2)\ge n(1-2\kappa+|a|)$ before normalization. In P §2.1 the support contributes only to level one. Its unused second level is at least the stated amount, since $a_p\le K-n\max(t_1,t_2)$. The arm contributions at level two use only noncentral vertices and open edges. We obtain

$$
0\ge D_\kappa(H)+\nu[(1-H)/2+1-2\kappa+|a|]+3a^2/4 ,
$$

with $5a^2/4$ in place of $3a^2/4$ if $|a|\le1-2\kappa$. The subscript on $D$ means to substitute $\kappa$ for $c$. At $c'$ the part independent of $a$ is exactly

$$
D(H)+\frac{\nu}{2}(c-H/2)-3\nu^2/16 .
$$

We have $H\le(2K+1)/n\le2c'\le.857$ by monotonicity. The last expression is positive throughout $[x,.857]\times[0,1/20]$ in $(H,\nu)$ by separate concavity and the four corner checks. Thus $H<x$.

Use the positive gap $\zeta_n$ between $cn-1/4$ and the largest integer strictly below it. We may take $\kappa=c'-\min(\zeta_n,.05)\nu$. For $H<x$, the derivative of $D_\kappa(H)$ with respect to $\kappa$ is $-(6-10\kappa-H)<-1.299$. Consequently the new contribution after $D(H)$, besides the imbalance terms, is at least

$$
\nu\left[\frac{c-H/2}{2}+1.299\min(\zeta_n,.05)-\frac{3\nu}{16}\right].
$$

Here $\zeta_n$ is the least positive residue of $4157n-2500$ modulo $10000$, divided by $10000$. For $20\le n<1400$ the checker verifies

$$
1.299\min(\zeta_n,.05)-3\nu/16\ge e_n,\qquad
e_n=\begin{cases}
.043&20\le n\le55,\\
.005&56\le n\le79,\\
0&\text{otherwise}.
\end{cases}
$$

For $n\ge1400$ we use $3\nu^2/16<10^{-7}$. Thus with $\Delta=x-H$,

$$
0\ge D_*(H)+\nu(a_0/2+e_n+\Delta/4+|a|)+3a^2/4. \tag{1}
$$

The coefficient upgrades to $5/4$ for $|a|\le1-2c'$. Also $F(\Delta)-\nu\Delta/4\ge D_*(x)+\nu(a_0/2+e_n)$. The left side increases on $\Delta\ge0$. At $\Delta=\nu/2$ the right side exceeds it by $D_*(x)+\nu^2/16+\nu e_n$, which is positive. Thus $\Delta>\nu/2$, which is immediate for $H\le1/5$ as well. In particular $1-H>c'$.

For subsequent uses of (1) we replace $a_0/2+e_n$ by $G_0=a_0/2+e_0$ using the following ranges, with $\nu\le\epsilon$.

$$
(\epsilon,e_0)=
\begin{cases}
(1/20,.043)&20\le n\le55,\\
(1/56,.005)&56\le n\le79,\\
(1/80,0)&n\ge80 .
\end{cases}
$$

### Improved protected counts on an arm

For this arm argument the letters $v,w$ are local, and $nv,nw$ are integers. For a near arm of normalized length $t$ excluding the support, let the $i$th row have at least $n(t-i/n)$ distinct lengths absent from outside targets, as in P(2). Suppose that in the first $nv$ rows the count is also at least $n(t-w+i/n)$, where $0\le v\le w\le t$. Then we may add to the expression bounded above by zero in (1)

$$
(V_+)^2+2\min(V,J)_+^2,\quad V=v-w/2,\quad J=(1-H)/2-K/n+t+v-w .\tag{2}
$$

This extends P(5). In the integral proof use $M(s)=t-s$ with its value upgraded to $\max(t-s,t-w+s)$ for $0\le s\le v$. For the first level the sum of gains dominates the integral of $(2s-w)_+$, giving $V_+^2$. At level two the improved right endpoint and the adjacent open edge dominate the trapezoid integral as in P(5), since locally the slope of $M$ is at least $-1$ and we can ignore the upgrade at $v$ in the next interval. Writing $I=(1-H)/2-K/n+t-w/2$, for $V>0$ the second gain is $2[(I+V)_+^2+(I-V)_+^2-2I_+^2]\ge 2\min(V,J)_+^2$. The case $V\le0$ is immediate. Both arms may contribute.

We now strengthen (2) to

$$
V_+^2+\nu V_+ + 2W^2+2\nu W,\qquad W=\min(V,J)_+. \tag{3}
$$

At level one, the trapezoid bound for the convex function $(2s-nw)_+$ gives

$$
\sum_{i=1}^{nv}(2i-nw)_+\ge n^2V_+^2+nV_+ .
$$

For level two let $b_0$ be the integer outside count. Up to $nv$ use the integer protected counts $M_i=\max(nt-i,nt-nw+i)$, and set $f_i=(b_0-2K+2M_i)_+$. On the interval ending at $i$, the right vertex and open edge supply at least

$$
f_i+(b_0+1-2K+M_i+M_{i-1})_+ .
$$

The second term is at least $f_{i-1}$. The sum $f_i+f_{i-1}$ pays twice the integral used in (2), by convexity on this interval. Whenever $M_i-M_{i-1}=1$, the edge gives $f_i$, leaving the additional amount $f_i-f_{i-1}$. If $nw$ is odd, the interval across the minimum of the two-piece graph has equal endpoint counts. Its extra edge contribution is $(d+1)_+-d_+$ with $d=b_0-2K+2M_i$, which is at least $d_+-(d-1)_+$. This covers the increase from the true minimum at the half-integer to that right endpoint. Hence, when $V>0$, the spare terms telescope to at least

$$
2n\big[J_+-(J-V)_+\big]=2n W .
$$

For $V\le0$ no additional term is claimed. After $nv$ use only the original lower bounds, also at the left end of the next interval. These are legitimate one-sided estimates on open edges. They require no second use of a vertex charge. Combining with the integral in (2) gives (3).

We also need a stronger lower bound for the integral at level two. Put

$$
 W_{\rm lin}=\min\{J,.59V+.41J,1.41V\}_+ .
$$

We may replace $2W^2$ by $2W_{\rm lin}^2$ in (3), keeping the original linear term $2\nu W$. For $V\le0$ this is immediate. Otherwise let $I=J-V$. We must verify

$$
 (I+V)_+^2+(I-V)_+^2-2I_+^2 \ge W_{\rm lin}^2.
$$

For $I\le0$ the left side is $J_+^2$, and for $I\ge V$ it is $2V^2\ge (1.41V)^2$. Between these regimes it equals $V^2+2VI-I^2$, which is at least $(V+.41 I)^2$ since $1.18VI\ge1.1681I^2$. This is the entire integral estimate. The separate edge surplus giving the linear term is unchanged.

Write $f(y)=y_+^2+\nu y_+$ and $T(y,p)=2py-p^2$. We will use the following consequences for $p\ge0$ and $\kappa_0\ge0$.

* If $y\ge R-\kappa_0\nu$, then
  $f(y)\ge T(R,p)-2p(\kappa_0-1/2)\nu-\nu^2/4$
  by completing the square in $y_++\nu/2$.
* For $y\ge R-.75\nu$ and $R\ge0$,
  $f(y)\ge R^2-R\nu/2-3\nu^2/16$. For $R\le.75\nu$ the right side is nonpositive. Otherwise substitute the lower bound for $y$.
* For $y\ge R-.25\nu$, we have $f(y)\ge R_+^2-\nu^2/16$ since $R_+\le y_++\nu/4$.

## 3. Two nested blocks at X

Write $u$ for the fraction exclusive to $X$ **excluding** $X$, and $w$ for the fraction within radius $b_X/3$ **excluding** $X$ (strict inequality). The arms numbered 1 and 2 lead to $Y$ and $Z$. Use subscripts for the corresponding fractions, so $u=v_1+v_2$, $w=w_1+w_2$. Let $t_i$ be the near arm fractions at $X$, and $P=t_1+t_2=H_X-\nu$. The exclusive block lies inside the radius block by P §3.1 or the geometry below. Coverage gives

$$
u+\nu=1-H_Y-H_Z+\rho,\qquad \rho=\text{fraction near both Y and Z}.
$$

Hence $u>m$ and $P<x-1.5\nu$.

For any initial subblock in the radius block, write $s_1,s_2$ for its arms, $s=s_1+s_2$, $d_i=t_i-s_i$, $d=d_1+d_2$ and $r=d_1-d_2$. Chords assigned by P §3.1 give distinct lengths at their receiving ends, absent from outside targets. Same-arm chords go to the end farther from $X$, cross-arm chords to one end, and the support has no assigned chords. Suppose further that each noncentral row on arm $i$ of the block has $nf_i$ additional lengths absent from the outside and distinct from each other and all assigned lengths there.

For cuts $0\le k_i\le s_i$ with $nk_i$ integral let

$$
G=s_1 f_1+s_2 f_2+k_1(t_1-f_1-s_2-k_1-\nu)+k_2(t_2-f_2-s_1-k_2-\nu)+k_1k_2.
$$

This is P(6) in normalized units. Here $s_i$ counts the noncentral rows on arm $i$ in units of $n$. In the first $nk_i$ rows of each arm use only the forward lengths, subtracting the displaced assignments. The mixed term accounts for the chords between the two discarded parts.

Retain the actual end counts $a_{\rm first}+a_{\rm last}$ in P §3.3 instead of their lower bound 2. The outside targets farther along each contact arm give pairwise distinct distances from the corresponding block endpoint, including when that endpoint is $X$. Write $L_1,L_2,L_3$ for the arc lengths in edges on $XY,XZ,YZ$. Arm $i$ gives $L_i-nt_i$ outside targets, even if the block has no noncentral vertex on this arm. These bounds apply separately to the two end counts, so no disjointness between their distance sets is required. Since $L_1+L_2+L_3=n$ and $L_3\le K$ by strict monotonicity from $Y$, we obtain

$$
a_{\rm first}+a_{\rm last}\ \ge\ n-K-nP>n(1-x-c)+1.75,
$$

using $P=H_X-\nu<x-1.5\nu$. For an explicit expansion take $S=s+\nu$, $H=S+d$, $b_0=1-H$ and $K_0=c-\nu/4$. Here $b_0$ and $K_0$ are normalized and $K_0$ is an upper bound for $K/n$. Let $U_0$ denote an upper bound for the sum of the block's outside-distance counts divided by $n^2$. From P(6) we can use

$$
U_0=SK_0-\tfrac12(S^2+\nu H-\nu S-\nu^2)-G .
$$

The four lower bounds in the argument of [P §3.3](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), before they are compared with the budget $b_0(b_0-\nu)/2$, are

$$
\begin{array}{ll}
\text{block ties}& 2Sb_0-3U_0,\\
\text{internal edge reversals}&(S-\nu)(b_0+\nu)-2U_0+\nu(1-x-c+1.75\nu),\\
\text{remaining near rows}&d(b_0-K_0)+(d^2+r^2)/4-d\nu/2,\\
\text{outside rows}&(b_0-K_0)(b_0-K_0-\nu).
\end{array}
$$

The endpoint term restores the two end counts after subtracting twice the sum over all rows. Adding these four lower bounds, subtracting the budget and expanding yields

$$
\begin{aligned}
 0\ge {}& A+Bs+(c-3s)d-d^2/4+r^2/4+5G\\
        &+[b(s,d)+5d]\nu+1.3125\nu^2,\\
 b(s,d)={}&B+4s-1/2-5d+1-x-c-(2-2c+3s-d)/4 .
 \end{aligned}\tag{4}
$$

### Extra counts past the block

For $H_X>1/5$, on either arm $i$ the following term may be added to the right side of (4) and hence in (5) below.

$$
 2\big(d_i+g-P/2-\nu/4\big)_+^2 . \tag{4a}
$$

Indeed the remaining near rows were charged only at level one, and the edges from the end of the block outward have not been used. For $j=1,\dots,nd_i$ use the lower bound $nd_i-j$ on forward protected lengths. Put $f(j)=(n(1-H_X)-2K+2nd_i-2j)_+$. The right vertex supplies at least $f(j)$ at level two and the incoming edge supplies at least $f(j-1)$. At the first edge, the endpoint in the block still has at least $nd_i$ forward protected lengths. This estimate on its outside count uses no additional vertex charge. The sum dominates twice the integral of this convex positive part over $[0,nd_i]$. Since $n(1-H_X)<2K$, after normalization this gives $2(d_i+(1-H_X)/2-K/n)_+^2$, proving (4a).

If $s\ge .211$, then $d\le x-s<s$. Apply P(7) with $f_i=0$, giving $G\ge d^2/4-d\nu-J$. For clarity, the cut before truncation is $k=\nu\lfloor (nd-1)_+/2\rfloor$. If arm 1 is shortened the positive part of the loss is $J=(k-s_1)(d_1-s_2-\nu)_+$, and likewise in the other direction. At most one is shortened. When the loss is positive the sum of its factors is at most $d-s+|r|/2$, so $J\le (3d-2s)_+^2/16$ using $|r|\le d$. Also, when $5d\le4s$ the sum of the factors is at most $|r|/4$, so $J\le r^2/64$ in that range. Consequently (4) implies

$$
0\ge A+Bs+(c-3s)d+d^2+r^2/4-5J+b(s,d)\nu,\quad
J\le(3d-2s)_+^2/16.\tag{5}
$$

In particular $w<.243633$. Otherwise use (5) with $s=w$. The function $b(s,d)$ increases in $s$ and decreases in $d$, so $b(w,d)\ge b(w_{\max},x-w_{\max})>0$. Since $5d<5(x-.243633)<4s$, $r^2/4-5J$ is nonnegative. For fixed $P=s+d<x$, the first four terms of (5) have derivative $2-4c+8s-5P>0$ at $s\ge.243633$ and their minimum at $s=.243633$ over unrestricted $d$ is $A+.243633B-(.730899-c)^2/4>0$.

### Geometry of the three cases

For a vertex exclusive to $S$ on arm $SR$ and $T$ the third support, scale $|SR|=1$. Its radius $r$ from $S$ in units of $b_S$ satisfies

$$
r^2+2r\sin S\cos T/\sin R\le\cos^2 S/\sin^2 R .\tag{6}
$$

Indeed its distance from $R$ is at least $\sin S$ and its angle subtending $SR$ at least $\pi-T$. Put $\alpha=\sin Y\cos X/\sin Z$ and $\beta=\sin Z\cos X/\sin Y$. Then $0<\beta\le\alpha\le1/2$, $\cos^2X=\alpha\beta$. At $X$ on $XY$, (6) becomes

$$
r^2+2r(1-\beta)\le \beta(\alpha+\beta-2\alpha\beta)/(1-\alpha\beta)
$$

and on $XZ$ swap $\alpha,\beta$. Each right hand side increases with both parameters, giving at most $1/3$, so $r<1/3$.

Call the $Y$ end long if some vertex exclusive to $Y$ on $YZ$ has radius at least $b_Y/2$, and similarly for $Z$. If $Y$ is long then (6) implies

$$
1/4+\alpha\le (1-\alpha)^2/(1-\alpha\beta)\le (1-\alpha)/(1+\alpha)
$$

so $\alpha<.30$. The preceding $X$ estimates imply $r<1/9$ on both arms. If $Z$ is long then

$$
1/4+\beta\le(1-\beta)^2/(1-\alpha\beta)\le (1-\beta)^2/(1-\beta/2),
$$

so $\beta<5/16$. Substituting $\alpha=1/2$, $\beta=5/16$ in the $X$ estimates gives $r<1/8$ on $XY$, $r<1/4$ on $XZ$. Finally the $Y$-exclusive vertices on $YX$ always have radius less than $b_Y/2$ by P §5.2 (the final estimate there does not require a long end).

## 4. Case 1. The Y end is long

Put $q=u-m$, $e=w-u$, $\ell_i=t_i-w_i$, $\ell=\ell_1+\ell_2$, $r=\ell_1-\ell_2$. Let $\Delta_S=x-H_S$. We have $\Delta_Y+\Delta_Z+\rho=q+\nu$ and $0<q<w_{\max}-m$. In particular $H_Y,H_Z>1/5$.

### Charging opposite outside lists

Use the chord assignment on the exclusive block at $X$. On arm $i$ consider the $j$th exclusive vertex as an outside observer for the support on the **other** arm. For instance on $XZ$ the support is $Y$, and its outside list starts on $YX$, runs through $X$ then through $Z$. Exactly $nv_1$ vertices precede $X$, and the observer has index $nv_1+1+j$. Write $S$ for the other support and $i'$ for the other arm. Define

$$
k_i=n(1-H_S)-K-nv_{i'}-1.
$$

The original number of later-target ties charged at this observer is $(k_i-j)_+$. In the arm penalty set $q_i=q+1.25\nu-\Delta_S$, where $\Delta_S=x-H_S$. The count giving $k_i$ now satisfies

$$
k_i-n(v_i-q_i)-1/2=nx-K-.25>n(x-c)>0.
$$

Since $\Delta_Y+\Delta_Z+\rho=q+\nu$ and each $\Delta_S>\nu/2$, we have $0\le q_i\le q+.75\nu$ and $q_1+q_2=q+1.5\nu+\rho$.

Suppose the row receives $F_j$ distinct assigned lengths, including all $j$ backward lengths. Each is below $2b_X/9$ by the long-case geometry. All later targets except possibly the next $nw_i-j$ on that arm are at radius at least $b_X/3$ from $X$, and hence farther than $2b_X/9$ from this observer. Thus at least $F_j-(nw_i-j)$ lengths are absent among later targets. Increasing the old later-tie count gives an additional lower bound

$$
F_j+j-nw_i-(j-k_i)_+ .
$$

Negative lower bounds are harmless. Summing the final penalty over the arm costs at most $n^2(q_i-\xi)_+^2/2$, by summing $(n(q_i-\xi)-h-1/2)_+$ over integers $h\ge0$ and using the midpoint bound for the integral of a convex function.

Take the last $ns_i$ rows in each exclusive arm. All $n^2s_1s_2$ cross chords between the suffixes are assigned to one of these rows. Adding both outside-list improvements and dividing by $n^2$ gives at least

$$
\sum_{i=1,2} s_i(2v_i-w_i-s_i+\nu)+s_1s_2-\tfrac12\sum_i(q_i-\xi)_+^2.
$$

Since $(q_i-\xi)_+^2\le q_i^2-2\xi q_i+\xi^2$, the total normalized penalty is at most

$$
(q+.75\nu)(q+1.5\nu+\rho)/2-\xi q+\xi^2.
$$

### Optimizing the suffixes

Set $h=u-w/2$, $a=v_1-v_2$, $e_i=w_i-v_i$, $b=e_1-e_2$, $d=a-b$. We have $2e\le2(w_{\max}-m)<m<u$. Write

$$
E_*=\frac{d^2-(d-3e_2)_+^2-(-d-3e_1)_+^2}{12}.
$$

Apart from the linear finite terms, the function to maximize for $0\le s_i\le v_i$ is

$$
s_1(v_1-e_1-s_1)+s_2(v_2-e_2-s_2)+s_1s_2 .
$$

Its unconstrained optimizer is $(h+d/6,h-d/6)$, of value $h^2+d^2/12$. Both lengths are nonnegative since $|d|\le u+e\le3(u-e)=6h$ by $2e\le u$. The upper constraints hold exactly when $-3e_1\le d\le3e_2$. If $d>3e_2$ take $s_2=v_2$, $s_1=(u-e_1)/2$ instead. The first partial derivative vanishes, the second is nonnegative and the value is $h^2+e_2 d/2-3e_2^2/4$. For $d<-3e_1$ interchange indices. This gives $h^2+E_*$ in all cases.

Round the two lengths independently to adjacent integer counts with the prescribed means. This preserves the expected mixed product and costs at most $\nu^2/4$ per variable from the square terms. The linear terms supply $\nu(s_1+s_2)$. In the unconstrained case the resulting extra gain is at least $2h\nu-\nu^2/2\ge h\nu-\nu^2/4$ since $h\ge m-w_{\max}/2>\nu/4$. In either boundary case one count is integral and the other length is at least $h$, again giving at least $h\nu-\nu^2/4$.

### The shared arc XY

Let $d_Y$ be the fraction near both $X,Y$ on $XY$. Let $b_Y'$ be the signed near-arm imbalance at $Y$, with $YX$ first. All vertices exclusive to $Y$ on that arm lie at distance less than half the altitude from $Y$, by the last paragraph of P §5.2. Use the level-one part of (3) with width equal to the near length of this arm and initial segment equal to its exclusive length. Its argument is

$$
y=(H_Y-\nu+b_Y')/4-d_Y
\ \ge\ (x-q+b_Y')/4-d_Y-3\nu/8
$$

by $\Delta_Y+\Delta_Z+\rho=q+\nu$ and $\Delta_Z>\nu/2$. This is a near-row contribution. The opposite-list contributions above are at outside observers, so both charges are available. With $N_Y=(x-q)/4-d_Y$ we have

$$
y_+^2+\nu y_+ +3(b_Y')^2/4
\ \ge\ (N_Y+b_Y'/4)_+^2+3(b_Y')^2/4-\nu^2/4
\ \ge\ \frac{12}{13}(N_Y)_+^2-\nu^2/4 .
$$

For the first step use $y_++\nu/2\ge(N_Y+b_Y'/4)_+$, and for the second complete the square.

Add (1) at $Y,Z$ with these gains. Each support uses its own bisector budget. Only the choice of assigned chords is shared. Use $D_*(x)>0$ and

$$
 F(\Delta_Y)+F(\Delta_Z)=F(q+\nu-\rho)-\Delta_Y\Delta_Z/2
 \le F(q+\nu-\rho)-\nu(q-\rho)/4.
$$

The last step follows by expanding $(\Delta_Y-\nu/2)(\Delta_Z-\nu/2)\ge0$. Thus

$$
\begin{aligned}
F(q+\nu-\rho)>{}&\nu(q-\rho)/4+[2G_0+(q+\nu-\rho)/4]\nu+h^2+E_*\\
 &+h\nu-\nu^2/2+\tfrac{12}{13}(N_Y)_+^2\\
 &-(q+.75\nu)(q+1.5\nu+\rho)/2+\xi q-\xi^2.
\end{aligned}
$$

Define $R'(u,w)=h^2-a_0q-3q^2/4+\xi q-\xi^2$. We claim

$$
R'(u,w)+E_*+\frac{12}{13}(N_Y)_+^2\le0. \tag{7}
$$

Use $F(q+\nu-\rho)-F(q)\le(a_0+q/2+\nu/4)\nu-a_0\rho$ and $h\ge m-w_{\max}/2+q$. To obtain (7) it suffices that

$$
2G_0+m-w_{\max}/2>a_0+.125 q+1.0625\nu,\qquad
 a_0>(q+.75\nu)/2+\nu/2 .
$$

Both follow at $q=w_{\max}-m$, $\nu=\epsilon$ in each range. The function $R'$ decreases in $w$ and in $u$ on $m\le u\le w\le w_{\max}$, since $2u>w$ and $4R'_u\le 4m-4c+2x+4\xi<0$. Also $R'(m,w_{\max})>0$.

### Two cuts on the exclusive block

At $X$ apply (4) to $s=u$ with $f_i=\ell_i$. From each exclusive observer these final near vertices on its own arm give distinct forward lengths absent from the outside targets. Their radii from $X$ are at least $b_X/3$, so each of these lengths exceeds $2b_X/9$, above all chords in the exclusive block. Label the arms so $\ell_1-\ell_2=-z\le0$. Both labelings were allowed in (7). Write

$$
V=A+Bu+(c-3u)e-e^2/4+(c-w/2)\ell-\ell^2/4 .
$$

Put $c_1=a+e_1$, $c_2=-a+e_2$, and

$$
\Phi(k_1,k_2)=k_1c_1+k_2c_2-k_1^2-k_2^2+k_1k_2 .
$$

Let $M$ be the maximum of $\Phi$ over the **entire** nonnegative quadrant. We claim

$$
0\ge V+J,\qquad J=-5az/2+(b-z)^2/4+5M. \tag{8}
$$

In fact the optimizer is $((e+c_1)/3,(2e-c_1)/3)$ for $-e\le c_1\le2e$, $(0,c_2/2)$ below this interval, and $(c_1/2,0)$ above. These follow from the two partial derivatives and strict concavity. The optimizer always has $k_i\le v_i$. In the interior formula $2(e+e_i)\le4e\le2u\le3u\pm a$ since $2(w_{\max}-m)\le m$. In either boundary formula use $e_i\le u$. Its coordinate sum is at most $w/2$, by $e\le u$ in the first formula and $|a|\le u$ otherwise.

Round the maximizer down in each coordinate to a multiple of $\nu$, losing $\delta_i\in[0,\nu)$. Each coordinate with nonzero loss has zero partial derivative. Including the linear penalty $-\nu(k_1+k_2)$ in (4), the loss relative to $M$ is

$$
\nu(k_1+k_2)+\sum_i(\delta_i^2-\nu\delta_i)-\delta_1\delta_2\le\nu w/2
$$

where the $k_i$ on the left are the unrounded maximizers. The term $(b(u,d)+5d)\nu$ from (4), with $d=P-u$, covers five times this loss because $b(u,d)+5d\ge b(m,0)>5w_{\max}/2+.04$. To see the constant part in (8), use $d=e+\ell$, $d_1-d_2=b-z$ and $v_1\ell_1+v_2\ell_2=(u\ell-az)/2$ in (4).

### Lower cutoff for the radius block

We claim $w>.211$. At any feasible point we have $V\le z^2$ by evaluating $\Phi$ at $(z/2,0)$ in the quadrant, which gives $J\ge-z^2+(3e_1+e)z/2+b^2/4$. Suppose $w\le.211$. Direct substitution gives

$$
 R'(.205,.211)>0,\qquad R'(.211,.211)>-.00035 .
$$

By monotonicity of $R'$ and (7) we have $u>.205$ and $N_Y<.02$, using $E_*\ge0$. This forces $\ell>.06$ since

$$
 N_Y\ge (x+m-.211)/4-(.211-.205)-\ell > .08-\ell .
$$

At fixed $\ell$, $V$ decreases in $w$ and increases in $u$, the latter derivative being $B-c+3u-5(w-u)/2>0$. Therefore

$$
 V-z^2 \ge V(.205,.211,\ell)-\ell^2>0
$$

where the last polynomial is concave and positive at $.06$ and $x-.205$. This contradicts (8).

### Strengthening (8)

For any $0\le h_2\le.04$ and $0\le\alpha\le1$, we can add the following quantity to $V+J$ in (8).

$$
\begin{aligned}
 A_{\rm tail}={}& e_1(v_1-\ell_1)+e_2(v_2-\ell_2)+e_1e_2\\
 &+4\alpha e_1(g-P/2+w_1-e_1/2)\\
 &+4h_2(g-w/2+e_2+z/2)-2h_2^2 .
\end{aligned}\tag{8a}
$$

Here $\alpha$ is a local weight. Use the chord assignment from P §3.1 on the full radius block. On each arm $i$ take the rows at indices $nv_i+j$ for $1\le j\le ne_i$. Each has $nv_i+j$ distinct backward lengths, and these are protected. Relative to the $n(e_i+\ell_i)-j$ lengths already counted at level one, the signed gain after summation and normalization is $e_i(v_i-\ell_i)+\nu e_i$. In addition, the $n^2e_1e_2$ chords between the two sets of rows are assigned to their endpoints with lengths distinct within each receiving row and disjoint from the backward lengths there. This proves the first line after dropping nonnegative terms. Using a new assignment here does not affect any count inside the exclusive block, because only chords between the two sets of additional rows are used for this extra contribution.

On arm 1, at index $k=nv_1+j$ in this range, both the right vertex at level two and its incoming edge supply at least $n(1-H_X)-2K+2k$, since the predecessor has at least $k-1$ backward protected lengths. Even on the first such edge the predecessor lies in the radius block. These edges and level-two terms were unused in (4). Summing and dividing by $n^2$ gives at least $4e_1(g-P/2+w_1-e_1/2)+\nu e_1$. Taking a fraction $\alpha$ of the first term is valid also when this term is negative, since we can always retain the original estimate instead.

On arm 2 use (4a) with $d_2=e_2+\ell_2$, giving $2(g-w/2+e_2+z/2-\nu/4)_+^2$. Its tangent at $h_2$ gives the last line in (8a) with a loss of $h_2\nu$. The spare $.04\nu$ in the rounding estimate for (8) covers this loss. Thus (8) is available both with and without the signed improvement.

## 5. Covering the long case

At $s=w$ inequality (5) implies

$$
L+b(w,\ell)\nu\le-z^2/4,\qquad
 L=A+Bw+(c-3w)\ell+\ell^2-5(3\ell-2w)_+^2/16.
$$

Use a closed rectangle $[w_0,W]\times[l,t]$ for $(w,\ell)$, starting with $[.211,w_{\max}]\times[0,x-.211]$. Discard if $w_0+l\ge x$ or $R'(W,W)>0$. Otherwise bisect the interval from $m$ to $W$ in millionths until the lower endpoint $u_b$ satisfies $R'(u_b,W)>0$ with the endpoints one millionth apart. A feasible $u$ exceeds $u_b$ by monotonicity of $R'$.

The expression $L$ increases in $w$ since $B>3(x-.211)$. Set $w=w_0$, minimize the unpenalized quadratic in $\ell$ at $(3w_0-c)/2$ clipped to $[l,t]$, and subtract $5(3t-2w_0)_+^2/16$. Add the correction

$$
\min(0,b(w_0,t))\,(x-w_0-l)/1.5
$$

because $\nu<(x-w-\ell)/1.5$ and $b(w,\ell)\ge b(w_0,t)$. Round this lower bound down to a multiple of $1/(16\cdot10^{12})$ to obtain $L_0$. If $L_0>0$ discard the rectangle. Otherwise $z\le Z$, where $Z$ is the lesser of $t$ and $2\sqrt{-L_0}$ rounded up to the next millionth.

### First test

The function $E_*$ of $d$ is convex, with linear continuations of the quadratic at both ends. Its tangent at $9e_2/8$ gives

$$
8E_*\ge\frac32 e_2(a-b)-\frac{27}{32}e_2^2.
$$

Use the same feasible maximum $M$ and $J$ as in (8), with the trial point $p=z/2-3e_2/10$, $s=(e-p)_+/2$ in $\Phi(p+s,s)$. These coordinates are nonnegative because $p\ge-.3e$. Substituting and using $e-p\ge e-z/2$ gives

$$
M\ge p(a+e_1)-p^2+(2e-z)_+^2/16.
$$

Put $\eta=320/673$ and $\sigma=805/2692$. The displayed tangent cancels $a$ exactly and gives

$$
\begin{aligned}
J+8E_* &\ge -z^2+2ez+e^2/4-4ee_2+\frac{673}{160}e_2^2+\frac5{16}(2e-z)_+^2\\
&=-(z-e)^2+\sigma e^2+\frac{673}{160}(e_2-\eta e)^2+\frac5{16}(2e-z)_+^2 .
\end{aligned}
$$

Recall $\ell_1=(\ell-z)/2$, $\ell_2=(\ell+z)/2$. The shared fraction $d_Y$ equals $e_i+\ell_i$ on the arm toward $Y$. Therefore

$$
N_Y\ge N-|e_2-\eta e|,\quad
N=\frac{x-u+m}{4}-\frac{\ell}{2}
-\max\{\eta e+z/2,(1-\eta)e-z/2\}.
$$

Since $160/673+13/96<3/8$, the square with coefficient $673/160$ and the term $(96/13)(N_Y)_+^2$ together give at least $(8/3)N_+^2$. Adding (8) and eight times (7) proves

$$
P+\frac83N_+^2\le0,\quad
P=V+8R'-(z-e)^2+\sigma e^2+\frac5{16}(2e-z)_+^2. \tag{9}
$$

Here $P$ denotes this polynomial expression locally. We reserve the earlier meaning of $P$ for the short cases.

First lower-bound $N$ at $u_b,W,t$ for fixed $z$. Indeed each of $\eta,1-\eta$ exceeds $1/4$, so $N$ increases in $u$ and decreases in $w,\ell$.

In $P$ increase $w$ to $W$. Its partial derivative in $w$ at fixed $u,\ell,z$ is

$$
c-3u-\ell/2-8h-(5/2-2\sigma)e+2z+\tfrac54(2e-z)_+.
$$

Put $T=c-3m-8(m-w_{\max}/2)$. For $z\ge2e$ this derivative is at most $T+3(x-.211)/2<0$, since $z\le\ell\le x-.211$. For $z\le2e$ it is at most $T+(1/2+2\sigma)(w_{\max}-m)<0$, again using $z\le\ell$. Next reduce $\ell$ to $l$, which decreases $V$ and leaves the other terms of $P$ unchanged. We use the constraint $z\le\ell$ before reducing $\ell$.

The $u$ derivative of $P$ is continuous and its second derivative away from the join satisfies

$$
P_{uu}\ge 15/2+2\sigma>8 .
$$

Consequently, at fixed $W,l,z$ and $u\ge u_b$, we have

$$
P(u)\ge P(u_b)+D_b(z)(u-u_b)+4(u-u_b)^2\ge P(u_b)-\min(0,D_b(z))^2/16
$$

where $D_b$ is the $u$ derivative at $u_b$. With $e_b=W-u_b$ the formula is

$$
D_b(z)= B-c+3u_b+8(u_b-e_b-a_0-3(u_b-m)/2+\xi)
 -(1/2+2\sigma)e_b-2z-\tfrac54(2e_b-z)_+ .
$$

Discard the positive $8R'(u_b,W)$ at the bisection point. Write $N_b(z)=N(u_b,W,t,z)$, in the order $u,w,\ell,z$. Then (9) requires $V(u_b,W,l)\le H(z)$, with

$$
H(z)=(z-e_b)^2-\sigma e_b^2-\tfrac5{16}(2e_b-z)_+^2
-\tfrac83 N_b(z)_+^2+\min(0,D_b(z))^2/16 .
$$

This $H$ is convex. The derivative correction is convex, since it is the square of the nonnegative convex function $(-D_b)_+$ times $1/16$. For the other terms, the two choices in the maximum defining $N_b$ give a maximum of two expressions in $H$. Each expression is continuously differentiable with piecewise quadratic coefficient at least $1-5/16-(8/3)/4=1/48$. Thus it suffices to check $V(u_b,W,l)>\max(H(0),H(Z))$ to discard a rectangle.

### Second test

On any rectangle left over we use (8) and (7) before the relaxation of their squares. For brevity set

$$
\theta=17/2,\quad \tau=12\theta/13,\quad y=a+e_1,\quad s=e_2,\quad r=y-2e .
$$

Thus $e_1=e-s$, $a=r+e+s$, $b=e-2s$ and $d=a-b=r+3s$. These local variables $r,s$ are used only for the new test.

Write $M(y)$ for the exact maximum of $\Phi$ above. Write $A_{\rm tail}$ for (8a). Combining (7) and the strengthened (8) gives

$$
V+\theta R'-\tfrac52az+5M(y)+(b-z)^2/4+\theta E_*+\tau(N_Y)_+^2+A_{\rm tail}\le0 . \tag{10}
$$

We can restrict to $y\ge-e$ when proving strict positivity of this expression. For $y<-e$, $M=(e-y)^2/4$ decreases with $y$, while $d<-3e_1$ gives derivative $-e_1/2$ for $E_*$. The $a$ term has derivative $-5z/2$, and $N_Y$ depends on the shared lengths, independently of $y$. The new term (8a) has derivative $(e_1-e_2)/2+2\alpha e_1\le 5e_1/2$, dominated by the contribution $-\theta e_1/2$ from $\theta E_*$. Hence replacing $y$ by $-e$ only lowers the expression. No realizability of the changed parameters is needed for testing positivity.

For $y\ge-e$, the exact formulae are

$$
M=\frac{(r+2e)^2}{4}+\frac{(-r)_+^2}{12},\qquad
 E_*=\frac{rs}{2}+\frac{3s^2}{4}+\frac{(-r)_+^2}{12}.
$$

Indeed $d-3e_2=r$ and $-d-3e_1=-r-3e\le0$. For $M$ substitute the optimizers from §4. After using the parameter bounds below we may relax $s$ to any real number and treat these polynomials on the two half-lines of $r$.

### Reducing to a box

Use a rectangle $[w_0,W]\times[l,t]$ in $(w,\ell)$, the upper bound $Z$ on $z$ and the lower bisection value $u_b$ from the rectangle construction. We also use $V\le z^2$ from the original (8), without the signed gain (8a). This follows directly by evaluating $\Phi$ at $(z/2,0)$ in the quadrant to get $J\ge-z^2+(3e_1+e)z/2+b^2/4$.

As $V$ increases in $\ell$ and decreases in $w$, we have $V(u,W,l)\le Z^2$. Its derivative in $u$ is $B-c+3u-5(W-u)/2$, positive and increasing. A tangent at $u_b$ therefore gives

$$
u\le u_b+\frac{Z^2-V(u_b,W,l)}{B-c+3u_b-5(W-u_b)/2}.
$$

Use $u_t$ equal to the smaller of $W$ and this bound rounded **up** to a millionth. Discard an empty interval.

For the two possible arms toward $Y$, replace $N_Y$ by its lower bound with $\ell=t$. These bounds are

$$
g_1+s,\quad g_1=(x-u+m)/4-e-(t-z)/2,\qquad
 g_2-s,\quad g_2=(x-u+m)/4-(t+z)/2.
$$

Choose $p$ from $\{0,.005,.010\}$ separately for each arm and rectangle, and use $(N_Y)_+^2\ge2p(g_i\pm s)-p^2$. In $V$ use $\ell=l$. For (8a), use $\ell=t$ because the coefficient of $\ell$ there is $-e/2-2\alpha e_1\le0$. Substitute $v_1=(w+r+s)/2$ and $v_2=(w-2e-r-s)/2$ to get the following lower bound.

$$
\begin{aligned}
 &e(w-t+z+r)/2+s(e/2-z-r)-2s^2\\
 &\qquad+2\alpha(e-s)(2g-t+e+r)+2h_2(1-2c-w+z+2s-h_2).
\end{aligned}
$$

Use $\alpha\in\{0,1/2,1\}$ and $h_2\in\{0,.01,.02,.03,.04\}$. These lower bounds apply at the original parameters before extending $s$ to the real line. Put $k=1/2+2\alpha$.

The resulting polynomial at fixed $u,z,r,s$ is quadratic in $w$ with leading coefficient $5+k+\theta/4$. Its value on $[w_0,W]$ is bounded below by the smaller endpoint value minus

$$
\mathcal C=(5+k+\theta/4)(W-w_0)^2/4 .
$$

This follows by subtracting the quadratic from its linear interpolant. It suffices to prove both endpoint values exceed $\mathcal C$ for all $u\in[u_b,u_t]$ and $0\le z\le Z$. The polynomial extension to the endpoints need not respect $w\ge u$ or the earlier bounds on $r,s$.

### Eliminating the remaining variables

At each endpoint $w$ put $e=w-u$, $T=3\theta/4-1$, $\theta_1=\theta-2-4\alpha$ and use the upper sign for arm one in

$$
\begin{aligned}
B_0&=2\alpha(2g-t+e),\\
b_s&=-(e+5z)/2\pm2\tau p+4h_2-B_0,\\
b_r&=(5+k)e-\tfrac52z-\frac{\theta_1 b_s}{4T}.
\end{aligned}
$$

The terms containing $s$ are $Ts^2+(b_s+\theta_1 r/2)s$. After minimizing them over $s$, the lower bound is

$$
f(u,z)+b_r r+P_{\pm}r^2,
$$

where the subscript of $P$ refers to the sign of $r$, independently of the arm. In detail

$$
\begin{aligned}
 f(u,z)&= V(u,w,l)+\theta R'(u,w)-\tfrac52ez+5e^2+(e-z)^2/4\\
 &\qquad+e(w-t+z)/2+e B_0+2h_2(1-2c-w+z-h_2)\\
 &\qquad+\tau(2pg_i-p^2)-b_s^2/(4T),\\
 P_+&=5/4-\theta_1^2/(16T),\qquad P_-=P_++(\theta+5)/12 .
\end{aligned}
$$

The coefficients of $u^2,z^2,ur,zr$ respectively are

$$
U=8+\theta/4+2\alpha-k^2/(4T),\quad Z_2=1/4-25/(16T),\quad
 j_u=-5-k-\theta_1 k/(4T),\quad j_z=-5/2+5\theta_1/(8T).
$$

They satisfy

$$
P_->P_+>0,\quad 4UP_+<j_u^2<4UP_-,\quad 4Z_2P_-<j_z^2.
$$

* For $r\le0$, minimize over unrestricted $r$ with coefficient $P_-$. The result $f-b_r^2/(4P_-)$ is concave in $z$ at fixed $u$. It suffices to use $z=0,Z$. At each such endpoint the result is a convex quadratic in $u$, minimized at the stationary point clipped to $[u_b,u_t]$.
* For $r\ge0$, a minimum exists by compactness in $u,z$ and the positive coefficient $P_+$. The case $r=0$ was already covered in the previous test. At a minimum with $r>0$, an interior value of $u$ is impossible, since the quadratic in $(u,r)$ has a negative direction by $4UP_+<j_u^2$. The same applies to $(z,r)$ since $4Z_2P_+<j_z^2$. Hence only the four corners in $u,z$ remain. At each use $f-\min(0,b_r)^2/(4P_+)$.

The checker scales lengths by $10^6$ and the quadratic values by $10^{12}$. It computes the stationary point using the central difference of a quadratic and checks the leading coefficient by its second difference. The same pair of tangent parameters is used for every corner in each arm test, with one common $\alpha$ for both arms of a rectangle.

If neither test discards the rectangle, subdivide along a coordinate at an interior integer number of millionths, retaining the dividing line on both sides. The checker finishes with 370 rectangles. Of these, 31 have positive corrected $L_0$, six fail the first necessary inequality and the remaining 333 fail the second. This excludes Case 1.

## 6. When the Y end is short

Return to $P=H_X-\nu$. Write $H=H_Y$, $b$ for its signed near-arm difference ($YX$ minus $YZ$), and $H_0=1-x-w_{\max}$. Coverage gives $H>H_0-\nu/2$. Using $G_0\ge a_0/2$ and the fact that $D_*$ is increasing up to $x$, we obtain

$$
D_*(H)+\nu[G_0+(x-H)/4]
 \ge D_*(H+\nu/2)+\nu^2/16>D_*(H_0).
$$

If $|b|\ge1-2c'=1-2c-\nu/2$, the imbalance terms of (1) give at least

$$
3(1-2c)^2/4+(1-2c)\nu/4-5\nu^2/16\ge3(1-2c)^2/4.
$$

As $D_*(H_0)+3(1-2c)^2/4>0$, this is impossible. Thus the coefficient upgrades to $5/4$, and $D_*(H_0)+5(.121)^2/4>0$ gives $|b|<.121$. If $H>.41$ we even have $|b|<.05$ by $D_*(.41)>-5(.05)^2/4$.

### The preliminary lower bound on u

Put $u'=\max(u,u_0)$. The initial exclusive vertices on $YZ$ lie within half the altitude from $Y$. The near fraction on this arm is $(H-\nu-b)/2$, and at most $\rho\le u+H+x-1+\nu/2$ of it is shared with $Z$. Use (3) with $w=t$ equal to this near fraction and $v$ equal to its exclusive part. Its arguments $V,J$ are at least $R-.75\nu,S-.75\nu$, respectively, where

$$
R=1-x-u'-3H/4-b/4,\qquad S=1-x-u'+g-H-b/2 .
$$

In fact $R>0$ using $u'<w_{\max}$ and either $H\le.41, |b|<.121$ or $H>.41, |b|<.05$. We have $R\le 1-x-u_0+.03025-3H/4$.

By (3) and the square estimate after it, the loss in obtaining $R^2$, **after subtracting** the available $(x-H)\nu/4$ from (1), is at most $\nu J_0'$ with

$$
J_0'=(1-x-u_0+.03025)/2-x/4-(H_0-\epsilon/2)/8+3\epsilon/16.
$$

The part $2f(W)$ of (3) with $p=.035$ pays $2T(\min(R,S),p)$ up to a loss of at most $p\nu+\nu^2/2$. In all three parameter ranges $G_0>J_0'+.035+\epsilon/2$. If $u\le u_0$, this forces

$$
0\ge D_*(H)+5b^2/4+R^2+2T(\min(R,S),.035)
$$

with $u'=u_0$. For either choice of minimum, the quadratic part is $5(H+3b/5)^2/16+6b^2/5$. Completing squares gives a positive minimum in both branches. Thus $u>u_0$.

### Case 2. Both ends are short

Let $H_*$ be the larger near fraction at $Y,Z$, and orient its near-arm imbalance $b_*$ with the shared arm second. Then $H_*\ge(1-w_{\max}-\nu)/2>.353$. Since $D_*(.353)+3(1-2c-\epsilon/2)^2/4>0$, (1) gives $|b_*|<1-2c'$, so the imbalance coefficient is $5/4$.

Here $\rho\le w_{\max}+2H_*-1+\nu$. On the shared arm, the two arguments in (3) are therefore at least $R-1.25\nu,S-1.25\nu$, where

$$
R=1-w_{\max}-7H_*/4-b_*/4,\qquad
 S=1-w_{\max}+g-2H_*-b_*/2 .
$$

Use $p=.036$. On $[.353,.39]$ take $q=.015$, and on $[.39,x-\nu/2]$ take $q=.011$. The intervals overlap at their common endpoint and $x-\nu/2>.39$. The tangent bounds cost at most $.75(2p+4q)\nu+3\nu^2/4$. Minimizing the resulting bound in $b_*$, it suffices to check positivity of

$$
D_*(H_*)+T(R_0,p)+2T(U_0,q)-(p/2+iq)^2/5+\nu(G_0-.75(2p+4q)-3\nu/4),
$$

where $R_0=1-w_{\max}-7H_*/4$, $S_0=1-w_{\max}+g-2H_*$ and $(U_0,i)$ is either $(R_0,1)$ or $(S_0,2)$. This is concave in $H_*$, and at $H_*=.353,.39$ and $H_*=x-\nu/2$ it is concave in $\nu$. The checker verifies the endpoints $0,\epsilon$ for each range, giving a contradiction.

### Case 3. Only Z is long

Write $a=t_1-t_2$, $j_i=t_i-v_i$, $j=P-u=j_1+j_2$, $r=j_1-j_2$. In particular $v_1=(u+a-r)/2$ and $v_2=(u-a+r)/2$. For the exclusive block $s=u$ in (5), we now recover the entire cut loss. Since $H_X>u>.2275$, (4a) on the arm with larger $j_i$ gives at least

$$
 \tfrac12 (|r|-u+2g-\nu/2)_+^2 .
$$

The sum of the two loss factors is at most $j-u+|r|/2$ when the loss is positive, giving $5J\le(5/16)(|r|-2(u-j))_+^2$. As $3u_0+2g>2x$ and $j=P-u<x-u-1.5\nu$, we have $2(u-j)>u-2g+\nu/2$. Thus (4a) covers $5J$ in full. Applying (5) with $b(u,j)\ge b(u_0,x-u_0)>-.041$ therefore gives

$$
C=A+Bu+(c-3u)j+j^2+r^2/4\le.041\nu .\tag{11}
$$

Use the following quantities, with $z=u+H+x-1$.

$$
\begin{aligned}
R_1&=(H-b)/4-z, & R_2&=g-b/2-z,\\
Q_1&=(H+b)/4-j_1, & Q_2&=g+b/2-j_1,\\
I_1&=(v_2-j_2)/2, & I_2&=1-H-c-v_1-j_2,\\
V_1&=(v_1+u-.243633)/2, & V_2&=g+a/2+u-.243633,\\
D_1&=(P-a)/4-j_2, & D_2&=g-a/2-j_2.
\end{aligned}
$$

Write $R_*,Q_*,I_*,D_{\min}$ for the respective minima within each of those four pairs, and put $V_*=\min\{V_2,.59V_1+.41V_2,1.41V_1\}$. The notation $D_{\min}$ distinguishes the arm minimum from the polynomial $D_*$.

At $X$ consider the first $nv_1$ rows on $XY$. Their backward lengths are below $b_X/8$, hence shorter than all lengths to targets of radius at least $b_X/3$. In addition to the original forward count, the $i$th row thus admits the alternative lower bound $i+n(t_1-w_1)$ on distinct protected lengths. Apply (2) with $t=t_1,v=v_1,w=w_1$. Since $w_1-v_1\le w-u<.243633-u$, its arguments are at least $V_1,V_2-\nu/4$. On $XZ$ the first $nv_2$ rows have all backward lengths protected since their radii are less than $b_X/4$. Apply (2) with $w=t=t_2$ to get at least $D_1,D_2-\nu/4$.
Use the piecewise integral estimate of §2 on $XY$. Each linear form defining $W_{\rm lin}$ is nondecreasing in both arguments and its $J$ coefficient is at most one. Thus $W_{\rm lin}\ge(V_*-\nu/4)_+$. Define

$$
 X_0=D_*(P)+3a^2/4+T(V_1,k)+2T(V_*,l)+T(D_1,d)+2T(D_{\min},e).
$$

Here $k,l,d,e$ are nonnegative parameters from the table below. The first arguments have no loss. The two double tangents cost at most $(l+e)\nu$. As $H_X=P+\nu$ and $D_*'\ge a_0$ on $[P,H_X]$, (1) gives

$$
X_0\le -X_g\nu,\qquad X_g=a_0+G_0-.061-.045>0 .
$$

At $Y$ the arguments on $YZ$ are at least $R_1-.75\nu,R_2-.75\nu$ as shown above. On $YX$ the initial exclusive fraction is the arm fraction less $j_1$, and these vertices are within half the altitude from $Y$. Applying (3) with $w=t$ gives arguments at least $Q_1-\nu/4,Q_2-\nu/4$.

We also add outside ties to this same count at $Y$. As in Case 1, use observers along $XZ$ in the outside list. At the $i$th exclusive observer after $X$, all its $i$ backward distances are shorter than all distances to targets outside the near set of $X$. There are only $nt_2-i$ later targets in that near set. Thus the improvement over $(k'-i)_+$, where $k'=n(1-H)-K-nv_1-1$, is at least

$$
\big(\min(2i-nt_2,\ i+k'-nt_2)\big)_+
\ge (i-\max(nt_2/2,nt_2-k'))_+.
$$

Summing for $1\le i\le nv_2$ and comparing with the integral gives after normalization at least $\frac12(I_*-.75\nu)_+^2$.

This last loss uses $K/n<c-\nu/4$ in the expression for $k'$. Put

$$
Y_0=D_*(H)+5b^2/4+R_1^2+2T(R_*,p)+T(Q_1,q)+2T(Q_*,t)+T(I_*,s)/2 .
$$

For $YZ$ the preliminary estimate for $R^2$ applies with $u'=u$, using up the $(x-H)\nu/4$ term of (1). The double tangent costs at most $p\nu+\nu^2/2$. For $YX$ use $f(V)\ge T(Q_1,q)-\nu^2/16$ and allow a loss $t\nu$ for the double tangent. The outside gain costs at most $.75s\nu$ in replacing it by its tangent. Thus by (1),

$$
Y_0\le\nu(Y_l-G_0),\qquad
 Y_l=J_0'+.0409+\epsilon/2+\epsilon/16+.02+.75(.048).
$$

The checker verifies $p\le.0409,t\le.02,s\le.048,l\le.061,e\le.045$ and $0<\lambda<4,\mu>5,\lambda/\mu\ge.32$ for all six rows. In each range $G_0+.32X_g>Y_l+.041/5$, so

$$
C+\lambda X_0+\mu Y_0\le\nu(.041-\lambda X_g+\mu(Y_l-G_0))<0 .
$$

The following table gives $(\lambda,\mu,p,q,t,s,k,l,d,e)$ after division by $10000$. Use the first applicable row. In the event of a tie, fix a choice for each minimum and then select its corresponding row. The 64 bit patterns used in the checker represent $2^4\cdot3=48$ choices. The bit distinguishing the last two options for $V_*$ is immaterial when $V_*=V_2$ is selected.

| Selected branch | Numerators in the order above |
| --- | --- |
| $V_*=V_2$ | $(25642,65211,386,219,152,184,405,588,508,329)$ |
| $I_*=I_2$ | $(21695,59020,313,202,114,360,509,531,377,233)$ |
| $D_{\min}=D_1$ | $(29584,79474,399,204,130,428,513,535,464,449)$ |
| $Q_*=Q_1$ | $(26603,62524,408,139,150,462,499,510,454,343)$ |
| $V_*=1.41V_1$ | $(29970,82776,371,111,107,480,456,610,445,396)$ |
| $V_*=.59V_1+.41V_2$ | $(29342,71683,378,179,138,437,458,583,415,335)$ |

For each of the 64 bit patterns and fixed $u$, the homogeneous quadratic part in the five remaining variables is

$$
\mu[5(H+3b/5)^2/16+6b^2/5]+(1-\lambda/4)P^2+3\lambda a^2/4+r^2/4 .
$$

Completing squares gives the unrestricted minimum, a quadratic in $u$. The checker verifies its concavity by the midpoint test and checks that both endpoint minima on $[u_0,w_{\max}]$ exceed $1/10000$ in every branch. This contradicts the negative weighted combination and finishes the proof.

## 7. Verification scope

Run `python3 -B checkPiecewise.py` in this directory with Python 3.9 or newer and assertions enabled. This computation uses exact integers and fractions, tests polynomial expansions on determining grids, covers the long-case domain and verifies the quadratic minima. It does not sample polygons or approximate the roots using floating point.

The [discrete arm proof](Arm.lean) establishes the underlying integer comparison for (3) from the row counts. The other Lean files in the directory cover selected results, some at earlier constants. The entire theorem stated here has not been formally verified. The reductions from planar geometry and the analytic justifications for the checker require mathematical review.
