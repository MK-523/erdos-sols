# A proposed 831/2000 bound for Erdős problem 982

This is a proposed extension of Doruk Yüksel's argument. References P(·) denote inequalities in [his 0.4141 paper](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), and we also use its chord assignment in §3.1. We use the reductions in his §§1–3, a radius observation from §5.2, the [elementary base bound](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/BASE.md), and elementary triangle geometry. The comparison is with his [version 1.4 bound of 0.41525](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/paper41525.tex). The proof below uses separate arithmetic checks and has not been formalized or externally refereed.

**Claim.** Every strictly convex planar polygon of order $n\ge3$ has a vertex determining at least $\lceil .41550 n-1/2\rceil$ distinct distances. All decimals are exact.

The gain comes from using some of the same short chords in two different counts. At the largest angle they supply lengths distinct in each row. From the viewpoint of the other two contacts, their receiving endpoints also have fewer distances available for later targets. Keeping the two deficits coupled in (6) reduces a quadratic error. Relative to [the 0.4154 note](Uniform4154.md), this proof also keeps the extra term $E$ for unequal arms and uses it in (8). A separate argument treats short radii on the common arc.

## Starting inequalities

Set $c=.41550$, $x=.417037$, $m=1-2x$, $g=1/2-c$, $\nu=1/n$, $A=c^2-2c+1/2$, $B=2-3c$, and

$$
D(s)=(1-c-s/2)^2+4g^2-(1-s)^2/2,\qquad F(q)=(c-x/2)q+q^2/4.
$$

Suppose the maximum $K<cn-1/2$. The base $K\ge 2n/5$ for $n\ge4$ and integrality, including $n=33,34$, reduce to $n\ge35$. A triangle is immediate.

As in P §1, take the acute contact triangle of the smallest enclosing circle, with angles $X\ge Y\ge Z$ (the antipodal case is immediate). Each of its three arcs has monotone distances from each vertex along the arc in either fixed direction. At each contact $S$ the vertices at distance less than its triangle altitude $b_S$ are called near, all others outside. Write $H_S$ for the near fraction, including $S$. Each vertex is near one or two supports, and exclusive means near just one. Each near and exclusive set consists of two initial arm segments and their common support. Counts of vertices are usually divided by $n$. Row indices and individual numbers of distances are integers.

For $H=H_S>1/5$, with $a$ the signed difference between the two near arm fractions, P(4) gives

$$
0\ge D(H)+(1-H)\nu/2+3a^2/4.\tag{1}
$$

The last coefficient upgrades to $5/4$ when $|a|\le 1-2c$. Since $H<2c$, $D$ increases here and $D(x)>0$. Thus $H<x$ and $F(x-H)=D(x)-D(H)>(1-H)\nu/2$, implying $x-H>\nu$. The same bound $H<x-\nu$ holds immediately for $H\le1/5$.

Here are the conventions for adding gains to the right of (1). Each outside pair has just one bisector intersection on its boundary path containing the near block. The basic count P §2 charges ties in near rows, strict order reversals between consecutive near rows, and ties among later or earlier targets at each outside observer. The final type uses $(b-i-K)_+$ later ties if $b=n(1-H)$ and $i$ is the outside list index starting at 1. Extra ties of this type add directly after division by $n^2$.

For a near arm of normalized length $t$ excluding the support, let the $i$th row have at least $n(t-i/n)$ distinct lengths absent from outside targets, as in P(2). Suppose that in the first $nv$ rows the count is also at least $n(t-w+i/n)$, where $0\le v\le w\le t$. Then we may add

$$
(V_+)^2+2\min(V,J)_+^2,\quad V=v-w/2,\quad J=(1-H)/2-K/n+t+v-w .\tag{2}
$$

Here $r_+=\max(0,r)$. This extends P(5). In the integral proof use $M(s)=t-s$ with its value upgraded to $\max(t-s,t-w+s)$ for $0\le s\le v$. For the first level the sum of gains dominates the integral of $(2s-w)_+$, giving $V_+^2$. At level two the improved right endpoint and the adjacent open edge dominate the trapezoid integral as in P(5), since locally the slope of $M$ is at least $-1$ and we can ignore the upgrade at $v$ in the next interval. Writing $I=(1-H)/2-K/n+t-w/2$, for $V>0$ the second gain is $2[(I+V)_+^2+(I-V)_+^2-2I_+^2]\ge 2\min(V,J)_+^2$. The case $V\le0$ is immediate. Both arms may contribute.

## A convenient block estimate at X

Write $u$ for the fraction exclusive to $X$ **excluding** $X$, and $w$ for the fraction within radius $b_X/3$ **excluding** $X$ (strict inequality). The arms numbered 1 and 2 lead to $Y$ and $Z$. Use subscripts for the corresponding fractions, so $u=v_1+v_2$, $w=w_1+w_2$. Let $t_i$ be the near arm fractions at $X$, and $P=t_1+t_2=H_X-\nu$. The exclusive block lies inside the radius block by P §3.1 or the geometry below. Coverage gives

$$
u+\nu=1-H_Y-H_Z+\rho,\qquad \rho=\text{fraction near both Y and Z}.
$$

Hence $u>m+\nu$.

For any initial subblock in the radius block, write $s_1,s_2$ for its arms, $s=s_1+s_2$, $d_i=t_i-s_i$, $d=d_1+d_2$ and $r=d_1-d_2$. Chords assigned by P §3.1 give distinct lengths at their receiving ends, absent from outside targets. Same-arm chords go to the end farther from $X$, cross-arm chords to one end, and the support has no assigned chords. Suppose further that each noncentral row on arm $i$ of the block has $nf_i$ additional lengths absent from the outside and distinct from each other and all assigned lengths there.

Substitute $S=s+\nu$ in P(9), using P(6) with cuts $k_1,k_2$ in normalized units. We get

$$
0\ge A+Bs+(c-3s)d-d^2/4+r^2/4+(B+4s-1/2)\nu+9\nu^2/4+5G,\tag{3}
$$

where for $0\le k_i\le s_i$, $nk_i$ integral,

$$
G=s_1 f_1+s_2 f_2+k_1(t_1-f_1-s_2-k_1-\nu)+k_2(t_2-f_2-s_1-k_2-\nu)+k_1k_2.
$$

This follows by using just forward distances in the first $nk_i$ rows in each arm and estimating the lost assignments.

If $s\ge .211$, then $d\le x-s<s$. Apply P(7) with $f_i=0$, giving $G\ge d^2/4-d\nu-J$. For clarity, the cut before truncation is $k=\nu\lfloor (nd-1)_+/2\rfloor$. If arm 1 is shortened the positive part of the loss is $J=(k-s_1)(d_1-s_2-\nu)_+$, and likewise in the other direction. At most one is shortened. When the loss is positive the sum of its factors is at most $d-s+|r|/2$, so $J\le (3d-2s)_+^2/16$ using $|r|\le d$. Also, when $5d\le4s$ the sum of the factors is at most $|r|/4$, so $J\le r^2/64$ in that range. As $B+4s-1/2-5d>0$, (3) implies

$$
0\ge A+Bs+(c-3s)d+d^2+r^2/4-5J,\quad
J\le(3d-2s)_+^2/16.\tag{4}
$$

In particular $w<.24241$. Otherwise use (4) with $s=w$. Since $5d<5(x-.24241)<4s$, the last two terms have nonnegative sum. For fixed $P=s+d<x$, its first four terms have derivative $2-4c+8s-5P>0$ at $s\ge.24241$ and their minimum at $s=.24241$ over unrestricted $d$ is $A+.24241B-(.72723-c)^2/4>0$.

## Geometry of the three cases

For a vertex exclusive to $S$ on arm $SR$ and $T$ the third support, scale $|SR|=1$. Its radius $r$ from $S$ in units of $b_S$ satisfies

$$
r^2+2r\sin S\cos T/\sin R\le\cos^2 S/\sin^2 R .\tag{5}
$$

Indeed its distance from $R$ is at least $\sin S$ and its angle subtending $SR$ at least $\pi-T$. Put $\alpha=\sin Y\cos X/\sin Z$ and $\beta=\sin Z\cos X/\sin Y$. Then $0<\beta\le\alpha\le1/2$, $\cos^2X=\alpha\beta$. At $X$ on $XY$, (5) becomes

$$
r^2+2r(1-\beta)\le \beta(\alpha+\beta-2\alpha\beta)/(1-\alpha\beta)
$$

and on $XZ$ swap $\alpha,\beta$. Each right hand side increases with both parameters, giving at most $1/3$, so $r<1/3$.

Call the $Y$ end long if some vertex exclusive to $Y$ on $YZ$ has radius at least $b_Y/2$, and similarly for $Z$. If $Y$ is long then (5) implies

$$
1/4+\alpha\le (1-\alpha)^2/(1-\alpha\beta)\le (1-\alpha)/(1+\alpha)
$$

so $\alpha<.30$. The preceding $X$ estimates imply $r<1/9$ on both arms. If $Z$ is long then

$$
1/4+\beta\le(1-\beta)^2/(1-\alpha\beta)\le (1-\beta)^2/(1-\beta/2),
$$

so $\beta<5/16$. Substituting $\alpha=1/2$, $\beta=5/16$ in the $X$ estimates gives $r<1/8$ on $XY$, $r<1/4$ on $XZ$. Finally the $Y$-exclusive vertices on $YX$ always have radius less than $b_Y/2$ by P §5.2 (the final estimate there does not require a long end).

## Case 1. The Y end is long

Put $q=u-m$, $e=w-u$, $\ell_i=t_i-w_i$, $\ell=\ell_1+\ell_2$, $r=\ell_1-\ell_2$. Let $\Delta_S=x-H_S$. We have $\Delta_Y+\Delta_Z+\rho=q+\nu$ and $0<q<.24241-m$. In particular $H_Y,H_Z>1/5$.

### Charging opposite outside lists

Use the chord assignment on the exclusive block at $X$. On arm $i$ consider the $j$th exclusive vertex as an outside observer for the support on the **other** arm. For instance on $XZ$ the support is $Y$, and its outside list starts on $YX$, runs through $X$ then through $Z$. Exactly $nv_1$ vertices precede $X$, and the observer has index $nv_1+1+j$. Write $S$ for the other support and $i'$ for the other arm. Define

$$
k_i=n(1-H_S)-K-nv_{i'}-1.
$$

The original number of later-target ties charged at this observer is $(k_i-j)_+$. Define $q_i=q+\nu-\Delta_S$. By the relation among the two deltas and $\rho$, we have $0\le q_i\le q$ and $q_1+q_2=q+\nu+\rho$. Since $x>c$,

$$
k_i> n(v_i-q_i)+1/2 .
$$

Suppose the row receives $F_j$ distinct assigned lengths, including all $j$ backward lengths. Each is below $2b_X/9$ by the long-case geometry. All later targets except possibly the next $nw_i-j$ on that arm are at radius at least $b_X/3$ from $X$, and hence farther than $2b_X/9$ from this observer. Thus at least $F_j-(nw_i-j)$ lengths are absent among later targets. Increasing the old later-tie count gives an additional lower bound

$$
F_j+j-nw_i-(j-k_i)_+ .
$$

Negative lower bounds are harmless. Summing the final penalty over the arm costs at most $n^2q_i^2/2$, by summing $(nq_i-h-1/2)_+$ over integers $h\ge0$ and using the midpoint bound for the integral of a convex function.

Take the last $ns_i$ rows in each exclusive arm. All $n^2s_1s_2$ cross chords between the suffixes are assigned to one of these rows. Adding both outside-list improvements and dividing by $n^2$ gives at least

$$
\sum_{i=1,2} s_i(2v_i-w_i-s_i+\nu)+s_1s_2-q(q+\nu+\rho)/2.
$$

We can use real $s_i\in[0,v_i]$ if we drop the $+\nu$ terms. Indeed round $ns_i$ independently to neighboring integers with unchanged expectation. The variance of each rounded integer is at most $ns_i$, so the $\nu s_i$ term covers the decrease in the expectation of the negative square. Independence preserves the mixed product.

Set $h=(u-e)/2>0$ since $w<.24241$ and $u>m$, and put $e_i=w_i-v_i$, $a=v_1-v_2$. Before the penalty, the suffix expression is at least

$$
h^2+E,\qquad E=\max(0,e_2(a/2-e_1/2-e_2/4)).
$$

To see the baseline $h^2$, take $s_1=s_2=h$ if both $v_i\ge h$. Otherwise suppose $v_2<h$ (interchanging labels if necessary here only). Take $s_2=v_2$, $s_1=(u-e_1)/2\le v_1$. The expression is $s_1^2-e_2v_2\ge h^2$ as $s_1=h+e_2/2$. To see the improvement when $E>0$, use the same $s_1,s_2$ in the original labeling. This is feasible since $a>0$ and gives exactly $h^2+E$.

Add (1) at $Y$ and $Z$, retaining these gains. Each separate budget is valid, and the only coupling uses the actual cross chords. Since $F(\Delta_Y)+F(\Delta_Z)\le F(q+\nu-\rho)$,

$$
F(q+\nu-\rho)>(1-x)\nu+h^2+E-q(q+\nu+\rho)/2.
$$

Here $F(q+\nu-\rho)-F(q)\le(c-x/2+q/2+\nu/4)\nu-(c-x/2)\rho$. Because $1-x>c-x/2+q+\nu/4$ and $c-x/2>q/2$, the finite terms may be dropped. We obtain

$$
R(u,w):=(2u-w)^2/4-(c-x/2)(u-m)-3(u-m)^2/4\le-E.\tag{6}
$$

This forces $w>.211$. Otherwise $m<u\le w\le .211$ and the difference $R(u,w)$ decreases in $u$ and in $w$ on that triangle, yet is positive at $u=w=.211$.

### Constraints from the two blocks at X

Applying (4) with $s=w$ gives

$$
L=A+Bw+(c-3w)\ell+\ell^2-5(3\ell-2w)_+^2/16\le-r^2/4.
\tag{7}
$$

In (3) use $s=u$ and $f_i=\ell_i$. Indeed, from each exclusive observer these last near vertices on its arm give distinct forward lengths absent from the outside targets and longer than all chords of the exclusive block.

For what follows interchange arm names if necessary so $r=-z\le0$. Use (6) with the resulting labeling, keeping $a=v_1-v_2$, and put $b=e_1-e_2$. Then $s_1 f_1+s_2 f_2=(u\ell-az)/2$. Cut only on arm 1 with $k_1=\nu\lfloor(a+e_1)_+/(2\nu)\rfloor$. This is at most $v_1$ since $e_1<u$. Put $h'=(a+e_1)_+$. The gain from the cut is at least $(h')^2/4-h'\nu/2$, since in integer units $\lfloor N/2\rfloor(N-1-\lfloor N/2\rfloor)\ge N^2/4-N/2$. Its linear loss multiplied by 5 is absorbed by $B+4u-1/2>5w/2$. Consequently (3) implies

$$
\begin{aligned}
V&=A+Bu+(c-3u)(w-u)-(w-u)^2/4+(c-w/2)\ell-\ell^2/4,\\
0&\ge V+J_0,\qquad J_0=-5az/2+5(h')^2/4+(b-z)^2/4.
\end{aligned}
$$

We claim that

$$
V\le z^2,\qquad V+3R(u,w)\le(z-e)^2+\frac{5}{28}e^2.\tag{8}
$$

If $a+e_1<0$, then $J_0\ge0$, so both are immediate. Otherwise complete a square to get

$$
J_0=-z^2+(3e_1+e)z/2+b^2/4+5(a+e_1-z)^2/4.
$$

This proves the first bound. For the second, add $3E\ge 3e_2(a/2-e_1/2-e_2/4)$ to this expression, and minimize the resulting quadratic over $a$. The lower bound is

$$
J_0+3E\ge-z^2+2ez+e_1^2/4-7e_1e_2/2-19e_2^2/20\ge -(z-e)^2-\frac{5}{28}e^2,
$$

since the quadratic in $e_1,e_2$ has minimum $-33e^2/28$ for fixed $e$ at $e_1=2e/7$. This proves (8) by (6). Indeed $V+3R\le -J_0-3E$.

### Exact exclusion of the long case

The [checker](check4155.py) covers the closed rectangle $[.211,.24241]\times[0,x-.211]$ in $(w,\ell)$, retaining only $w+\ell<x$. Each split is at an integer number of millionths, with the splitting line included on both sides. We give the tests on $[w_0,W]\times[l,t]$.

Since $2u>w$, $R$ decreases in $w$. At $W$ it decreases in $u$ on $[m,W]$ since $4 R_u=2u-4W+6m-4c+2x\le4m-4c+2x<0$. Discard the rectangle if $R(W,W)>0$. Otherwise use integer bisection to obtain $u_0$ with $R(u_0,W)>0$, so a feasible $u$ must exceed $u_0$. This is possible since $R(m,W)>0$.

At fixed $\ell,z$, both $V$ and $P_0=V+3R-(z-e)^2-5e^2/28$ increase in $u$ and decrease in $w$. Indeed, writing $e=w-u$,

$$
\begin{aligned}
V_u&=B-c+3u-5e/2, &V_w&=c-3u-e/2-\ell/2,\\
(P_0)_u&=B-c+3u/2-22e/7-3(c-x/2)+9m/2-2z,\\
(P_0)_w&=c-9u/2-19e/14+2z-\ell/2 .
\end{aligned}
$$

The signs follow from $m\le u$, $0\le e\le .2425-m$ and $0\le z\le\ell\le x-.211$. We may therefore increase $w$ to $W$, then decrease $u$ to $u_0$. Dropping the positive $3R(u_0,W)$ and using that $V$ increases in $\ell$ gives, with $e_0=W-u_0$,

$$
V_0=V(u_0,W,l)\le \min\{z^2,(z-e_0)^2+5e_0^2/28\}.
$$

Also $L$ increases in $w$ since $B>3(x-.211)$. To obtain a lower bound $L_0$ substitute $w_0$, minimize the unpenalized quadratic in $\ell$ at $(3w_0-c)/2$ clipped to $[l,t]$, and subtract $5(3t-2w_0)_+^2/16$. We require $L_0\le -z^2/4$.

* If $z\le e_0$, then $V_0\le (33/56)^2 e_0^2$ by splitting at $z=33e_0/56$.
* If $z\ge e_0$, we need $t\ge e_0$, $T_0=V_0-5e_0^2/28\le(t-e_0)^2$ and $T_0t^2\le z^2(t-e_0)^2\le -4L_0(t-e_0)^2$. The middle comparison uses $t(z-e_0)\le z(t-e_0)$.

With $N=10^6$, the integer variables `V`, `L`, `T` in the checker represent $4N^2 V_0$, $16N^2 L_0$, $28N^2 T_0$. The cover has 316 leaves. Three violate $w+\ell<x$, 104 have $L_0>0$, and the remaining 209 fail both alternatives. This excludes the whole continuous domain.

## Cases with a short Y end

Set $H=H_Y$ and let $b$ be its near arm difference, $YX$ minus $YZ$. Since $u\le w<.24241$, $H>1-x-.24241$ by coverage. Using (1) and $D(1-x-.24241)>-3(.16)^2/4$ gives $|b|<.16<2g$. The upgraded coefficient yields $|b|<.12$.

On $YZ$ the fraction of initial short vertices is at least the near arm fraction less $\rho$, with $\rho\le u+H+x-1$. Apply (2) with $w=t$ there. If $u\le u'\le .24241$, its two gain arguments satisfy

$$
V\ge R-\nu/4,\qquad J\ge S,\qquad
R=1-x-u'-3H/4-b/4,\quad S=1-x-u'+g-H-b/2.
$$

Here $0<R\le(x+.12)/4$. For the lower bound use $H\le.41$ and $|b|<.12$, or else use $D(.41)>-5(.05)^2/4$ giving $|b|<.05$. Denote the tangent $T(v,p)=2pv-p^2\le v_+^2$ for $p\ge0$. If $u\le.2305$, take $u'=.2305$ and $p=.035$. The finite terms in (1) cover the loss from replacing $(R-\nu/4)_+^2$ by $R^2$ and $2\min(V,J)_+^2$ by $2T(\min(R,S),p)$, since $R/2+p<(1-H)/2$. Hence

$$
0\ge D(H)+5b^2/4+R^2+2T(\min(R,S),p).
$$

For both choices of the minimum the unrestricted quadratic minimum in $H,b$ is positive (checked in the script). Thus $.2305<u<.24241$.

## Case 2. Both Y and Z ends are short

Take the support with larger near fraction $H_*$ of the two. Its near arm difference $b_*$ is oriented with the shared arm second. Then $.36<H_*<x$ since $2H_*\ge1-u-\nu$. Here $\rho\le .24241+2H_*-1+\nu$. Thus in (2) for the shared arm $V\ge R-5\nu/4$ and $J\ge S-\nu$, where

$$
R=1-.24241-7H_*/4-b_*/4,\qquad S=1-.24241+g-2H_*-b_*/2 .
$$

Applying tangents and absorbing the loss $(5/4)(.08+.048)\nu$ in (1) gives

$$
0\ge D(H_*)+3b_*^2/4+T(R,.04)+2T(\min(R,S),.012).
$$

In both branches, after minimizing over $b_*$ the result is concave in $H_*$ and positive at both endpoints, a contradiction.

## Case 3. Only Z is long

Write $a=t_1-t_2$, $j_i=t_i-v_i$, $j=P-u=j_1+j_2$, $r=j_1-j_2$. In particular $v_1=(u+a-r)/2$ and $v_2=(u-a+r)/2$. For the exclusive block we have $J\le 7r^2/400$. Indeed for $j>0$, $J\le (1.5-u/j)_+^2r^2/4$ since $|r|\le j<u$ and the sum of the loss factors is at most $j-u+|r|/2$. Use $u/j>.2305/(x-.2305)$, and for $j=0$ the loss vanishes. Applying (4) therefore gives

$$
C=A+Bu+(c-3u)j+j^2+13r^2/80\le0 .\tag{9}
$$

Use the following quantities, with $z=u+H+x-1$.

$$
\begin{aligned}
R_1&=(H-b)/4-z, & R_2&=g-b/2-z,\\
Q_1&=(H+b)/4-j_1, & Q_2&=g+b/2-j_1,\\
I_1&=(v_2-j_2)/2, & I_2&=1-H-c-v_1-j_2,\\
V_1&=(v_1+u-.24241)/2, & V_2&=g+a/2+u-.24241,\\
D_1&=(P-a)/4-j_2, & D_2&=g-a/2-j_2.
\end{aligned}
$$

Write $R_*,Q_*,I_*,V_*,D_*$ for the respective minima within each pair.

At $X$ consider the first $nv_1$ rows on $XY$. Their backward lengths are below $b_X/8$, hence shorter than all lengths to targets of radius at least $b_X/3$. In addition to the original forward count, the $i$th row thus admits the alternative lower bound $i+n(t_1-w_1)$ on distinct protected lengths. Apply (2) with $t=t_1,v=v_1,w=w_1$. Since $w_1-v_1\le w-u<.24241-u$, its arguments are at least $V_1,V_2$. On $XZ$ the first $nv_2$ rows have all backward lengths protected since their radii are less than $b_X/4$. Apply (2) with $w=t=t_2$ to get at least $D_1,D_2$. Using $D(H_X)>D(P)$, inequality (1) gives, for nonnegative tangency parameters,

$$
X_0=D(P)+3a^2/4+T(V_1,k)+2T(V_*,l)+T(D_1,d)+2T(D_*,e)\le0.\tag{10}
$$

At $Y$ the arguments for $YZ$ are at least $R_1-\nu/4,R_2$ as shown above. On $YX$ the initial exclusive fraction is the arm fraction less $j_1$, and these vertices have radius less than $b_Y/2$. Applying (2) with $w=t$ gives arguments at least $Q_1-\nu/4,Q_2$.

We also add outside ties to this same count at $Y$. As in Case 1, use observers along $XZ$ in the outside list. At the $i$th exclusive observer after $X$, all its $i$ backward distances are shorter than all distances to targets outside the near set of $X$. There are only $nt_2-i$ later targets in that near set. Thus the improvement over $(k'-i)_+$, where $k'=n(1-H)-K-nv_1-1$, is at least

$$
\big(\min(2i-nt_2,\ i+k'-nt_2)\big)_+
\ge (i-\max(nt_2/2,nt_2-k'))_+.
$$

Summing for $1\le i\le nv_2$ and comparing with the integral gives after normalization at least $\frac12(I_*-\nu/2)_+^2$.

Consequently

$$
Y_0=D(H)+5b^2/4+R_1^2+2T(R_*,p)+T(Q_1,q)+2T(Q_*,t)+T(I_*,s)/2\le0.\tag{11}
$$

For the five parameter lists below the total finite loss is bounded by
$\nu[(x+.12)/8+p+q/2+t+s/2]<(1-H)\nu/2$.

Finally expand $C+\lambda X_0+\mu Y_0$ for each of the 32 choices of the minima. Use the first applicable row below for $(\lambda,\mu,p,q,t,s,k,l,d,e)$, divided by 10000.

* If $V_*=V_2$, use $(25904,64307,378,217,155,170,408,602,503,344)$.
* If $I_*=I_2$, use $(22268,58764,304,188,113,366,525,525,394,234)$.
* If $D_*=D_1$, use $(33364,91629,402,175,135,441,508,507,448,447)$.
* If $Q_*=Q_1$, use $(27663,64855,409,139,143,471,504,507,466,339)$.
* Otherwise use $(27618,71412,379,143,120,461,513,514,463,323)$.

For fixed $u$ the homogeneous quadratic part in the remaining variables is

$$
\mu\left[5(H+3b/5)^2/16+6b^2/5\right]+
(1-\lambda/4)P^2+3\lambda a^2/4+13r^2/80.
$$

Completing the squares gives an unrestricted minimum quadratic in $u$. The script verifies concavity by the midpoint test and verifies that both endpoint minima at $.2305$ and $.24241$ exceed $1/5000$ in every branch. This contradicts (9)–(11) and completes the proposed proof.

## Verification and limitations

Run `python3 -B check4155.py` with Python 3.9 or newer and assertions enabled. This checks the stated numerical certificates. It leaves the passage from geometry to the inequalities for mathematical review. The argument relies on the cited earlier lemmas. The target $\lfloor n/2\rfloor$ remains out of reach of this estimate.

