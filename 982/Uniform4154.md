# A proposed 2077/5000 bound for Erdős problem 982

This is a proposed extension of Doruk Yüksel's argument. References P(·) denote inequalities in [his 0.4141 paper](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), and we also use its chord assignment in §3.1. We use only the reductions in his §§1–3, the [elementary base bound](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/BASE.md), and elementary triangle geometry. The comparison is with his [version 1.4 bound of 0.41525](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/paper41525.tex). The proof below uses separate arithmetic checks and has not been formalized or externally refereed.

**Claim.** Every strictly convex planar polygon of order $n\ge3$ has a vertex determining at least $\lceil .41540 n-1/2\rceil$ distinct distances. All decimals are exact.

The gain comes from using some of the same short chords in two different counts. At the largest angle they supply lengths distinct in each row. From the viewpoint of the other two contacts, their receiving endpoints also have fewer distances available for later targets. Keeping the two deficits coupled in (6) reduces a quadratic error. A separate argument treats short radii on the common arc.

## Starting inequalities

Set $c=.41540$, $x=.416347$, $m=1-2x$, $g=1/2-c$, $\nu=1/n$, $A=c^2-2c+1/2$, $B=2-3c$, and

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

In particular $w<.242$. Otherwise use (4) with $s=w$. Since $5d<5(x-.242)<4s$, the last two terms have nonnegative sum. For fixed $P=s+d<x$, its first four terms have derivative $2-4c+8s-5P>0$ at $s\ge.242$ and their minimum at $s=.242$ over unrestricted $d$ is $A+.242B-(.726-c)^2/4>0$.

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

Put $q=u-m$, $e=w-u$, $\ell_i=t_i-w_i$, $\ell=\ell_1+\ell_2$, $r=\ell_1-\ell_2$. Let $\Delta_S=x-H_S$. We have $\Delta_Y+\Delta_Z+\rho=q+\nu$ and $0<q<.242-m$. In particular $H_Y,H_Z>1/5$.

### Charging opposite outside lists

Use the chord assignment on the exclusive block at $X$. On arm $i$ consider the $j$th exclusive vertex as an outside observer for the support on the **other** arm. For instance on $XZ$ the support is $Y$, and its outside list starts on $YX$, runs through $X$ then through $Z$. Exactly $nv_1$ vertices precede $X$, and the observer has index $nv_1+1+j$. Write $S$ for the other support and $i'$ for the other arm. Define

$$
k_i=n(1-H_S)-K-nv_{i'}-1.
$$

The original number of later-target ties charged at this observer is $(k_i-j)_+$. Put $\delta_S=\Delta_S-\nu>0$, so that $\delta_Y+\delta_Z=q-\rho-\nu$ and $\delta_S<q$. Using $x>c$ and the assumed bound for $K$,

$$
k_i> n(v_i-q+\delta_S)+1/2 .
$$

Suppose the row receives $F_j$ distinct assigned lengths, including all $j$ backward lengths. Each is below $2b_X/9$ by the long-case geometry. All later targets except possibly the next $nw_i-j$ on that arm are at radius at least $b_X/3$ from $X$, and hence farther than $2b_X/9$ from this observer. Thus at least $F_j-(nw_i-j)$ lengths are absent among later targets. Increasing the old later-tie count gives an additional lower bound

$$
F_j+j-nw_i-(j-k_i)_+ .
$$

Negative lower bounds are harmless. Summing the final penalty over the arm costs at most $n^2(q-\delta_S)^2/2$, by summing $(n(q-\delta_S)-h-1/2)_+$ over integers $h\ge0$ and using the midpoint bound for the integral of a convex function.

Take the last $ns_i$ rows in each exclusive arm. All $n^2s_1s_2$ cross chords between the suffixes are assigned to one of these rows. Adding both outside-list improvements and dividing by $n^2$ gives at least

$$
\sum_{i=1,2} s_i(2v_i-w_i-s_i+\nu)+s_1s_2-E,\qquad
E=\tfrac12\left((q-\delta_Y)^2+(q-\delta_Z)^2\right).
$$

We can use real $s_i\in[0,v_i]$ if we drop the $+\nu$ terms. Indeed round $ns_i$ independently to neighboring integers with unchanged expectation. The variance is at most $ns_i$, paid by $\nu s_i$.

This yields at least $(u-e)^2/4-E$. To see this, set $h=(u-e)/2>0$ since $w<.242$ and $u>m$. If $v_i\ge h$ on both arms take $s_1=s_2=h$. Otherwise suppose $v_2<h$, write $e_i=w_i-v_i$, and take $s_2=v_2, s_1=(u-e_1)/2\le v_1$. Before the penalty the expression is $s_1^2-e_2v_2\ge h^2$ as $s_1=h+e_2/2$.

Add (1) at $Y$ and $Z$, retaining these gains. The two counts are separate. For example, a pair charged in the $Y$ count need not be disjoint from a pair charged in the $Z$ count. As $D(x)>0$ we obtain

$$
 (2u-w)^2/4 < F(\Delta_Y)+F(\Delta_Z)+E-(1-x)\nu .
$$

There is a saving in the joint penalty. Since $\delta_Y+\delta_Z=q-\rho-\nu$ and both terms are nonnegative, we have

$$
 E=\tfrac12(q^2+(\rho+\nu)^2)-\delta_Y\delta_Z
 \le \tfrac12 q^2+\tfrac12 q(\rho+\nu).
$$

Write $a_0=c-x/2$. The other terms satisfy

$$
 F(\Delta_Y)+F(\Delta_Z)\le F(q+\nu-\rho)
 \le F(q)+(a_0+q/2+\nu/4)\nu-a_0\rho.
$$

Here $0<q<.075<a_0$ and $a_0+q+\nu/4<1-x$. Dropping the resulting negative correction proves

$$
(2u-w)^2\le (4c-2x)(u-m)+3(u-m)^2 .\tag{6}
$$

This forces $w>.211$. Otherwise $m<u\le w\le .211$ and the difference of left and right sides decreases in $u$ and in $w$ on that triangle, yet is positive at $u=w=.211$.

### Constraints from the two blocks at X

Applying (4) with $s=w$ gives

$$
L=A+Bw+(c-3w)\ell+\ell^2-5(3\ell-2w)_+^2/16\le-r^2/4.
\tag{7}
$$

In (3) use $s=u$ and $f_i=\ell_i$. Indeed, from each exclusive observer these last near vertices on its arm give distinct forward lengths absent from the outside targets and longer than all chords of the exclusive block.

For this calculation only, interchange arm names if necessary so $r=-z\le0$. Write $a=v_1-v_2$ and $b=e_1-e_2$. Then $s_1 f_1+s_2 f_2=(u\ell-az)/2$. Cut only on arm 1 with $k_1=\nu\lfloor(a+e_1)_+/(2\nu)\rfloor$. This is at most $v_1$ since $e_1<u$. Put $h=(a+e_1)_+$. The gain from the cut is at least $h^2/4-h\nu/2$, since in integer units $\lfloor N/2\rfloor(N-1-\lfloor N/2\rfloor)\ge N^2/4-N/2$. Its linear loss multiplied by 5 is absorbed by $B+4u-1/2>5w/2$. Finally

$$
-5az/2+5h^2/4+(b-z)^2/4\ge-z^2 .
$$

For $a+e_1<0$ this is immediate. Otherwise complete the square in $a+e_1-z$ and use $b=2e_1-e$ to leave $-z^2+(3e_1+e)z/2+b^2/4$. Substituting into (3) gives

$$
V=A+Bu+(c-3u)(w-u)-(w-u)^2/4+(c-w/2)\ell-\ell^2/4\le r^2 .\tag{8}
$$

The interval check in the accompanying Python file excludes (6)–(8) with $|r|\le\ell$, $u\le w$, $.211<w<.242$, $w+\ell<x$. It partitions $w,\ell$ into intervals of length $10^{-4}$. For $w$ in $[w_0,w_1]$, (6) is easiest at $w_1$ since $2u>w$. There the signed difference decreases for $m\le u\le w_1$, since its derivative is $2u-4w_1+6m-(4c-2x)\le4m-(4c-2x)<0$. Integer bisection in millionths thus provides a lower bound for $u$ or discards the interval. In $V$ the first four terms increase in $u$ and decrease in $w$ on these ranges. All other terms in $V,L$ are bounded separately by endpoints, rounding the lower bound down if needed. Specifically, the script uses $N=10^6$. For each rectangle let $V_-,L_-$ bound $4N^2 V$ and $4N^2(L+5(3\ell-2w)_+^2/16)$ from below, and let $w_0$ and $t$ denote the lower endpoint of $w$ and upper endpoint of $\ell$, in millionths. It requires at least one of the following two integers to be strictly positive.

$$
 V_- - 4t^2,\qquad 4L_- + \max(0,V_-)-5(3t-2w_0)_+^2.
$$

The first contradicts $V\le r^2\le\ell^2$ and the second contradicts $4L+\max(0,V)\le0$. The lower bound on $u$ used in the calculation is the last excluded millionth, a conservative choice.

## Cases with a short Y end

Set $H=H_Y$ and let $b$ be its near arm difference, $YX$ minus $YZ$. Since $u\le w<.242$, $H>1-x-.242$ by coverage. Using (1) and $D(1-x-.242)>-3(.15)^2/4$ gives $|b|<.15<2g$. The upgraded coefficient yields $|b|<.117$.

On $YZ$ the fraction of initial short vertices is at least the near arm fraction less $\rho$, with $\rho\le u+H+x-1$. Apply (2) with $w=t$ there. If $u\le u'\le .242$, its two gain arguments satisfy

$$
V\ge R-\nu/4,\qquad J\ge S,\qquad
R=1-x-u'-3H/4-b/4,\quad S=1-x-u'+g-H-b/2.
$$

Here $0<R\le(x+.117)/4$ by the established bounds. Denote the tangent $T(v,p)=2pv-p^2\le v_+^2$ for $p\ge0$. If $u\le.2314$, take $u'=.2314$ and $p=.035$. The finite terms in (1) cover the loss from replacing $(R-\nu/4)_+^2$ by $R^2$ and $2\min(V,J)_+^2$ by $2T(\min(R,S),p)$, since $R/2+p<(1-H)/2$. Hence

$$
0\ge D(H)+5b^2/4+R^2+2T(\min(R,S),p).
$$

For both choices of the minimum the unrestricted quadratic minimum in $H,b$ is positive (checked in the script). Thus $.2314<u<.242$.

### Case 2. Both Y and Z ends are short

Take the support with larger near fraction $H_*$ of the two. Its near arm difference $b_*$ is oriented with the shared arm second. Then $.36<H_*<x$ since $2H_*\ge1-u-\nu$. Here $\rho\le .242+2H_*-1+\nu$. Thus in (2) for the shared arm $V\ge R-5\nu/4$ and $J\ge S-\nu$, where

$$
R=1-.242-7H_*/4-b_*/4,\qquad S=1-.242+g-2H_*-b_*/2 .
$$

Applying tangents and absorbing the loss $(5/4)(.08+.048)\nu$ in (1) gives

$$
0\ge D(H_*)+3b_*^2/4+T(R,.04)+2T(\min(R,S),.012).
$$

In both branches, after minimizing over $b_*$ the result is concave in $H_*$ and positive at both endpoints, a contradiction.

## Case 3. Only Z is long

Write $a=t_1-t_2$, $j_i=t_i-v_i$, $j=P-u=j_1+j_2$, $r=j_1-j_2$. In particular $v_1=(u+a-r)/2$ and $v_2=(u-a+r)/2$. From (4) applied to the exclusive block with $5j\le 5(x-.2314)<4u$ and $J\le r^2/64$,

$$
C=A+Bu+(c-3u)j+j^2+11r^2/64\le0 .\tag{9}
$$

Use the following quantities, with $z=u+H+x-1$.

$$
\begin{aligned}
R_1&=(H-b)/4-z, & R_2&=g-b/2-z,\\
Q_1&=(H+b)/4-j_1, & Q_2&=g+b/2-j_1,\\
I_1&=(v_2-j_2)/2, & I_2&=1-H-c-v_1-j_2,\\
V_1&=(v_1+u-.242)/2, & V_2&=g+a/2+u-.242,\\
D_1&=(P-a)/4-j_2, & D_2&=g-a/2-j_2.
\end{aligned}
$$

Write $R_*,Q_*,I_*,V_*,D_*$ for the respective minima within each pair.

At $X$ consider the first $nv_1$ rows on $XY$. Their backward lengths are below $b_X/8$, hence shorter than all lengths to targets of radius at least $b_X/3$. In addition to the original forward count, the $i$th row thus admits the alternative lower bound $i+n(t_1-w_1)$ on distinct protected lengths. Apply (2) with $t=t_1,v=v_1,w=w_1$. Since $w_1-v_1\le w-u<.242-u$, its arguments are at least $V_1,V_2$. On $XZ$ the first $nv_2$ rows have all backward lengths protected since their radii are less than $b_X/4$. Apply (2) with $w=t=t_2$ to get at least $D_1,D_2$. Using $D(H_X)>D(P)$, inequality (1) gives, for nonnegative tangency parameters,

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

For the three parameter lists below the total finite loss is bounded by
$\nu[(x+.117)/8+p+q/2+t+s/2]<(1-H)\nu/2$.

Finally expand $C+\lambda X_0+\mu Y_0$ for each of the 32 choices of the minima. Use these ten parameters $(\lambda,\mu,p,q,t,s,k,l,d,e)$, divided by 1000.

* If the second expression is chosen for $I_*$, use $(2142,5328,29,15,15,35,50,49,40,26)$.
* Otherwise, if the second expression is chosen for $V_*$, use $(2269,5020,32,17,17,39,49,48,40,26)$.
* In all other cases use $(2137,5366,37,13,14,44,48,49,46,33)$.

For fixed $u$ the homogeneous quadratic part in the remaining variables is

$$
\mu\left[5(H+3b/5)^2/16+6b^2/5\right]+
(1-\lambda/4)P^2+3\lambda a^2/4+11r^2/64.
$$

Completing the squares gives an unrestricted minimum quadratic in $u$. The script verifies concavity by the midpoint test and verifies that both endpoint minima at $.2314$ and $.242$ exceed $3/10000$ in every branch. This contradicts (9)–(11) and completes the proposed proof.

## Verification and limitations

Run [check4154.py](check4154.py) from this directory using `python3 -B check4154.py` with the standard library. The check passes 511,496 rectangles for the long case and 32 quadratic branches in the last case. The first size where the proposed ceiling exceeds that from 0.41525 is $n=59$, giving 25 instead of 24.

This AI-assisted research note uses the earlier papers linked above. The checker verifies the arithmetic reductions. The geometry, including the use of the cited earlier lemmas, requires separate review. The target $\lfloor n/2\rfloor$ remains out of reach of this estimate.

