# Testing the limits of the three-contact count

This note uses the notation of [the all-orders proof](Piecewise.md). Its proposed coefficient is $.4157$. We study which additional information is needed to improve it. Each decimal below is exact.

All test points below are **scalar assignments**. They give no polygon, and they concern only the stated relaxations. The tests discard the finite terms by putting $\nu=0$. Thus they concern arguments designed to give a strictly positive margin on the closed limiting domain.

## 1. Why refining the rectangles alone cannot suffice

In the long case consider the simultaneous requirements

$$
 L+z^2/4\le0,\qquad
 R'+E_*+\tfrac{12}{13}(N_Y)_+^2\le0,\qquad
 V+J+A_{\rm tail}\le0 .
$$

Keep the last test for every $\alpha\in[0,1]$ and every allowed $h_2$, as well as $V+J\le0$. Set $N=10^6$ and use integers in units of $1/N$ in this table.

| $c$ | $x$ | $w_{\max}$ | $w$ | $u$ | $\ell$ | $z$ | $e_2$ | $a$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 415725 | 418589 | 243789 | 225065 | 193967 | 57812 | 57762 | 31086 | 36567 |

Take arm 2 toward $Y$. In the same units one obtains

$$
\begin{aligned}
(v_1,v_2,e_1,\ell_1,\ell_2)&=(115267,78700,12,25,57787)/N,\\
(q,y,r,d,N_Y)&=(31145,36579,-25617,67641,7988)/N .
\end{aligned}
$$

The support cutoff passes $4N^2D(x)=409679>400000$ and the radius cutoff passes $4N^2[A+Bw_{\max}-(3w_{\max}-c)^2/4]=1046036>0$. Here $3\ell<2w$, $-3e_1\le d\le 3e_2$, and $-e<y<2e$. Thus $E_*=d^2/12$ and $M=y^2/4+(2e-y)^2/12$.

The last test is strongest at $\alpha=1$ and $h_2=.0317095$, even allowing all real tangent parameters in the specified interval. Indeed $g-w/2+e_2+z/2=.0317095$. The three lines in (8a), multiplied by $2N^2$, are then $1303714908,5578512,4021969561$ respectively, all positive. Substitution gives

$$
\begin{aligned}
4N^2(L+z^2/4)&=-49223540,\\
156N^2(R'+E_*+\tfrac{12}{13}(N_Y)_+^2)&=-629676063,\\
12N^2(V+J)&=-32135552172,\\
12N^2(V+J+\max A_{\rm tail})&=-147974286.
\end{aligned}
$$

All signs are strict. Thus even exact joint optimization of these three tests at the displayed parameters permits a point at $.415725$.

## 2. A geometric correction to the radius-block test

For the long case the following nonnegative quantity may be **added** to the left side of $L+b(w,\ell)\nu+z^2/4\le0$ in §5.

$$
 5\sum_{i=1}^2 (v_i-\ell/2)_+(\ell_i-e_{3-i})_+ .\tag{A}
$$

To see this, assign chords on the radius block as in §3, and consider an exclusive row on arm $i$ retained after the two cuts. Each assigned chord to another exclusive vertex has length below $2b_X/9$. All backward assignments in this row already have both endpoints exclusive. The remaining assignments whose other endpoint is nonexclusive number at most $ne_{3-i}$. The $n\ell_i$ forward targets on the same arm beyond the radius block, still near $X$, give distinct protected lengths exceeding $2b_X/9$. At most $ne_{3-i}$ of these can conflict with the assigned lengths. Thus this row admits at least $n(\ell_i-e_{3-i})_+$ extra distinct protected lengths beyond its original assignments.

In the proof of (5), at most $n\ell/2$ rows are cut on each arm. The above extra lengths are used only on retained rows, so their gain survives the replacement count in P §3.2. Each added unit of normalized protected count enters the block bound with coefficient five. This proves (A), including the finite case. It uses the budget for the radius block by itself, separately from the exclusive-block test.

At the point in §1, just arm 2 contributes

$$
 5(.078700-.028906)(.057787-.000012)=.01438424175 .
$$

This exceeds the slack $.000012305885$ in the first inequality of §1. Thus the additional geometric information excludes that point.

## 3. A separate obstruction when both ends are short

Here is a numerical limitation of the single-arm test in §6, Case 2. Even if one retains the full squares in that test, a uniform contradiction is unavailable at $c=.41575$. Use

$$
 u=.243940,\qquad H_Y=H_Z=H=.410400,\qquad b_Y'=b_Z'=.016000 .
$$

These two imbalances are directed with the arm toward $X$ first. Use the actual $u$, which is stronger than replacing it by the upper cutoff. The shared fraction on $YZ$ would be $\rho=u+2H-1=.06474$. With $b=.016$ put

$$
 R=1-u-7H/4-b/4=.03386,\qquad
 S=1-u+g-2H-b/2=.01151 .
$$

The unrelaxed scalar test gives

$$
 D(H)+5b^2/4+R^2+2\min(R,S)^2=-.0000114677 .
$$

This uses $D$ itself, so the negative sign persists with $D_*$. The second-level integral for this arm already has $S-R<0$, making the three-piece refinement ineffective here.

Again, a separate count eliminates this point. Suppose also $P\le x=.418762$, so the two shared lengths on the arms at $X$ sum to $j=P-u$. At the exclusive block, write $r=j_1-j_2$ with $XY$ first. We have $5j<4u$ and in fact $3u+2g>2x$. As in the recovery of the cut loss in §6, (5) with (4a) gives

$$
 r^2\le -4[A+Bu+(c-3u)j+j^2]\le (3u-c)^2-4(A+Bu)=.0000046549 .
$$

In particular $|r|<.003$ and $j_1\le(x-u+.003)/2=.088911$. On the $YX$ arm the exclusive vertices are within half the altitude. Their level-one gain in (3) is at least

$$
 ((H+b)/4-j_1)_+^2 \ge (.1066-.088911)^2 > .0003 .
$$

This is a separate arm at $Y$ and outweighs the deficit. This argument uses the counts at $X$ and $Y$, while the original test used only a single arm at a support maximizing the near fraction among $Y,Z$.

## 4. A limitation of the uniform suffix hypothesis

Three preliminary requirements of the current proof, by themselves, are incompatible for $.415742\le c\le1/2$. They are

$$
 D_c(x)>0,\qquad
 Q_c(w_{\max})=A+Bw_{\max}-(3w_{\max}-c)^2/4>0,\qquad
 2w_{\max}\le3(1-2x)
$$

with $0<x<1/2$ and $w_{\max}>0$. In fact let $c_0=.415742$. Then $4N^2D_{c_0}(.418705)=-649305$. The function $D_c(x)$ decreases in $c$ and increases in $x$ on the indicated range. Hence $x>.418705$ and $w_{\max}<.243885$. But $Q_c(w)$ decreases in $c$ for $w\ge0$. At $c_0$ it increases for $0\le w\le.243885$, and $4N^2 Q_{c_0}(.243885)=-10233353$.

This restriction can be relaxed. The following observation permits the argument to check $2e\le u$ **after** obtaining a preliminary bound on $u$. It concerns only the suffix maximization step.

Suppose $0\le e\le u$, $h=(u-e)/2\ge\nu/4$ and put $A_i=v_i-e_i$. Then the suffix gain before the outside penalties can always reach at least

$$
 h^2+h\nu-\nu^2/4 .
$$

For $|d|\le6h$ use the unconstrained optimizer $(h+d/6,h-d/6)$, with the same upper clipping as in §4 of the proof. If $d>3e_2$ the boundary optimizer $((u-e_1)/2,v_2)$ is feasible since $a>e_1+2e_2$, and its first coordinate is at least $h$. The reflected boundary is identical. The continuous gain is at least $h^2$ and the original rounding proof works unchanged.

For $d>6h$, we have $A_1=h+d/2>4h$. Take $(A_1/2,0)$, which is feasible because $0<A_1\le v_1$. Its continuous gain exceeds $4h^2$ and independent rounding of the sole nonzero coordinate costs at most $\nu^2/4$ with a linear term exceeding $2h\nu$. Reflect for $d<-6h$.

Thus whenever the remaining finite estimates in the derivation of (7) hold, one can first deduce $R'\le0$ without the uniform $2e\le u$ assumption. If $2w_{\max}/3\ge m$ and $R'(2w_{\max}/3,w_{\max})>0$ with the usual monotonicity, then $u>2w_{\max}/3$ follows, which implies $2e\le u$. If $2w_{\max}/3<m$ this was already automatic. One can then return to the full optimizer in §4.

The observations above eliminate individual obstructions and distinguish three different sources of loss. They give no stronger uniform coefficient by themselves. The all-orders estimate proved in the main argument remains the proposed $.4157n-1/4$ before rounding.
