# A finite correction to the deletion bound

**Proposed theorem.** For $n\ge4$ points in the plane with no three collinear,
$$
 D(P)>\max(0.35135n,\ 0.3525n-1/3),\qquad
 D(P)\ge\frac{13}{37}n .
$$
This partial result on Erdős 1082(i) uses [UniformSplit.md](UniformSplit.md) and [Coupled.md](Coupled.md).

Take a least counterexample to $k=D(P)>Cn$ for $C=0.35135$. Above order 300 the affine bound suffices. Comparing integer parts of $Cn$ and $\max(0.351n,0.3525n-1/3)$ leaves only
$$
 n\in\{94,131,168,188,205,225,242\},\qquad k=\lfloor Cn\rfloor .
$$
Use the notation of [Positive.md](Positive.md). The mean squared radius is one, the centroid is zero, $r_i=|x_i|^2-1$, $nt=\sum_i r_i^2$ and $nst=\sum_i(r_i)_+^2$. If $t=0$ the circle bound suffices. For a length $d$ write $v=(d^2/4-1)_+$.

## Centering the tail

Put $j(y)=\#\{i:r_i>y\}$ for $y\ge0$. Deleting these sites removes all lengths with $v>y$. By minimality there are at most $\lfloor Cj(y)\rfloor$ such lengths whenever at least four sites survive. The two-short-length argument in [UniformSplit.md](UniformSplit.md) gives this for fewer survivors as well, since $k-2\le C(n-3)$.

The integral bound $\langle v^2\rangle\le Cst$ has a second version. Put $p=j(0)$ and $R=\sum_i(r_i)_+=\sum_i(r_i)_-$. Monotonicity gives
$$
 R^2=2\int_0^\infty j(y)\int_0^y j(w)\,dw\,dy
 \ge \int_0^\infty 2y j(y)^2\,dy .
$$
The negative squared deviations sum to at least $R^2/(n-p)$ by Cauchy–Schwarz. Since $j(y)\le p<n$, adding the positive squared deviations gives
$$
 nt\ge\int_0^\infty 2y\left(j(y)+\frac{j(y)^2}{n-j(y)}\right)\,dy .
$$
Consequently
$$
 \boxed{\ \langle v^2\rangle\le t\min(Cs,C_n),\qquad
 C_n=\max_{1\le j<n}\frac{\lfloor Cj\rfloor(n-j)}{nj}.\ } \tag{1}
$$
Indeed the count of lengths with $v>y$ is at most $C_n n j(y)/(n-j(y))$. This uses the cost of balancing the large positive radii by negative deviations.

## A shorter diameter cutoff

In addition to the cutoff in [Diameter.md](Diameter.md), we may use
$$
 v\ge1,\quad 7v^2>nt\quad\Longrightarrow\quad m_d\le30/n.
$$
Two deletions cannot erase any length, and five cannot erase two. By [Radius.md](Radius.md) only the diameter can qualify. As in [Diameter.md](Diameter.md), deleting a site of maximum radius leaves two disjoint edges or a triangle costing at least $4v^2$. Thus $x=\max_i r_i/v<\sqrt3<7/4$. For any incident site, the triangle inequality and monotonicity there, with $w=1/v\le1$, give
$$
 \frac{r_i}{v}\ge4+x+4w-4\sqrt{(1+w)(x+w)}
 \ge39/4-4\sqrt{11/2}>1/3.
$$
The matching, five-cycle or triangle-and-edge argument there supplies at most six incident sites with squared deviations totaling at least $6v^2$. Nine further incident sites would use more than the remaining $v^2$. Thus at most fourteen sites are incident, and the planar diameter bound gives $m_d\le28/n$.

## Variance range

For the seven orders, $\epsilon=3k/n-1+1/n$ is above $1/23$. It is at most $0.065$ for the first two and $0.060$ for the other five. Use the corresponding rows of the small-variance table in [UniformSplit.md](UniformSplit.md), replacing the coefficient in upper bounds by $0.352$. The two final right sides are at most $0.490262$ and $0.490757$. Thus $t>0.008$ or $t>0.015$, respectively.

For an upper bound, the symmetric truncation of [Coupled.md](Coupled.md) §2 works here with the tail error replaced by $Cu$ for $b<1$. Indeed when one to three sites survive, at most $k$ labels vanish with one survivor, and at most $k-1$ with two or three. For $b\ge1$ use two short lengths as above. With $u=1/n\le1/37$, $H\le3\epsilon\le1/4$, the argument would give for $t\ge32$
$$
 (30.2/33)^2
 \le \tfrac14\left(8(0.352)(1+(9/16)^4)+16(0.352)/(37\cdot33)\right)<0.776 ,
$$
which is impossible.

## Exact checks

Each [record](centered.txt) uses the format of [UniformSplit.md](UniformSplit.md) with both integer orders equal to $n$. Use its geometric restriction $6v^2\le t\min(n-6,ns)$ and the shorter diameter cutoff above. On the remaining interval beyond $Z$ use $m\le30/n$ and only the first degree branch. In (3) of [Positive.md](Positive.md) and its following averaged test, put $\alpha=k/n$, $u=1/n$, $x=Gt/t_0$, and $\chi=2$ for $c\ge0$ or $4$ otherwise. The necessary inequality becomes
$$
\begin{aligned}
0\ge{}& h\alpha+a(1-u)+2bu+c(\chi+2t-4u)+ft\\
 &-x(9\alpha-3+3u)-16\kappa\min(Cb_*,C_n)t\\
 &-\eta(t^2+2\sigma^2(t+2))-1+3u-\Pi .
\end{aligned}
$$
Here $b_*$ is the upper endpoint for $s$. The penalty is $t/(4(x-1))$ for $A=0$ and $(2t+t^2)/(32A^2(x-A-1/(4A)))$ otherwise. Concavity in $t$ allows both endpoints to suffice. For each order the checker verifies coverage in $(s,t)$, the sign conditions and strict positivity at each endpoint, contradicting the necessary inequality.

Run **node check_centered.cjs** after the two prerequisite results. The [checker](check_centered.cjs) imports [replay_positive.cjs](replay_positive.cjs) for the polynomial checks. The V8 run on the repository inputs passed all 214 records, with 47,525 terminal triangles to depth at most 11. The minimum endpoint margin times $10^{12}$ rounded down is 407,739,709.

Finally the same checker verifies $1+\lfloor\max(Cn,0.3525n-1/3)\rfloor\ge13n/37$ up to order 300. Above that order the affine estimate alone suffices.
