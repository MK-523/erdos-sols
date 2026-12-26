# A uniform bound of nineteen fifty-fourths

**Proposed theorem.** If $P$ consists of $n\ge4$ planar points with no three collinear, then
$$
 D(P)>\max\{0.35185n,\ 0.353n-1/3\},\qquad D(P)\ge\frac{19}{54}n .
$$
This is a computer-assisted partial result on Erdős 1082(i).

## Reduction to fourteen orders

Suppose $P$ is a least counterexample to $k=D(P)>Cn$ with $C=0.35185$. By [CenteredTail.md](CenteredTail.md) and [Paired.md](Paired.md),
$$
 13n/37\le k,\qquad 0.353n-1/3<k .
$$
Also $n\ne37$ by [Order37.md](Order37.md). For $n>310$ the affine estimate alone suffices. Enumerating integer possibilities leaves $k=\lfloor Cn\rfloor$ and
$$
 n\in\{74,91,111,128,145,148,165,182,185,199,202,219,236,253\}.
$$
As in the earlier proofs, set $\alpha=k/n$, $u=1/n$, $t=\mathbb E r_i^2$ with $r_i=|x_i|^2-1$, $v=(d^2/4-1)_+$ for a label $d$ and $s=\mathbb E(r_i)_+^2/t$ when $t>0$. A least counterexample permits the deletion argument of [CenteredTail.md](CenteredTail.md) with the present $C$. In particular its estimate (1) applies,
$$
 \langle v^2\rangle\le t\min(Cs,C_n),\qquad C_n=\max_{1\le j<n}\frac{\lfloor Cj\rfloor(n-j)}{nj}.
$$
The argument with two short lengths applies even at 74 since $(n-2)(n-4)>8(n-1)$. The variance upper bound $t<32$ in that note also applies since $H\le9\alpha-3+3u<1/4$.

## Short proof of a stronger diameter cutoff

For all these orders, two deletions preserve every length and five cannot erase two. We claim
$$
 v\ge1,\quad 8v^2>nt\quad\Longrightarrow\quad m_d\le30/n .
$$
By [Radius.md](Radius.md) this $d$ is the diameter. Delete a site with maximal $r_i=xv$. The remaining diameter edges have no one-vertex cover. They therefore include two disjoint edges or a triangle. In either case at most four sites contribute at least $4v^2$ to the sum of squared centered radii, as in [Diameter.md](Diameter.md). Hence $1\le x<2$.

If there were sixteen incident vertices, at least eleven would remain after omitting the maximum and these at most four sites. Each has
$$
 \frac{r_i}v\ge 8+x-4\sqrt{2(1+x)}\ge\frac32-\frac23x>0.
$$
The first step uses the triangle inequality in [Diameter.md](Diameter.md) with $1/v\le1$. For the second, square $13/2+5x/3$ and subtract $32(1+x)$. The resulting quadratic has positive leading coefficient and negative discriminant. Therefore
$$
 nt/v^2\ge 4+x^2+11(3/2-2x/3)^2\ge4+891/212>8,
$$
a contradiction. At most 15 sites are incident, so there are at most 15 diameter edges, proving the claim.

## Eleven orders through 202

Use the small-variance calculation in [UniformSplit.md](UniformSplit.md) with $\epsilon=3\alpha-1+u>1/23$, $\epsilon\le E$, $\sqrt{3E}<B$, $\sqrt{t_{\min}}<b$. The following entries apply just to the indicated candidates.

| Orders | $E$ | $B$ | $t_{\min}$ | $b$ |
|---|---:|---:|---:|---:|
| 74 | 0.068 | 0.452 | 0.003 | 0.055 |
| 91 through 148 | 0.066 | 0.446 | 0.008 | 0.090 |
| 165 through 202 | 0.061 | 0.428 | 0.015 | 0.123 |

In all three rows $E+\sqrt{3(0.352)E}<0.35$ and
$$
 4.5E+1.44^2(0.352)/5+1.5t_{\min}+bB<0.496 .
$$
Thus $t>t_{\min}$. Use [these records](uniform19.txt) on $[t_{\min},32]\times[0,1]$ in $(t,s)$. The tests are exactly those in [CenteredTail.md](CenteredTail.md), using the stronger diameter cutoff above for the extra interval where needed.

## The remaining three orders

For $n=219,236,253$ the computation gives $C_n\le0.33$. We improve the variance cutoff using the diameter, whose mean degree is at most two. Thus $U=\langle(m-3)^2\rangle\ge1/n$ and
$$
 H\le9\alpha-3+2u<0.176 .
$$
Use (1) and the subsequent row argument of [Paired.md](Paired.md) with additive tail error $Cu$ below $b=1$ as in [CenteredTail.md](CenteredTail.md). If $t\ge149/20$ this yields
$$
 0.560<\left(\frac{t-9/8}{1+t}\right)^2
 \le0.176\left(8(0.352)(1+(9/16)^4)+16(0.352)/(219(1+t))\right)<0.546 ,
$$
a contradiction. The [paired records](paired.txt) cover this range of $t$. Their local tests remain unchanged. In (8) of [Coupled.md](Coupled.md) replace $C-u/3$ by the actual $k/n$ and $16\kappa Ct$ by $16\kappa(0.33)t$. Both endpoint margins are strictly positive for every row at each of the three orders.

## Reproduction

After the cited prerequisites, run **node check_uniform19.cjs**. The [checker](check_uniform19.cjs) imports [replay_positive.cjs](replay_positive.cjs). In V8 the 355 records for the first eleven orders took 73,331 terminal triangles to depth 13, with the minimum endpoint margin times $10^{12}$ rounded down equal to 1,003,228. The last three orders have minimum margins times $10^8$ rounded down equal to 3,600, 21,489 and 36,974, respectively.

Finally the checker verifies that the least integer strictly above both real lower bounds is at least $19n/54$ through order 310. Above 310 this follows directly from the affine bound. At order 54 these inequalities alone still allow 19 distances.
