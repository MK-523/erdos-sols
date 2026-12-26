# Erdős 357 · Distinct consecutive sums

For [problem 357](https://www.erdosproblems.com/357), a valid list is a strictly increasing sequence of positive integers at most $n$ whose nonempty consecutive blocks all have different sums. Let $f(n)$ be the largest possible length and $V(n)$ the number of valid lists, including the empty one.

**Status.** The arguments here do not prove $f(n)=o(n)$ or $V(n)^{1/n}\to1$. The two conclusions are equivalent by [ListEntropy.lean](ListEntropy.lean). [Finish.lean](Finish.lean) proves both conclusions conditional on the fourth-moment estimate below. [Jump.lean](Jump.lean) proves an unconditional packing obstruction and a second sufficient criterion. Both estimates proposed as finishing steps are explicit hypotheses. The [unrestricted version of the second estimate fails](Squares.md). The refinement about the number of large jumps is a written proof.

## Current upper bounds

The [computer-assisted arguments and verifiers](Bounds/) give

$$
 f(n)\le \frac{27067}{57600}n+\sqrt{2n}+28,\qquad
 \limsup_{n\to\infty} V(n)^{1/n}<1.163863744641.
$$

The finite scan input to the length bound and the counting estimates are outside the Lean kernel. No claim of priority is made.

## Ordered collisions in arbitrary increasing lists

[Collisions/](Collisions/) studies the stronger goal $T=\sum_{v>0}r(v)(r(v)-1)>(m+1)/2$ for every fixed positive density, where $r(v)$ counts nonempty blocks of sum $v$. The [Lean proof](Collisions/Threshold.lean) gives this for all sufficiently large lists at any fixed density greater than $176/315$. A [weighted argument](Collisions/Weighted.md#6-a-stronger-rational-bound-from-thirteen-bands) lowers the sufficient density to $46976/84375$. Only the final arithmetic of that improvement is checked in Lean.

With the additional condition $a_i\le A+Ci$ for a fixed $C$ and $A=o(n)$, [InitialScales.lean](Collisions/InitialScales.lean) gives a quadratic lower bound at any fixed positive density. The [dyadic prefix estimate](Collisions/ManyScales.lean) also applies when only some of the prefixes meet a linear bound.

**Changes of gap.** [QCenters.lean](Collisions/QCenters.lean) proves that for any fixed $C,t$ there are $D,N$ such that if $n\ge N$, $n\le Cm$ and $T\le tn$, then the consecutive gaps change more than $m/D$ times. At each fixed separation $h\ge1$, the [stronger theorem](Collisions/#first-differences-at-every-fixed-separation) gives the same conclusion for the number of indices $i$ with $a_{i+h+1}-a_{i+h}\ne a_{i+1}-a_i$, allowing $D,N$ to depend on $h$. At positive density, $o(m)$ exceptions to any fixed gap period force $T/n\to\infty$. The proof [matches blocks with a shared integer mean at many odd lengths](Collisions/#shared-means-and-changes-of-gap). Positive density alone does not give the required control on gap changes.

If $2T\le m+1$, [Cubic.lean](Collisions/Cubic.lean) proves that every interval of $w$ integers in $[1,n]$ omits at least $w^3/(896n^2)-1$ values from the list. There is also a [progression version](Collisions/APCubic.lean) allowing insertions and omissions at any offset.

For $R$ disjoint arithmetic stretches of lengths $w_i+2$, [Pieces.lean](Collisions/Pieces.lean) proves $(\sum_i w_i)^2\le R L(2n+T)$ for every integer $L$ with $L^2\ge6400n$. The [periodic variant](Collisions/PieceThreshold.lean) treats stretches whose first differences are periodic. See the [full hypotheses and proof outline](Collisions/#many-disjoint-pieces).

At arbitrary positive density, the half bound is [equivalent in Lean](Collisions/Reduction.lean) to $T/(m+1)\to\infty$ uniformly. A [second equivalence](Collisions/Diagonal.lean) reduces both to finding **one** function $g(m)\to\infty$ such that $g(m)T/(m+1)\to\infty$ uniformly for lists with terms at most $m g(m)$. This estimate is still missing. The [growth implication](Collisions/GrowthBridge.lean) and [replay log](Collisions/Replay.txt) give the precise formal scope.

## 1. A single fourth moment

Take $1\le a_1<\cdots<a_m\le n$, let $S_0=0$ and let $S_j$ be the first $j$ terms' sum. Put
$$
 q=2mn+1,\qquad M=m+1,\qquad
 F(r)=\sum_{j=0}^m \exp(2\pi i rS_j/q).
$$
Fix any positive integer $d$. The missing estimate, called **Target** in Finish.lean, asks whether for all sufficiently large $n$ and every such list with $dm>n$,
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4
 \ \ge\ \left(2-\frac1{2d}\right)M^2. \tag{1}
$$
Here the quantifier ranges over strictly increasing lists without any validity assumption. The family of estimates for every fixed $d$ suffices.

**Why it would work.** Orthogonality identifies the fourth moment including frequency zero with the number of ordered quadruples satisfying
$$
 S_i-S_j=S_k-S_l.
$$
Congruence implies equality because the absolute difference between the two sides is at most $2mn<q$. If the list is valid, every positive difference has exactly one representation when it occurs, and the same holds for negative differences. There are $M^2$ equalities of zero differences and $M(M-1)$ equalities of identical nonzero differences. Therefore
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4=2M^2-M-\frac{M^4}{q}.
$$
If $dm>n$, then $q<2dM^2$ and the right side is strictly below (1). Thus (1) would force $dm\le n$ for every valid list at all sufficiently large $n$. This holds for every fixed $d$, giving $f(n)=o(n)$. The equivalence in ListEntropy.lean then gives subexponential growth, with the empty list providing the lower bound one for the growth base.

**How demanding is (1)?** For any list, if $r(s)$ counts its consecutive representations of $s>0$, the exact general identity is
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4=
 2M^2-M-\frac{M^4}{q}+2\sum_{s>0}r(s)(r(s)-1).
$$
A single collision would give a positive last term. The proposed lower bound is more demanding. For $m\ge\delta n$ choose $d>2/\delta$. Then $M^2/q\ge\delta/2$, so (1) would imply $\sum_s r(s)(r(s)-1)\ge\delta M^2/8$. A proof of (1) would give a quantitative abundance of collisions. The identity itself cannot establish (1).

**The available elementary estimate.** Parseval and Cauchy–Schwarz give only
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4
 \ \ge\ \frac{(qM-M^2)^2}{q(q-1)}.
$$
At fixed positive density this is $(1-o(1))M^2$, leaving a substantial gap. This lower bound uses distinct marks. A stronger proof must bring in a property beyond mere distinctness. A property available here is $S_{i+2}-2S_{i+1}+S_i\ge1$ at every position.

**Lean scope.** Finish357.valid_cap proves the upper bound sufficient for contradiction, allowing the slack $M$. Finish357.sufficient proves the implication to Count357.Sublinear. Finish357.finish proves the implication to the Mathlib little-o statement and Count357.Subexponential. Finish357.Target is defined as a proposition, never postulated as an axiom. No proof of Target is present.

## 2. A finite obstruction for every shift of large enough order

The key is to translate **one** set of differences many times. Work in the group $G=\mathbb Z/q\mathbb Z$ of section 1, and let $A$ consist of all $M$ prefix marks. Define
$$
 U(z)=\#\{(x,y,w)\in A^3:x-y+w=z,\ x\ne y,\ y\ne w\}.
$$
Equivalently, subtract $(2M-1)1_A(z)$ from the unrestricted count. The two trivial cases have $M$ choices each and overlap in one choice when $z\in A$. This subtracted expression is the definition in Jump.lean.

For $h\in G$ put
$$
 L(h)=\max_{E\subseteq G,\ |E|=M}
 \left|\sum_{z\in E}(U(z+h)-U(z))\right|.
$$

**Finite theorem.** Suppose the list is valid, $d$ is a positive integer, $dm>n$ and $M\ge24d$. Then **every** $h$ of additive order at least $8d$ satisfies
$$
 L(h)>\frac{M^2}{128d^2}. \tag{2}
$$
In fact this holds for every set $A$ with distinct nonzero directed differences in any cyclic group of size $q<2dM^2$, subject to $M\ge24d$.

**Proof.** Let $R(t)$ count solutions $x-y-(a-w)=t$ with all four variables in $A$. Write $r(t)$ for the number of ordered pairs in $A$ with difference $t$. Reorganizing the count gives
$$
 R(t)=\sum_{a\in A}U(a+t)+(2M-1)r(t).
$$
Validity implies $r(t)\le1$ at nonzero $t$. Also $R(0)\le2M^2$ and hence $\sum_{a\in A}U(a)\le M$. In fact $U$ vanishes on $A$, but the weaker bound suffices.

Take $K=8d$ and $B=\{0,h,\ldots,(K-1)h\}$. For $0\le i,j<K$, telescope along translates of $A$ from $0$ to $ih$ and from $(i-j)h$ to $ih$. Each step costs at most $L(h)$. If $i\ne j$,
$$
 R((i-j)h)\le3M+2K L(h).
$$
Count the $KM^2$ triples $(x,y,b)\in A^2\times B$ by the value of $x-y-b$. Cauchy–Schwarz gives
$$
 \frac{K^2 M^4}{q}
 \le\sum_{b,c\in B}R(b-c)
 \le 2KM^2+K^2(3M+2K L(h)).
$$
The formal proof obtains the same first inequality by keeping frequency zero in a nonnegative sum. Divide by $K^2$. If $L(h)\le M^2/(128d^2)$, the right side is at most
$$
 \frac{M^2}{4d}+\frac{M^2}{8d}+\frac{M^2}{8d}=\frac{M^2}{2d},
$$
whereas $M^4/q>M^2/(2d)$. This proves (2).

**Correction to the proposed finishing step.** The unrestricted estimate for all dense increasing lists is false. The [odd-number example](Squares.md) has square prefix marks. Its $L(h)$ is at least a constant times $M^2\log M$ for every nonzero shift. It already has collisions, so it does not affect the packing theorem. [A stronger construction](SmallExcess.md) rules out even the relaxation $R(0)\le(2+\varepsilon)M^2$ with any fixed positive $\varepsilon$ independent of the density parameter $d$.

**What would finish the problem.** It suffices to consider lists with $R(0)\le2M^2$. For each fixed $d$, show that every sufficiently large strictly increasing list satisfying this extra bound and $dm>n$ admits a single shift $h$ of order at least $8d$ for which $L(h)\le M^2/(128d^2)$. Every valid list meets the added energy condition. The packing theorem would give a contradiction. This restricted estimate is unproved.

**How strong is this step?** The restricted version is equivalent, asymptotically, to showing $R(0)>2M^2$ for all such dense increasing lists without the extra bound. One direction follows immediately if there are no lists of low energy. For the other, note
$$
 R(0)=2M^2-M+\sum_{t\ne0}r(t)(r(t)-1).
$$
If $R(0)\le2M^2$ then $r(t)\le1+\sqrt M$ for $t\ne0$. The proof of (2) still works, replacing $3M$ by $3M+2M^{3/2}$, which is at most $M^2/(8d)$ for large $M$ at fixed $d$. Thus a small shift is impossible for *any* such low-energy list of sufficient size. This equivalence is a written observation. A direct proof that the total number of ordered pairs of distinct positive blocks with equal sum exceeds $M/2$ would already suffice. The original problem needs only one collision.

**Lean scope.** Jump357.packing and Jump357.obstruction prove the finite inequalities under the stated hypotheses on the set, without any conjectural input. Jump357.finish takes Jump357.LowEnergyTarget as an explicit argument. Finish357.Target and Jump357.LowEnergyTarget are alternative sufficient assumptions.

### A refinement using the number of large jumps

Here is a hand proof of a stronger necessary condition. Assume $M^2/q\ge\alpha>0$ and fix $0<\epsilon<1/4$. Set $K=\lceil 8/(\epsilon\alpha)\rceil$. If $A$ has distinct nonzero differences and $M$ is large enough in terms of $\epsilon,\alpha$, then for every $h$ of order greater than $2K$ there are at least
$$
 2(1-2\epsilon)M-8K
$$
distinct sites $z$ with
$$
 |U(z+h)-U(z)|\ \ge\ \frac{\epsilon\alpha}{16K}\,M.
$$
Thus the number of sites forced to have a jump of size proportional to $M$ can be brought arbitrarily close to $2M$ from below, by changing the proportionality constant.

To prove this, let $B$ contain the marks $b$ for which $U(b+kh)<\epsilon\alpha M/16$ throughout $1\le k\le K$. Suppose $|B|\ge\epsilon M$. The set
$$
 D_B=\{b-w:b\in B,\ w\in A,\ w\ne b\}
$$
has $L=|B|(M-1)$ elements. The $K+1$ translates $D_B+jh$ have sum of ordered pairwise intersection sizes at least $(K+1)^2L^2/q$ by Cauchy–Schwarz. Omitting the diagonal and dividing by $(K+1)^2$ leaves at least
$$
 L^2/q-L/(K+1)\ \ge\ 3L^2/(4q)\ \ge\ 3\epsilon\alpha |B|M/16.
$$
But for $1\le k\le K$,
$$
 |D_B\cap(D_B+kh)|\le M+\sum_{b'\in B}U(b'+kh).
$$
Indeed $b-w=b'-w'+kh$ gives a triple unless $w=w'$. In that case $b-b'=kh$ determines $b,b'$ uniquely, leaving at most $M$ choices. The same intersection size holds for $-kh$. For large $M$ each off-diagonal intersection is at most $\epsilon\alpha |B|M/8$, a contradiction.

Apply the same argument to $-h$. All but at most $2\epsilon M$ marks therefore rise from zero to at least $\epsilon\alpha M/16$ in at most $K$ steps in both directions. Each direction forces a jump of the stated size. If the progressions of two distinct marks intersect, their difference belongs to $\{jh:1\le |j|\le 2K\}$. Each such difference has at most one ordered representation. Removing at most $4K$ marks suffices to make the remaining progressions disjoint, proving the count.

This refinement is outside the formal replay. Proving a conflicting upper bound on the number of large jumps for strictly increasing lists remains open in this work.


**Sharpness for cyclic Sidon sets.** [An exact example](Sharpness/) gives $2M$ or $2M-2$ large jumps for every nonzero shift. The same note proves that no rotation of these near-maximal cyclic sets has increasing gaps for large sizes. The example tests the limits of the argument using only distinct differences.

## 3. A local criterion using three marks

Use the [power-saving result](Shifts/PowerSaving.md) for a hypothetical valid list of length at least $\delta n$. Work now modulo $N=4n^2+1$. It gives two separated sets $P,C$ of prefix marks, each of size $v\asymp_\delta n$, and a labeling $b$ of $P$. For
$$
 W(t)=\#\{(c,p,c',p')\in C\times P\times C\times P:
  c-p-c'+p'=t,\ b(p)\ne b(p')\}
$$
the result gives $W(t)\ge c_\delta n^2$ when the cosine conditions at a bounded number of frequencies hold, apart from $O_\delta(n^{1-\eta})$ shifts for some $\eta>0$. Validity forces $W(0)=0$.

Define the three-mark representation count
$$
 U(z)=\#\{(c,p,p')\in C\times P\times P:c-p+p'=z,\ b(p)\ne b(p')\}.
$$
Then $W(t)=\sum_{c'\in C} U(c'+t)$, and $U(c')=0$ at every $c'\in C$. For each qualifying nonexceptional shift, Hölder gives
$$
 \sum_{z\in\mathbb Z/N\mathbb Z}|U(z+t)-U(z)|^4
 \ \ge\ \frac{W(t)^4}{v^3}\ \gg_\delta n^5. \tag{3}
$$
There are many such shifts even within $1\le t\le H=\lfloor n^{1-\eta/2}\rfloor$. Partition $0,\ldots,H$ according to the phases of the bounded frequency set into arcs of width at most a quarter turn. Subtract the first member of a largest cell from every later member of that cell. This gives $\gg_\delta H$ distinct shifts satisfying the cosine conditions. The exceptions consume only $o(H)$ of them.

Consequently an upper bound
$$
 \frac1H\sum_{t=1}^H\sum_z |U(z+t)-U(z)|^4=o_\delta(n^5)
$$
for those windows and labels would contradict (3). This is a possible way to use average information without demanding a Fourier approximation at one prescribed shift. It is a strong requirement. For instance, residue-class fluctuations can contribute to the left side. I do not have this estimate.

[The additional Lean modules](Shifts/) include the finite theorem on exceptional shifts and a [comparison family](Shifts/Parabola.md) showing why a strictly convex limit is insufficient. The local argument with labels in this section is a written reduction.

## Reproduction

Run `sh replay.sh` to set up the pinned dependencies and compile the twelve Lean files. With the matching Lean binary and compiled Mathlib already on the search path, run `sh replay.sh --prebuilt`. [Replay.txt](Replay.txt) records a clean run of all twelve core modules with Lean 4.33.1 and warnings treated as errors. [JumpReport.txt](JumpReport.txt) isolates the axiom report for the packing results. The replay verifies the implication from the low-energy hypothesis. It does not prove the hypothesis.
