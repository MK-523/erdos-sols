# A radius tradeoff and a bounded-multiplicity case

Write $R_z=|\{|x-z|:x\in P\}|$ and $R(P)=\min_z R_z$. Allow radius zero. Let $D(P)\le Cn$ for a fixed $C$.

## A single circle

For a circle centered at $z$ of positive radius $c$ containing $m$ sites, put $t=R_z-2$. When $t\ge1$, for every fixed $\varepsilon>0$ we have
$$
 m\ll_{C,\varepsilon} n/t+n^{8/9+\varepsilon}t^{-1/9}. \tag{1}
$$
Consequently, if $R_z\ge\alpha n$ for fixed $\alpha>0$, then $m\ll_{C,\alpha,\varepsilon}n^{7/9+\varepsilon}$. This lemma allows collinear triples.

For the proof, choose just one source on each of $t$ distinct positive radii different from $c$. Use all $tm$ segments to the targets on the chosen circle. Each source has at most two targets at a prescribed length. Among ordered pairs of segments, at least
$$
 (tm)^2/(Cn)-2tm
$$
have equal lengths and different sources, by Cauchy–Schwarz. If $tm<4Cn$ the first term in (1) suffices. Otherwise take two additional targets independently, one on either side of each equality. This gives $\gg_C t^2m^4/n$ shifted equalities.

Use the curves of [RichCircle.md](RichCircle.md), §2, with both target radii equal to $c$. If $p$ is the angle of the original target, $q$ the additional target, and $b$ the source angle on radius $r$, put $h=p-q$ and $u=q-b$. Use $j,v,s$ on the other side. There are $O_C(n^2)$ points $(h,j)$ since each chord determines at most two directed differences on the target circle, and $O(t^2m^2)$ parameter lists $(r,u,s,v)$. Given the list and the point, one recovers the entire shifted equality. In fact $r$ determines $b$ by the source choice, then $u$ determines $q$, and $h$ determines $p$. The other side is recovered in the same way. As $r\ne s$, the irreducibility and bounded multiplicity argument there applies.

The four-parameter incidence estimate in that note thus gives
$$
 t^2m^4/n\ll_{C,\eta}
 n(tm)^{7/4+2\eta}+n^{4/3}(tm)^{4/3}+n^2+t^2m^2.
$$
The respective upper bounds on $m$ are $O_{C,\varepsilon}(n^{8/9+\varepsilon}t^{-1/9})$ for sufficiently small $\eta>0$, $O_C(n^{7/8}t^{-1/4})$, $O_C(n^{3/4}t^{-1/2})$ and $O_C(\sqrt n)$. Since $1\le t\le n$, the first bound dominates the last three.

## A consequence using the spatial argument for Erdős 98

**Proposed transfer of the argument in the preprint.** Fix $C,\alpha,\beta>0$ and an integer $B$. For sufficiently large $n$ there is no set of $n$ points with no three collinear, $D(P)\le Cn$, $R(P)\ge\alpha n$, and a subset $S$ of size at least $\beta n$ such that
$$
 |\{y\in S:|x-y|=d\}|\le B\qquad(x\in S,\ d>0).
$$
In particular if $R(P)\ge\alpha n$ and $D(P)=O(n)$ along a growing sequence, then for every fixed $B$, all but $o(n)$ pins have a circle about them containing more than $B$ points. Otherwise take $S$ to consist of a positive fraction of the exceptional pins.

We give the transfer details because the theorem of [Avezzano on problem 98](https://hexagonmath.org/pdf/2612.05244v1), denoted A, has a stronger circle hypothesis. This is an argument using the proof in A. Its main theorem and Lean formalization have different hypotheses. It should be checked alongside that proof.

Assume such a sequence exists. By [Motion.md](Motion.md) it suffices to produce condition (1) **of that note** on some positive fraction. Apply the spatial argument of A §§3–6 to $S$. The following verifies its inputs throughout passage to further positive-proportion subsets and similarities.

* The motion conclusions A (2.7) and (2.8) follow on the ambient set by [Motion.md](Motion.md), §2. They pass to any subset of fixed positive proportion, by monotonicity of hits and of copies and changing the implicit constants. Similarities conjugate the motion group. No lower bound on $R(S)$ is needed.
* For A §2.5 the line cap is unchanged. Any assignment between two sites of $S$ meets at most $B|S|$ other assignment lines, by choosing a second source and counting possible second targets at the required distance. This also works with a reflected input. Consequently deleting all assignments from motions with at least $|S|^{0.99}$ hits still costs $O(|S|^{2.12})$ comparisons. For reguli, the conic calculation there is unchanged except when the conic is a circle. In that case (1) above, with $\varepsilon=1/90$, gives $O(n^{71/90})$ sites since $R_z\ge\alpha n$ for every center. This exponent is below $0.99$. Thus the regulus cap is $O(\sqrt M)$ whenever the line allowance $M\ge|S|^{1.98}$, as required for A (2.11). A (2.12)–(2.13) follow with the same powers.
* In A §3 each pin law in a subset of size $m$ is dominated by $B$ times the normalized label counting measure with mass $1/m$ per label including zero. Each ordered segment has at most $Bm$ ordered targets. The same bound with the size of the target list in place of $m$ holds when the first target is restricted to that list. These facts give the domination on the limiting horizontal line, the bounds on total comparison mass and the bounded-density estimates for the agreement measures there. All constants may depend on $B$.
* In A §4 the list measure between two positive roots still has mass bounded below, since a single pin sees at least the target size divided by $B$ different distances to the other root. The row domination on cylinders uses at most $B$ partners per label. At the comparison step in §4 the number of ordered pairs within a cell matched into the same cell is at most $B$ times the cube of its size, by choosing both sources and the first target. All subsequent applications use a finite domination constant, together with the motion and line estimates above.
* The projection argument in A §5 is independent of the circle cap. In A §6 the same within-cell count applies to the rich comparisons in §6.3 and the final counting step. The bounds for lower richness are the line estimates already checked. This gives the same spatial power with constants allowed to depend on $B$.

Hence the conclusion of A §4 gives, after passage to a subsequence, a positive-proportion subset in a bounded chart with a weak empirical limit giving zero mass to every line. Applying A §6 with its parameter $1/4$ as in A §7.1 gives precisely the pair bound of [Motion.md](Motion.md), contradicting $R(P)\ge\alpha n$. This transfer uses the written arguments of A, including its spatial normalization and projection steps. No independent formal verification of those arguments is claimed.
