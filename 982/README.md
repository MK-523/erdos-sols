# Erdős 982 · Pinned distances in convex polygons

[Problem statement](https://www.erdosproblems.com/982) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean)

Write $D(p)$ for the number of distinct positive distances from $p$ to a finite planar set $P$ of size $n$. Must some vertex of every strictly convex $n$-gon satisfy $D(p)\ge\lfloor n/2\rfloor$?

**Status.** Partial results. The strongest proposed general bound here is $\lceil 831n/2000-1/3\rceil$. The full conjecture remains open in this work. The geometric argument needs independent review. No priority claim is intended.

## Research notes

| Hypothesis | Result | Verification |
| --- | --- | --- |
| Arbitrary strictly convex polygon | [Base argument](Uniform4155.md) and [additive improvement](Additive.md) to $\lceil 0.4155n-1/3\rceil$ | [Exact checker](checkAdditive.py), partial Lean proofs below |
| Two coordinate inequalities in an orthonormal frame | Each maximizer of $\lvert x\rvert$ meets the sharp target | [Lean proof](Coordinate.lean) for actual Euclidean distances |
| Squared radial width at most $6s^2/5$ for minimum separation $s$, $n\ge22$ | [At least half the points meet the target](Annulus.md), with a stronger count in odd order | Written proof |
| Coordinates in a real number field of odd degree, or the more general valuation condition | [Sum of the pinned counts at least $n^2/2$](Dyadic.md), for sets with no three collinear | Written proof |

The formal result of [Yüksel](https://github.com/dorukyksl/erdos-982-lean/tree/26f26faceb5fce13354a0d599af9984e192d88c6) uses the coefficient $0.41525$. The stronger coefficient proposed here requires independent review. A [separate research draft](https://hexagonmath.org/2612.03846v3) proposes the full bound for sufficiently large polygons. Its asymptotic arguments are not used here.

## Verification

Run `python3 -B checkAdditive.py` with Python 3.9 or newer in this directory. It checks the two finite count expansions, the initial inequalities, all 32 quadratic branches and 319 closed rectangles. The [preceding computation](check4155.py) uses 316 leaves without the additive correction. The [earlier 0.4154 argument](Uniform4154.md) is retained for comparison.

The Lean files were tested with Lean 4.33.1 and Mathlib. [Coordinate.lean](Coordinate.lean) proves the special case below from its stated geometric hypotheses. The general argument has a different verification scope. [Coupled.lean](Coupled.lean) derives (6) from charging assumptions in the base argument. [Unequal.lean](Unequal.lean) derives (8) and the two alternatives. [Rectangle.lean](Rectangle.lean) bounds each polynomial on a rectangle. [Certificate.lean](Certificate.lean) checks the 319 leaves by kernel reduction. The full deduction from convex position has not been formalized.

## A two-coordinate criterion

Suppose that in some orthonormal frame the points of $P$ satisfy both inequalities whenever $|x_1|\le |x_2|$.

$$
 |y_1|\ge |y_2|,\qquad x_1^2+y_1^2\le x_2^2+y_2^2 .
$$

Every point $p$ maximizing $|x|$ sees each positive distance at most twice. Hence each such point sees at least $\lceil(n-1)/2\rceil=\lfloor n/2\rfloor$ distances. Convexity is unnecessary for this criterion.

**Proof.** Reflect the horizontal coordinate if needed so that $p=(C,T)$ with $C=\max |x|$. We have $|T|\le |y|$ everywhere. In each of the sets $y\ge 0$ and $y<0$ the horizontal coordinate distinguishes the points, since equal $|x|$ forces equal $|y|$.

Take two targets $(u,U),(v,V)$ in the same set, with $u<v$. Their common weak sign gives

$$
 2|T|\,|V-U|\le (|V|+|U|)|V-U|=|V^2-U^2|.
$$

Put $\delta=v^2-u^2$, $\eta=V^2-U^2$. The hypotheses give opposite weak signs for $\delta,\eta$ and $|\eta|\le|\delta|$. Thus the second squared distance minus the first is bounded above by

$$
 -2C(v-u)+\delta+\eta+|\eta|
 \le -2C(v-u)+|\delta|
 =(v-u)(|u+v|-2C)<0 .
$$

Indeed $-C\le u<v\le C$. The distances decrease strictly in each of the two lists. Each radius occurs at most once in either list. $\square$

## Examples

It suffices that $y^2=F(x^2)$ on the sample, where every secant slope of $F$ on the sampled values lies in $[-1,0]$. This includes ellipses with horizontal major axis. For context, see the conic result by NikitaSergeev07 cited in [Wu and Peng, reference 8](https://hexagonmath.org/pdf/2612.00258v1).

A nonconic example is the closed oval

$$
 4y^2=(1-x^2)(3-x^2),\qquad -1\le x\le 1 .
$$

Here $F'(s)=-1+s/2$ on $[0,1]$. The upper graph is strictly concave. With $h(x)=(1-x^2)(3-x^2)$ and $s=x^2$, the sign of its second derivative on $(-1,1)$ is the sign of

$$
 2hh''-(h')^2=8\big(s(s-3)^2-6\big)<0 ,
$$

since $s(s-3)^2$ increases from 0 to 4. Thus any finite sample of distinct points on the oval is in convex position. The criterion applies even when the sample lacks reflection symmetry.

## The remaining obstruction

It suffices to handle $n=2m$, since deleting any vertex of a $(2m+1)$-gon preserves the target $m$ for $m\ge2$. The triangle case is immediate. At each vertex of a putative even counterexample, write $a_j$ for the number of positive distances occurring exactly $j$ times. Then

$$
 \sum_{j\ge3}(j-2)a_j-a_1=2m-1-2D(p)\ge1.
$$

Every vertex needs a triple, and each singleton increases the required excess by one. A triple at every vertex is possible even in convex position, as illustrated by [Fishburn and Reeds](https://doi.org/10.1016/0925-7721(92)90026-O). The coordinate conditions above exclude triples at specific vertices. General convexity alone does not give those conditions.
