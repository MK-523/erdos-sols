# Erdős 982 · Pinned distances in convex polygons

[Problem statement](https://www.erdosproblems.com/982) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean)

Write $D(p)$ for the number of distinct positive distances from $p$ to a finite planar set $P$ of size $n$. Must some vertex of every strictly convex $n$-gon satisfy $D(p)\ge\lfloor n/2\rfloor$?

**Status.** Partial results. The strongest proposed general bound here is $\lceil 4157n/10000-1/4\rceil$. An additional integer argument improves this guarantee by one at fifteen orders, including 22 and 24. The full conjecture remains open in this work. The geometric argument needs independent review. No priority claim is intended.

## Research notes

| Hypothesis | Result | Verification |
| --- | --- | --- |
| Arbitrary strictly convex polygon | [Consolidated proof](Piecewise.md) of $\lceil 0.4157n-1/4\rceil$ | [Exact checker](checkPiecewise.py), partial Lean proofs below |
| $n=22,24,27,34,39,46,51,58,63,75,87,92,104,116,128$ | [Integer bounds](Orders.md) of $10,11,12,15,17,20,22,25,27,32,37,39,44,49,54$ respectively | [Integer checker](checkOrders.py), [hand proof for 22](TwentyTwo.md) and [rank proof for 24](TwentyFour.md) |
| $n=26$ with at least two contact arcs of ten or more edges | [At least twelve distances](TwentyFour.md#5-extension-to-a-restricted-class-at-order-26) | [Rank chains](checkRanks.cjs) and integer checker |
| $2m$ vertices with enclosing contacts forming an acute triangle and separating arcs of $m-1,m-1,2$ edges, $m\ge4$ | [At least one sharp pin](Saturated.md), including arcs of $10,10,2$ at order 22, plus a restriction on $10,9,3$ | Written proof |
| $L=\max(1,(b^2-a^2)/s^2)$ and $n\ge 10^{100} L$ | [At least $n/128$ sharp pins](GrowingAnnulus.md) using reflections and [explicit estimates](EffectiveAnnulus.md) | Written proof |
| Two coordinate inequalities in an orthonormal frame | Each maximizer of $\lvert x\rvert$ meets the sharp target | [Lean proof](Coordinate.lean) for actual Euclidean distances |
| Squared radial width at most $6s^2/5$ for minimum separation $s$, $n\ge22$ | [At least half the points meet the target](Annulus.md), with a stronger count in odd order | Written proof |
| Coordinates in a real number field of odd degree, or the more general valuation condition | [Sum of the pinned counts at least $n^2/2$](Dyadic.md), for sets with no three collinear | Written proof |

The [reconstruction theorem](Reconstruction.md) extends the field criterion for one sharp pin to ratios of repeated lengths alone. In a counterexample the coordinates up to similarity can be recovered using at most $3n-6$ edges whose lengths repeat at an endpoint. [Further criteria](Val.md) use the rotations of tied pairs, the squared-distance form, and angles at a contact of the enclosing circle.

The formal result of [Yüksel](https://github.com/dorukyksl/erdos-982-lean/tree/26f26faceb5fce13354a0d599af9984e192d88c6) uses the coefficient $0.41525$. For example, at $n=32$ the proposed estimate gives 14 compared with 13 from $\lceil0.41525n-1/2\rceil$. At $n=22$ both general estimates give 9. The separate [integer proof](TwentyTwo.md) gives 10, one short of the target of 11. The proof builds on [Yüksel’s bisector argument](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md). The [consolidated proof](Piecewise.md) and [one exact checker](checkPiecewise.py) cover all orders directly. A [study of the limiting inequalities](Limits.md) identifies exact scalar obstructions and derives additional geometric corrections. The earlier estimates and refinements are retained to document the development. A [separate research draft](https://hexagonmath.org/2612.03846v3) proposes the full bound for sufficiently large polygons. Its asymptotic arguments are not used here.

Here $a,b$ are the minimum and maximum radii about any common center, $s$ is the minimum separation and a sharp pin reaches $\lfloor n/2\rfloor$. The [fixed-factor proof](FixedAnnulus.md) and the [independent rotation argument](AnyAnnulus.md) address fixed $L$ for sufficiently large $n$. The [growing-factor proof](GrowingAnnulus.md) also covers $L=o(n)$.

## Necessary conditions for a counterexample

* [Two nearby pins](TwoPins.md) and [the four-step test](FourSteps.md) give local criteria using the order of distances. The [weighted count](WeightedPins.md) strengthens the [six-pin criterion](SixPins.md). In a hypothetical 22-gon at least 14 directed lists must have a weak decrease among their first nine entries, at least six within eight, and those counts must sum to at least 22. [An example](Bisectors.md#why-the-existence-of-decreases-alone-is-insufficient) explains why a decrease alone says little.
* [Farthest targets](Farthest.md) gives a count of vertices that never occur as farthest targets. The note also constructs an abstract metric satisfying the strict crossing inequalities with only nine different distances at its best pin for order 22. This example cannot be a convex planar polygon.
* [Eight consecutive positions](Windows.md) uses [a 4,760-pattern certificate](checkWindows.py) to force dispersed repeated distances. Its [annulus application](WiderAnnulus.md) reaches the sharp target for squared radial width at most $2s^2$ when $n\ge22$, $3s^2$ when $n\ge50$, and $3.4s^2$ when $n\ge120$. A [convexity argument](AsymptoticAnnulus.md) and a [nine-position criterion](Nine.md) address longer windows.

## Verification

Run the following commands in this directory with Python 3.9 or newer, Node.js and Lean 4.33.1. Mathlib is pinned in [lakefile.toml](lakefile.toml).

```sh
python3 -B checkAdditive.py
python3 -B checkQuarter.py
python3 -B checkSharp.py
python3 -B checkDual.py
python3 -B checkEight.py
python3 -B checkJoint.py
python3 -B checkTails.py
python3 -B checkPiecewise.py
python3 -B checkOrders.py
python3 -B checkSixPins.py
python3 -B checkWeightedPins.py
python3 -B checkNine.py
lake update
lake build
```

The [ten-module and finite-check replay](https://github.com/MK-523/erdos-sols/actions/runs/51913949689) passed. The geometric input to the general bound is still a written argument. The 370 rectangles and 64 encoded choices of quadratic branches for the newest bound are checked in Python. The following list identifies what Lean proves, with earlier constants where indicated.

* [Coordinate.lean](Coordinate.lean) proves the special case below for actual finite subsets of the Euclidean plane.
* [Arm.lean](Arm.lean) proves the discrete gain from vertices and open edges in the quarter-offset proof, starting from the integer row counts.
* [Coupled.lean](Coupled.lean) and [Finite.lean](Finite.lean) use the earlier constants to derive the coupled estimate from row and chord counts, check the finite corrections, and prove the support cutoff.
* [Unequal.lean](Unequal.lean) proves the unequal-arm estimate. [Rectangle.lean](Rectangle.lean), [Certificate.lean](Certificate.lean) and [Long.lean](Long.lean) exclude the real long case with the restricted form of (7), using 319 closed rectangles.
* [Simple.lean](Simple.lean) and [Short.lean](Short.lean) check the initial quadratic reductions and exclude all 32 alternatives in the remaining case from their stated inequalities.

The [quarter-offset checker](checkQuarter.py) uses $c=.4155$. The [next checker](checkSharp.py) uses $c=.415505$, and the [two-cut checker](checkDual.py) uses $c=.41555$. The [weight-eight argument](Eight.md) uses $c=.41558$. The [two-regime calculation](Joint.md) and [previous proof](Bound.md) reach $c=.4156$. The [first tail refinement](Tails.md) reaches $c=.41565$. The [preceding computation](check4155.py) uses 316 leaves without the additive correction. The [earlier 0.4154 argument](Uniform4154.md) is retained for comparison.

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
