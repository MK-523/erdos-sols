# Erdős 1082 · Distinct distances without collinear triples

[Problem statement](https://www.erdosproblems.com/1082) · [Uniform bound](Uniform320.md) · [Affine bound](Affine354.md) · [Sharp concentric-circle theorem](AllRadii.md) · [Earlier checks](verify.py)

Let $P$ consist of $n$ points in the Euclidean plane, no three collinear. Part (i) asks whether the number $D(P)$ of distinct positive distances is at least $\lfloor n/2\rfloor$. **The general question is unresolved here.** The stronger pinned assertion in part (ii) has a known counterexample.

## General lower bound

The proposed result for $n\ge4$ is

$$
 D(P)\ge\frac{113}{320}n,\qquad D(P)>0.354n-1/3 .
$$

These are computer-assisted arguments for review. They build on [Yuxuan Zhou's explicit bounds](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex), which give $D(P)>0.345n$ for every $n\ge4$ and $D(P)>0.35n$ from $510{,}000$ onward, as summarized in [Section 4.1 of his paper](https://aixiv.online/pdf/2612.07813). In particular, the initial affine step reuses his numerical coefficient table. The later estimates use new interval records. No claim of priority or external review is made.

### Reading order

1. [Tail.md](Tail.md) introduces the notation, moment identities and energy method, proving $D(P)>0.35032n-0.326$ for $n\ge2$.
2. [Finite.md](Finite.md), [Through100.md](Through100.md) and [Small.md](Small.md) handle small orders. The last note gives a shorter alternative for 20 and 23 using the convex equality and six-distance classifications.
3. [Integer.md](Integer.md) explains how to use two lower bounds for the same local moment, one exploiting integral degrees. [Radius.md](Radius.md) controls the two largest distances by graph matchings. Together they yield [more than seven twentieths](SevenTwentieths.md) at every order from four onward.
4. [Affine.md](Affine.md) extends the verification to an unbounded quadrant. [Shifted.md](Shifted.md) uses a signed endpoint correlation to prove the $0.35064n-0.32$ bound.
5. [Diameter.md](Diameter.md) uses the fact that an exceptionally long distance can involve at most 15 sites in a least counterexample. It covers the remaining orders for $0.3504n$ and proves the rounded bound. The [239 records](rows3504.txt) cover all 1,197 integer orders from 137 through 1,333.
6. [Positive.md](Positive.md) uses the share of radial variance outside the unit circle to improve the affine estimate. It checks 127 rectangles and 217,448 triangles.
7. [UniformSplit.md](UniformSplit.md) covers the 84 remaining orders with 575 records and 332,270 triangles. This completes the earlier uniform bound.
8. [Coupled.md](Coupled.md) gives a separate proof of the affine bound for every order from two onward. It relates the degree of a point at a given distance to the vector and radius sums of its neighbors. The exact certificate checks 185,976 boxes.
9. [CenteredTail.md](CenteredTail.md) accounts for the cost of balancing large radii by small ones. Seven finite orders suffice for the uniform estimate $13n/37$.
10. [Paired.md](Paired.md) strengthens the truncation and certifies $0.353n-1/3$ for all $n\ge2$. [Order37.md](Order37.md) separately gives at least 14 distances for 37 points, using the diameter and three identities at each pin.
11. [Uniform19.md](Uniform19.md) proves the earlier $19n/54$ bound with a shorter sparse diameter proof and fourteen remaining orders.
12. [Order54.md](Order54.md) gives at least 20 distances on 54 sites. [Tangent.md](Tangent.md) reduces the uniform $0.3525n$ estimate to thirteen orders between 71 and 196.
13. [Affine354.md](Affine354.md) proves the current affine bound directly with 59 intervals and 421,515 boxes. [Orders196.md](Orders196.md) treats the intermediate orders using information about the diameter.
14. [SixSeventeenths.md](SixSeventeenths.md) proves the intermediate uniform estimate, using the previous bounds and a single new local certificate for the last four orders.
15. [Order34.md](Order34.md) gives at least 13 distances for 34 sites, excluding equality in the uniform estimate at that order.
16. [Orders68.md](Orders68.md) proves the 51- and 68-point exclusions. [Uniform320.md](Uniform320.md) gives the current uniform estimate using these results and a fresh coverage check for 42 orders. It gives a shorter reading and verification path.

The earlier [projection argument](Projection.md), [0.3501 bound](Uniform.md) and [0.3503 bound](Uniform3503.md) are retained for comparison. [Endpoints.md](Endpoints.md) proves a separate restriction on individual distance classes.

## Reproduction

The current estimates require these additional checks with Node.js supporting BigInt, using only built-in modules.

```sh
node check_coupled.cjs
node check_centered.cjs
node check_paired.cjs
node check_37.cjs
node check_uniform19.cjs
node check_54.cjs
node check_tangent.cjs
node check_affine354.cjs
node check_196.cjs
node check_617.cjs
node check_34.cjs
node check_68.cjs
node check_320.cjs
```

The JavaScript verifiers were tested in V8 with the repository inputs in memory. The paired, order 37 and uniform 19 checks cover 298,023 boxes, 210,632 boxes and 73,331 terminal triangles respectively. [search_coupled.cjs](search_coupled.cjs) illustrates the numerical coefficient search and is unnecessary for verification.

In this directory use Python 3.10 or later, standard library only, with assertions enabled. The first command runs the main numerical checks including the pinned example. The second also checks earlier estimates and repeats the interval arithmetic using alternative polynomial code.

```sh
python3 verify.py
python3 verify.py --all
```

The main diameter certificate inspects 157,092 triangles and 2,500 rectangles in a separate radius calculation. [replay.py](replay.py) and [replay_shifted.py](replay_shifted.py) reconstruct the quadratic coefficients by interpolation, multiply the polynomials explicitly and check coverage in reverse order. They share a weight-selection heuristic with the original programs. The latter replay verifies 101,825 terminal triangles for the diameter inequality. The different counts reflect different subdivisions and counting conventions.

For a second check of the local polynomials in the positive variance proof, run `node replay_positive.cjs`. This [BigInt replay](replay_positive.cjs) recovers the three quadratic forms from evaluations on rays and sums of rays, then multiplies their coefficients explicitly. It passed all 756 records in [positive.txt](positive.txt), [positive4.txt](positive4.txt) and [uniform_split.txt](uniform_split.txt), with 58,188, 163,340 and 249,773 terminal triangles respectively. Use the Python checks for parameter coverage, margins, and the auxiliary diameter bound.

In a Lean 4.33.1 environment with the matching Mathlib available, run `lean Cut.lean`, `lean Moment.lean` and `lean Positive.lean`. [Cut.lean](Cut.lean) proves the arithmetic implication for a two-part cut. [Moment.lean](Moment.lean) proves the integral degree penalty, an abstract shifted-moment inequality and the nonpositive cross term on all ordered pairs. [Positive.lean](Positive.lean) verifies the one-sided degree estimate from the positive part of the radial variance. The Lean proofs cover only those lemmas. The numerical scripts check inequalities and interval coverage. The geometric reductions, external inputs and the correspondence between proof and code require mathematical review.

## Cases of the half bound and other restrictions

* [Cuts](Cut.md) and [mixed lengths](CutRobustness.md) give restrictions on any least counterexample. [A valuation argument](Ramification.md) treats certain coordinate fields, including odd-degree real number fields, and classifies equality for the stated pinned average.
* [Odd ramification](OddRamification.md) proves the half bound for $n<8p$ under the stated valuation hypothesis in residue characteristic $p\ge11$, and a strict bound in residue characteristic zero. [Quadratic.md](Quadratic.md) extends the range to $n<p(p-1)+2$ for $p\ge31$. [WeightedLists.md](WeightedLists.md) proves this range for all $p\ge5$.
* [Residue classes](Residues.md) shows that a characteristic-two norm reduction of a least counterexample has either three or four equidistant labels, or at least five labels with each class smaller than $n/3$. It also treats the next scale of splitting for three equal classes over the four-element field.
* [Order24Cut.md](Order24Cut.md) restricts subsets with disjoint internal and crossing distance sets at order 24.
* [Many points on one circle](RichCircle.md), the [inverse argument](Inverse.md) and its [quantitative form](Quantitative.md) give a proposed sufficient threshold $n^{6/7-10^{-10}}$ for all sufficiently large $n$. The starting order has not been calculated.
* [Motion.md](Motion.md) gives a necessary condition involving concentric circles when a positive fraction satisfies the spatial hypothesis in the note. [RadiusTradeoff.md](RadiusTradeoff.md) gives a bound on one circle in terms of the number of radii around its center and treats a bounded-multiplicity case.
* [SpatialTransfer.md](SpatialTransfer.md), [RotationRank.md](RotationRank.md) and [Center.md](Center.md) give proposed structural restrictions on growing counterexamples, conditional on transferring parts of Avezzano's preprint. These include a common center for all isometries taking any fixed positive fraction of sites into the set, and rotations of bounded rank.
* [AllRadii.md](AllRadii.md) gives the sharp leading constant $(R-1)/2+2^{-R}$ for any fixed number $R$ of occupied positive radii about a point, with equality and stability results for angular differences. [Classification.md](Classification.md) gives a sharp leading constant of $9/8$ for three positive radii about one center and a construction attaining it. [Superlinear.md](Superlinear.md) proposes that $D(P)/n$ tends to infinity whenever every circle contains $o(n)$ sites, using the [spatial transfer and its review](TransferReview.md). Together these would force boundedly many concentric circles for any fixed linear bound on distances.
* [Asymptotic.md](Asymptotic.md) derives the half bound for sufficiently large orders under the stated preprint inputs. This supplies an alternative route to a conclusion already proposed by Zhou. No starting order is obtained.
* [RankGraph.md](RankGraph.md) uses intersections of cosine-law curves to restrict orbit sizes on radii of bounded multiplicative rank.
* [A regular polygon argument](Regular.md) gives the half bound for sets containing at least $(33/5)\sqrt n$ vertices of any single regular polygon.

## Part (ii)

[The exact eight-point check](check_h8.py) verifies the [known configuration of Heiko Harborth](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1082.lean) in $\mathbb Q(\sqrt3)$. Each pin determines three distances, whereas the set determines four. This refutes part (ii) and is consistent with part (i).
