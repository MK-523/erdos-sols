# Sharp incidence mismatch at positive loss

**Formal statement.** [Sharp11Pair.lean](lean/Sharp11Pair.lean) combines the two estimates. Lean verifies the finite inequalities below, expressed using integer accuracy parameters. The asymptotic interpretation follows by taking the parameter arbitrarily large.

Let $N=k^2$, $d=k-c$ and $Q=k+c$. Assign the N vertices of a simple d-regular graph G distinct points and independently distinct lines in a projective plane of order q. Let F count ordered pairs $(x,y)$ where adjacency and incidence of the point of x with the line of y differ. Include the diagonal. Both added and deleted incidences count.

## Result

Take positive integers m and c with

$$c\ge2048,\qquad (48m)^2\le 2c+1.$$

* **Lower bound for every large k.** If $k\ge512(2c+1)^6$ and $q\le(d-2)^2$, then
  $$m F\ \ge\ (m-1)c^2(Q+1).$$
  This includes all projective planes in that range, with no field or polarity assumption. It also applies to graphs containing four-cycles. See [Sharp11All.lean](lean/Sharp11All.lean), theorem `Square.Geom.asym_lower`.
* **Matching examples at arbitrarily late k for each such c.** The same size conditions hold, $q=Q$, and one can take G to be four-cycle-free and use only deletions, with
  $$F=(c^2+2c)(k-c),\qquad m F\ \le\ (m+1)c^2(Q+1).$$
  See [Critical11Rows.lean](lean/Critical11Rows.lean), [Critical11Asym.lean](lean/Critical11Asym.lean) and [Sharp11Pair.lean](lean/Sharp11Pair.lean).

Thus the best possible leading constant in the uniform lower bound relative to $c^2(Q+1)$ is **one** as c increases in this range. The lower bound is universal in k. Attainment to leading order is along a sequence of roots for each loss. The result does not assert existence of a plane of order Q at other roots.

**Improved upper construction.** [Ramsey11.lean](lean/Ramsey11.lean), theorem `Square.General.sharp_examples`, uses the first interval of [Interval.md](Interval.md) instead. At $k^2$ the added set has size $(c-1)^2$. The exact distance is then $(c-1)^2(k-c+2)\le c^2(Q+1)$. This version and the older construction below have both been checked.

## Lower bound argument

If a plane has enough points, $q\ge k$. For $q\ne Q$ in the permitted range, the estimates in [Geom11Ambient.lean](lean/Geom11Ambient.lean) already force discrepancy greater than $N/4$ by total incidence count. The formal proof also uses the equivalent order reduction from [Geom11Full.lean](lean/Geom11Full.lean).

Consider the critical order $q=Q$. Set

$$h=2c+1,\quad t=c^2+2c,\quad L=8h^3,\quad b=q^2+q+1-k^2.$$

There are b omitted points B and b omitted lines D, with $b+t=h(q+1)$. Mismatches bound the sums of absolute degree errors on either side. We may assume $F\le h^2(q+1)$ since otherwise the conclusion follows immediately.

The concentration lemmas in [Geom11Peak.lean](lean/Geom11Peak.lean) give h points S each incident with at most L retained lines, and at most $2h$ lines J incident with more than L omitted points. Write w for the number of incidences between S and J, and z for the number between B and D.

The two estimates in [Geom11Sums.lean](lean/Geom11Sums.lean) and [Geom11Count.lean](lean/Geom11Count.lean) give

$$hb \le z+Lh^2+hL^2+(q+1)w,\qquad z+t(q+1)\le F+h(q+b).$$

For the first inequality count joins of S to B. On lines outside J through two or more selected points, charge repeated incidences to pairs in S. On retained lines outside J use the L bound at each selected point. On J use at most $q+1$ omitted points per incidence with S. The second inequality also follows by expressing the retained incidence count via inclusion-exclusion. Since $h^2\le L$ and $8L^2\le q$, combining gives

$$t(q+1)\le F+(3h+w)(q+1).$$

The improvement is to keep the parameter in the weighted pair bound variable. Set $u=48m$. The [weighted incidence inequality](lean/FaultWeights.lean) at weight one gives

$$u w\le 2hu^2+4h^2\le 6h^2.$$

Also $48m\le h$, hence $m(3h+w)\le h^2/4\le t$. Multiplying the preceding estimate by m proves $mF\ge (m-1)t(q+1)$. Since $t\ge c^2$, this is sufficient. The integer calculation is [Sharp11.lean](lean/Sharp11.lean).

## Matching construction

Take a field of characteristic two and order $q\ge c^2+1$. The Lean tower supplies arbitrarily large orders $2^{2^r}$. Take d labels A closed under $a\mapsto a+1$. Keep all affine points $(x,a)$ with $a\in A$, whose line labels have slope x and intercept a. Incidence between two such vertices is $a+b=xy$. Add $c^2$ ideal points with distinct nonzero slopes, each labeled by the vertical line at that slope. The vertex count is $dq+c^2=(q-c)^2$.

Split those slopes into a set T of size $2c-1$ and an inversion-closed set U of size $(c-1)^2$. Remove the loops at abscissa zero. Delete the edges $(0,a)\sim(t,a)$ for $t\in T$, and the matching $(u,a)\sim(u^{-1},a+1)$ for $u\in U$. For each selected slope s, the ideal point is adjacent to all d vertices with first coordinate s. The old degrees now equal d as well. The two labelings are injective, so two distinct vertices have at most one common neighbor by the projective plane axioms.

Each zero-abscissa row loses $2c$ incidences, including the diagonal. Each of the $c^2$ other selected abscissas contributes one lost incidence per label. Thus exactly $(c^2+2c)d$ ordered entries differ. See [Critical11Graph.lean](lean/Critical11Graph.lean), [Critical11Degree.lean](lean/Critical11Degree.lean) and [Critical11Distance.lean](lean/Critical11Distance.lean).

The result limits approximation by a full incidence matrix. It does not imply that arbitrary regular graphs are close to such a matrix, or that large loss is impossible.
