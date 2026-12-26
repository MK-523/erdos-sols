# An eight-point restriction at order 24

**Proposed result with a finite check.** Let $P$ have 24 points in the plane with no three collinear and $D(P)\le11$. Let $A$ be a nonempty proper subset with $a=|A|$. Assume

* the $u=D(A)$ lengths within $A$ are disjoint from the palette of lengths between $A$ and $P\setminus A$,
* $u\ge\lfloor a/2\rfloor$.

Then $a\le8$. If $a=8$ then $u=5$ and exactly six lengths occur between $A$ and the outside. Indeed the crossing count $v$ must satisfy $16(8-v)\le 8u$ as shown below.

The second hypothesis is automatic in a smallest counterexample of order 24. In particular, every class in a norm reduction as in [Residues.md](Residues.md) has at most eight sites at this order. Three classes would have to have sizes $8,8,8$, all using the same five internal lengths and the same six crossing lengths from each class to its complement. The argument also applies to a separated palette at a finer scale, provided the disjointness holds with respect to **all** sites outside the subset.

The result places a restriction on a potential counterexample. It leaves open both the existence of such a subset in general and the equal-class case.

## Witness count

Write $b=24-a$. Let $I$ count a pin in $P$ together with two distinct unordered targets in $A$ equidistant from that pin. Each target pair has at most two witnesses on its perpendicular bisector, so $I\le a(a-1)$. The pins inside $A$ contribute at least $a(a-1-u)$, since a nonempty class of size $s$ costs $\binom{s}{2}\ge s-1$. Hence the outside pins have a budget $au$. If $v$ is the number of crossing lengths then $u+v\le11$.

For $a\ge12$, the outside pins cost at least $ab(a/v-1)/2$ by Cauchy–Schwarz. Thus
$$
 11\ge u+v\ge u+\frac{ab}{b+2u}\ge\frac{a-1}2+\frac{ab}{23}>11.
$$
The function is increasing for $u\ge(a-1)/2$ since $23^2>2ab$, and $a>23/2$. For $8\le a\le11$ the simpler outside bound gives
$$
 b(a-11+u)\le b(a-v)\le au.
$$
At $a=10,11$ this already fails for $u\ge\lfloor a/2\rfloor$. At $a=9$ it gives $u\le5$, and at $a=8$ it gives $u\le6$.

## Four internal lengths

Use [Shinohara, Theorems 1.1(a) and 1.2(a)](https://www.sciencedirect.com/science/article/pii/S0012365X07006498). The first, due to Erdős and Fishburn, allows only four similarity types of nine-point four-distance sets, including the regular nonagon. The second allows the regular octagon, the regular heptagon with its center, eight-point subsets of the nine-point examples and at most one further type.

To dispense with any reliance on interpreting the figures, we identify the three nonregular nine-point types explicitly. Two examples have the following coordinates, with $(x,y)$ in this table denoting the point $(x/2,\sqrt3\, y/2)$.

| $y$ | First set, values of $x$ | Second set, values of $x$ |
|---:|---|---|
| $2$ | | $1$ |
| $1$ | $-2,0,2$ | $-2,0,2$ |
| $0$ | $-1,1,3$ | $-3,-1,1$ |
| $-1$ | $-2,0,2$ | $0,2$ |

The squared lengths $1,3,4,7$ have multiplicities $(16,9,7,4)$ and $(15,9,6,6)$ respectively by the squared-difference formula $((\Delta x)^2+3(\Delta y)^2)/4$. Both sets have at least two disjoint horizontal collinear triples. A third example consists of $r\omega^j$ with $\omega$ a primitive cube root of unity, $j=0,1,2$ and $r\in\{1,1+\sqrt3,-2-\sqrt3\}$. The squared lengths, computed as $(r-s)^2$ or $r^2+rs+s^2$, are $3,6+3\sqrt3,12+6\sqrt3,21+12\sqrt3$. Their ratios distinguish this example from the first two. The three triples at fixed $j$ are collinear. Thus any eight sites of each of the three nonregular types contain a collinear triple.

If $A$ is the regular octagon or is eight or nine vertices of a regular nonagon, each outside pin must repeat a length to them since $v\le7$. Their perpendicular bisectors are symmetry axes of the full polygon. For the octagon four of its eight axes already have two sites, so at most eight outside pins are possible. For the nonagon each of its nine axes has one vertex, with possibly one missing, allowing at most ten outside pins. This excludes all these cases.

For $a=8$ the outside pins cost at least $16$ witnesses, leaving at most $40$ of the possible $56$ for internal pins. The regular heptagon plus its center already costs $7\cdot3+\binom72=42$.

The remaining eight-site type must be Harborth's example in [check_h8.py](check_h8.py), with vertices $(\pm2,0),(0,\pm2)$ and $(\pm t,\pm t)$, $t=1+\sqrt3$, using independent signs. Indeed it has no collinear triple by inspection of the sides and diagonals of the two squares. The four squared lengths are $8,16,4t^2,8t^2$, and all pins have multiplicities $4,2,1$ in some order. It has a square hull, distinguishing it from all the remaining candidates above. Its internal witness count is $8(\binom42+\binom22)=56$, impossible. This excludes $u=4$.

## The two tight cases

For $(a,u)=(9,5)$ and $(8,6)$ there is equality in the simpler outside bound. All internal pins see every internal length and all outside pins see every crossing length to $A$. Every such class of targets in $A$ has size at most two, by equality in $\binom s2\ge s-1$. In particular every point of $A$ is an endpoint of a diameter of $A$ and hence an exposed vertex.

Here are the necessary conditions used in the finite check. Number vertices cyclically from zero. Replace the $u$ lengths by their ranks $0,\ldots,u-1$ and record each row starting at its own vertex, writing $-1$ there.

1. The row strictly increases to the maximum, takes that value once or twice, and strictly decreases afterwards. To see this, fix a vertex $x$ and its first diametral partner $y$ in one direction. For $p,q$ strictly between them in order $x,p,q,y$, let $t$ be a diametral partner of $q$. It lies on the opposite arc from $y$ to $x$ including $y$, since disjoint diameters must cross and $q$ is not a partner of $x$. In the quadrilateral $x,p,q,t$ the diagonal sum exceeds the sum of either pair of opposite sides, by strict triangle inequality at the intersection. In particular $|x-q|+|p-t|>|x-p|+|q-t|$, giving $|x-q|>|x-p|$. The other direction works identically. Between two diametral partners of $x$ on the remaining arc any vertex could be paired diametrally only with $x$ by the same crossing rule, and three such partners are excluded.
2. Each row uses every rank. For odd $a$ some vertex has two diametral partners by parity of the degree sum, so take it as vertex zero.
3. For rows based at two vertices, check symmetry and use the strict diagonal-sum inequality for two further vertices on one open arc between the base vertices. Reject if the two diagonal ranks, sorted, are both at most the corresponding ranks of the opposite sides. This uses only a necessary condition on the numerical lengths.
4. For any ordered quadruple $i,j,x,y$ the five lengths on $ij,ix,jx,iy,jy$ together with the bit recording whether $x,y$ are on the same side of $ij$ determine $|x-y|$. Indeed fix $i,j$ and choose one side for $x$. The circle intersections then specify both remaining points uniquely. The side bit follows from cyclic order. Reject a matrix if it gives two answers for the same data.

The check leaves the following numbers of labeled matrices. It uses neither coordinates nor floating-point distance tests.

| $a$ | $u$ | Possible individual rows | Matrices after steps 1–3 | After step 4 |
|---:|---:|---:|---:|---:|
| 9 | 5 | 32 | 1,524 | 0 |
| 8 | 6 | 112 | 932 | 4 |

In all four remaining matrices the row based two steps later is identical in its own cyclic coordinates. Thus shifting all vertices two steps preserves all distances and is induced by an orientation-preserving isometry, since a noncollinear triple determines it and cyclic order is preserved. This isometry has order four. Its orbits are two concentric squares. They have equal radii, since the larger square alone realizes twice the larger radius, which no site on a smaller square could attain. Every site has a diametral partner.

Each outside pin must now see eight sites in five lengths with exactly three doubled classes. It cannot lie on a radial line containing a vertex because the opposite vertex is also present. Each repeated pair in $A$ is reflected across the radial line of the pin. Passing to the opposite pair by central inversion pairs up these reflected pairs unless some repeated pair is itself antipodal. In that case its perpendicular bisector contains the other two vertices of its square, also impossible. Thus the number of repeated pairs is even, a contradiction.

## Reproducible check

Run the following JavaScript with Node.js. The two output arrays have the columns of the table. The assertion on the survivors checks the only additional information needed about them.

```js
function check(n, k) {
  const rows = []
  const mask = (1 << (k - 1)) - 1
  for (let l = 0; l <= mask; ++l)
    for (let r = 0; r <= mask; ++r)
      for (let t = 1; t <= 2; ++t) {
        if ((l | r) !== mask) continue
        const row = [-1]
        for (let i = 0; i < k - 1; ++i)
          if (l & (1 << i)) row.push(i)
        for (let j = 0; j < t; ++j) row.push(k - 1)
        for (let i = k - 2; i >= 0; --i)
          if (r & (1 << i)) row.push(i)
        if (row.length === n) rows.push(row)
      }

  function canExceed(a, b, c, d) {
    return Math.min(a,b) > Math.min(c,d) || Math.max(a,b) > Math.max(c,d)
  }
  // Two rows based at 0 and j. Check all pairs of columns x,y on one open arc.
  function compatible(a, b, j) {
    if (a[j] !== b[n-j]) return false
    for (let x = 1; x < n; ++x)
      for (let y = x + 1; y < n; ++y) {
        if (y < j && !canExceed(a[y], b[n+x-j], a[x], b[n+y-j])) return false
        if (x > j && !canExceed(a[x], b[y-j], a[y], b[x-j])) return false
      }
    return true
  }
  const ok = Array.from({length:n}, (_,j) =>
    j === 0 ? [] : rows.map(a => rows.map(b => compatible(a,b,j))))
  const picked = []
  function d(i,j) { return rows[picked[i]][(j-i+n)%n] }
  function consistent() {
    const seen = new Map()
    for (let i = 0; i < n; ++i)
      for (let j = 0; j < n; ++j) if (j !== i)
        for (let x = 0; x < n; ++x) if (x !== i && x !== j)
          for (let y = 0; y < n; ++y) if (y !== i && y !== j && y !== x) {
            const arc = z => (z-i+n)%n < (j-i+n)%n
            const key = [d(i,j), d(i,x), d(j,x), d(i,y), d(j,y), arc(x)===arc(y)].join()
            if (seen.has(key) && seen.get(key) !== d(x,y)) return false
            seen.set(key, d(x,y))
          }
    return true
  }
  let complete = 0, kept = 0
  function search(i) {
    if (i === n) {
      ++complete
      if (consistent()) {
        ++kept
        if (n !== 8 || !picked.every((v,j) => v === picked[(j+2)%n]))
          throw Error("Unexpected survivor")
      }
      return
    }
    next: for (let h = 0; h < rows.length; ++h) {
      if (n % 2 && i === 0 && rows[h].filter(x => x === k - 1).length !== 2) continue
      for (let j = 0; j < i; ++j) if (!ok[i-j][picked[j]][h]) continue next
      picked[i] = h
      search(i + 1)
    }
  }
  search(0)
  return [n,k,rows.length,complete,kept]
}
console.log(check(9,5), check(8,6))
```
