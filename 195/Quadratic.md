# A quadratic cost for interleaving the parities

This strengthens [the parity obstruction](Split.md). There is **no ordering assumption within the two windows** below. In particular both parities and both signs may be interleaved.

Let $t:\mathbb Z\to\mathbb N$ be injective. Fix a positive integer $m$, and an integer $M\ge6m$ so large that all points of magnitude below $6m$ precede all points of magnitude at least $M$. Choose any prefix $P=\{x:t(x)\le L\}$ containing $[-M-6m,M+6m]$, and a bound $n$ on its magnitudes. Such choices exist for every $m$.

Choose parities $r,i$ independently. Count the following unordered pairs, with their members identified by parity.

* In $P\cap\{|x|\ge M\}$ count every pair of opposite parity where the point of parity $r$ comes **second**.
* In $[-5n,5n]\setminus P$ count every pair of opposite parity where the point of parity $i$ comes **second**.

Let $E$ be the sum of the two counts. Let $H$ count the ordered odd-step four-term progressions whose **first two** points have magnitude at most $n$. The last two then have magnitude at most $5n$.

**Theorem.** $E+H\ge m^2$.

In particular, if the order avoids odd-step four-term progressions, even the best choice of the two preferred parities leaves at least $m^2$ reversed pairs. This applies to every enumeration that could solve the avoidance problem. The bound is quadratic in $m$. We make no claim that $m$ is comparable to the outer radius $n$.

[Quadratic.lean](Quadratic.lean) proves the inequality for any finite lists covering the indicated pairs and progressions. Taking lists without repetitions gives these counts.

## Proof

Write $F$ for the parity $i$ and $D$ for the other parity. Among points of $P$ of magnitude at least $M$, call all points eligible if $r=i$, and only $D$ points eligible otherwise. Choose the $m$ eligible points of largest magnitude, breaking ties arbitrarily, and call this set $T$. The required interval inside $P$ guarantees enough of either parity.

For each $x\in T$, form a row of $3m$ starting pairs $(a,b)$.

* If $x\in D$, take $b=x$ and let $a$ run over the $F$ points of sign opposite to $x$ with magnitude below $6m$, including zero if available.
* If $x\in F$, we have $r=i$. Take $a=x$ and let $b$ run over the $D$ points of sign opposite to $x$ with magnitude in $[M,M+6m)$.

These $3m^2$ initial pairs are distinct. The size of $a$ tells us which of the two rules was used. All have $a\in F,b\in D$ and both terms in $P$. Write $c=2b-a$ and $d=3b-2a$. Both are larger in magnitude than $x$, and have respective parities $F,D$.

Discard a pair if $d\in P$, or if $r=i$ and $c\in P$. Each such continuation is eligible, hence belongs to $T$ by maximality. In a fixed row every $c$ is different and every $d$ is different. Thus each row loses at most $2m$ pairs, leaving at least $m^2$ in total.

For each remaining pair, $d$ lies outside $P$. There are three ways for the four points to fail to be in order.

1. If $b$ precedes $a$, the small-$a$ case is excluded by the choice of $M$. Hence $r=i$ and $(a,b)$ is a reversed pair in the first window.
2. If $c$ precedes $b$, then $c\in P$ and $r\ne i$ by the discard rule. The pair $(b,c)$ is reversed in the first window.
3. If $d$ precedes $c$, the pair $(c,d)$ is reversed in the second window.

Any reversed pair charged this way determines the entire progression. In the first window the choice $r=i$ or $r\ne i$ distinguishes cases 1 and 2. In the second window only case 3 is possible. Thus each reversed pair is charged at most once. The remaining progressions contribute separately to $H$. This proves the inequality.
