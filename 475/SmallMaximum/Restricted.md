# Restricting the crossing tests

**Theorem.** In [Short.md](Short.md), $n\ge24H$ suffices.

We retain the proof and notation of that note with the following changes. The first test $x\ne-u_{-\sigma}$ is kept for every candidate to which the selection test applies. Apply the three landing tests **only** if the consecutive edges $y,x$ are both crossing, meaning both go between a height below $a$ and one above $W-a$. This is the only case that uses those tests. In deciding which candidate to take we know $p,y$ and the proposed $x$, hence both edges.

There are at most
$$
 1+q+\lceil q/2\rceil
$$
exclusions. To see this, reflect a peak to a trough if needed, keeping the corresponding fixed path reflected as well. For a fixed sign of the candidate the designated magnitude $\alpha$ is fixed and $\alpha\ge a$. Write $y=-b$, $z=p-b<a$, $v=z+x>W-a$. The three candidate heights are
$$
 v+b-\alpha,\qquad v-\alpha,\qquad v .
$$
As $x$ varies the last two lie in disjoint ranges since $W-a<v\le W$ and $v-\alpha\le W-a$. They vary injectively and together exclude at most one candidate per vertex of the fixed path. The first height ranges over a translate of the half-open interval $(W-a,W]$. Consecutive vertices of the fixed path are separated by at least $a$, by minimality of the chosen magnitude $a$ in the cycle. No two consecutive vertices can therefore lie in this interval of width $a$. At most $\lceil q/2\rceil$ of its $q$ vertices can exclude a candidate for the first landing. Including the original single ban proves the estimate.

Keep $K=2q-2$ and use
$$
 F=K+1+q+\lceil q/2\rceil=3q-1+\lceil q/2\rceil\le4q .
$$
As before a good step has occurrence number greater than $K$ in its sign and at least $F$ later occurrences. The new exclusion bound ensures at least $K$ smaller same-sign labels remain later in the window, and the first $K$ smaller labels are already present on the left. Good steps still permit all the insertions of Short.md, including the two-edge case with both edges crossing.

Give the cycle a window of $23q$ labels. Trim $4q$ positions from each end when searching, so the center has length $15q$. At most $B=K+F$ bad positions remain in the center, since the first $K$ and last $F$ were necessarily bad. Under failure the unchanged count of runs in Section 4 of Short.md would give a central length of at most
$$
 2B+1+2K=14q-9+2\lceil q/2\rceil\le15q-8 .
$$
This is impossible. The side capacities and outward construction used in Short.md require only $4q$ labels on either side and hence still apply. The required $23H$ labels outside the cycles are available when $n\ge24H$.
