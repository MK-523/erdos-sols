# A strict uniform bound above 0.35

**Theorem proposed for review.** For $n\ge4$ points in the Euclidean plane with no collinear triple, $D(P)>0.3501n$.

Let $C=0.3501$ and suppose that $P$ is a smallest counterexample. Up to $n=516$ we have $\lfloor Cn\rfloor=\lfloor7n/20\rfloor$, so [SevenTwentieths.md](SevenTwentieths.md) suffices. From $n=1482$ the result follows from [Tail.md](Tail.md), since $(0.35032-C)1482>0.326$. Thus $517\le n\le1481$.

We give all changes to [Integer.md](Integer.md). Use $C=0.3501$ for the deletion inequality and all occurrences of the upper bound for $\alpha$. The same minimality argument works, with every two-point deletion preserving all labels. Apply [Radius.md](Radius.md) to obtain $z\le1+\sqrt{(n-6)t/6}$.

We still have $1/23\le\epsilon\le0.06$, now with $H+U+\Delta\le0.1509+3/517<0.157$. In the lower bound on $t$ use $0.351$ in place of $0.35$ under the radical. Indeed $0.06+\sqrt{0.351(0.18)}<0.312$ and $1.5-1/(46\cdot0.351)<1.44$. The numerical contradiction remains valid since $0.18+0.09+1.44^2(0.351)/5+0.0225+0.123(0.425)<0.5$.

For the upper bound on $t$, use $H\le0.1509+(3-Z_*^2)u$ with $u=1/n$. For $Z_*\le\sqrt3$ we can use $H\le0.157$. For $\sqrt3<Z_*\le3$ the product
$$
 (2+16Cx)(0.1509+(3-x^2)/1481)
$$
is increasing in that interval and is less than $2.763$ at $3$. Also $16H\sqrt{CU}<0.23$ by maximizing under $H+U\le0.157$. The bound on $V=\sqrt t/L$ from [Integer.md](Integer.md) now gives
$$
 0.237V^2\le0.23V+0.157(2.624),
$$
so $V<2$ and $t<8$.

The same local and corner tests apply. The file [rows3501.txt](rows3501.txt) covers every $n$ in the indicated range and every $t\in[0.015,8]$, with the improved upper bound on $z$. After verifying the inputs in [SevenTwentieths.md](SevenTwentieths.md), run `python3 check_3501.py` with assertions enabled. The program verifies 57 rows with 65,678 triangles inspected, maximum depth 12 and minimum corner margin exceeding $0.00000448$. Thus the necessary inequality for a smallest counterexample fails on every permitted rectangle. This is a computer-assisted argument. Its exact arithmetic checks are distinct from verification of its geometric deductions.
