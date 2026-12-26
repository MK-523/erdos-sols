# Two paths at arbitrary endpoint with controlled small gaps

Let $T,E$ be disjoint sets of positive integers at most $m$, with $E$ nonempty and $s=\sum E$. Use both signs of $T$ and the positive signs of $E$. The goal is an ordering with all vertices, including zero, distinct in $[-m,m+s]$.

**Theorem.** Take any positive integer $d<\max E$. Suppose the least paired magnitude is $d$, or the first two paired magnitudes differ by $d$. Write $g_1,\ldots,g_N$ for the successive gaps after that start, counting from its largest magnitude. A desired order exists whenever
$$
 g_i+g_{i+1}\ge d \qquad(1\le i<N).
$$
In particular all gaps at least $d/2$ suffice. So do alternating gaps $1,d-1,1,d-1,\ldots$ when $d\ge2$. These results permit any single extra $s>d$ and arbitrarily large $d$. The proof generalizes the six constructions for endpoint two.

There is a second condition which can allow smaller spacings. Assume $d\ge2$ and take integers $c,C$ with
$$
 1\le c\le C<d,\qquad C<2c,\qquad C+d<4c.
$$
Every subsequent gap may be in $[c,C]$ or at least $d$. These conditions suffice as well. For example $c=C$ permits any fixed small gap strictly greater than $d/3$ interspersed with arbitrary gaps at least $d$.

A third sufficient condition is that every three consecutive gaps include at least one gap of size $d$ or more. The other gaps may be arbitrarily small.

Under any of these conditions let $c,C$ be the minimum and maximum gaps below $d$ when present. For a single extra $s\ne d$ the construction works already when
$$
 s>d-\min(c,d-C).
$$
If the tail is empty or ends in a gap of at least $d$, it works for any single $s\ne d$.

## The two paths

At the current level $h$, write $P,Q$ for simple words with endpoint $d$, with vertices in $[0,h+d]$ and $[0,h]$ respectively. Together $P,-Q$ realize the signed pairs through $h$. For a word $W$, let $W^*$ denote reversal, $V(W)$ its vertices including zero, $M(W)=\max V(W)$.

Call a gap small (S) if it is below $d$ and large (G) otherwise. Write $L_i$ for a nonnegative slack at each small gap $g_i$. The proof works whenever the following inequalities hold. In the list $p,q,r$ are small gaps and a letter G denotes any large gap. A string is consecutive and ends at position $i$.

* $L_i\le g_i$.
* For $p,q,r$ require $p+q+r\ge d+L_i$.
* For $\mathrm{S},p,q,r$ require $L_{i-3}+p>r$.
* For $\mathrm{S},p,q,\mathrm{G},r$ require $L_{i-4}+p>r$.

Under the first gap condition take $L_i=g_i$. The first two gaps of any triple have sum at least $d$. In the last two tests the small gap preceding $p$ and $p$ sum to at least $d>r$. Under the second condition take $L_i=C+1-c$, since this value is at most $c$, its sum with $c$ exceeds $C$, and $3c\ge d+C+1-c$. Under the third condition no string of three consecutive small gaps occurs. The last three tests are then vacuous. More generally the largest possible slacks can be used in the last two tests. Start at $L_i=g_i$, and if three small gaps $p,q,r$ end there reduce it to $\min(g_i,p+q+r-d)$. Reject a negative value or a failed test.

Use the following conditions.

* D means that both words miss all of $1,\ldots,d-1$.
* A means D and $P$ misses the open interval $(h,h+d)$.
* F, used after a small gap at position $i$, means $M(Q)\le h-L_i$.

If there are no small gaps put $c=d,C=d-1$ for the next invariant. All constructed words miss the open interval $(0,\min(c,d-C))$. Any initial paths satisfying A may be used. In particular take $P=Q=(d)$ at level $d$, or $P=Q=(y,-x)$ at level $y$ for the two least paired magnitudes $x<y$ with $y-x=d$.

Write $R_y(W)=(y,W^*,-y)$. The interior vertices are $y+d-V(W)$, yielding a simple path if $M(W)<y+d$ and $y\notin V(W)$. It has no positive vertex below $d$ if $M(W)<y$, and no vertex in $(y,y+d)$ if $W$ has no positive vertex below $d$. For $d=1$ each new $y$ can be handled by $(P,Q)\mapsto(R_y(Q),P)$, since the previous first maximum is at most $h+1\le y$. Henceforth $d\ge2$.

In each construction $i$ denotes the index of the last gap added. Letters in a string stand for successive gaps and can have different sizes. Every rule below uses both signs of each new magnitude once in $P',-Q'$. Exchanging the two old words negates their combined signed multiset, preserving the old pairs. The new level is the last added magnitude.

## Six constructions

**1. A followed by S or SS gives F.** Keep $Q$ unchanged and wrap $P$ successively at the new magnitudes $y$ and, if present, $z$. The first wrap works since $P$ misses $(h,h+d)$. The second works since the first wrapped word misses $(y,y+d)$. Every interior vertex of the first wrap is at least $y-h\ge c$, and of the second at least $z-y\ge c$. The unchanged $Q$ gives F since the last gap is at least $L_i$.

**2. D followed by G gives A.** For $y\ge h+d$ take $(R_y(Q),P)$. The old second maximum is strictly below $y$ and the old first maximum is at most $y$.

**3. Any paths followed by SG give D, and starting with D gives A.** With $y=h+p$ and $z\ge y+d$, take $(R_z(P),R_y(Q))$. Both old maxima are strictly below their respective wrapping labels, and $y+d\le z$.

**4. F followed by SSS, or any paths followed by GSS, give F.** Write $a=h+p$, $b=a+q$, $f=b+r$. Use
$$
 P'=(a,Q^*,-b,f,-a,b,-f),\qquad Q'=P.
$$
The translated set $a+d-V(Q)$ lies in $(d+r,a+d]$, since $M(Q)+r<a$. Indeed in the F case $r<p+L_{i-3}$, and in the G case $r<d\le p$. The other vertices are
$$
 0,\ d-q,\ f+d-q,\ d+r,\ f+d,\ d.
$$
They are distinct and outside that set, since $f+d-q=a+r+d>a+d$. The least positive vertex is $d-q\ge d-C$. Also $f-h=p+q+r\ge d+L_i$ by the slack test or $p\ge d$ and $r\ge L_i$, so $Q'$ gives F.

**5. D followed by SSS gives F.** With the same notation take
$$
 P'=(f,-b,a,Q^*,-a,b,-f),\qquad Q'=P.
$$
The translated set $a+r+d-V(Q)$ lies strictly above $r+d$ and strictly below $f+d$. The other vertices are
$$
 0,\ f,\ r,\ r+d,\ f+d,\ d.
$$
They are distinct since $0<r<d$ and $f>r+d$. The translated set misses $f$ since $Q$ misses $d-q$. Again $f-h\ge d+L_i$ gives F.

**6. D or F followed by SSGS gives F.** Write $a=h+p$, $b=a+q$, $y=b+g$, $z=y+r$, where $g\ge d$ and $p,q,r$ are small.

From D take
$$
 P'=(z,-y,P,y,-z),\qquad Q'=(b,-a,Q,a,-b).
$$
Besides $r+V(P)$ and $q+V(Q)$ the respective vertices are $0,z,z+d,d$ and $0,b,b+d,d$. The translated sets lie strictly below $z,b$ respectively, since $h+d+r<z$ and $h+q<b$. They miss $d$ by D and have least vertices $r,q$. We have $b+d\le z-r\le z-L_i$.

From F take instead
$$
 P'=(y,-a,b,-y,z,-b,Q,a,-z),\qquad Q'=P.
$$
Besides $g+r+q+V(Q)$ the first vertices are
$$
 0,\ y,\ g+q,\ y+q,\ q,\ z+q,\ z+d,\ d.
$$
These are distinct since $0<q<d\le g$ and $r>0$. The translated set lies strictly between $g+q$ and $y$, since $M(Q)+r<a$ follows from F and $r<p+L_{i-4}$. The least positive vertex is $q$, and $z-h\ge d+r\ge d+L_i$ gives F.

## Covering arbitrary gap strings and finishing

Call the empty prefix and every prefix ending with G boundaries. At each boundary D can be attained. After any positive number of consecutive S following it, up to the next G, F can be attained. The paths used for different prefix lengths need not be the same.

At the initial boundary use A and rules 1 and 5 for the first three lengths, and rule 4 for lengths larger by three. Suppose the next boundary follows $k$ small gaps and then G. If $k=0,1$, rules 2 and 3 from D yield A there. For $k\ge2$, apply rule 3 to the final SG from the prefix with $k-1$ small gaps to get D. For the next single S, use rule 1 if $k\le1$. Otherwise use the final SSGS by rule 6 from the prefix with $k-2$ small gaps, which has D or F. For two small gaps after this G use rule 4 on GSS from just before G. Three use rule 5 at the boundary, and every larger length uses rule 4 from three earlier. This proves both assertions.

Finally take $P^*$, the positive extras in increasing order and $-Q^*$. The outside vertex sets are $d-V(P)$ and $s+V(Q)$, within $[-h,d]$ and $[s,s+h]$. When $\max E>d$ all internal vertices of the middle word lie strictly between $d$ and $s$. For a single extra $s<d$, there are no internal vertices of the middle word. A collision of the outside sets would require two vertices, one of each word, summing to $d-s$. This is impossible when $0<d-s<\min(c,d-C)$ by the invariant, and under D whenever $0<s<d$.
