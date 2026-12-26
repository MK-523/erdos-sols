# A weighted bound for ordered collisions

Let $1\le a_1<\dots<a_m\le n$ be integers with $n\ge1$. A block is a nonempty interval of indices. Let $r(v)$ count blocks with sum $v$, and let
$$
 T=\sum_{v>0}r(v)(r(v)-1),\qquad
 J=\lceil\log_{4/3} n\rceil.
$$
Thus $T$ counts ordered pairs of distinct blocks with the same sum. We obtain
$$
 \boxed{9m\le \left(\frac{155}{48}+\frac{3\sqrt3}{4}\right)n
                +\frac74T+9\sqrt{2n}+3J+12500.}                 \tag{1}
$$
In particular, $T\le(m+1)/2$ implies
$$
 m\le\frac8{65}\left[
    \left(\frac{155}{48}+\frac{3\sqrt3}{4}\right)n+
    9\sqrt{2n}+3J+12500+\frac78\right].
$$
The leading coefficient is approximately $0.557317510442$. This forces $T>(m+1)/2$ at every fixed density strictly above this coefficient for all sufficiently large $n$.

**Verification status.** This is a self-contained written proof. The weighted argument and bound (1) have not been formally verified in Lean. The first five bands below give an explicit certificate. Section 6 improves the leading constant to $46976/84375$ using thirteen bands. The proof does not depend on the correctness or optimality of a numerical search. The bound leaves smaller positive densities open.

## 1. Accounting for ordered collisions

Put $S_0=0$ and $S_j=\sum_{i=1}^j a_i$. Use $(i,j]$ for the block with indices $i+1,\ldots,j$. In any unordered equality of distinct blocks we can order their ends $j<l$. Then
$$
 S_j-S_i=S_l-S_p,\qquad i<p,
$$
by positivity. If $j\ne p$, the companion equality is
$$
 S_p-S_i=S_l-S_j.
$$
This involution pairs each strictly separated equality ($j<p$) with an overlapping equality ($j>p$). The overlapping equality has larger common sum. Each such class keeps its largest endpoint $l$ and contributes one unit to $T/4$. An adjacent equality ($j=p$) is a class by itself worth half a unit.

In particular, any distinct strictly separated equalities with common sums above $n$ can each receive one unit. Neither member of their classes has sum at most $n$. Let $D$ be the total units of classes with at least one equality of sum at most $n$. If $C$ counts any collection of distinct strictly separated equalities with common sums above $n$, we have
$$
 D+C\le T/4.                                                   \tag{2}
$$

We use a simple variation estimate twice. For any positive integer $L$, put
$$
 V_l(L)=a_l-a_{\max(1,l-L+1)}.
$$
Then $\sum_{l=1}^m V_l(L)\le(L-1)n$, since each consecutive jump occurs in at most $L-1$ differences.

## 2. Weighted offers at sums up to $n$

For real $y>0$ define
$$
 w(y)=
 \begin{cases}
 2&1/2<y\le2/3,\\
 7&2/3<y\le1,\\
 0&\text{otherwise}.
 \end{cases}
$$
Define a target contribution $d(u)$ for $0<u\le1$ by
$$
 d(u)=
 \begin{cases}
 9&u\le1/5,\\
 \min\{9,\ \sum_{h=1}^4 w(hu)\}&u>1/5.
 \end{cases}
$$
We claim
$$
 \sum_{l=1}^m d(a_l/n)
 \le\frac83n+7D+9\sqrt{2n}+11754.                            \tag{3}
$$

At endpoint $l$, offer all final blocks ending there whose sums $v$ have $w(v/n)>0$. For each integer $v$ ever offered its first offer earns $w(v/n)$. Each additional offer can be matched to its first offer, giving an unordered equality at the additional offer's endpoint. All such equalities are distinct. The total earned from first offers is at most
$$
 2(n/6+1)+7(n/3+1)=8n/3+9.
$$

Let $b_l$ be the maximum length of a final block at $l$ of sum at most $n$. Ignore $l$ with $S_l\le n$, of which there are at most $\sqrt{2n}$ since $S_l\ge l(l+1)/2$. Otherwise the last $b_l+1$ terms have sum above $n$. Every suffix of $h\le b_l$ terms has sum greater than $hn/(b_l+1)$ by strict increase.

If $b_l\ge8$, use the offers of lengths $b_l,b_l-1,b_l-2$. All three have weight $7$. Charge $7/2$ for each repeat to its matched unordered equality. A two-element class pays at most $7$, and a class of one adjacent equality pays at most $7/2$. This earns at least $21/2>9$ including first offers.

For endpoints with $b_l\le7$, we can charge full weight to every repeat outside at most $1281$ exceptional endpoints. Indeed, suppose a match at $l$ is adjacent or overlapping, so the earlier block ends at $j\ge l-h$ where the later block has length $h\le7$. Write $k$ for the earlier length. The lengths differ since sums of a fixed length strictly increase with their endpoint.

* If $k>7$, then the last eight terms at $j$ sum to at most $n$, whereas those at $l$ exceed $n$. Since $l-j\le7$ and the sums of length eight increase, there are at most seven possible $l$.
* If $k\le7$, both blocks lie within the last fourteen terms at $l$. Their means differ by $v|1/h-1/k|\ge n/98$. Hence $V_l(14)\ge n/98$, giving at most $13\cdot98=1274$ possible $l$.

At all other such endpoints the matches are strictly separated, so their classes are distinct. Classes charged at different endpoints cannot coincide. The total charged for repeats in both cases is therefore at most $7D$.

To see that the offers suffice, if $a_l/n\le1/5$ then $S_l>n$ ensures $b_l\ge5$. The final blocks of lengths $b_l,b_l-1$ both have weight $7$. For $a_l/n>1/5$, compare each actual length-$h$ offer with $w(ha_l/n)$ for $1\le h\le4$. At most $h-1$ initial endpoints lack such a block. At each threshold $z\in\{1/2,2/3,1\}$, a discrepancy in the threshold comparison requires
$$
 a_{l-h+1}\le zn/h<a_l.
$$
There are at most $h-1$ such endpoints. We may thus ignore at most $4\sum_{h=1}^4(h-1)=24$ more endpoints. Outside these exceptions the earnings cover $d(a_l/n)$. Losing at most $9$ at each ignored endpoint gives (3), since $9+9(1281+24)=11754$.

## 3. Candidate windows above $n$

For $q\ge2$ an integer and $1\le A<B$, set
$$
 P=(A/(q+1),B/(q+1)],\qquad Q=(A/q,B/q].
$$
We will use only $P,Q\subseteq(0,1]$. For any interval $E$ write $N_E$ for the number of $a_i/n$ in $E$ and $h_E$ for the number of missing integers in $nE$. Define $\alpha_q=1$ for odd $q$ and $\alpha_q=2$ for even $q$.

For all integers
$$
 \frac{An}{q(q+1)}<t\le \frac{Bn}{q(q+1)}-1
$$
use the two candidate windows of integers, endpoints included,
$$
 P_t=[qt,qt+q],\qquad Q_t=[(q+1)t+1,(q+1)t+q].
$$
There are at least $(B-A)n/[q(q+1)]-2$ candidates. Their lower and upper windows belong to $nP,nQ$, respectively, and both sums equal $q(q+1)(t+1/2)\in(An,Bn]$. A completely present window gives a consecutive block of the actual list. Lower windows overlap only at shared endpoints and upper windows are pairwise disjoint. For even $q$, at most $2h_P+h_Q$ candidates are lost to missing terms.

For odd $q\ge3$, the loss can be reduced to $h_P+h_Q$. Mark each candidate whose lower window contains a hole. Join marked neighbors $t-1,t$ when their common endpoint $qt$ is missing. Each component of $s$ marked candidates has $s-1$ different shared holes. A hole belonging to two candidates joins them, so holes counted for different components are distinct.

A component with at least $s$ holes can lose all $s$ candidates. In any component with just $s-1$ holes, necessarily $s\ge2$. Pick one edge at $qt$ and restore one candidate by using
$$
 P'_t=[qt-(q+1)/2,qt+(q+1)/2]\setminus\{qt\},\qquad
 Q'_t=[(q+1)t-(q-1)/2,(q+1)t+(q-1)/2].
$$
The lower window lies inside $P_{t-1}\cup P_t$ and its only hole is the omitted $qt$, since the other shared holes are at least $q$ away. It gives a consecutive block of the actual list. The upper window lies in the interval spanned by $Q_{t-1},Q_t$. Both new sums equal $q(q+1)t\in(An,Bn]$. Retained upper windows, including replacements, are still disjoint because replacements in distinct components use disjoint spans and both original windows in each span were discarded. This proves the claimed loss, first charging at most $h_P$ for lower holes and then at most $h_Q$ for upper holes.

We now have equalities between blocks of lengths $q+1$ and $q$ with distinct upper windows. We will require strict separation.

* For $q=2,3$, take only indices $t\ge q+1$ from the start, losing at most $q$ candidates. The lower window then precedes the upper window, even in a replacement. If they are adjacent, their means differ by more than $n/[q(q+1)]\ge n/12$ and both lie within seven consecutive terms. At most $6\cdot12=72$ upper endpoints are possible by $V_l(7)$.
* If $P$ lies entirely below $Q$, take all candidate indices. At most one pair is adjacent because its upper window must start at the smallest present term of $nQ$.

In particular for $q=2,3$ with $C_{q,A,B}$ the resulting number of strictly separated equalities,
$$
 C_{q,A,B}+\alpha_q h_P+h_Q
 \ge\frac{(B-A)n}{q(q+1)}-2-q-72.
$$
Since $h_E\le n|E|+1-N_E$, rearrangement gives
$$
 \alpha_q N_P+N_Q
 \le\frac{(\alpha_q+1)(B-A)}{q+1}\,n+C_{q,A,B}+79.            \tag{4}
$$
Here $2+q+72+\alpha_q+1=79$ for both choices of $q$.

## 4. Five weighted bands

Take the following five rows. For each row multiply (4) by $c$. The last column gives the resulting coefficient of $n$.

| Row | $q$ | $A$ | $B$ | $c$ | $c(\alpha_q+1)(B-A)/(q+1)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | $9/8$ | 1 | $1/8$ |
| 2 | 2 | $3/2$ | $27/16$ | 1 | $3/16$ |
| 3 | 2 | $27/16$ | 2 | 2 | $5/8$ |
| 4 | 3 | $3/2$ | $9/4$ | 2 | $3/4$ |
| 5 | 3 | $9/4$ | $81/32$ | 1 | $9/64$ |

All counted equalities are distinct. Different $q$ give different block lengths, and at fixed $q$ the common-sum intervals are disjoint. Denote the total count without weights by $C_0$. The total weighted count is at most $7C_0$.

For each $u=a_i/n$, the next table displays its contribution to the left side of (3) and to the five weighted copies of (4). Each entry for a row is $c(\alpha_q\mathbf 1_P(u)+\mathbf 1_Q(u))$. Intervals are open on the left and closed on the right.

| Range of $u$ | $d(u)$ | 1 | 2 | 3 | 4 | 5 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(0,1/3]$ | 9 | 0 | 0 | 0 | 0 | 0 | 9 |
| $(1/3,3/8]$ | 7 | 2 | 0 | 0 | 0 | 0 | 9 |
| $(3/8,1/2]$ | 7 | 0 | 0 | 0 | 2 | 0 | 9 |
| $(1/2,9/16]$ | 2 | 1 | 2 | 0 | 4 | 0 | 9 |
| $(9/16,81/128]$ | 2 | 0 | 0 | 4 | 2 | 1 | 9 |
| $(81/128,2/3]$ | 2 | 0 | 0 | 4 | 2 | 0 | 8 |
| $(2/3,3/4]$ | 7 | 0 | 0 | 0 | 2 | 0 | 9 |
| $(3/4,27/32]$ | 7 | 0 | 1 | 0 | 0 | 1 | 9 |
| $(27/32,1]$ | 7 | 0 | 0 | 2 | 0 | 0 | 9 |

For the first line, $1/5<u\le1/4$ gives weights at least $2$ and $7$ at lengths three and four. For $1/4<u\le1/3$ use lengths two and three.

Put $R=(a,b]=(81/128,2/3]$. The table and $8/3+117/64=863/192$ give
$$
 9m-N_R\le\frac{863}{192}n+7(D+C_0)+9\sqrt{2n}+12307.         \tag{5}
$$
Simply using $N_R\le(b-a)n+1$ here gives the rational threshold $1739/3120$ under $T\le(m+1)/2$. We sharpen it by accounting for the holes in $R$.

## 5. Recovering the deficit in $R$

Start with $(a_0,b_0]=(a,b]$. At each of $J$ stages write $x=a_i$, $y=b_i$ and $s=x/(y-x)$. We start with $s=243/13>3$. Take the largest odd integer $q\le2s$ and put $\rho=1+1/q$. Then $q>2s-2\ge4s/3$, and
$$
 \rho<1+1/s=y/x<\rho^2.
$$
Use Section 3 with $A=(q+1)x$ and $B=qy$. Here $A>1$, and
$$
 P=(x,y/\rho],\qquad Q=(\rho x,y]
$$
are disjoint. Calling the resulting strict count $C_i^*$, the odd-$q$ loss bound and the at-most-one adjacency give
$$
 h_P+h_Q+C_i^*\ge n\left(\frac y{q+1}-\frac xq\right)-3.       \tag{6}
$$
Continue on $(a_{i+1},b_{i+1}]=(y/\rho,\rho x]$. The product of endpoints stays $ab$. The ratio of the new width to the old width is
$$
 \frac{2s/q+s/q^2-1}{\rho}
 <\frac32+\frac3{16}-1=\frac{11}{16}<\frac34.
$$
Thus $s$ increases and every stage has $q>3$. The intervals used in different stages are disjoint, so all holes charged are distinct and the equalities are distinct across stages. The block lengths distinguish them from the five rows.

The main term telescopes since
$$
 \frac y{q+1}-\frac xq=x+y-(y/\rho+\rho x).
$$
After $J$ stages the remaining width is at most $1/n$ and the endpoints straddle $\sqrt{ab}$. Their sum is at most $2\sqrt{ab}+1/n$. Writing $C_*=\sum_i C_i^*$ and adding (6) gives
$$
 h_R+C_*\ge n(a+b-2\sqrt{ab})-3J-1.
$$
Consequently
$$
 N_R\le n(b-a)+1-h_R
       \le n(2\sqrt{ab}-2a)+C_*+3J+2.
$$
Use this in (5). By (2), $7(D+C_0)+C_*\le7T/4$. Finally,
$$
 \frac{863}{192}+2\sqrt{ab}-2a
 =\frac{863}{192}+\frac{3\sqrt3}{4}-\frac{81}{64}
 =\frac{155}{48}+\frac{3\sqrt3}{4}.
$$
This proves (1).


## 6. A stronger rational bound from thirteen bands

Keeping the same argument but changing the weights gives the stronger estimate
$$
 \boxed{14m\le \frac{23488}{3375}n+3T+14\sqrt{2n}+20657.}       \tag{7}
$$
Consequently $T\le(m+1)/2$ implies
$$
 m\le\frac{46976}{84375}n+\frac{28}{25}\sqrt{2n}+\frac{41317}{25}.
$$
The new leading coefficient is $0.556752592592\ldots$. No iteration is needed for this bound.

**Verification status.** A finite linear program suggested the bands. The rational endpoints, coefficients and resulting threshold have been checked separately by exact fraction arithmetic. The tables below suffice to verify the certificate by hand, without assuming the linear program found an optimum. [WeightedCertificate.lean](WeightedCertificate.lean) verifies the combination of the thirteen inequalities, the base estimate and the deficit bound, including the final threshold. These estimates and the collision budget are explicit hypotheses of the arithmetic lemma. The proofs supplying those hypotheses are by hand. In the formal statement the denominator is 243000, $d=2D$, $C_i$ counts the pairs in row $i$, and $r$ is an integer upper bound for the initial loss.

### Revised base weights

In Section 2 replace the weights $2,7$ by $2,12$ and the cap $9$ by $14$, including in the definition of $d$. Call the resulting function $d'$. Its values are
$$
 d'(u)=
 \begin{cases}
 14&0<u\le1/3,\\
 12&1/3<u\le1/2,\\
 2&1/2<u\le2/3,\\
 12&2/3<u\le1.
 \end{cases}
$$
The three offers at $b_l\ge8$ now earn at least $3\cdot12/2=18$, and the two full-weight offers for $a_l/n\le1/5$ at $5\le b_l\le7$ earn $24$ outside the same exceptions. The first offers cost at most $2(n/6+1)+12(n/3+1)=13n/3+14$. Thus (3) becomes
$$
 \sum_l d'(a_l/n)\le\frac{13}{3}n+12D+14\sqrt{2n}+18284,       \tag{8}
$$
where $18284=14(1+1281+24)$.

### Certificate

Use the following copies of (4). For compactness, each row specifies $P=(s,t]$ directly, so $A=(q+1)s$, $B=(q+1)t$ and $Q=((q+1)s/q,(q+1)t/q]$. Each row is multiplied by $c$. Its contribution to the coefficient of $n$ is $c(\alpha_q+1)(t-s)$.

| Row | $q$ | $P$ | $Q$ | $c$ | Coefficient of $n$ |
| ---: | ---: | --- | --- | ---: | ---: |
| 1 | 2 | $(1/3,2/5]$ | $(1/2,3/5]$ | 1 | $1/5$ |
| 2 | 2 | $(14/27,8/15]$ | $(7/9,4/5]$ | 1 | $2/45$ |
| 3 | 2 | $(8/15,2/3]$ | $(4/5,1]$ | 2 | $4/5$ |
| 4 | 3 | $(2/5,7/12]$ | $(8/15,7/9]$ | 2 | $11/15$ |
| 5 | 3 | $(7/12,3/5]$ | $(7/9,4/5]$ | 1 | $1/30$ |
| 6 | 5 | $(1/2,8/15]$ | $(3/5,16/25]$ | 6 | $2/5$ |
| 7 | 5 | $(8/15,5/9]$ | $(16/25,2/3]$ | 3 | $2/15$ |
| 8 | 7 | $(245/486,14/27]$ | $(140/243,16/27]$ | 3 | $7/81$ |
| 9 | 7 | $(14/27,21/40]$ | $(16/27,3/5]$ | 1 | $7/540$ |
| 10 | 7 | $(14/25,140/243]$ | $(16/25,160/243]$ | 3 | $196/2025$ |
| 11 | 9 | $(1/2,63/125]$ | $(5/9,14/25]$ | 3 | $3/125$ |
| 12 | 9 | $(21/40,8/15]$ | $(7/12,16/27]$ | 1 | $1/60$ |
| 13 | 9 | $(16/27,3/5]$ | $(160/243,2/3]$ | 3 | $2/45$ |

For $q\ge5$ in this table, $q$ is odd and $P$ lies below $Q$. Section 3 therefore gives (4) even with error $2+1+2=5$ instead of $79$. We use the uniform error $79$ throughout. All rows have $A\ge1$ and the intervals $P$ at fixed $q$ are disjoint. Equalities from different rows are distinct by their common sum or their lengths, and (2) applies to their total number $C$.

For clarity, the next table sums the contributions $c(\alpha_q\mathbf1_P+\mathbf1_Q)$ by value of $q$. This is the entire partition of $(0,1]$ at the endpoints occurring in the certificate and in $d'$.

| Range of $u$ | $d'$ | $q=2$ | $q=3$ | $q=5$ | $q=7$ | $q=9$ | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(0,1/3]$ | 14 | 0 | 0 | 0 | 0 | 0 | 14 |
| $(1/3,2/5]$ | 12 | 2 | 0 | 0 | 0 | 0 | 14 |
| $(2/5,1/2]$ | 12 | 0 | 2 | 0 | 0 | 0 | 14 |
| $(1/2,63/125]$ | 2 | 1 | 2 | 6 | 0 | 3 | 14 |
| $(63/125,245/486]$ | 2 | 1 | 2 | 6 | 0 | 0 | 11 |
| $(245/486,14/27]$ | 2 | 1 | 2 | 6 | 3 | 0 | 14 |
| $(14/27,21/40]$ | 2 | 3 | 2 | 6 | 1 | 0 | 14 |
| $(21/40,8/15]$ | 2 | 3 | 2 | 6 | 0 | 1 | 14 |
| $(8/15,5/9]$ | 2 | 5 | 4 | 3 | 0 | 0 | 14 |
| $(5/9,14/25]$ | 2 | 5 | 4 | 0 | 0 | 3 | 14 |
| $(14/25,140/243]$ | 2 | 5 | 4 | 0 | 3 | 0 | 14 |
| $(140/243,7/12]$ | 2 | 5 | 4 | 0 | 3 | 0 | 14 |
| $(7/12,16/27]$ | 2 | 5 | 3 | 0 | 3 | 1 | 14 |
| $(16/27,3/5]$ | 2 | 5 | 3 | 0 | 1 | 3 | 14 |
| $(3/5,16/25]$ | 2 | 4 | 2 | 6 | 0 | 0 | 14 |
| $(16/25,160/243]$ | 2 | 4 | 2 | 3 | 3 | 0 | 14 |
| $(160/243,2/3]$ | 2 | 4 | 2 | 3 | 0 | 3 | 14 |
| $(2/3,7/9]$ | 12 | 0 | 2 | 0 | 0 | 0 | 14 |
| $(7/9,4/5]$ | 12 | 1 | 1 | 0 | 0 | 0 | 14 |
| $(4/5,1]$ | 12 | 2 | 0 | 0 | 0 | 0 | 14 |

The sum of the last column of the first table plus $13/3$ is $140921/20250$. The second table loses three units only in $(63/125,245/486]$. There are at most $(245/486-63/125)n+1$ terms there, so this costs at most $7n/20250+3$. Since $\sum c=30$ and $\max c=6$, the weighted sum of (4) together with (8) gives
$$
 \begin{aligned}
 14m&\le\frac{140921+7}{20250}n+12D+6C+14\sqrt{2n}
               +18284+30\cdot79+3\\
     &\le\frac{23488}{3375}n+3T+14\sqrt{2n}+20657.
 \end{aligned}
$$
Here we used $12D+6C\le12(D+C)\le3T$. This proves (7).

