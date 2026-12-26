# Localizing the vacancies and counting the crossings

Let $f(n)$ be the maximum size of an increasing list of positive integers at most $n$ with all nonempty consecutive sums distinct. Using the same finite checks as [Triad.md](Triad.md), we obtain
$$
 \boxed{ f(n)\le \frac{106}{225}n+0.080640\sqrt n+O(n^{1/4}). }
$$
This is a hand proof using the earlier computer-assisted price estimates. It has not been verified in Lean. It does not establish $f(n)=o(n)$.

There are two refinements of the count. Each start for which we cannot take two crossings contributes an extra unselected event in the first part of the price scan. This alone gives a coefficient below $0.096119$ on $\sqrt n$. Counting additional events on the intervals between groups of such starts gives the displayed result.

## 1. The input and the dependence on the scan rate

Use the notation of [FullCross.md](FullCross.md), [Triad.md](Triad.md) and [Suffix.md](Suffix.md). Write $1\le a_1<\cdots<a_k\le n$, $S_i=\sum_{j=1}^i a_j$, $S_0=0$. Let $u$ count the early endpoints, those with $a_j\le n/5$ and $S_j\le n$. In particular $u\le\sqrt{2n}$.

In $(n/2,n]$ the terms and the sums of adjacent terms from $(n/3,n/2]$ are marked. All other integers in this range are vacancies. A vacancy has price 6 or 12, and always costs 6 above $3n/5$. Write $P$ for total price. Let $H$ count missing terms in $I=(n/2,9n/16]\cap\mathbb Z$. The middle vacancies are those in $(2n/3,3n/4]$. The scan assigns certain middle vacancies to disjoint runs of 21 occupied positions. Write $R$ for the number of free middle vacancies, those left after this assignment.

For generality, take a fixed rate $r\ge1$ for which the scan proves
$$
 4H+6R\ge rn/16-O(1). \tag{1}
$$
We assume this estimate at every integer threshold, for the assignments in Triad, with a uniform error. The rate $r=1$ follows from Triad (2). For instance, a finite prefix check with weights $4b,6b$ and target $a$ per position gives $r=a/b$ by the same decomposition, provided the terminal deficit is bounded. Only the global bound (1) needs the specified rate. For the shorter intervals we use the original rate 1. Put
$$
 c=c_r=\frac{106}{225}-\frac{r-1}{192},
 \qquad
 p_r=\frac{26}{75}+\frac{r-1}{16},
 \qquad c=\frac12-\frac{p_r}{12}.
$$
We take $c>0$. All constants implicit in the proof are uniform over valid lists and may depend on the fixed scan bounds.

The first part of the price scan uses ticks $F=(3n/2,9n/5]$. Split this into $A=(3n/2,27n/16]$ and $B'=(27n/16,9n/5]$. A vacancy $y\in(n/2,2n/3]$ has tick $3y$ and type $H$ in the event word. A vacancy $y\in(3n/4,n]$ has tick $2y$ and type $U$. The selected events are the consecutive pairs and triples of terms in $(n/4,n/3]$. They alternate. In particular, if $Z$ counts any distinct unselected $U$ events in $A$, then
$$
 P_A=P_F-P_{B'}\ge12H-6+6Z . \tag{2}
$$
Indeed each unselected $H$ event in $A$ costs 12. Each selected $H$ costs 6 and, with at most one exception, is accompanied by a distinct selected $U$ in that interval. This leaves all $Z$ unselected events available for the extra count.

The other price inputs of Triad (1) are
$$
 P=P_F+P_W+6R,\quad
 P_F\ge 11n/50-O(1),\quad P_{B'}\ge33n/400-O(1),\quad
 P_W\ge11n/100-O(1).
$$
Combining (1) and (2) gives
$$
 \begin{aligned}
 P&\ge\tfrac23P_F+\tfrac13P_{B'}+P_W+rn/16+2Z-O(1)\\
  &\ge p_r n+2Z-O(1). 
 \end{aligned} \tag{3}
$$

We use the funding argument of FullCross Section 2 in the following form. If $N$ distinct vacancies above $3n/5$ are unused for funding the original terms, then
$$
 12k+P+6N\le 6n+12u+O(1). \tag{4}
$$
This is Suffix (2) with any such collection in place of $W_0$. To see the accounting directly, each vacancy has 12 units and pays its own price. The original funding uses the balances on a designated set of vacancies to pay 12 per term at most $n/3$, with a shortfall at most $12u+54$. Each of the $N$ unused vacancies has a balance of 6. The slot count in FullCross Section 1 gives (4). A vacancy can contribute its price to (3) and its remaining balance to (4).

One detail of the original funding can be simplified. At a non-early endpoint with term at most $n/5$, let the longest suffix of sum at most $n$ have length $m\ge5$. The sums of that suffix and its final $m-1$ terms exceed $mn/(m+1)$ and $(m-1)n/(m+1)$, respectively. Thus both cost 6, so just these two suffice to fund the endpoint. The longer one exceeds $5n/6$. At an eligible endpoint in $(n/5,n/4]$ the triple and quadruple are used, with the quadruple exceeding $4n/5$. The selected pairs and triples in the higher band lie outside the middle range. Consequently **at most one middle vacancy per endpoint is needed for funding**. An assignment to a run of 21 affects where the price was counted and does not itself consume the balance.

From (3) and (4) with $Z=N=0$ we have $k\le cn+u+O(1)$. Applying this to the initial segment through $a_i$, with the threshold changed to $a_i$, gives
$$
 i\le ca_i+\sqrt{2a_i}+O(1). \tag{5}
$$

## 2. Forcing many terms below a threshold near $2n/9$

Let $L=\lceil110\sqrt n\rceil$. We take $n$ sufficiently large throughout. With $s=\lfloor n/2\rfloor+1$, the interval $J=[s,s+L)\cap\mathbb Z$ lies in $I_*$ of Triad Section 2. Let $H_J$ count its missing terms and $R_J$ the free vacancies in
$$
 K=[\lceil4s/3\rceil,\lceil4(s+L)/3\rceil)\cap\mathbb Z .
$$
The successful prefix decomposition of Triad (3), including its remainder estimate, gives $4H_J+6R_J\ge L-25$. All successful prefixes use the same assignment of middle vacancies, and their associated intervals lie in $K$.

The initial portion of $F$ before tick $3(s+L)$ contains precisely the $H$ events from $J$. By alternation its price is at least $12H_J-6\ge3L-18R_J-O(1)$. The remainder of $F$ has at least $3n/10-3L-O(1)$ ticks. The estimate $11/15$ per tick up to an additive constant for every subinterval of $F$ in FullCross Section 5 gives
$$
 P_F\ge11n/50+(4/5)L-18R_J-O(1).
$$
Substitute in the first line of (3) with $Z=0$ and average with the second line at $Z=0$. The result is
$$
 P\ge p_r n+(4/15)L-6R_J-O(1). \tag{6}
$$
Define
$$
 d=\frac{2n}{9}+\frac49(L+1),\qquad
 t=\#\{i:a_i\le d\}.
$$
A funding triple from the band $(n/5,n/4]$ with sum in $K$ has first term at most $d$ because its average is at most $4(s+L)/9$. Its endpoint has index at most $t+2$. The smaller band only uses endpoints of index at most $t$. Since each such endpoint needs at most one middle vacancy, at least $R_J-t-2$ vacancies from $K$ remain unused for funding. Use (4) and (6) to conclude
$$
 k\le cn+u-L/45+t/2+O(1).
$$
If $t\le2\sqrt n$, this is at most $cn+O(1)$ since $110/45>1+\sqrt2$. Henceforth suppose $t>2\sqrt n$. Then $S_t\ge t(t+1)/2>2n$, and every term through index $t$ is at most $d\le0.223n$ for all sufficiently large $n$.

## 3. Two crossings and the price of a missing crossing

Let $v$ count the early endpoints with $S_j\le3n/5$. Reserve the specific slots of Suffix (3), the prefixes for $v<j\le u$ and the suffixes $S_j-S_1$ for $v+1<j\le u$. These give at least $2(u-v)-1$ distinct unused vacancies above $3n/5$. We do not reserve all of $W_0$, since some later choices might also belong to that set.

For each start mark $i$ with $3\le i<v$ and $a_i\le n/150$, let $j=j(i)$ be the first index with
$$
 S_j-S_i>3n/5.
$$
Only $O(1)$ of the $v$ starts are excluded, since $S_v\le3n/5$. We have $j+1\le t$ because $S_{t-1}>2n-d$ and $S_i\le3n/5$. The first crossing $y_i=S_j-S_i$ is at most $3n/5+d$. Moreover
$$
 S_j-S_{i-3}\le 3n/5+d+3a_i<n.
$$
It is therefore unused for the original funding. Indeed, at endpoints with term at most $n/5$ it can be extended by three preceding terms while staying at most $n$, so it is outside the three longest suffixes of sum at most $n$. At endpoints with term greater than $n/5$ it contains the term $a_{i+1}\le n/5$ since $i<v$, so it was not used as a sum wholly in a higher band. The same reasoning applies to the second crossing $S_{j+1}-S_i$ whenever
$$
 S_{j+1}-S_{i-3}\le n.
$$
Both sums, whenever taken, are vacancies since they exceed $3n/5$ and use only terms at most $d<n/4$. Their intervals are distinct from those of the Suffix payments, whose start marks are 0 and 1. They are also distinct from one another by the start mark and the endpoint. Validity now gives distinct values.

Call the start bad if $S_{j+1}-S_{i-3}>n$, and let $B$ count these bad starts. We have found at least $2u-B-O(1)$ slots for (4). Each bad start has
$$
 y_i> n-a_{j+1}-3a_i\ge (1-0.223-0.02)n>3n/4,
 \qquad
 y_i\le 3n/5+d<27n/32.
$$
It therefore gives a distinct unselected $U$ event in $A$. The event cannot be a selected triple since the terms through $t$ are at most $d<n/4$. If we can exhibit $E$ further distinct unselected $U$ events in $A$, separate from these $B$ events, take $Z=B+E$ in (3). Substituting in (4) yields
$$
 k\le cn+B/3-E/6+O(1). \tag{7}
$$
This is the first improvement from counting the price of a bad crossing as well as its unused balance.

## 4. Short separated intervals of prefix sums

Group the bad starts by their index $j$ and define
$$
 A_j=S_{j-1}-3n/5,\qquad B_j=S_{j+1}-n .
$$
The use of $B_j$ as an endpoint here is distinct from $B$, the number of bad starts. Each bad start $i$ in group $j$ satisfies
$$
 S_i\ge A_j,\qquad S_{i-3}<B_j. \tag{8}
$$
By subtracting the first-crossing bound from the bad-start condition we get
$$
 a_j+a_{j+1}>2n/5-3a_i\ge0.38n .
$$
Thus $a_{j+1}>0.19n$, and $a_j>0.38n-d>0.15n$. There are only $O(1)$ groups since $n<S_{j+1}\le 6n/5+2d$ and the possible values of $S_{j+1}$ for distinct groups are separated by more than $0.19n$.

Remove the first four bad starts in increasing order from each group, or all if there are fewer. For each remaining start $i$ use the term of index $m=i-3$. These indices are distinct. Both $S_{m-1}$ and $S_m$ lie in $[A_j,B_j)$ by (8), since $i-4$ is at least the first bad start of the group. In particular $A_j<B_j$ for every retained group. The group sum of the terms $a_m$ is bounded by the interval length. Put
$$
 \ell_n=2d-2n/5=\ell n+O(\sqrt n),\quad \ell=2/45,
 \qquad
 g_n=2n/5-d=g n+O(\sqrt n),\quad g=8/45=4\ell .
$$
The length of each retained interval is at most $\ell_n$, and the gap to the next retained interval is at least $g_n$ because $A_{j+1}-B_j=2n/5-a_{j+1}$. All the charged intervals $[S_{m-1},S_m]$ are in $[0,3n/5]$.

Number the retained groups in increasing order of $j$ by $h=1,\ldots,q$, writing $j_h$ for the corresponding index, $b_h$ for its retained count and $m_h$ for its smallest charged index. Then
$$
 B=\sum_{h=1}^q b_h+O(1),\qquad
 a_{m_h}\le\ell_n/b_h . \tag{9}
$$
The last bound follows from monotonicity and the group sum. All group counts are $O(\sqrt n)$ since they use only indices at most $v$.

## 5. More unselected events between the groups

Consider two consecutive retained groups $h-1,h$ with endpoints $j'=j_{h-1}$ and $j=j_h$. On the prefix-sum axis, take the following two intervals lying in the gap $[B_{j'},A_j)$.
$$
 \begin{aligned}
 &[B_{j'},B_{j'}+D_n), &&D_n=n/4-d=n/36+O(\sqrt n),\\
 &[A_j-C_n,A_j), &&C_n=27n/32-3n/5-d=(31/1440)n+O(\sqrt n).
 \end{aligned}
$$
They are inside the gap for large $n$ since $C_n+D_n<g_n$. For any mark $S_s$ in the first interval take the sum $S_{j'}-S_s$. Its bounds are
$$
 S_{j'}-S_s>n-a_{j'+1}-D_n\ge3n/4,\qquad
 S_{j'}-S_s\le n-a_{j'+1}<0.81n<27n/32.
$$
For any mark $S_s$ in the second interval take $S_j-S_s$. Its bounds are
$$
 S_j-S_s>3n/5+a_j>3n/4,\qquad
 S_j-S_s\le3n/5+a_j+C_n\le27n/32.
$$
These are nonempty consecutive sums, since the displayed positive lower bounds force the start mark to precede the endpoint. They are unselected $U$ events in $A$ by the term bound through $t$. Distinct endpoint and start pairs give distinct sums. Even when the same endpoint is used for two adjacent gaps the two sets of starts are disjoint, one below $A_j$ and the other at or above $B_j$.

For the second interval, no earlier bad-start event with endpoint $j$ can reappear, by (8). For the first interval at most three bad starts with endpoint $j'$ can have $S_i\ge B_{j'}$, since they must have $S_{i-3}<B_{j'}$. Delete these possible overlaps. No overlap with a different endpoint is possible by validity.

Both intervals are within $[0,S_{m_h}]$ and all increments there are at most $a_{m_h}$. An interval of length $T$ within this range has at least $T/a_{m_h}-1$ prefix marks, by summing the gaps between successive marks and including the two boundary pieces. By (9) we have found at least
$$
 \frac{C_n+D_n}{\ell_n} b_h-O(1)=\frac{71}{64}b_h-O(1)
$$
extra unselected events per gap. The equality up to $O(1)$ uses $b_h=O(\sqrt n)$. The number of gaps is bounded. With $b_1=0$ if there are no groups, (7) now gives
$$
 k\le cn+\frac13\left(b_1+\frac{57}{128}\sum_{h\ge2}b_h\right)+O(1). \tag{10}
$$
If one omits this additional step, (7) with $E=0$ gives the same expression with weight 1 in place of $57/128$.

## 6. Counting the terms in the intervals

Define
$$
 D=\sqrt{2c\ell n},\qquad x_h=b_h/D,
 \qquad F_0(x)=\frac{\sqrt{x^2+9}-x}{9}\quad(x\ge0).
$$
By (5), uniformly for $i\le u$,
$$
 ca_i\ge i-O(n^{1/4}). \tag{11}
$$
Indeed for $a_i\le (2/c)\sqrt n$ this follows at once from (5), and otherwise $ca_i\ge i$ since $u\le\sqrt{2n}$. For any set of $b=O(\sqrt n)$ charged terms with all indices greater than an integer $z$, their total sum $W$ thus satisfies
$$
 cW\ge zb+b^2/2-O(n^{3/4}). \tag{12}
$$
Use $z=0$ and $W\le\ell_n$ on the first group to get $x_1\le1+O(n^{-1/4})$.

If $q\ge4$, there are at least three gaps of length $g_n$ between the charged groups in $[0,3n/5]$. Hence the total of all charged terms is at most
$$
 3n/5-3g_n=n/15+O(\sqrt n).
$$
Equation (12) gives $\sum_h x_h\le\sqrt{3/2}+O(n^{-1/4})$. We will use this bound below for both choices of the weight.

Now let $q\le3$, padding any missing groups by zeros at the end. Before each noninitial group $h$, the gap in the prefix sums has width at least $g_n$. If $m'$ is the preceding group's last charged index then $S_{m_h-1}-S_{m'}\ge g_n$. Each increment in that gap is at most $a_{m_h}\le\ell_n/b_h$. There are therefore at least
$$
 g_n b_h/\ell_n\ge4 b_h-O(1)
$$
intervening indices. In (12) for the second group we may use $z=b_1+4b_2-O(1)$, and for the third group $z=b_1+5b_2+4b_3-O(1)$. Their total sums separately are at most $\ell_n$. Dividing by $c\ell n$ gives
$$
 \begin{aligned}
 x_1^2&\le1+O(n^{-1/4}),\\
 2x_1x_2+9x_2^2&\le1+O(n^{-1/4}),\\
 2(x_1+5x_2)x_3+9x_3^2&\le1+O(n^{-1/4}).
 \end{aligned} \tag{13}
$$
These inequalities also hold for the padded zeros.

For $0\le\omega\le1$, the resulting bound is
$$
 x_1+\omega\sum_{h\ge2}x_h
 \le 1+\omega\big[F_0(1)+F_0(1+5F_0(1))\big]+O(n^{-1/4}). \tag{14}
$$
For $q\le3$, first divide all $x_h$ by $\sqrt{1+C n^{-1/4}}$ with a common sufficiently large $C$ to remove the errors in (13). The resulting variables satisfy $x_1\le1$, $x_2\le F_0(x_1)$ and $x_3\le F_0(x_1+5x_2)$. Because $-1/9\le F_0'\le0$, the function $x_2+F_0(x_1+5x_2)$ is increasing in $x_2$. After substituting $x_2=F_0(x_1)$ the weighted objective is increasing in $x_1$, with derivative at least $1-2\omega/9$. This proves (14) after undoing the scaling. For $q\ge4$, use $(1-\omega)x_1+\omega\sum_h x_h$ and $\sqrt{3/2}-1<F_0(1)$ to get (14) directly.

Substituting (14) in (10) proves
$$
 \boxed{ f(n)\le c_r n+\beta_r(57/128)\sqrt n+O(n^{1/4}), }
$$
where
$$
 \beta_r(\omega)=\frac{\sqrt{4c_r/45}}{3}
 \left[1+\omega\big(F_0(1)+F_0(1+5F_0(1))\big)\right].
$$
The same argument without Section 5 gives $\beta_r(1)$ instead. For $r=1$ these coefficients are $0.0806395632\ldots$ and $0.0961188502\ldots$, respectively. The finitely many small values excluded in the proof can be included by increasing the implied constant.

The formula also gives the following numerical specializations, conditional in each row on the corresponding scan estimate (1). The coefficients in the two right columns are rounded upward.

| Rate $r$ | $c_r$ | $\beta_r(1)$ | $\beta_r(57/128)$ |
|---|---|---:|---:|
| $1$ | $106/225$ | 0.096119 | 0.080640 |
| $91/90$ | $40699/86400$ | 0.096113 | 0.080635 |
| $26/25$ | $6781/14400$ | 0.096098 | 0.080622 |
