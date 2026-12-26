# A stronger finite upper bound using the underlying terms

This note supplies a new, computer-assisted inequality for arbitrary increasing lists of positive integers with all nonempty consecutive sums distinct. For $f(n)$, the maximum length when all terms are at most the positive integer $n$, the result is

$$
\boxed{f(n)\le\frac{106}{225}n+\sqrt{2n}+21.}
$$

The coefficient is $0.471111\ldots$. The earlier bound in FullCross.md has coefficient $1511/3200=0.4721875$. This is partial progress. The desired estimate $f(n)=o(n)$ remains open in this argument. The checks in C++ and Python are independent of Lean.

## 1. Inputs from FullCross.md

We retain Sections 1–4 and the subsection “Using the first two searches” in Section 5 of FullCross.md. We replace the additional inequality and the final combination. The previous Cross.cpp search is unnecessary here.

Write $S$ for the set of terms, $k=|S|$, and $C=S\cap(n/3,n/2]$. In $(n/2,n]$ mark every element of $S$ and every sum of two consecutive members of $C$. These are distinct. An unmarked integer is a vacancy. In $(n/2,2n/3]$ the vacancies are exactly the missing terms, since sums of two members of $C$ exceed $2n/3$. Write
$$
I=(n/2,9n/16]\cap\mathbb Z,\qquad H=|I\setminus S|.
$$
The middle vacancies $M$ are those in $(2n/3,3n/4]$. Some of these are assigned, each to its own run of 21 consecutive occupied integers $w,w+1,\dots,w+20$ in $(9n/10,n]$. The chosen runs are disjoint. An assigned $m$ satisfies
$$
\lceil3w/4\rceil\le m\le \lfloor 3(w+20)/4\rfloor.
$$
Write $R$ for the number of remaining, free middle vacancies.

Call an endpoint early if its term is at most $n/5$ and the sum of the prefix ending there is at most $n$. Write $u$ for their number. Retaining the exact count of early endpoints and using the unrounded tick estimates in Sections 1–5 of the earlier proof gives prices $P,P_F,P_{B'},P_W$ and such an assignment satisfying
$$
\begin{aligned}
12(n/2-k)&\ge P-12u-72,\qquad P=P_F+P_W+6R,\\
P_F&\ge 11n/50-89,\qquad P_{B'}\ge33n/400-89,\\
P_W&\ge11n/100-66,\qquad P_F-P_{B'}\ge12H-6.
\end{aligned}\tag{1}
$$
The finite checks for these inputs are ExactF.cpp, Middle.py and RunW.cpp, with the same parameters as in FullCross.md.

Here are the details of the improved constants. The only use of $\sqrt{2n}$ in the funding argument of Section 2 of FullCross.md is as an upper bound for $u$. The shortfall at these endpoints is at most $12u$. The other shortfalls and rounding costs are at most $18+36+18=72$.

For $E=F=(3n/2,9n/5]$ or $E=B'=(27n/16,9n/5]$, the estimate in “Using the first two searches” gives
$$
P_E\ge\frac{11}{15}\ell_E-\frac{32}{3}-\frac25\cdot194
=\frac{11\ell_E-1324}{15},
$$
where $\ell_E$ counts integer ticks. The real lengths are $3n/10$ and $9n/80$, respectively. Each exceeds its tick count by at most one, so in both cases the total loss is at most $(1324+11)/15=89$. For $W=(9n/5,2n]$ the right endpoint is an integer, giving $\ell_W=2n-\lfloor9n/5\rfloor\ge n/5$. Thus
$$
P_W\ge\frac{11}{20}\ell_W-\frac{30}{4}-\frac3{10}\cdot195
=\frac{11\ell_W-1320}{20}\ge\frac{11}{100}n-66 .
$$
These estimates use the same assignment of vacancies as in FullCross.md. The last inequality in (1) is unchanged.

## 2. A new vacancy inequality

For every assignment just described we prove
$$
\boxed{4H+6R\ge n/16-27.}\tag{2}
$$
In particular we do not charge the same middle vacancy to two different searches. The main change from the earlier scan is to reconstruct the actual pattern of membership in $C$ at half the middle positions. The sum of two consecutive terms in $I$ must differ from the sum of three consecutive terms in this lower stream. Keeping only the sums of pairs, as in the previous scan, does not directly test these odd-length triples.

Use $I_*=\{i\in I:i+1\le9n/16\}$, so $|I_*|\ge n/16-2$. For any run of $j$ successive integer positions of $I_*$ beginning at $s$, take the associated interval
$$
K(s,j)=[\lceil4s/3\rceil,\lceil4(s+j)/3\rceil)\cap\mathbb Z.
$$
It lies in $(2n/3,3n/4]$, and disjoint runs have disjoint associated intervals. The assertion checked by Triad.cpp is that for any 120 successive positions of $I_*$ there is a nonempty prefix of length $j\le120$ with
$$
4|[s,s+j)\cap(I_*\setminus S)|+
6|\{m\in K(s,j):m\text{ is free}\}|\ \ge j.
\tag{3}
$$
There is also a checked bound for shorter intervals. If every nonempty prefix of a run of fewer than 120 positions fails (3), its total cost is at least its length minus 25. Remove successful prefixes from the left, each of length at most 120, until no further such prefix exists. The remaining interval has fewer than 120 positions and incurs a deficit of at most 25. Since both the removed intervals and their associated intervals are disjoint, this gives
$$
4H+6R\ge |I_*|-25\ge n/16-27.
$$
Thus the 27 in (2) includes two units for endpoint rounding. It is distinct from the deficit measured in the search.

## 3. The finite prefix test

### Three recorded streams

Suppose every prefix through length 120 fails (3). Read integers $i=s,s+1,\dots$ in order. Call the occupied positions in this interval $Y$. For each $i$, first process all integers $j$ with
$$
\lceil4i/3\rceil\le j<\lceil4(i+1)/3\rceil .
$$
Record those belonging to $S$ as stream $X$. For each $j$, before deciding its status, extend the third stream $Z$, consisting of members of $C$ in the integer interval from $\lfloor2s/3\rfloor$ through $\lfloor j/2\rfloor$. This last interval can start just outside the range of $C$. Recording only members of $C$ always leaves a consecutive part of the original list. The other streams also give consecutive parts, even though their occupied integer positions can have gaps.

Translate $s$ by $-9Q$ into $[27,35]$ and apply the same shift to $Y$. Translate $X$ and all trial middle vacancies by $-12Q$, $Z$ by $-6Q$, and the starts $w$ of all assigned runs by $-16Q$. The formulas for the ranges, including floors and ceilings, are preserved. A sum of two positions of $Z$ translates exactly as one of $X$.

Each time an occupied position is appended, the function add compares all newly completed block sums against the previously recorded blocks of the other streams. The pairs of lengths tested are positive multiples of the rows below.

| Streams | First length | Second length | Common shift in units of $-Q$ |
|---|---:|---:|---:|
| $Y,X$ | 4 | 3 | 36 |
| $Y,Z$ | 2 | 3 | 18 |
| $X,Z$ | 1 | 2 | 12 |

At fixed length the block sums strictly increase, so when scanning backwards the first value below the target ends that search. Any equality is forbidden since the original block lengths in the two streams are different.

### Checking the pair claims

A middle integer $j$ has four possible statuses. It can be in $X$, it can be a sum of two adjacent terms of $C$, or it can be an assigned or a free vacancy. These possibilities are disjoint and exhaustive. In a pair claim the smaller of the two underlying terms must be the last member of $C$ at or below $\lfloor j/2\rfloor$ and the larger must be the first above that cutoff.

Keep the last recorded $Z$ term $p$, or $-1$ if none has appeared. When $p$ is known, keep a lower bound lo on the next $Z$ term and a flag required specifying whether the next term is prescribed to equal lo. An absent next term is treated as infinitely far away if there is no prescription. Reset the bound to $p+1$ and clear the flag at each new $p$. Membership at each successive integer in the $Z$ range is branched over, subject to these conditions.

While $p$ remains fixed, there can be only one pair claim. If the next term is $q$, this happens precisely at $j=p+q$. The scan tries a claim when there has been none and $j-p$ is at least lo, setting the prescription to $j-p$. For the other statuses, before any claim, raise the lower bound to at least $j-p+1$. Indeed, the value $p+q$ cannot have been passed without a claim. It is at least the first processed integer because $p\ge\lfloor2s/3\rfloor$ and $q>\lfloor\lceil4s/3\rceil/2\rfloor$ when the latest term is already recorded at the first cutoff. More explicitly, for $j_0=\lceil4s/3\rceil$ we have $p\ge \lfloor2s/3\rfloor$ and $q\ge\lfloor j_0/2\rfloor+1$. Their sum is at least $j_0$ for all three residues of $s$ modulo three. If $p$ is recorded later the bound also holds. At the tick $p+q$, exactly $p$ of the two terms has been reached by the cutoff, so the scan would have seen the claim. After a claim the prescription is simply maintained until the next term.

Before the first recorded $Z$ term, a member below the recorded range could be the left endpoint. The scan permits one arbitrary claim in this period, without prescribing the right endpoint. This relaxation cannot exclude any actual path.

### Assigned vacancies

For each middle vacancy $m$ declared assigned, a possible run start satisfies
$$
\lceil4m/3\rceil-20\le w\le\lfloor4m/3\rfloor.
$$
A recorded block sum $v$ in $Y,X,Z$ excludes every run containing an equal sum of consecutive integers. The scanned pairs of lengths (recorded block, run block) are all multiples of $(16,9)$ for $Y$, $(4,3)$ for $X$, and $(8,3)$ for $Z$ with run length at most 21. These exactly preserve translation and compare unequal original lengths. For run block length $b$, the first integer must equal $u=(v-b(b-1)/2)/b$. If this is integral, mark all starts in $[u+b-21,u]$ impossible.

Disjoint occupied runs are ordered like their assigned vacancies because their associated middle intervals are disjoint and ordered. The routine feasible greedily places each required run in order at the first allowed start after the preceding run. By induction these starts can never be later than those in an actual placement. Thus failure is a sound rejection. Only the necessary conditions are tested.

### Prefix cuts and the checked ranges

The variable deficit starts at zero. Add one on finishing each position of $I_*$, subtracting four if it was missing. Subtract six for each free vacancy as soon as it is read. A branch with all prefixes failing (3) has positive deficit after each completed position. Before that position is completed, a branch paying a cost can be omitted when the cost would leave a nonpositive deficit even after adding the pending unit. This explains the strict comparisons in scan. Appends restore their old list lengths and blocked starts on backtracking. Under the supposition of failure, the actual choices thus lead to depth 120.

All three lists, including their initial zero prefix sums, and the list of assigned vacancies fit in 256 entries each. The translated coordinates have $27\le i\le154$, $36\le j\le206$ and $18\le k\le103$ for positions actually appended. The largest translated candidate run start is less than 300. The smallest start is positive, since every block average after rescaling to the run is at least 48 and candidate runs have length 21. Thus the 512-bit array suffices. In particular each assigned vacancy allows a run starting no earlier than 28, so starting the greedy placement with last equal to zero is valid.

The check visits all nine starting phases, with 5,354,537,273 visits in total. The greatest feasible depth is 88, strictly less than 120. This proves (3). To check the remaining interval we need the maximum deficit over shorter paths as well. The variable maxDeficit is updated at every feasible node, including the state immediately after the last position of any shorter failing interval. The interval need not extend to any longer feasible path. The nine maxima in Triad.log are
$$
23,\ 24,\ 23,\ 22,\ 23,\ 23,\ 22,\ 25,\ 24 .
$$
Their maximum is 25, which justifies the remainder bound in Section 2.

## 4. Combining the estimates

By (1) we have $4H\le(P_F-P_{B'})/3+2$. Thus (2) gives
$$
6R\ge n/16-(P_F-P_{B'})/3-29.
$$
Substituting into the total price yields
$$
\begin{aligned}
P &\ge \tfrac23P_F+\tfrac13P_{B'}+P_W+n/16-29 \\
&\ge (11/75+11/400+11/100+1/16)n-(89+66+29) \\
&=\tfrac{26}{75}n-184 .
\end{aligned}
$$
The first inequality in (1) therefore proves
$$
k\le \left(\tfrac12-\tfrac{26}{900}\right)n+u
       +\tfrac{184+72}{12}
 = \tfrac{106}{225}n+u+\tfrac{64}{3}.
\tag{4}
$$
The early endpoints form an initial segment. Its $i$th term is at least $i$ and its total sum is at most $n$, so $u(u+1)\le2n$. If $u\ge1$, then $(u+1/3)^2\le u(u+1)$. If $u=0$, positivity of $n$ gives $(u+1/3)^2\le2n$ directly. In both cases $u+1/3\le\sqrt{2n}$. Substituting in (4) proves
$$
k\le \tfrac{106}{225}n+\sqrt{2n}+21.
$$

## 5. Reproduction and scope

From this directory run

~~~sh
python3 Middle.py
c++ -O3 -std=c++17 ExactF.cpp -o ExactF
./ExactF 0 5
./ExactF 5 12
c++ -O3 -std=c++17 RunW.cpp -o RunW
./RunW
c++ -O3 -std=c++17 Triad.cpp -o Triad
./Triad
lean -DwarningAsError=true Triad.lean
~~~

The logs record the separate runs. The Lean 4.33.1 file uses core Lean only. Triad357.cover_checked proves the decomposition with the checked deficit of 25. Its input is the local alternative established by the scan, with $A$ the cumulative cost of the processed positions and their associated intervals. Triad357.vacancy_bound accounts for the endpoints of $I_*$ to deduce (2).

Triad357.price_bounds verifies the three tick estimates from the unrounded inequalities. Triad357.sharper verifies (4) in the form $225k\le106n+225u+4800$. Triad357.early and Triad357.bound21 then use $u(u+1)\le2n$ to obtain the exact integer form of the final bound,
$$
\big[\;225k-(106n+225\cdot21)\;\big]_+^2\le 225^2\cdot2n .
$$
Here $[t]_+=\max(t,0)$ and subtraction on natural numbers in Lean takes the positive part automatically. The file also retains a weaker fallback pair of lemmas, Triad357.cover and Triad357.combine, which do not use the maximum deficit. These fallback lemmas are unnecessary for the main result.

The hypotheses about prices and the finite searches are not proved in Lean. The logic connecting the finite computations to valid sequences above is handwritten.

## 6. A local inequality on all scales

The scan gives more than a bound for the global counting function. Let $s,L$ be any positive integers, put $J=[s,s+L)$, and let $A,B,C_0,D$ count terms in $J,(4/3)J,(2/3)J,(16/9)J$, respectively. Write $K=(4/3)J\cap\mathbb Z$ and $T=(16/9)J\cap\mathbb Z$. Then
$$
4A+6(B+C_0+g)\le 11L+37,\qquad
g\ge\max(0,D-(20/21)(|T|+1))
$$
for some nonnegative integer $g$.

Indeed, mark all singletons and **all** sums of two adjacent terms that lie in $K$. Partition each run of occupied integers in $T$ into disjoint 21-blocks with a remainder of at most 20. There are at most $|T|-D+1$ such remainders, proving the bound on the number $g$ of 21-blocks. For each 21-block, the vacancy lemma supplies a distinct unmarked member of $K$. The lemma is local. Its proof uses only the list of singletons and consecutive pair sums in its tested interval, so it applies with the underlying list of all terms in place of the earlier restricted $C$. All its tested intervals lie in $K$ by the factor $3/4$ in their endpoints.

Assign these $g$ vacancies to the indicated 21-blocks. Now use the scan with all terms in the lower stream, and with $J$ in place of $I_*$. The translation and every condition in Section 3 are unchanged. Distinct block lengths still force unequal sums, even if some intervals overlap. With $R$ now the number of remaining vacancies in $K$ we obtain $4(L-A)+6R\ge L-25$. But $R+B+(C_0-1)+g\le |K|$, since at least $C_0-1$ adjacent pairs have both terms in $(2/3)J$ and their sums in $K$. Substitution and $|K|\le4L/3+1$ prove the inequality.

Consequently every weak limit of the measures $n^{-1}\sum_{a\in S}\delta_{a/n}$, extended by zero outside $[0,1]$, has a density $p$ satisfying almost everywhere on $x>0$
$$
p(x)+2p(4x/3)+p(2x/3)
+\frac83\left[p(16x/9)-\frac{20}{21}\right]_+
\le\frac{11}{4}.
$$
Here $[t]_+=\max(t,0)$. Indeed the distinct integer terms bound each limiting interval mass by the interval length. Apply the finite result on intervals whose rescaled left endpoints tend to $x$ and whose rescaled lengths tend to a fixed positive width. Pass to the weak limit, divide by four times the width, then let that width tend to zero at common Lebesgue points of the four densities.

Triad357.local_count verifies the arithmetic passing from the finite scan and run hypotheses to the local estimate. The weak-limit and interval arguments are handwritten.
