# Two stronger prefix searches

Use the notation and reduction of Triad.md. Write $H$ for the vacancies in $(n/2,9n/16]$, and $R$ for the free middle vacancies after the disjoint assignments. On the shorter integer interval $I_*$ of that proof the cost of a run of positions is four times its number of vacancies plus six times the number of free middle vacancies in its associated interval $K$. The $K$ intervals concatenate exactly. All these charges are nonnegative. We retain the earlier searches ExactF.cpp, RunW.cpp and Middle.py. The additional tests below are alternatives to the last search, with the same local validity rules. We also retain the original Triad.cpp test on shorter intervals used by Localized.md.

### Strict inequality

Strict.cpp tests for a prefix whose cost is strictly larger than its length. It retains equality as a candidate failure in both pruning conditions. This is correct because a branch still waiting to finish its current position can gain only one more unit of length before the prefix test applies. In each of the nine starting phases the search passed, across 12,551,032,338 recursive visits. The deepest failing prefix had length 89 and the maximum deficit was 25. The depth and deficit are recorded after feasibility is checked, which suffices since the real paths always pass that check. Thus one can remove winning prefixes of length at most 90, leaving at most 89 positions and deficit at most 25. Because the costs are even, a strict win at any length from 1 through 90 gives cost at least $90/89$ times the length, including length 90 itself. The short remainder loses at most one additional unit at that rate. Hence
$$
 4H+6R\ge (90/89)|I_*|-26\ge(90/89)n/16-29.
$$
The linear coefficient becomes $603701/1281600$. The algebra with these particular constants is checked by Triad357.Speed.strict and Triad357.Speed.strict_price.

### Rate $26/25$

Bonus.cpp counts 26 points of deficit per completed position, subtracting 100 per vacancy in the first interval and 150 per free vacancy in the associated interval. These are the only changes to the recurrence of Triad.cpp. The target is non-strict. The input arguments select a half-open range of starting phases. Each path failing the prefix bound must keep the deficit strictly positive after every completed position. The feasibility, ordering, memory bounds and translation checks of Triad.md apply without change. The absolute value of the deficit fits comfortably in a signed 32-bit integer, since there are at most 120 positions of weight 26 and at most 161 associated positions in one trial.

Across all phases the test made 21,986,055,448 recursive visits. The deepest prefix failing the target had length 100 and the maximum deficit was 666. For a remaining interval of length below 120, use a successful prefix if one exists. Otherwise the observed deficit bound applies. With the conservative upper bound 700 we obtain
$$
 4H+6R\ge \frac{26}{25}|I_*|-28 \ge \frac{26}{25}\frac{n}{16}-31.
$$
The loss in the last inequality uses $|I_*|\ge n/16-2$.

In the notation of Triad.md let $Z$ count any specified distinct unselected $U$ events of $A$. Alternation gives $P_F-P_{B'}\ge12H-6+6Z$. Substituting yields
$$
\begin{aligned}
 P&\ge \tfrac23 P_F+\tfrac13 P_{B'}+P_W+\tfrac{26n}{400}-33+2Z\\
 &\ge \tfrac{419}{1200}n-188+2Z.
\end{aligned}
$$
Write $u$ for the number of early endpoints. Using the funding inequality at $Z=0$ proves
$$
 k\le\frac{6781}{14400}n+u+\frac{65}{3}
 \le\frac{6781}{14400}n+\sqrt{2n}+22.
$$
Here the second inequality uses the triangular bound for $u$. For the finer asymptotic use the last row of Localized.md. It relies on this global rate and the original rate-one local test.

### Scope of verification

Theorems chain, bonus, bonus_price and bonus_final in Speed.lean check the covering and arithmetic steps from the displayed scan and accounting hypotheses. Starts.lean checks additional arithmetic and crossing lemmas from the refinement of Suffix.md. In particular the first crossing above $3n/5$ is spare for a start $i$ with $3\le i\le v-9$ when the terms at most $n/4$ have total above $6n/5$, where $v$ counts early endpoints with sum at most $3n/5$. Keeping the specific Suffix slots at starts 0 and 1 leaves all these new slots available. The lemmas do not assert that the entire analysis of Localized.md was formalized. In particular the search and the proof that actual lists are represented in it are outside Lean.

Run the commands of Triad.md first, then run these in this directory.

~~~sh
for name in Strict Bonus
do
  c++ -O3 -std=c++17 "$name.cpp" -o "$name"
  "./$name" 0 3
  "./$name" 3 6
  "./$name" 6 9
done
~~~

There are three logs per search. The integer arguments are required. Searches were split into separate ranges, with exactly one completed run for each of the nine phases.
