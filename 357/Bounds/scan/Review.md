# Audit of the joint scan

The scan gives
$$
 P_{W_0}+P_{W_1}\ \ge\ \frac{39}{320}n-179
$$
including the assigned middle vacancies. The same argument with the weaker potential floor zero gives loss 180. Both bounds use only the successful phases below. This is a mathematical audit of the program and recorded outputs, separate from Lean.

## Price and assignment conventions

Use the notation of Sections 1–4 of FullCross.md and split $W$ at $243n/128$ into
$$
 W_0=(9n/5,243n/128],\qquad W_1=(243n/128,2n].
$$
Write $\ell_i$ for the number of integer ticks in each. The $H$ vacancies have tick $3y$, the $U$ vacancies tick $2x$. Read $H$ before $U$ on ties. In $W_i$ pay six per vacancy event and an additional $r_i$ for **each unselected** $H$, with $r_0=2$ and $r_1=0$. In particular the surcharge in $W_0$ applies precisely to unselected $H$ in $(3n/5,81n/128]$. The $U$ values here exceed $9n/10$, so no lower-bin discount applies. Include in $P_{W_i}$ six units per middle vacancy assigned during that scan.

Being selected means arising from an adjacent pair or triple, respectively, of terms in $(n/4,n/3]$. These events alternate with spacings at least three. The proof only needs the necessary conditions for such a selection. No assertion that every path through the graph comes from a list is used.

## Code and certificates

The base graph in Joint.cpp is the one in ExactF.cpp and RunW.cpp. It has 3,966,722 states and 9,408,237 edges before the memory bit. The graph tests and the remote pair flag of Section 3 of FullCross.md therefore apply unchanged, even across the split since all three windows are defined on the whole list. Start the event memory in each $W_i$ opposite its first event, arbitrarily if there is none. This avoids charging a fictitious repeat at the first event. Keep the memory fixed along the path through subsequent prefix cuts.

Let $h,u\in\{0,1\}$ indicate emissions on an edge, and $h'$ indicate a repeated $H$, detected by the input memory. The integer weight before the subtraction in cost is
$$
 w=24h+24u+4r_i h'.
$$
For all edges the program verifies $D=w-1+g(\mathrm{source})-g(\mathrm{target})\ge0$ and $4\mid D$. Every potential lies in $[1,30]$. Indeed the initialization is zero, relaxation only raises values, and the final adjustment adds an integer between one and four inclusive. Both output heights equal 30. Write $c=D/4$. Every $H$ run contains at most one selected event. A run of size $a$ thus has $a-1$ or $a$ unselected events according to whether a selection occurs. The repeat component of $w/4$ covers the $a-1$ part. An additional $r_i$ may be credited for a run with no selection.

The prefix score sums $c$ on all edges. Ignore the first $p$ edges only for detecting the following two kinds of certificate.

- For $r_i=2$, use the complete-run test from ExactF.cpp. The test of possible choices of selected events is unchanged. In particular the first $H$ run is skipped if the incoming memory permits it to cross the cut. Each tested group ends before the newly seen $U$. Choices must satisfy the spacing, reconstruction and longer-sum tests in FullCross.md, Section 4. These tests concern the ordered selected subsequence and its underlying terms, independently of the location $F$ or $W_0$. Failure of every choice ensures a wholly unselected $H$ run in the group. Consuming the group earns **two** extra units, exactly the missing surcharge. The routine is skipped for $r_i=0$.
- For both scans, count successive occupied $X$ centers at even ticks and reset on a missing center or on reaching 21. A completed group with first center $x$ earns six units by the vacancy lemma of FullCross.md, verified by Middle.py for all 163,840 masks. Assign one vacancy in $[\lceil 3x/4\rceil,\lfloor3(x+20)/4\rfloor]$ to this group. These intervals lie in $(2n/3,3n/4]$. They are disjoint even across prefix cuts and across the split between $W_0$ and $W_1$, since all occupied groups used are disjoint. This is precisely the class of assignments allowed by Triad.md and Speed.md. Their free-vacancy count excludes **all** assignments from both scans.

Thus the two procedures use disjoint resources, even if the score increases of both kinds occur at the same tick. For disjoint winning prefixes, the sum of their scores is at most the sum of all $c$, the extra surcharges for completely unselected runs, and six times the number of assignments.

## State logic

The three streams, relative-coordinate checks and auxiliary tests occurrence and advance are carried over from ExactF.cpp. They test necessary equalities and noncollisions for actual lists at any location in $W$. The first reading is translated by a multiple of 12. At relative tick $t$ the three centers are $\lfloor t/3\rfloor,\lfloor t/2\rfloor,\lfloor t/4\rfloor$. The removed translations preserve the tests at matched block lengths. In particular an adjacent pair in the third stream and a singleton in the second have the same translation. The lookup of a previous emission in the array U is safe even though only missing centers are written. If the earlier center had been occupied, the singleton-versus-pair collision would already have failed the preceding Seen test. Reading the high endpoints of actual windows is permitted even when they extend past the current interval.

The largest possible relative tick is $11+360-2=369$. There are at most seven initial positions and 180 appended positions in each stream, and at most $120+180$ emitted events in 360 ticks. The allocated arrays of 192 prefix entries, 256 emission flags and 400 event entries suffice. On backtracking, positions and events need only be restored up to their previous lengths, and the pending bounds are restored before testing each branch. The consecutive-center counter is passed by value. The visit cap of 2,500,000,000 is a check on each invocation and cannot certify a partial search. The phases for the positive surcharge are therefore run in two separate invocations.

## Prefix lengths and losses

Let $\beta$ denote the target **score** per tick, so the final price rate is $1/4+\beta$. The successful output lines give the following data.

| Surcharge | Phases | $\beta$ | $p=\lfloor1/\beta\rfloor$ | Visits | Deepest |
|---|---|---|---|---|---|
| 2 | 0–5 | $2/5$ | 2 | 1,494,736,214 | 190 |
| 2 | 6–11 | $2/5$ | 2 | 1,483,714,439 | 185 |
| 0 | 0–11 | $8/25$ | 3 | 1,293,198,645 | 272 |

A failure of every nonempty prefix needs zero edge costs on the first $p$ edges. The incoming and outgoing zero-cost length arrays are checked on every zero-cost edge exactly as in FullCross.md. Their cap is 12. After a further edge at prefix length $j'$ with score $q<\beta j'$, every edge up to
$$
 e=\min(360,\lfloor(q+1)/\beta\rfloor)
$$
must have zero cost for failure to persist. Otherwise some prefix scores at least $q+1\ge\beta e$. This justifies the look-ahead pruning as long as $e$ lies in the trial interval.

For surcharge two the greatest attempted length is at most $190+1=191$. Hence $q\le76$ on a failing attempt and $e\le\lfloor77\cdot5/2\rfloor=192$. For surcharge zero the greatest attempted length is at most $272+1=273$, so $q\le87$ and $e\le88\cdot25/8=275$. The deepest counter is updated after the necessary state tests. A genuine failure through 192 or 275 ticks respectively would pass all these tests, including the look-ahead, and reach a depth exceeding the recorded one. Thus these shorter trial lengths suffice.

Remove winning prefixes until at most 191 or 274 ticks respectively remain. Restart certificate detection at each cut and retain the original edge costs. Since all costs are nonnegative and the potential telescopes over the whole interval, including the remainder, we obtain
$$
\begin{aligned}
 P_{W_0}&\ge \ell_0/4-29/4+(2/5)(\ell_0-191)
          = (13/20)\ell_0-83.65,\\
 P_{W_1}&\ge \ell_1/4-29/4+(8/25)(\ell_1-274)
          = (57/100)\ell_1-94.93 .
\end{aligned}
$$
Even an interval shorter than the trial length satisfies the stated inequality. We have $\ell_0+\ell_1\ge n/5$ and $\ell_0\ge63n/640-1$. Therefore
$$
 P_{W_0}+P_{W_1}\ge (57/100)(n/5)+(2/25)(63n/640-1)-178.58
 = (39/320)n-178.66.
$$
Bounding the potential drop by 30 instead of 29 in both intervals raises this last loss to 179.16.

## Reproduction

Run the following commands with the files in the same directory.

~~~sh
python3 -B Middle.py
c++ -O3 -std=c++17 Joint.cpp -o Joint
./Joint 0 6 2 2 5
./Joint 6 12 2 2 5
./Joint 0 12 0 8 25
~~~

The last two arguments are the numerator and denominator of the score target. Both positive-surcharge runs and the zero-surcharge run must finish successfully. The analysis uses the recorded completed outputs, a comparison with both prior C++ programs and a fresh check of Middle.py. It does not constitute machine verification of the C++ search.

