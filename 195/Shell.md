# Arbitrary step bounds at every start

For any function $H:\mathbb N_0\to\mathbb N_0$ there is a one-sided enumeration of all integers such that every ordered four-term progression with starting term $a$ and signed step $h$ satisfies
$$
|h|>H(|a|)+2|a|.
$$
No monotonicity or computability of $H$ is required. There is no ordered five-term progression. The enumeration is not a solution to the four-term question. For each fixed $a$, arbitrarily large $h>0$ give ordered progressions from $a$ with **both** steps $h$ and $-h$.

[Shell.lean](Shell.lean) verifies `arbitrary`, `survivors` and `smallStarts` with Lean 4.33.1. These results use a radial construction that also motivates a separate counting refinement.

## Construction

Write $H^*(m)=\max_{0\le j\le m}H(j)$. Set $R_0=0$ and
$$R_{k+1}=7R_k+3H^*(R_k)+1.$$
List the shells $R_k\le |x|<R_{k+1}$ in increasing $k$. Within a shell order by the least significant differing binary digit of the signed values, preferring $k\bmod2$. The rank function in Lean uses [BandKey](BandKey.lean) with width $2R_{k+1}+(k\bmod2)$.

Three consecutive progression terms cannot be ordered in the same shell. Two terms in one shell followed by two in the next cannot work either, since the two outer pairs are compared at the same binary digit and the preferred bit has changed. Thus if $a$ is in shell $k$, the last term satisfies
$$7R_{k+1}+3H^*(R_{k+1})+1=R_{k+2}\le |a+3h|\le |a|+3|h|.$$
This proves the bound. In a five-term occurrence one would have both $|h|>2|a|$ and $|h|>2|a+h|$, which is impossible.

For the surviving examples fix $a$, choose $k$ arbitrarily large with parity different from $a$ and take an odd $h$ close to $3R_{k+1}/8$. For either sign the second and third terms lie in shell $k$ with the preferred parity first. The fourth term is in a later shell. The proof `survivors` constructs $h$ in the rank order used for the enumeration.

## Consequence for boxes

For any function $g$ tending to infinity the construction can simultaneously ensure that every ordered four-term progression inside $[-N,N]$ has $|a|<g(N)$. Choose $L(k)$ so $g(N)>k$ for every $N\ge L(k)$ and apply the construction to $H+L$. Then $N\ge |a+h|\ge |h|-|a|>L(|a|)$. This is `smallStarts`. Counting the possible first two terms gives at most $2g(N)(2N+1)$ occurrences, with this last multiplication a written consequence. The construction with holes in the shells improves the count further.
