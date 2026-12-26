# A fixed common binary completion cannot work at all prefixes

A natural transfer of [Ho's nonnegative-integer method](https://arxiv.org/abs/2609.12780) is to retain a finite listed prefix and order every unused integer by one common binary order. A prefix is safe for the order if this completion has no ordered four-term progression. Ho extends between safe prefixes, so an obstruction at intermediate prefixes alone does not rule out such a construction.

**Theorem.** In any enumeration of the integers, for either parity $r$, arbitrarily far out there is a prefix ending at a record $b$ for magnitude in that parity which is unsafe for **every** common binary order preferring the other parity. Only the root and its preferred child's comparisons are needed. In particular, no fixed binary order makes every prefix safe.

The stronger output in [Record.lean](Record.lean) gives the two early points $x,y$ explicitly as an existential statement. Their continuations $2y-x,3y-2x$ are both outside the prefix. A binary order would compare those continuations in progression order. Thus in any genuinely four-term-free enumeration the two future ranks must instead be reversed. The conclusion permits both sparse checkpoints and nonbinary continuations.

## Proof

Take $b$ in the disfavored parity at a record for absolute value within that parity. Write $B=|b|$. Take $B$ so large that $B\ge9$ and every point of magnitude at most eight precedes every point of magnitude at least $B$. Such records exist by choosing the earliest point of that parity beyond an arbitrarily large threshold.

Let $i$ modulo four be the residue preferred within the favored parity. Suppose for any pair $x,y$ in the prefix, occurring in this order, with $x$ preferred to $y$ at the root or inside its favored child, at least one of $2y-x,3y-2x$ is in the prefix. This is necessary for safety since these two values have the same separating comparison as $x,y$.

Choose $a\equiv i\bmod4$ of sign opposite to $b$ and magnitude between five and eight. The pair $a,b$ forces $2b-a$ into the prefix, since $3b-2a$ exceeds the record in its parity. This gives a point of class $i+2$ modulo four of magnitude at least $2B+5$.

Let $v$ be a point of greatest magnitude in the prefix in that class. Use $i\in\{0,1,2,3\}$ itself as the first point of the pair $i,v$. The point $3v-2i$ would be still larger in the same class as $v$, so $w=2v-i$ is in the prefix. It precedes $b$ and is in the favored parity.

Now $3b-2w$ is outside the prefix by the record property of $b$. The pair $w,b$ therefore forces $2b-w$ into the prefix. But $2b-w$ belongs to the class of $v$ and has magnitude at least $2|v|-3-2B>|v|$. This contradicts maximality.

The Lean theorem `frequent` verifies the existence of these records and the failure of the necessary pair condition, simultaneously for both choices of $i$ at the same record. No avoidance or block assumption on the original enumeration is used.
