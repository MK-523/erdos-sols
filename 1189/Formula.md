# An exact expression for the minimum in Erdős problem 1189

## Result

Let $S$ be a finite set of distinct integers greater than 1. It covers if one can assign a single residue to each $d\in S$ so that their congruence classes cover **all integers**. It is irreducible if it covers and no proper subset covers, even after all residues are chosen afresh. Write $m(k)$ for the least possible $\max S$ at size $k$.

For every $k\ge5$, the answer is the output $v_{462}$ of the fixed arithmetic expression in [FixedStraight.lean](Proof/FixedStraight.lean). Every row is a binary operation on $k,0,1,2$ or earlier rows. For $0\le k<5$ the feasible family is empty. Values returned by a total function there have no extremal meaning.

| $k$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $m(k)$ | 12 | 24 | 36 | 36 | 30 | 30 | 36 | 36 | 36 | 36 |

In particular $m(9)<m(8)$. The theorem **first_ten** checks these values through independent bounds and the general identity. Evaluating the enormous integers directly is unnecessary.

Lean also proves that a **single finite expression tree** in the variable $k$ with just three kinds of nodes suffices,

$$
      x\mathbin{\dot{-}}y=\max(x-y,0),\qquad
      \left\lfloor x/y\right\rfloor,\qquad 2^x.
$$

The tree is independent of $k$. Every divisor is strictly positive for every natural input. [Minimum1189.lean](Proof/Minimum1189.lean) defines the expression as `minimumTree`. The implementation shares repeated subexpressions so that constructing it requires no search and no numerical evaluation.

This is a fixed-length arithmetic encoding of the finite possibilities. It still represents every candidate and assignment in parallel. Its cost in bits is enormous. For instance the main table alone at $k=5$ has $30\cdot 2^{65}$ positions of 72 bits each, about $8.0\cdot10^{22}$ bits before temporary products. There is no claim of an efficient evaluation algorithm, a simple pattern in the minimizers, or priority.

## A compact specification of the formula

Here is the expression using named subexpressions. The symbols $\&,\,\lor,\,\oplus$ denote bitwise AND, OR and XOR, and $//$ denotes floor division. All calculations in the expression use natural numbers, with truncated subtraction. Juxtaposition in the formulas means multiplication.

Set
$$
\begin{aligned}
 B&=R=2^k,&L&=B^k,&C&=k+1,\\
 w&=2(k(k+1)+k)+2,&Q&=2^w,&J&=BLC,\\
 N&=JLR^2k,& F&=LR^2kw,& S&=LCF .
\end{aligned}
$$

For $V$ given below, the output is
$$
\boxed{\displaystyle
 m(k)= B - \left(\big((V\ \&\ M)\ //\ 2^{S-1}\big)
                     \bmod (2^S-1)\right),\quad
 M=2^{S-1}\frac{2^{BS}-1}{2^S-1}.}
$$

In the unrolled expression $V=v_{454}$, $S=v_{13}$ and the mask is implemented by two ANDs. The key fact is that bit $zS+S-1$ of $V$ is set exactly when $m(k)+z<B$, for $0\le z<B$. The mask keeps these bits. The quotient moves them to positions $zS$. Reduction modulo $2^S-1$ counts them because each contributes 1 and the total is less than the modulus. The result of that count is $B-m(k)$.

### Basic operations on blocks of bits

The following straight-line definitions are pseudocode with `^` for powers, `&` for AND, `|` for OR and `xor` for XOR. A block is read at its highest bit, counting the least significant bit of the entire integer as position zero. Unused higher bits of intermediate masks do not affect the final answer.

```text
ones(t)           = 2^t - 1
rev(t,X)          = ones(t) xor X
stripe(t,b,s,r)   = (ones(s*b*t) // ones(s*b)) * ones(s) * 2^(s*r)
mark(n,s)         = stripe(n*s,s,1,s-1)
low(n,s)          = rev(n*s,mark(n,s))
any(n,s,X)        = X | ((X & low(n,s)) + low(n,s))
some(n,b,s,X)     = any(n,b*s,mark(n*b,s) & X)
all(n,b,s,X)      = rev(n*b*s,some(n,b,s,rev(n*b*s,X)))
eq(X,Y)           = rev(N*w,any(N,w,X xor Y))
crop(u,r,X)       = (X // 2^u) & (stripe(N,w,1,0) * ones(r))
```

Within the first `t` bits, `stripe` selects positions `j` with `(j // s) % b = r`. Adding the low-bit mask causes a carry into a block's top bit when a lower bit was set. This gives `any`. Reading only the top bit of each subblock gives `some` and `all` over groups of `b` consecutive subblocks of width `s`, with `n` groups.

### Producing and multiplying the coordinates

The integer has $N$ consecutive base-$Q$ digits. The next operations work with all those digits in parallel. In `cycle`, `rise`, `fall` below, use $T=Q^s$.

~~~text
G(s)          = ((Q^s)^N - 1) // (Q^s - 1)
cycle(s,b,Y)  = (((Q^s - 1) // (Q-1)) * Y * G(s*b)) % Q^N
rise(s,b)     = (b*T^b - T*((T^b-1) // (T-1))) // (T-1)
fall(s,b)     = ((T^b-B^b) // (T-B)) + (1 // (T-B+1))
field(s,b)    = cycle(s,b,rise(s,b))
power(s,b)    = cycle(s,b,fall(s,b))
mask(s)       = (Q-1)*G(s)

times(X,Y)
    X0 = X % Q^N
    Y0 = Y % Q^N
    A  = (Y0*G(N)) & mask(N+1)
    D0 = (X0*A) & mask(N+2)
    return ((D0*G(N+1)) // Q^((N+1)*(N-1))) % Q^N

pick(b,D,P)   = crop(k*(b-1),k,times(D,P))
~~~

At position $j$, the digit of `field(s,b)` is $(j\mathbin{//}s)\bmod b$, and that of `power(s,b)` is $B^{b-1-((j\mathbin{//}s)\bmod b)}$. The geometric series for the two patterns give `rise` and `fall`.

The product in `times` first spaces the digits of $Y$ by $N+1$ places. Multiplication by $X$ then places cross-products at positions $i+(N+1)j$. The second mask keeps only $i=j$. One final geometric multiplier and a shift bring the diagonal back together. The width bound ensures that no cross-product causes a carry. Multiplying by a reverse power of $B$ in `pick` puts the requested digit at a common offset for every position.

### Testing coverage and every deletion

With the same variables and operations, compute the following quantities.

~~~text
s  = k*R*R*L
I  = field(1,k)
Q0 = field(k,R)
X  = field(k*R,R)
A  = field(k*R*R,L)
H  = field(s,C)
D  = field(s*C,L)
Z  = field(s*C*L,B)
Pi = power(1,k)
Ph = power(s,C)
Di = pick(k,D,Pi)
Dh = pick(C,D,Ph)
Ai = pick(k,A,Pi)

U = rev(N*w,eq(crop(1,k,Di),0))
    & eq(crop(k,1,Di+Z),0)
    & (eq(I,H) | rev(N*w,eq(Di,Dh)))
Y = rev(N*w,eq(I,H)) & eq(times(Di,Q0)+Ai,X)

W = some(J,L,R*R*k*w,
      all(J*L,R,R*k*w,
        some(J*L*R,R,k*w,
          some(J*L*R*R,k,w,Y))))
K = all(J,L,R*R*k*w,
      all(J*L,R,R*k*w,
        all(J*L*R,R,k*w,
          all(J*L*R*R,k,w,U))))
P = K & rev(J*F, W xor stripe(J*F,C,F,k))
V = some(B,L,C*F,all(B*L,C,F,P))
~~~

Together with the boxed readout this specifies the whole expression. The Lean source is authoritative. The program has 71 powers, 26 additions, 120 multiplications, 78 truncated subtractions, 54 floor divisions, 20 remainders, 43 ANDs, 34 XORs and 16 ORs. The count treats each operation on unbounded integers as one step, with reuse of prior results. The Python audit checks the row count and dependency order separately from Lean's correctness proof.

## Why the expression is exact

**A bound on the search region.** The set $\{2,3,4,6,12\}$ is irreducible. The binary lift takes $S$ to $\{2\}\cup\{2d:d\in S\}$ and preserves irreducibility. Iterating gives a feasible height $12\cdot2^{k-5}<2^k$. Hence $B$ is large enough to represent a minimizer. A separate lower bound on admissible sizes proves the assertion below 5.

**A sharp testing window.** The window bound is the classical [Crittenden–Vanden Eynden theorem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/275.lean). The proof here uses translations over the integers. For fixed residues $a_d$ and an auxiliary integer vector $v$, form
$$
 f(x,v)=\prod_{d\in S}
 \left(((v_d+x)\bmod d)-((v_d+a_d)\bmod d)\right).
$$
A covered point makes this zero for every $v$, and taking $v=0$ detects every uncovered point. Expansion gives $2^{|S|}$ terms. Each term at $x+1$ is its value at $x$ after incrementing a fixed subset of coordinates of $v$. These translations commute.

For a sum of $r$ terms with this property, vanishing for all $v$ at $x=0,\ldots,r-1$ forces vanishing at every $x\ge0$. To see this, choose one term's translation $T$. The difference $f(x+1,v)-f(x,Tv)$ has at most $r-1$ terms with the same translation property. It vanishes initially at $r-1$ points, hence everywhere by induction. Start at $x=0$ to recover vanishing of $f$. Periodicity then reaches negative integers too.

Consequently the $R=2^k$ tests suffice for the full set and every deletion. The uniform window is tight. Use moduli $2^j$ and residues $2^{j-1}-1$ for $1\le j\le k$. They cover the first $2^k-1$ nonnegative integers. No assignment can cover a full period because the sum of the densities is $1-2^{-k}$.

**Quantifiers in the correct order.** A position encodes $(z,D,h,a,x,q,i)$ in radices $(B,L,C,L,R,R,k)$, with $i$ varying fastest. The base-$B$ digits of $D$ and $a$ give moduli $d_i$ and residues $a_i$. The mask $U$ enforces
$$
    1<d_i,\quad d_i+z<B,\quad i=h\ \text{or}\ d_i\ne d_h.
$$
At $h=k$ the extra digit $d_k$ is zero. Testing all $h$ forces distinctness. For a fixed $h$ the mask $W$ tests
$$
 \exists a<L\;\forall x<R\;\exists q<R\;\exists i<k:
     \quad i\ne h\ \land\ d_iq+a_i=x .
$$
A genuine cover can use the least nonnegative residue for each modulus. Conversely any solution supplies a cover after reduction of the digits modulo their moduli. In the equation $q\le x$, so its bound loses nothing.

The test $P$ requires success exactly for $h=k$, which excludes no index. For each $h<k$, success is forbidden even with a new assignment $a$. This order matters. A test that merely removed one congruence from one chosen covering assignment could accept a reducible set. Any cover on a smaller proper subset extends to a cover on a one-element deletion. The final two operations forming $V$ enforce every deletion and allow any $D$. Thus the selected bit for $z$ is set precisely when some irreducible set has maximum less than $B-z$. This proves the readout.

## Removing bitwise operations

For $x,y\ge0$ set $n=x+y+1$. In the box $0\le i,q,r,s,t,u,v,a,b<n$, count solutions of
$$
\begin{aligned}
 x&=(2q+1)2^i+r, & r+s+1&=2^i,\\
 y&=(2t+1)2^i+u, & u+v+1&=2^i,\\
 a+b+1&=2^i .
\end{aligned}
$$
For every common set bit $i$, the first two rows determine the quotients, remainders and slack variables uniquely. The last row has $2^i$ solutions. No other $i$ contributes. This count therefore equals $x\,\&\,y$.

The count itself admits a fixed arithmetic expression. Write $P$ for the sum of the five squared residuals. Put $w_0=100n$ and $H=2^{w_0}$. The formal bound is $0\le P<H$ at each position. Place $(H-1)P$ in the corresponding base-$H^2$ digit of an integer $Z_0$, in the variable order displayed above with $b$ fastest. When $P>0$,
$$
       (H-1)P=(P-1)H+(H-P)
$$
has exactly $w_0$ one-bits because the halves complement each other. Zero contributes none. Thus
$$
           x\,\&\,y=n^9-\operatorname{popcount}(Z_0)/w_0 .
$$

To form $Z_0$ without a variable-length sum, expand $P$ into positive and negative monomials. Each factors into nine independent one-variable expressions. The exponents on ordinary coordinates are at most two. The functions of $i$ are $1,2^i,4^i$. For a digit axis with positional ratio $T>1$, the three needed series for $1,j,j^2$ have values
$$
 S_0=\frac{T^n-1}{T-1},\qquad
 S_1=\frac{nT^n-TS_0}{T-1},\qquad
 S_2=\frac{n^2T^n-T(2S_1+S_0)}{T-1}.
$$
For $c^i$ use $S_0$ at $cT$. Here $T=(H^2)^{n^d}$ for an axis with $d$ faster axes. [PureExpand.lean](Proof/PureExpand.lean) checks the factorization and the entire expansion.

Finally the binary digit sum of $z$ is $\nu_2\binom{2z}{z}$. The coefficient is a digit of $(2^{2z+1}+1)^{2z}$ in base $2^{2z+1}$. For the positive integer $a$ given by that coefficient, let $D=a+2,\ b=2^a,\ M_0=2^{a+2}-1$. Define
$$
 g=\left(\frac{(D^b)^a-1}{D^b-1}\bmod(D^a-1)\right)\bmod D.
$$
It counts $0\le j<a$ with $a\mid bj$, so $g=2^{\nu_2(a)}$. Consequently
$$
 \nu_2(a)=\left\lfloor\frac{g^{a+2}\bmod M_0^2}{M_0}\right\rfloor
$$
by expanding $(1+M_0)^{\nu_2(a)}$ modulo $M_0^2$. These identities remove AND. OR equals $x+y-(x\,\&\,y)$ and XOR subtracts the intersection once more.

## Reducing to three operations

The last translation is structural. Write $E(x)=2^x$. Constants start with $0=k\dot{-} k$ and $1=E(0)$. A tower of $E$'s on $k$ bounds any fixed expression built from the three operations because subtraction and division cannot increase their left argument. Given an upper bound $v$ on both operands, put $A=E(E(v))$. Then
$$
 x+y=A\dot{-}((A\dot{-} x)\dot{-} y).
$$
For multiplication, set $M=2^{2(x+y)}$, so $M>(xy)^2$. Floor inversion gives
$$
 xy=M\mathbin{//}((M\mathbin{//}x)\mathbin{//}y).
$$
This intermediate identity uses the Lean natural-number convention $x\mathbin{//}0=0$. Remainders use $x\dot{-} (x\mathbin{//}y)y$. With $s=xy+x+1$, the identity
$$
 x^y=2^{sy}\bmod(2^s-x)
$$
follows by congruence and the strict bound $x^y<2^s-x$.

Finally eliminate every potentially zero denominator in $x\mathbin{//}y$ by replacing it with
$$
 d=A\dot{-}\big((A\mathbin{//}2^{1\dot{-} y})\dot{-} y\big).
$$
This gives $d=y$ for $y>0$ and $d=A/2>x$ for $y=0$. Thus division stays ordinary floor division with a strictly positive denominator. [PureSyntax.lean](Proof/PureSyntax.lean) checks the resulting tree semantics.

## How to inspect the constructed expression

[PureSyntax.lean](Proof/PureSyntax.lean) defines the four permitted tree constructors. [DataTree.lean](Proof/DataTree.lean) implements arithmetic using those constructors. [SharedAnd.lean](Proof/SharedAnd.lean) builds AND from arithmetic using the count above. [SharedFormula.lean](Proof/SharedFormula.lean) assembles the 462 operations using the compiler. Its result includes the tree itself, a proof of positive divisors, and a proof that its evaluation equals the original function. [Minimum1189.lean](Proof/Minimum1189.lean) ties that function to both the extremal definition and the sharp asymptotic.

The [project overview](README.md) includes reproduction instructions. The Python translation is illustrative. The theorem is about the Lean expression.

The general idea of arithmetic encodings for functions of integers has a substantial literature. For a related use of fixed straight-line programs and arithmetic replacements for bitwise operations, see [Short Recurrences and Straight-Line Programs for Primes](https://arxiv.org/abs/2610.13365).
