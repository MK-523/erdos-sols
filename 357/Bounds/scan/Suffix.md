# Using the surplus from early consecutive sums

Let $f(n)$ denote the largest size of a subset of $\{1,\ldots,n\}$ whose increasing list has distinct nonempty consecutive sums. Put
$$
c=\frac{106}{225},\qquad q=\frac35,\qquad U(x)=\sqrt{2qx/c}.
$$
For every positive integer $n$ the following three estimates hold.

$$
f(n)\le cn+\sqrt{2qn}+\frac{43}{2}. \tag{A}
$$

$$
f(n)\le cn+\sqrt{2qcn}+\frac23\sqrt{2qU(n)}+\frac{130}{3}. \tag{B}
$$

$$
f(n)\le cn+\sqrt{2qcn}+\frac23\sqrt{2qcU(n)}
+\frac8{15}\sqrt{2qU(U(n))}+\frac{391}{6}. \tag{C}
$$

The coefficient of $\sqrt n$ in (B) and (C) is $\sqrt{212/375}\approx 0.751887$. In (C) the next two terms are approximately $0.633250\,n^{1/4}$ and $0.829585\,n^{1/8}$. The leading coefficient remains $106/225$. This does not settle sublinear growth.

The improvement comes from a second use of the pricing argument in FullCross.md. Each unmarked integer above $3n/5$ has six units left after paying its price. Sums wholly inside the early segment were omitted from the original funding argument. Using these sums reduces the total allowed for the remaining early terms from $n$ to $3n/5$, at a cost of at most half an endpoint.

## 1. Retain the unused slots

Fix a valid list $a_1<\cdots<a_k\le n$, put $S_j=\sum_{i=1}^j a_i$ with $S_0=0$, and write $s$ for the number of terms at most $n/3$. An endpoint $j$ is early if $a_j\le n/5$ and $S_j\le n$. These are precisely $1,\ldots,u$ for some $u$, possibly zero.

Use the marks, prices and assignments of FullCross.md and Triad.md. Write $V$ for the set of vacancies, $p(d)$ for the price of vacancy $d$, and $P=\sum_{d\in V}p(d)$. Recall that in $(n/2,n]$ the marks consist of the terms and the sums of consecutive pairs of terms from $(n/3,n/2]$. Every vacancy costs at most 12. A price of 12 is possible only in $(n/2,3n/5]$, since the exceptional unselected events occur at ticks $3d\le 9n/5$. Thus $p(d)=6$ for every vacancy strictly above $3n/5$.

Let $D\subseteq V$ be exactly the slots used to pay for terms in Section 2 of FullCross.md. Include the selected pairs and triples from $(n/4,n/3]$, the two sums per eligible endpoint from $(n/5,n/4]$, and the three sums per non-early endpoint at most $n/5$. The slot count in Section 1 and the shortfalls $18,36,12u$ from Section 2 give
$$
12|V|+12k\le 6n+12s+18,\qquad
12s+\sum_{d\in D}p(d)\le 12|D|+12u+54. \tag{1}
$$
Every member of $D$ has a representation ending at a position greater than $u$. So does every mark above $3n/5$, since an early singleton is at most $n/5$ and both terms forming a pair mark exceed $n/3$.

Define $W_0$ to be the integers in $(3n/5,n]$ having **no** representation as a consecutive sum ending after position $u$. It follows that $W_0\subseteq V\setminus D$. Each of these slots costs 6, even if its price was counted through an assignment in the scan. The assignment only decides where that price is counted in $P$. Consequently
$$
P\le\sum_{d\in D}p(d)+6|W_0|+12(|V|-|D|-|W_0|).
$$
Combining this with (1) yields
$$
12k+P+6|W_0|\le 6n+12u+72. \tag{2}
$$

## 2. Pay twice except at one endpoint

Let $v$ be the number of early endpoints with $S_j\le 3n/5$. They form the first $v$ positions. The set $E=\{a_1,\ldots,a_v\}$ has total sum at most $3n/5$.

For every $v<j\le u$, the sum $S_j$ belongs to $(3n/5,n]$. For every $v+1<j\le u$, a second sum belongs to this interval since
$$
S_j-S_1=S_{j-1}+a_j-a_1\ge S_{j-1}>3n/5.
$$
The first sum starts at position 1 and the second at position 2. Every interval in these two collections is nonempty, ends no later than $u$, and is distinct from every other interval in the collections. By validity, their sums are all different and none has a representation ending after $u$. All belong to $W_0$. This proves
$$
|W_0|\ge (u-v)+\max(0,u-v-1),\qquad 2u\le 2v+|W_0|+1. \tag{3}
$$
In particular, the first crossing need only receive one payment. This saves half an endpoint compared with discarding its contribution entirely.

The price estimate $P\ge(26/75)n-184$ in Section 4 of Triad.md is unchanged. Applying (3) to (2) and then this estimate gives
$$
12k+P\le 6n+12v+78,\qquad
k\le cn+v+\frac{131}{6},\qquad \sum_{a\in E}a\le qn. \tag{4}
$$
The integer form of the middle inequality is $450k\le212n+450v+9825$. In particular $v(v+1)\le 2qn$ by positivity and distinctness. Hence $v+1/3\le\sqrt{2qn}$, including $v=0$ since $n\ge1$. This proves (A).

## 3. Sum the improved prefix estimates

For a fixed valid set $A$, write $N_A(x)$ for its number of terms at most $x$. Apply (4) to every initial segment cut at a positive integer threshold. Each segment is valid, and each has its own set $E\subseteq A$. Thus (A) also holds for $N_A(p)$ at every integer $p\ge0$, with the zero case following from positivity.

Suppose that for every integer $p\ge0$,
$$
N_A(p)\le cp+b\sqrt p+e p^{1/4}+d
$$
with $b,e,d\ge0$. Choose $E$ from (4) at threshold $n$. Its counting function obeys the same estimate since $E\subseteq A$. The finite summation in Early.md, applied at the real cutoff $t=U(n)$ and with total sum at most $qn$, gives
$$
|E|\le \frac{qn}{t}+\frac{ct}{2}+\frac23 b\sqrt t+\frac45 e t^{1/4}+d.
$$
The first two terms sum to $\sqrt{2qcn}$. Consequently
$$
N_A(n)\le cn+\sqrt{2qcn}+\frac23 b\sqrt{U(n)}
+\frac45 e U(n)^{1/4}+d+\frac{131}{6}. \tag{5}
$$
First substitute $(b,e,d)=(\sqrt{2q},0,43/2)$ from (A). This gives (B) at every threshold. Now use $(b,e,d)=(\sqrt{2qc},(2/3)\sqrt{2q}\,(2q/c)^{1/4},130/3)$ from (B). This gives (C) because $e x^{1/4}=(2/3)\sqrt{2qU(x)}$. Maximizing over $A\subseteq\{1,\ldots,n\}$ completes the argument.

## 4. Formal verification and assumptions

Suffix.lean imports Triad.lean and Early.lean. The Lean proofs use zero-based positions. The finite list may be extended strictly increasingly after the last term, for example by successive integers. Validity is required only through the given length.

The structure Original records (1), the representation conditions on marks and previously used slots, and the price rules. The structure Ledger adds the early prefix and the original tick and vacancy estimates of Triad.md. The hypothesis Triad357.Suffix.Scan supplies these data at each positive integer threshold. The underlying C++ and Python searches and the derivation of these data from an arbitrary valid list remain outside Lean.

Within Triad357.Suffix, recover proves (2) from Original. Theorems spare_mem and payments verify the distinct consecutive sums and (3). Theorems small_total and reduced give the total sum and integer bound in (4). Theorems basic, first and second prove (A), (B) and (C) for $N_A(n)$, using the finite summation verified in Early.lean.

With Lean 4.33.1 and Mathlib on the Lean path, run from this directory

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o Triad.olean Triad.lean
lean -j2 -DwarningAsError=true -o Early.olean Early.lean
lean -j2 -DwarningAsError=true Suffix.lean
~~~

SuffixLean.log records the axiom checks.
