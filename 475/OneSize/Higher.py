"""Verify rank by determinants at all exceptional primes simultaneously."""
from itertools import combinations
from math import comb, gcd
from Hall import alternating

def determinant(rows):
    a = [r[:] for r in rows]
    z = 1
    for i in range(len(a) - 1):
        if not a[i][i]:
            l = next((j for j in range(i+1,len(a)) if a[j][i]),None)
            if l is None:
                return 0
            a[i], a[l] = a[l], a[i]  # sign immaterial
        for j in range(i+1,len(a)):
            for t in range(i+1,len(a)):
                num = a[j][t]*a[i][i] - a[i][t]*a[j][i]
                assert num % z == 0
                a[j][t] = num // z
        z = a[i][i]
    return abs(a[-1][-1])

def proof(k):
    n = 2*k
    m = n-1
    full = (1<<m)-1
    c = alternating([k]*m)
    for p in range(2,n+1):
        while c % p == 0:
            c //= p
    transitions, weights, rank = [], [], []
    for mask in range(full):
        transitions.append([(j, mask|(1<<(j-1)), (-1)**(mask>>j).bit_count())
                            for j in range(1,n) if not (mask>>(j-1)&1)])
        weights.append(sum(j for j in range(1,n) if mask>>(j-1)&1))
        rank.append(mask.bit_count())
    choose = [[comb(h,j) for j in range(n+k)] for h in range(n*k+1)]
    zero = [0]*(n+k)

    def row(extra,r):
        prefix = []
        h = 0
        for a in extra:
            h += a+k
            prefix.append(h)
        # Sum of all assignments on a prefix of positions with no correction.
        f = [0]*(full+1)
        f[0] = 1
        for mask in range(full):
            if f[mask]:
                z = prefix[rank[mask]] - weights[mask]
                assert z >= 0
                C = choose[z]
                for j, nxt, sign in transitions[mask]:
                    f[nxt] += f[mask] * C[j] * sign
        # Suffix transitions after the degree-r drop.
        out = [0]*(m+(r>1))
        g = [0]*(full+1)
        g[full] = 1
        for mask in range(full-1,-1,-1):
            i = rank[mask]
            z = prefix[i] - weights[mask]
            C = choose[z-r] if z >= r else zero
            for j, nxt, sign in transitions[mask]:
                g[mask] += C[j]*sign*g[nxt]
                if r>1 and j+r>=n and f[mask]:
                    out[-1] += f[mask]*choose[z][j+r]*sign*g[nxt]
            out[i] += f[mask]*g[mask]
        return out

    result = []
    for r in range(1,k+1):
        matrix = []
        for i in range(m):
            e = [r-1]+[0]*(m-1)
            e[i] += 1
            matrix.append(row(e,r))
        if r>1:
            for i in (1,2):
                e = [r-2,1]+[0]*(m-2)
                e[i] += 1
                matrix.append(row(e,r))
        a = c
        for sub in combinations(matrix,len(matrix[0])):
            a = gcd(a,determinant(sub))
            if a == 1:
                break
        result.append(a)
    print(k,c,*result,flush=True)
    assert max(result) == 1

if __name__ == '__main__':
    for k in range(4,10):
        proof(k)
