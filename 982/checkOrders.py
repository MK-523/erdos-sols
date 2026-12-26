"""Integer bisector certificates for selected orders of Erdos problem 982.

Run with Python 3.9 or later, with assertions enabled. For orders 24 and 26 also install Node.js.
No numerical or geometric library is needed.
"""

from functools import lru_cache
from pathlib import Path
from subprocess import run
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(n, K):
    """Seek a scalar configuration when every vertex sees at most K distances."""
    @lru_cache(None)
    def costs(B):
        # Exact minimum number of tied pairs in at most K-p classes.
        return tuple(B*q - (K-p)*q*(q+1)//2
                     for p in range(K) for q in (B//(K-p),))

    @lru_cache(maxsize=120000)
    def count(a, b, v=0, V=0, *, block=False, widths=None, layer=False):
        """Budget excess. A positive result excludes this support."""
        m = max(a, b)
        B = n-1-a-b
        assert m < K and B > 0
        charge = costs(B)
        center = max(v,V)+max(a-v,b-V) if layer else m
        if center >= K:
            return 1
        excess = (charge[center] - B*(B-1)//2
                  + max(B-K, 0)*max(B-K-1, 0))
        w, W = (a, b) if widths is None else widths
        need = v*V
        prices = []
        for t, u, r, opp in ((a, v, w, V), (b, V, W, v)):
            assert 0 <= u <= r <= t
            p = [center]
            for i in range(1, t+1):
                f = i+t-r if i <= u else i if block and widths and i <= r else 0
                p.append(max(t-i, f))
            edge = [0]+[B+1-2*K+p[i]+p[i-1] for i in range(1, t+1)]
            excess += sum(charge[j] for j in p[1:])
            excess += sum(max(0, e) for e in edge)
            if not block:
                continue
            for i in range(1, u+1):
                # Up to p[i]-(i+t-r) chord assignments are free.
                start = i+t-r
                need -= min(opp, p[i]-start)
                for k in range(p[i], min(start+opp, K-1)):
                    paid = k-p[i]
                    prices.append(charge[k+1]-charge[k]
                                  + int(edge[i]+paid >= 0)
                                  + int(i < t and edge[i+1]+paid >= 0))
        if block and need > 0:
            if need > len(prices):
                return 1
            excess += sum(sorted(prices)[:need])
        if n in (24,26) and m >= K-5:
            # Bounds from the independent consecutive-rank calculation.
            # Baseline costs alone dispose of the other pairs.
            if m == K-5 and min(a,b) in (K-7,K-5):
                return 1
            if m == K-5 and min(a,b) == K-6:
                return excess + 3
            assert excess > 0
        return excess

    if n in (24,26):
        assert 2*K == n-4
        run(["node", str(Path(__file__).with_name("checkRanks.cjs"))], check=True)
    pairs = [(a,b) for a,b in product(range(K), repeat=2)
             if count(a,b) <= 0]
    height = max(1+a+b for a,b in pairs)
    by_size = {s: [(a,b) for a,b in pairs if 1+a+b == s]
               for s in range(1, height+1)}

    @lru_cache(None)
    def fits(a, b, v, V):
        return count(a,b,v,V,block=True) <= 0

    @lru_cache(None)
    def blocks(a, b, v, V, long_y, long_z):
        out = []
        for w, W in product(range(v,a+1), range(V,b+1)):
            if not fits(a,b,w,W):
                continue
            if count(a,b,w,W,block=True,layer=True) > 0:
                continue
            if long_y:
                if count(a,b,v,V,block=True,widths=(w,W)) > 0:
                    continue
            elif long_z:
                # Arm 1 has the extra forward lengths. On arm 2 use
                # only the backward lengths through the exclusive part.
                if count(a,b,v,V,widths=(w,b)) > 0:
                    continue
            out.append((w,W))
        return out

    @lru_cache(None)
    def suffixes(S, r, opp, cut):
        result = [0]
        threshold = n-S-K-opp-1
        for j in range(r, 0, -1):
            result.append(result[-1]+2*j-cut-max(0, j-threshold))
        return result

    # Filter X, then Y, then Z, then the two long/short flags.
    passes = [0]*5
    for a,b in pairs:
        for v in range(a+1):
            for V in range(max(0, n-1-2*height-v), b+1):
                if not fits(a,b,v,V):
                    continue
                passes[0] += 1
                j, k = a-v, b-V
                for Y in range(max(1, n-1-v-V-height), height+1):
                    for c,d in by_size[Y]:
                        if c < j or 1+c+v > K:
                            continue
                        if count(c,d,c-j) > 0:
                            continue
                        passes[1] += 1
                        hmax = 1+v+V+Y+height-n
                        if count(c,d,c-j,max(0,d-hmax)) > 0:
                            # Y must be long, even allowing maximal overlap.
                            if all(max(suffixes(Y,V,v,W)) > -count(c,d,c-j)
                                   for w,W in blocks(a,b,v,V,True,True)):
                                continue
                        for Z in range(max(1, n-1-v-V-Y), height+1):
                            h = 1+v+V+Y+Z-n
                            for e,f in by_size[Z]:
                                if h > min(d,f) or e < k:
                                    continue
                                if 1+V+e > K or 1+d+f-h > K:
                                    continue
                                if n == 26:
                                    L,M,O = 1+c+v,1+V+e,1+d+f-h
                                    if sorted((L,M,O))[1] < 10:
                                        continue  # Only the stated subcase.
                                    if ((a+b == 11 and max(L-a,M-b) > 4) or
                                        (c+d == 11 and max(L-c,O-d) > 4) or
                                        (e+f == 11 and max(M-e,O-f) > 4)):
                                        continue
                                passes[2] += 1
                                for ly,lz in product((False, True), range(3)):
                                    if ((ly and d == h) or (lz == 1 and f == h)
                                            or (lz == 2 and e == k)):
                                        continue
                                    sy = -count(c,d,c-j,0 if ly else d-h)
                                    sz = -count(e,f,0 if lz else e-k,0 if lz == 1 else f-h)
                                    if min(sy,sz) < 0:
                                        continue
                                    passes[3] += 1
                                    for w,W in blocks(a,b,v,V,ly,lz):
                                        passes[4] += 1
                                        G = suffixes(Y,V,v,W if ly else b)
                                        I = suffixes(Z,v,V,w if ly else a)
                                        if max(G) > sy or max(I) > sz:
                                            continue
                                        if any(g+i+r*s > sy+sz
                                               for r,g in enumerate(G)
                                               for s,i in enumerate(I)):
                                            continue
                                        # The full radius block also admits a
                                        # chord assignment, with cutoffs b,a.
                                        G = suffixes(Y,W,v,b)
                                        I = suffixes(Z,w,V,a)
                                        if max(G) > sy or max(I) > sz:
                                            continue
                                        if any(g+i+r*s > sy+sz
                                               for r,g in enumerate(G)
                                               for s,i in enumerate(I)):
                                            continue
                                        raise AssertionError((n,K,a,b,c,d,e,f,
                                                              j,k,h,ly,lz,w,W))
    print(n, 'two arcs >= 10 only' if n == 26 else 'all', K+1, height, passes, "no survivors", flush=True)
    count.cache_clear()
    costs.cache_clear()
    fits.cache_clear()
    blocks.cache_clear()
    suffixes.cache_clear()


if __name__ == "__main__":
    for order in (22, 24, 27, 34, 39, 46, 51, 58, 63, 75, 87, 92, 104, 116, 128):
        candidate = (4157*order-2500+9999)//10000
        verify(order, candidate)
    verify(26, 11)
