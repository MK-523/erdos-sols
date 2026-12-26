"""Verify the 21-term vacancy lemma by exhaustive enumeration. Python 3."""
from collections import Counter

def possible_pair_sums(d):
    # Consecutive 2-term sums d_i of one strictly increasing sequence
    # must obey d_(i+1) - d_i = g_i + g_(i+1) with positive gaps.
    if len(d)<2:
        return True
    for g in range(1,d[1]-d[0]):
        for left,right in zip(d,d[1:]):
            g=right-left-g
            if g < 1:
                break
        else:
            return True
    return False

def sums(seq,h):
    return {sum(seq[i:i+h]) for i in range(len(seq)+1-h)}

def reason(x,points,mask):
    single=[p for i,p in enumerate(points) if mask>>i & 1]
    double=[p for i,p in enumerate(points) if not (mask>>i & 1)]
    if not possible_pair_sums(double):
        return 'gaps'
    # Use each other pair in a chain, so the underlying blocks tile.
    even=double[::2]
    odd=double[1::2]
    if sums(single,2) & (sums(even,2) | sums(odd,2)):
        return 'two_vs_four'
    for h in (1,2):
        if sums(range(x,x+21),3*h) & (sums(single,4*h) | sums(even,4*h) | sums(odd,4*h)):
            return 'full_run'
    raise ValueError((x,single,double))

for x in range(4):
    points=range((3*x+3)//4,3*(x+20)//4+1)
    counts=Counter(reason(x,points,mask) for mask in range(1<<len(points)))
    print('start',x,'patterns',sum(counts.values()),dict(counts))
print('All checks passed.')
