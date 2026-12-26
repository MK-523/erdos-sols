"""Check a finite order obstruction using only the Python standard library.

Each JSON line consists of a clause and a list of earlier line numbers.
A clause is a disjunction of pairs [a,b] meaning rank(a) < rank(b).
An empty justification must be a specified initial clause. Other clauses
are proved by supposing all their literals false, then forcing the only
remaining literal of each cited clause until a contradiction occurs.
"""
from itertools import permutations
from pathlib import Path
import json

NUM, DEN = 7, 2

def require(correct, reason):
    if not correct:
        raise ValueError(reason)

def initial(clause):
    # A necessary comparison under the assumed radial separation.
    if len(clause) == 1:
        a,b = clause[0]
        return a != 0 and NUM*abs(a) <= DEN*abs(b)
    # Reverse every literal. Its conjunction must be impossible.
    for chain in permutations((b,a) for a,b in clause):
        if len(chain) not in (2,3):
            return False
        if any(p[1] != q[0] for p,q in zip(chain,chain[1:])):
            continue
        x = [p[0] for p in chain] + [chain[-1][1]]
        if len(x) == 4 and x[0] == x[-1]:
            return True  # cycle of strict comparisons
        if len(x) == 3:
            x.insert(0,0)  # 0 is assumed to be earlier than every nonzero value
        a,b,c,d = x
        if a != b and a+c == 2*b and b+d == 2*c:
            return True
    return False

def check(proof):
    results = []
    scope = set()
    for i,line in enumerate(proof):
        literals, reasons = json.loads(line)
        clause = [tuple(v) for v in literals]
        for a,b in clause:
            require(type(a) is int and type(b) is int and a != b, f'invalid literal at {i}')
            scope.update([a,b])
        if not reasons:
            require(initial(clause), f'unknown premise at {i}')
        else:
            true = {(b,a) for a,b in clause}
            conflict = False
            for j in reasons:
                require(type(j) is int and 0 <= j < i, f'invalid reference at {i}')
                left = [(a,b) for a,b in results[j] if (b,a) not in true]
                if not left:
                    conflict = True
                    break
                require(len(left) == 1, f'no unique consequence at {i} from {j}')
                true.add(left[0])
            require(conflict, f'missing contradiction at {i}')
        results.append(clause)
    require(results and not results[-1], 'last line must prove the empty clause')
    print(f'Checked {len(results)} clauses on [{min(scope)},{max(scope)}].')
    print(f'Every avoiding order with 0 first has an inversion of ratio at least {NUM}/{DEN}.')

if __name__ == '__main__':
    with Path(__file__).with_name('RadialProof.jsonl').open() as proof:
        check(proof)
