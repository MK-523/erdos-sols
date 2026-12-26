"""Expand the bundled trace into proof instructions for Prefix.lean.

The input is a gzipped JSON array. Each record [edges, hints, ap] negates
a conjunction of strict comparisons. The code 69*i+j means rank i < rank j.
An input row is either a three-cycle or the folded progression starting
with two specified integers. Other rows list earlier clauses for unit
propagation. The Lean kernel checks the resulting proofs independently.
"""
import gzip
import json
from pathlib import Path


def reverse(edge):
    return edge % 69 * 69 + edge // 69


def expand(rows, out):
    for index, (edges, hints, ap) in enumerate(rows):
        data = [len(edges), *edges]
        if ap:
            data.extend([1, *ap])
        elif not hints:
            a, b, c = edges
            if a % 69 != b // 69:
                b, c = c, b
            assert a % 69 == b // 69 and b % 69 == c // 69 and c % 69 == a // 69
            data.extend([0, a // 69, b // 69, c // 69, edges.index(b), edges.index(c)])
        else:
            data.append(2)
            facts = {v: j for j, v in enumerate(edges)}
            for k, j in enumerate(hints):
                assert 0 <= j < index
                required = rows[j][0]
                missing = [u for u in required if u not in facts]
                if k == len(hints) - 1:
                    assert not missing
                    data.extend([0, j, len(required), *[facts[t] for t in required]])
                else:
                    u, = missing
                    data.extend([u, j, len(required), *[facts.get(t, len(facts)) for t in required]])
                    assert reverse(u) not in facts
                    facts[reverse(u)] = len(facts)
        print(*data, file=out)


if __name__ == "__main__":
    import sys
    with gzip.open(Path(__file__).with_name("trace.json.gz"), "rt") as file:
        trace = json.load(file)
    assert len(trace) == 25450 and trace[-1][0] == []
    expand(trace, sys.stdout)
