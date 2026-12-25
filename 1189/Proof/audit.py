#!/usr/bin/env python3
"""Read the checked straight-line expression, count primitives and check dependencies.
This script deliberately does not run the expression on a mathematical input.
Use a recent Python 3. No extra packages are required.
"""
import re
from pathlib import Path
from collections import Counter
from operator import add, mul, and_, or_, xor

def read():
    text = Path(__file__).with_name("FixedStraight.lean").read_text()
    lines = text.split("def straight (k : ℕ) : ℕ :=\n")[1].split("\n\n")[0].splitlines()
    assert lines.pop() == "  v462"
    seen = {"0", "1", "2", "k"}
    ops = {}
    for i, line in enumerate(lines, 1):
        m = re.fullmatch(r"  let (v\d+) : ℕ := (\w+) (\S+) (\w+)", line)
        assert m, line
        out, a, op, b = m.groups()
        assert out == f"v{i}" and a in seen and b in seen
        assert op in ["+", "-", "*", "/", "%", "^", "&&&", "|||", "^^^"]
        seen.add(out)
        ops[out] = a, op, b
    need = {"v462"}
    for v in reversed(ops):
        assert v in need, "unused statement " + v
        a, _, b = ops[v]
        need.update([a,b])
    assert len(ops) == 462
    return ops

def tiny_regression(ops):
    # k=1 checks the data path only. It lies outside the theorem's domain.
    val = {"k":1, "0":0, "1":1, "2":2}
    fun = {"+":add, "*":mul, "&&&":and_, "|||":or_, "^^^":xor,
           "-":lambda a,b:max(0,a-b), "/":lambda a,b:a//b if b else 0,
           "%":lambda a,b:a%b if b else a}
    for out, (x,op,y) in ops.items():
        a,b = val[x],val[y]
        if op == "^":
            assert a.bit_length()*b <= 2_000_000
            val[out] = a**b
        else:
            val[out] = fun[op](a,b)
        assert val[out].bit_length() <= 2_000_000
    assert val["v462"] == 2
    print("Tiny arithmetic regression passed outside the domain of m.")

if __name__ == "__main__":
    ops = read()
    print("Rows",len(ops))
    print("Counts",dict(Counter(op for _,op,_ in ops.values())))
    tiny_regression(ops)

