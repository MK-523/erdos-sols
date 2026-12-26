"""Check source identities and report local import counts for Publication1189.

This inventory reads this project's single-line Lean imports. It is a source
audit only. The kernel replay, which includes external imports, is separate.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TREES = ("", "Structure", "SecondOrder", "Relative", "Grouped", "Moments", "Binary")


def inventory():
    sources = {"Publication1189": HERE / "Publication1189.lean"}
    for tree in TREES:
        base = ROOT / tree
        for record in (base / "SHA256SUMS").read_text().splitlines():
            digest, name = record.split("  ", 1)
            if not name.endswith(".lean"):
                continue
            path = base / name
            if sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f"Source mismatch in {path}")
            if path.stem in sources:
                raise ValueError(f"Ambiguous module name {path.stem}")
            sources[path.stem] = path
    print(f"Matched {len(sources) - 1} earlier Lean sources to their manifests.")
    reached = set()
    todo = ["Publication1189"]
    while todo:
        mod = todo.pop()
        if mod in reached:
            continue
        reached.add(mod)
        path = sources[mod]
        for line in path.read_text().splitlines():
            if not re.match(r"^(?:public )?import\s+", line):
                continue
            dep = line.split()[-1]
            if dep in sources:
                todo.append(dep)
            elif dep.split(".")[0] not in {"Mathlib", "PrimeNumberTheoremAnd", "Lean", "Std", "Init"}:
                raise ValueError(f"Unknown import {line} in {mod}")
    counts = Counter(sources[mod].parent.name for mod in reached)
    print("Local modules reachable from Publication1189")
    for tree, count in sorted(counts.items()):
        print(f"{tree:14} {count:3}")
    print(f"Total          {len(reached):3}")
    print("External modules and the separate Audit.lean report are excluded.")


if __name__ == "__main__":
    inventory()
