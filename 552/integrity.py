"""Validate this distribution against its recorded build. Run verify.sh to replay."""
from pathlib import Path
import hashlib, re
base = Path(__file__).resolve().parent
def require(b, explanation):
    if not b:
        raise SystemExit("FAIL " + explanation)
def read(rel):
    return (base / rel).read_text(encoding="utf-8")
entries = {}
for l in read("SHA256SUMS").splitlines():
    h, n = l.split("  ", 1)
    require(n not in entries and not Path(n).is_absolute() and '..' not in Path(n).parts, n)
    entries[n] = h
    f = base/n
    require(f.is_file() and not f.is_symlink(), n)
    require(hashlib.sha256(f.read_bytes()).hexdigest() == h, n)
require({"README.md","Erdos-552-Positive-Loss.md","modules","lean-toolchain","verify.sh",
         "replay.log","integrity.py"} <= entries.keys(), "manifest")
mods = read("modules").split()
require(len(set(mods)) == len(mods) == 136 and mods[-1] == "Positive552", "module count")
files = {"lean/" + m + ".lean" for m in mods}
require(files <= entries.keys() and files == {p.relative_to(base).as_posix()
        for p in (base/"lean").glob("*.lean")}, "exact imported source list")
order = []
texts = {m: read("lean/" + m + ".lean") for m in mods}
def visit(m):
    if m == 'Init' or m in order:
        return
    require(m in texts, "missing module " + m)
    for dep in re.findall(r"^import (\w+)", texts[m], re.MULTILINE):
        visit(dep)
    order.append(m)
visit("Positive552")
require(order == mods, "dependency order or unused sources")
log = read("replay.log")
require(log.startswith("Lean (version 4.33.1,"), "Lean version")
require(re.findall(r'^Checking (\w+)$', log, re.M) == order, "compilation record")
require(log.rstrip().endswith("replaying Positive552 with --fresh\nPASS Positive552"), "replay")
require(not re.search(r"sorryAx|: (error|warning)(?:\(|:)",log), "diagnostic")
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
seen = set()
for line in log.splitlines():
    if "depends on axioms:" in line:
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        require(m and set(m.group(2).split(', ')) <= allowed, line)
        seen.add(m.group(1))
targets = re.findall(r'^#print axioms (\S+)$', texts["Positive552"], re.M)
require(len(set(targets)) == len(targets) == 55, "root audit count")
rootlog = log.split("\nChecking Positive552\n")[-1]
for t in targets:
    require((t in seen and "'"+t+"' depends on axioms:" in rootlog)
            or "'"+t+"' does not depend on any axioms" in rootlog, "root audit " + t)
print("PASS", len(entries), "file hashes,", len(mods), "modules,", len(targets),
      "root audits and a recorded fresh kernel replay")

