"""Run from 1189/Proof using lake env python3 ../Moments/replay.py."""
import concurrent.futures as futures
import graphlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

project = Path(__file__).resolve().parents[1]
sources = {}
for part in ("Proof", "Structure", "Moments"):
    for file in (project / part).glob("*.lean"):
        if file.stem in sources:
            raise RuntimeError(f"Duplicate module {file.stem}")
        sources[file.stem] = file
sources["Catalog1189"] = project / "SecondOrder" / "Catalog1189.lean"
deps = {}


def visit(name):
    if name in deps:
        return
    text = sources[name].read_text()
    deps[name] = {m for m in re.findall(r"^import\s+(\w+)", text, re.M)
                  if m in sources}
    for dep in deps[name]:
        visit(dep)


visit("Moments1189")
print(f"Checking {len(deps)} local modules", flush=True)
with tempfile.TemporaryDirectory(prefix="moment-") as dest:
    for name in deps:
        shutil.copyfile(sources[name], Path(dest) / f"{name}.lean")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([dest, *paths])
    env["LEAN_NUM_THREADS"] = "1"

    def run(*cmd):
        subprocess.run(cmd, cwd=dest, env=env, check=True)

    def build(name):
        print(f"Checking {name}", flush=True)
        run("lean", "-j1", "-o", name + ".olean", name + ".lean")
        return name

    run("lean", "--version")
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    pending = set()
    with futures.ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "3"))) as pool:
        while graph.is_active():
            pending.update(pool.submit(build, m) for m in sorted(graph.get_ready()))
            done, pending = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
            for item in done:
                graph.done(item.result())
    print("Replaying all dependencies from an empty environment", flush=True)
    run("leanchecker", "--fresh", "-v", "Moments1189")
    print("Build and kernel replay passed.", flush=True)
