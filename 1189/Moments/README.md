# Erdős 1189 · Deterministic coefficient formula

**Verification in progress.** This branch contains a Lean proof candidate. The final assembly and fresh replay still need confirmation.

From the repository root run

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env python3 ../Moments/replay.py
~~~

The script compiles the full local import closure into a temporary directory and invokes `leanchecker --fresh -v Moments1189`. Set `JOBS=1` on machines with limited memory.
