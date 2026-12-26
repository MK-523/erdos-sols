# Erdős 552(ii) · Lean replay

Read [Erdos-552-Positive-Loss.md](Erdos-552-Positive-Loss.md) for the mathematical argument, exact parameters and limitations. The unrestricted conjecture is still open in this development.

## Reproduce

Use a complete Lean 4.33.1 distribution with both `lean` and `leanchecker`, a POSIX shell, and standard command-line utilities. A toolchain pin is included for elan. No Mathlib or other Lean packages are required. Python 3.10 or newer is used only for the optional integrity check. With the toolchain already installed, the replay can run offline.

From the extracted folder run

```sh
python3 integrity.py
sh verify.sh
```

You may set `LEAN` to the absolute path of the Lean 4.33.1 executable. The script finds `leanchecker` in the same distribution. It creates a fresh temporary directory, copies the Lean sources only, compiles in the order in `modules` with warnings treated as errors, checks the axiom reports, and runs `leanchecker --fresh -v Positive552`. Success ends with `PASS Positive552`. No compiled proofs are supplied.

The manifest includes the report, Lean sources, verifier, toolchain pin, module order, original replay log and integrity script. Its purpose is to detect changes to the supplied files. It does not authenticate the author. The Python check inspects the supplied record. Run the shell script for independent verification.

## Start reading the code

- [Synthesis.lean](lean/Synthesis.lean) contains `E552.Network.full_factor`, the structural result.
- [DesignRamsey.lean](lean/DesignRamsey.lean) defines the strengthened class and proves both Ramsey equivalences.
- [DesignExamples.lean](lean/DesignExamples.lean) supplies arbitrarily late positive examples.
- [Unrestricted.lean](lean/Unrestricted.lean) and [Ramsey.lean](lean/Ramsey.lean) contain the integer statement and the ordinary two-coloring definitions.
- [Positive552.lean](lean/Positive552.lean) lists the 55 root checks.

The code uses natural numbers for graph sizes and clears denominators in all estimates. The report distinguishes formal statements from informal interpretations, source comparisons and priority questions.

