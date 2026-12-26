# Erdős 552 · Four-cycles versus stars

**The unbounded-saving question remains open.** This directory contains two independent Lean 4.33.1 projects. The structural project includes the original 136-module development below. The five numerical results are checked separately.

| Result | Proof and scope |
|---|---|
| [Five exact values](Exact/) | For 83, 98, 102, 582 and 584 leaves, the respective Ramsey numbers are 93, 109, 113, 607 and 609. Only the last two are candidates for new values. |
| [Covering criterion](Obstruction/Covering.md) | An equivalent condition for unbounded savings, and arbitrarily late failures of that condition at individual roots. |
| [Separated families](Obstruction/Families.md) | Exponentially many examples with large defect cliques, robust even under relabeling. |
| [Deletion bound](Obstruction/Robust.md) | An explicit lower bound on the number of edge deletions needed to raise the minimum degree. |
| [Additional results](Obstruction/) | Proofs on walk counts, consecutive orders and projective-plane incidence error. |

## Reproduce both projects

From this directory with a full Lean 4.33.1 distribution on the path, run

```sh
python3 integrity.py
sh Obstruction/verify.sh
sh Exact/verify.sh
```

The two scripts replay 258 and 25 modules respectively. Keep their source trees separate because they reuse some module names. The logs end in `PASS Beyond552` and `PASS Five552`. Each script builds in an empty temporary directory. The [structural](Obstruction/replay.log) and [finite](Exact/replay.log) replay records include the axiom checks.

## Original regular-factor development

Read [Erdos-552-Positive-Loss.md](Erdos-552-Positive-Loss.md) for the mathematical argument, exact parameters and limitations. The unrestricted conjecture is still open in this development.

### Reproduce just the 136-module base

Use a complete Lean 4.33.1 distribution with both `lean` and `leanchecker`, a POSIX shell, and standard command-line utilities. A toolchain pin is included for elan. No Mathlib or other Lean packages are required. Python 3.10 or newer is used only for the optional integrity check. With the toolchain already installed, the replay can run offline.

From the extracted folder run

```sh
python3 integrity.py
sh verify.sh
```

You may set `LEAN` to the absolute path of the Lean 4.33.1 executable. The script finds `leanchecker` in the same distribution. It creates a fresh temporary directory, copies the Lean sources only, compiles in the order in `modules` with warnings treated as errors, checks the axiom reports, and runs `leanchecker --fresh -v Positive552`. Success ends with `PASS Positive552`. No compiled proofs are supplied.

The manifest includes the report, Lean sources, verifier, toolchain pin, module order, original replay log and integrity script. Its purpose is to detect changes to the supplied files. It does not authenticate the author. The Python check inspects the supplied record. Run the shell script for independent verification.

### Start reading the code

- [Synthesis.lean](lean/Synthesis.lean) contains `E552.Network.full_factor`, the structural result.
- [DesignRamsey.lean](lean/DesignRamsey.lean) defines the strengthened class and proves both Ramsey equivalences.
- [DesignExamples.lean](lean/DesignExamples.lean) supplies arbitrarily late positive examples.
- [Unrestricted.lean](lean/Unrestricted.lean) and [Ramsey.lean](lean/Ramsey.lean) contain the integer statement and the ordinary two-coloring definitions.
- [Positive552.lean](lean/Positive552.lean) lists the 55 root checks.

The code uses natural numbers for graph sizes and clears denominators in all estimates. The report distinguishes formal statements from informal interpretations, source comparisons and priority questions.
