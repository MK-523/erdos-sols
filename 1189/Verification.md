# Verification

The combined entry point is [Minimum1189.lean](Proof/Minimum1189.lean). The goal is the minimum of the largest modulus. [Exact.lean](Proof/Exact.lean) defines `Largest k` as the set of attained maxima of irreducible covering sets of size $k$. Lean's `IsLeast` requires both membership and optimality. The definition of irreducibility rules out coverage on each proper subset under *every* possible reassignment of residues.

## Results in the final module

| Theorem | Meaning |
|---|---|
| `minimumTree_valid` | Every denominator of the constructed arithmetic expression is positive at every natural input. |
| `minimumTree_eval` | The expression computes the function given by the 462-operation formula. |
| `minimumTree_spec` | A number is the attained minimum at size $k$ exactly when $k\ge5$ and it equals the expression's value. |
| `minimumTree_limit` | The limit of this same function divided by $k$ is $1/(1-\log 2)$. |
| `minimum_result` | Combines validity, exactness and the sharp limit. |

The construction of `minimumTree` uses expression data checked by Lean. The compiler maintains the numerical meaning of each intermediate expression in its type. The tree is built once without taking $k$ as a parameter. Integer evaluation is defined separately. The constructor was run separately and returned a tree whose outer operation is truncated subtraction. Materializing the integer values of its intermediate expressions is infeasible at admissible sizes.

## Proof history

Some intermediate files describe the hypotheses being worked on at the time. In particular [SharpFinal](Proof/SharpFinal.lean) gives a conditional reduction. [JointLimit](Proof/JointLimit.lean) then proves `physical_rows`, `dense_rows` and `sharp_limit`. [JointComplete](Proof/JointComplete.lean) states the full interval theorem. [Minimum1189](Proof/Minimum1189.lean) is the current top-level module. Its final theorem has no unproved construction hypothesis.

## What was checked

- Lean 4.33.1 with Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.
- The complete import closure contains 461 project modules and 44,084 source lines. The two previously built developments share ten modules with identical sources. The combined build reused verified compiled modules after matching their source bytes and compiled the five additional modules. The [module log](lean-output.txt) records 864 axiom listings. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.
- [Fresh kernel replay](kernel-replay.txt) of `Minimum1189` succeeded. With `--fresh`, Lean's checker starts with an empty environment and replays the declarations from the target and all imports.
- [Small tests](small-tests.txt) cover the Python reference implementation and the operation count. These tests are separate from the formal proofs.

## Reproduce locally

Install the Lean version manager and run these commands from the repository root.

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
python3 audit.py
python3 test_formula.py
~~~

The script builds each project source in dependency order and runs `leanchecker --fresh -v Minimum1189`. The first run requires network access for the pinned dependencies. Replay of Mathlib and the project can take several minutes. No generated Lean objects are committed.

To check the published files without compiling them, run `shasum -a 256 -c SHA256SUMS` from the `1189` directory. The manifest covers the proof sources, guide, scripts and recorded logs.
