# Erdős 778(i) · The unbiased clique game

Alice starts. Players alternately claim one unclaimed edge of the complete graph until none remain. Bob wins ties. [The question](https://www.erdosproblems.com/778) asks whether Bob can win for every $n\ge 3$.

**Partial progress.** The general question remains open here.

## Strategy lemmas

[Game.lean](Erdos778/Game.lean) treats finite alternating games whose winning condition improves when a player obtains more cells or the opponent obtains fewer.

* `reserve` shows that a player with a second-player guarantee may take any one cell in advance and retain the guarantee as second player on the remaining board. If the original strategy asks for the reserved cell, play a spare one and apply the same argument recursively.
* `steal` deduces the corresponding first-player guarantee.
* `meet` plays two compatible strategies against each other to obtain an actual partition satisfying both terminal guarantees and the correct move counts.

## Checking the Lean code

Run the following from this directory with Elan installed. The toolchain and Mathlib revision are pinned.

```sh
lake update
lake build
```
