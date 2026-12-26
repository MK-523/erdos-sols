#!/bin/sh
# Run via lake env sh ../Binary/verify.sh from 1189/Proof.
set -eu
cd "$(dirname "$0")"
here=$(pwd -P)
base="$here/../Proof"
supp="$here/../Structure"
order="$here/../SecondOrder"
rel="$here/../Relative"
grp="$here/../Grouped"
mom="$here/../Moments"
shasum -a 256 -c SHA256SUMS > /dev/null
(cd "$mom" && shasum -a 256 -c SHA256SUMS > /dev/null)
sh "$grp/verify.sh" --build-only
export LEAN_PATH="$base:$supp:$order:$rel:$grp:$mom:$here:$LEAN_PATH"
lean --version
(cd "$mom" &&
  for mod in Avoidance Spare Spread1189 Symmetric1189 Contraction1189 Moments1189
  do
    printf 'Checking %s\n' "$mod"
    lean -j1 -o "$mod.olean" "$mod.lean"
  done)
for mod in WordSum MarkSupport SparsePop Binary1189
do
  printf 'Checking %s\n' "$mod"
  lean -j1 -o "$mod.olean" "$mod.lean"
done
echo 'Replaying all dependencies from an empty environment'
LEAN_NUM_THREADS=1 leanchecker --fresh -v Binary1189
echo 'Binary formula and fresh kernel replay passed.'
