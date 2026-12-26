#!/bin/sh
# Run via lake env sh ../Relative/verify.sh from 1189/Proof.
set -eu
cd "$(dirname "$0")"
here=$(pwd -P)
base="$here/../Proof"
supp="$here/../Structure"
order="$here/../SecondOrder"
for dir in "$base/.." "$supp" "$order" "$here"; do
  (cd "$dir" && shasum -a 256 -c SHA256SUMS > /dev/null)
done
if [ ! -f "$base/Minimum1189.olean" ] || [ ! -f "$supp/Structure1189.olean" ]; then
  echo 'First compile the base and structural supplement as described in README.md.' >&2
  exit 1
fi
export LEAN_PATH="$base:$supp:$order:$here:$LEAN_PATH"
lean --version
(cd "$order" && lean -j1 -o Catalog1189.olean Catalog1189.lean)
for mod in PackedFamily IndexBook FirstGap Canonical PairSampling Padding SampleSize PowerGrid Probe SeedLimit SeedUniform AlmostSure1189 Median1189 Relative1189
do
  printf 'Checking %s\n' "$mod"
  lean -j1 -o "$mod.olean" "$mod.lean"
done
echo 'Replaying all dependencies from an empty environment'
LEAN_NUM_THREADS=1 leanchecker --fresh -v Relative1189
echo 'Relative estimate and fresh kernel replay passed.'
