#!/bin/sh
# Run from a compiled checkout's 1189/Proof directory, via lake env.
set -eu
supp=$(CDPATH= cd "$(dirname "$0")" && pwd -P)
base=$(pwd -P)
test -f "$base/Minimum1189.olean" || {
  echo "First build the pinned sources in 1189/Proof as described in 1189/Structure/README.md." >&2
  exit 1
}
test -f "$base/../SHA256SUMS"
(cd "$base/.." && shasum -a 256 -c SHA256SUMS > /dev/null)
(cd "$supp" && shasum -a 256 -c SHA256SUMS > /dev/null)
echo "Base and supplement manifests verified."
lean --version
export LEAN_PATH="$base:$supp:$LEAN_PATH"
for mod in ShapeFurther FiberNew LayerLower Envelope LayerSupply GreedyValue LayerBank ShortAvoid ShortPacked ShortCode ShortReal ShortBatch ShortOrder ShortRatio GreedyTail GreedyLower Scale ScaleGrowth GreedyExact MainBasis GreedyScale ProfileLoss LcmProfile ShortGrowth ProfileConcentration ProfileLimit ProfileInteger ProfileCount HyperLimit HyperTable SimpleCut CutMeasure ShortLimit AreaRatio Sparse SparseCount SparseLimit AllPeriods Results DirectPeriods DirectScale DirectLimit Strict Structure1189
do
  printf 'Checking %s\n' "$mod"
  lean -j1 -R "$supp" -o "$supp/$mod.olean" "$supp/$mod.lean"
done
echo 'Replaying the complete Structure1189 import closure'
LEAN_NUM_THREADS=1 leanchecker --fresh -v Structure1189
echo 'Supplement and fresh kernel replay passed.'
