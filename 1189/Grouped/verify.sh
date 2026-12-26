#!/bin/sh
# Run via lake env sh ../Grouped/verify.sh from 1189/Proof.
set -eu
cd "$(dirname "$0")"
here=$(pwd -P)
base="$here/../Proof"
supp="$here/../Structure"
order="$here/../SecondOrder"
rel="$here/../Relative"
for dir in "$base/.." "$supp" "$order" "$rel" "$here"; do
  (cd "$dir" && shasum -a 256 -c SHA256SUMS > /dev/null)
done
if [ ! -f "$base/Minimum1189.olean" ] || [ ! -f "$supp/Structure1189.olean" ]; then
  echo 'Build the base and structural supplement as described in README.md first.' >&2
  exit 1
fi
export LEAN_PATH="$base:$supp:$order:$rel:$here:$LEAN_PATH"
lean --version
(cd "$order" && lean -j1 -o Catalog1189.olean Catalog1189.lean)
(cd "$rel" && lean -j1 -o PackedFamily.olean PackedFamily.lean &&
    lean -j1 -o SampleSize.olean SampleSize.lean)
for mod in AnchorBarrier AnchorInteger ArithmeticGap BlockCount Histogram SeparateSum NoPivot PivotRows PoolScale RecordBound GroupedCount Example63 Domain1189 BoxScale BoxMember PowerAllowance Typical1189 SparseHistogram SparseSplit PackedCensus Grouped1189
do
  printf 'Checking %s\n' "$mod"
  lean -j1 -o "$mod.olean" "$mod.lean"
done
if [ "${1:-}" != "--build-only" ]; then
  LEAN_NUM_THREADS=1 leanchecker --fresh -v Grouped1189
  echo 'Grouped formula and fresh kernel replay passed.'
fi
