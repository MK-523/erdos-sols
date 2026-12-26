#!/bin/sh
# Run via lake env sh verify.sh from 1189/SecondOrder.
set -eu
cd "$(dirname "$0")"
here=$(pwd -P)
base="$here/../Proof"
supp="$here/../Structure"
for dir in "$base/.." "$supp" "$here"; do
  (cd "$dir" && shasum -a 256 -c SHA256SUMS > /dev/null)
done
echo 'All three manifests verified.'
if [ ! -f "$base/Minimum1189.olean" ] || [ ! -f "$supp/Structure1189.olean" ]; then
  echo 'First build the base and supplement as described in README.md.' >&2
  exit 1
fi
export LEAN_PATH="$base:$supp:$here:$LEAN_PATH"
lean --version
for mod in PrimeDefs Moments TailAlgebra Dual PrimeAbel Summation TailBounds DualPrime PrimeMoments PrimeShift SecondAlgebra DualEstimate PrimeFinite DualAverage PrimeTransfer DualScale TailBridge PrimeFromPsi DualLogs Large LogScales GainBounds Analytic SecondEstimate SecondLimit Leading1189 SecondCount Catalog1189 PrimeMedium PrimeCheby PrimePNT SecondOrder1189
do
  printf 'Checking %s\n' "$mod"
  lean -j1 -o "$mod.olean" "$mod.lean"
done
echo 'Replaying all dependencies from an empty environment'
LEAN_NUM_THREADS=1 leanchecker --fresh -v SecondOrder1189
echo 'Second-order estimate and fresh kernel replay passed.'
