#!/bin/sh
# Run with sh verify.sh. All generated build files go into a new directory.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
lean --version

# Build the modules imported by other proofs in dependency order.
for module in Merge SignSplit ThreeBlocks OddRadix ScaleOrder BandKey Bands Staged RadialSeven FarPairs GapSpectrum GapPairs Shell Thin ThinOrder ThinCount ThinExample Record
do
  echo "Building $module"
  lean -j2 -o "$build/$module.olean" "$module.lean"
done
lean -j2 -o "$build/Series.olean" Series.lean
