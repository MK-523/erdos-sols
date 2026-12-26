#!/bin/sh
# Run with sh verify.sh. All generated build files go into a new directory.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
lean --version

# Build the modules imported by other proofs in dependency order.
for module in Merge BandKey Shell Thin ThinOrder ThinCount Record
do
  echo "Building $module"
  lean -j2 -o "$build/$module.olean" "$module.lean"
done
status=0
lean -j2 Series.lean || status=1
lean -j2 Split.lean || status=1
exit "$status"
