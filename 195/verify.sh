#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for module in GapSpectrum FarPairs
do
  lean -j2 -o "$build/$module.olean" "$module.lean"
done
rc=0
for file in GapPairs Mixed Reflection
do
  echo "Checking $file"
  lean -j2 "$file.lean" || rc=1
done
exit "$rc"
