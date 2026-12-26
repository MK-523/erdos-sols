#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for m in Merge BandKey Shell Thin ThinOrder ThinCount
do
 lean -j2 -o "$build/$m.olean" "$m.lean"
done
lean -j2 ThinExample.lean
