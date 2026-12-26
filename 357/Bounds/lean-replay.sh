#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" != "--prebuilt" ]; then
    lake update
    lake exe cache get
    exec lake env sh Bounds/lean-replay.sh --prebuilt
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
for name in ListEntropy Bounds/scan/Triad Bounds/scan/Early Bounds/scan/Suffix Bounds/scan/Starts Bounds/scan/Speed Bounds/entropy/Margins Bounds/Funding Bounds/Prices Bounds/Bound
do
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$work/${name##*/}.olean" "$name.lean"
done
echo "Lean replay passed"
