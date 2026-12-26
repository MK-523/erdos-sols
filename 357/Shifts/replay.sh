#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" != "--prebuilt" ]; then
    lake update
    lake exe cache get
    exec lake env sh Shifts/replay.sh --prebuilt
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
for name in ListEntropy Correlation Cells Mass Gap Forcing Schedule Bridge Deletion Application Shifts/Zero Shifts/Truncate Shifts/Approx Shifts/Predictor Shifts/Moment Shifts/Upper Shifts/Positive Shifts/Distinct Shifts/Small Shifts/Factorial Shifts/Compare Shifts/Middle Shifts/Band Shifts/Power Shifts/Uniform Shifts/Saving Shifts/Off Shifts/Bohr Shifts/Windows Shifts/Forced Shifts/ListShift Shifts/Clique Shifts/Parabola
do
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$work/${name##*/}.olean" "$name.lean"
done
echo "Lean replay passed"
