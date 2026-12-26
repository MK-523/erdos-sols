#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  cd ..
  lake update
  lake exe cache get
  exec lake env sh Collisions/replay.sh --prebuilt
fi
if [ "$#" -ne 1 ] || [ "$1" != "--prebuilt" ]; then
  echo "usage: sh replay.sh [--prebuilt]" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for name in SuffixCredit CollisionCount Bands Runs Reserve CreditSplit SixFive RepairDef RisingBand WindowCode RepairedRuns RepairedCount Threshold; do
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done
echo "Lean replay passed"
