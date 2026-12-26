#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
"$LEAN" --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for name in Band Balance Join Separate Cycles Disjoint
do
  echo "Checking $name.lean"
  "$LEAN" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done

