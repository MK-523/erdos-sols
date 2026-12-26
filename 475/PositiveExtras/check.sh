#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
export LEAN_PATH=.
for n in Paths Arms Gap Exterior
do
  "$LEAN" -DwarningAsError=true -o "$n.olean" "$n.lean"
done
python3 -B OffsetChains.py
