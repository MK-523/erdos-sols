#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
"$LEAN" -DwarningAsError=true Linear.lean
python3 -B Linear.py
"$LEAN" -DwarningAsError=true Short.lean
python3 -B Short.py
node Group.js
python3 -B Short.py --restricted
python3 -B Disjoint.py
./Formal/check.sh
