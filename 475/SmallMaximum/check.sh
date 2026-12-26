#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
"$LEAN" -DwarningAsError=true Linear.lean
python3 -B Linear.py
