#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
"$LEAN" --version
"$LEAN" -DwarningAsError=true Lengths.lean
python3 --version
python3 -B Audit.py
python3 -B Small.py
echo 'All checks passed.'

