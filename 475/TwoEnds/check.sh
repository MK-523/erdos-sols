#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
"$LEAN" --version
python3 --version
"$LEAN" -DwarningAsError=true GirthBounds.lean
if grep -nE '(^|[^A-Za-z])(sorry|admit|axiom)([^A-Za-z]|$)' GirthBounds.lean
then
  exit 1
fi
for file in Long Sweep Valley; do
    echo "Checking $file.py"
    python3 -B "$file.py"
done
echo 'All checks passed.'
