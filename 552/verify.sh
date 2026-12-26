#!/bin/sh
set -eu
cd "$(dirname "$0")"
prefix=$("${LEAN:-lean}" --print-prefix)
export PATH="$prefix/bin:$PATH"
export LEAN="$prefix/bin/lean"
"$LEAN" --version
"$LEAN" --version | grep -q 'version 4.33.1,'
src=$(pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/e552.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$tmp"
cd "$tmp"
export LEAN_PATH=.
if grep -nwE '(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)' ./*.lean; then exit 1; fi
for m in $(cat "$src/modules"); do
    echo "Checking $m"
    "$LEAN" -s 131072 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    cat "$m.log"
    if grep 'depends on axioms:' "$m.log" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
done
for name in $(awk '/^#print axioms / {print $3}' Positive552.lean); do
    grep -Fq "'$name' depends on axioms:" Positive552.log || grep -Fq "'$name' does not depend on any axioms" Positive552.log
done
"$prefix/bin/leanchecker" --fresh -v Positive552
echo 'PASS Positive552'

