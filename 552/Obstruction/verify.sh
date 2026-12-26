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
cp ../lean/*.lean lean/*.lean "$tmp"
cd "$tmp"
export LEAN_PATH=.
export LEAN_NUM_THREADS=2
if grep -nwE '(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)' ./*.lean; then exit 1; fi
for m in $(cat "$src/../modules" "$src/modules"); do
    echo "Checking $m"
    "$LEAN" -j 2 -s 131072 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    cat "$m.log"
    if grep 'depends on axioms:' "$m.log" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
done
for file in Positive552 Beyond552; do
    for name in $(awk '/^#print axioms / {print $3}' "$file.lean"); do
        grep -Fq "'$name' depends on axioms:" "$file.log" || grep -Fq "'$name' does not depend on any axioms" "$file.log"
    done
done
"$prefix/bin/leanchecker" --fresh -v Beyond552
echo 'PASS Beyond552'
