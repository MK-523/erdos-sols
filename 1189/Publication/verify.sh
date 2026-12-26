#!/bin/sh
# From 1189/SecondOrder, after the prerequisite builds, run
# lake env sh ../Publication/verify.sh
set -eu
cd "$(dirname "$0")"
here=$(pwd -P)
root=$(cd .. && pwd -P)
for dir in "$root" "$root/Structure" "$root/SecondOrder" "$root/Relative" \
           "$root/Grouped" "$root/Moments" "$root/Binary" "$here"
do
    (cd "$dir" && shasum -a 256 -c SHA256SUMS >/dev/null)
done
export LEAN_PATH="$root/Proof:$root/Structure:$root/SecondOrder:$root/Relative:$root/Grouped:$root/Moments:$root/Binary:$here:$LEAN_PATH"
export LEAN_NUM_THREADS=1
for mod in Proof/Divisors Proof/ReciprocalFormula Structure/Structure1189 \
           SecondOrder/SecondOrder1189 Binary/Binary1189
do
    test -f "$root/$mod.olean" || {
        echo "First complete the prerequisite builds in Publication/README.md" >&2
        exit 1
    }
done
python3 inventory.py | diff -u inventory.txt -
python3 test_extrema.py | diff -u test_extrema.txt -
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
lean -j1 -o Publication1189.olean Publication1189.lean > "$tmp/entry" || {
    cat "$tmp/entry" >&2
    exit 1
}
lean -j1 Audit.lean > "$tmp/audit" || {
    cat "$tmp/audit" >&2
    exit 1
}
cat "$tmp/entry" "$tmp/audit"
grep 'depends on axioms' lean-output.txt > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/entry"
diff -u audit-output.txt "$tmp/audit"
echo 'Checking the combined import closure'
leanchecker --fresh -v Publication1189
echo 'Publication1189 fresh kernel replay passed.'
