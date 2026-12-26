#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for n in Band Join Marks Guard Common Large; do
    case "$n" in
        Band|Join) src="../SmallMaximum/Formal/$n.lean" ;;
        *) src="$n.lean" ;;
    esac
    cp "$src" "$tmp/$n.lean"
    "${LEAN:-lean}" --root="$tmp" -DwarningAsError=true -o "$tmp/$n.olean" "$tmp/$n.lean"
done
python3 check.py
