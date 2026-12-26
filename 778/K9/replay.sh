#!/bin/sh
# Rebuild all four strategy tables, check each, then discard the scratch files.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/clique-nine.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
"$cxx" -std=c++17 -O3 policy.cpp -o "$tmp/policy"
"$cxx" -std=c++17 -O3 verify.cpp -o "$tmp/verify"
check_case() {
    "$tmp/policy" 2 01 23 "$2" "$3" > "$tmp/table"
    "$tmp/verify" "$1" "$tmp/table"
}
check_case 0 02 12
check_case 1 04 14
check_case 2 24 04
check_case 3 45 04
