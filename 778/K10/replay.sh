#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
compiler=${CXX:-c++}
"$compiler" -O3 -std=c++17 policy.cpp -o "$tmp/policy"
"$compiler" -O3 -std=c++17 verify.cpp -o "$tmp/verify"
for pair in 02 04 24 45; do
  "$tmp/policy" "$pair" > "$tmp/action"
  "$tmp/verify" "$pair" < "$tmp/action"
done
