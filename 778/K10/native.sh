#!/usr/bin/env bash
# Run after lake update, cache download and lake build, from the 778 directory.
set -euo pipefail
lake build +Erdos778.FastExec:dynlib
lib=.lake/build/lib/lean
so=$(find "$lib" -name '*FastExec*.so' -o -name '*FastExec*.dylib' | head -1)
test -n "$so"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
compiler=${CXX:-c++}
"$compiler" -O3 -std=c++17 K10/policy.cpp -o "$tmp/policy"
"$compiler" -O3 -std=c++17 K10/export.cpp -o "$tmp/export"

verify_opening() {
  local code="$1"
  "$tmp/policy" "$code" > "$tmp/action$code"
  "$tmp/export" "$code" < "$tmp/action$code" > "K10/k$code.txt"
  time lake env lean --plugin="$PWD/$so" -s 65536 -j1 -o "$lib/Ten$code.olean" "$PWD/Ten$code.lean"
}
pids=()
for code in 02 04 24 45; do
  verify_opening "$code" &
  pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
if [ "$status" -ne 0 ]; then exit 1; fi
lake env lean -s 65536 -j2 -o "$lib/TenNative.olean" "$PWD/TenNative.lean"
