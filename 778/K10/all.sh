#!/usr/bin/env bash
# Run in 778 after building the library, with a C++17 compiler and Node.js available.
# The four opening checks are run here if the caller has not already done so.
set -euo pipefail
lib=.lake/build/lib/lean
if [[ ${1:-} != --after-ten ]]; then bash K10/native.sh; fi
for n in 3 4 5 6 7 8; do node Small/generate.js "$n" > "Small/k$n.txt"; done
node Weak/generate.js > Weak/k9.txt
for name in SmallNative NineNative TenThresholds; do
  time lake env lean -s 65536 -j2 -o "$lib/$name.olean" "$PWD/$name.lean"
done
