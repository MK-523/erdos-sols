#!/bin/sh
# Run with sh verify.sh. All generated build files go into a new directory.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
lean --version

# Build the modules imported by other proofs in dependency order.
for module in Merge SignSplit ThreeBlocks OddRadix ScaleOrder BandKey Bands Staged RadialSeven FarPairs GapSpectrum GapPairs Shell Thin ThinOrder ThinCount ThinExample Record
do
  echo "Building $module"
  lean -j2 -o "$build/$module.olean" "$module.lean"
done
for file in *.lean
do
  if [ ! -e "$build/${file%.lean}.olean" ]; then
    echo "Checking $file"
    lean -j2 "$file"
  fi
done

python3 CheckRadial.py
python3 Blocks.py --radius 1024 --depth 0
python3 Blocks.py --radius 1024 --depth 0 --one-way
node Aligned.js
python3 BandOrder.py --radius 1024

echo 'Checking the reflected-prefix certificate'
python3 prefix/Expand.py > "$build/terms.txt"
cp prefix/Prefix.lean prefix/Hole.lean "$build/"
(
  cd "$build"
  lean -j2 -o Prefix.olean Prefix.lean
  lean -j2 Hole.lean
)
echo 'All checks passed.'
