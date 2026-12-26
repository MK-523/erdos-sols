#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  cd ..
  lake update
  lake exe cache get
  exec lake env sh Collisions/replay.sh --prebuilt
fi
if [ "$#" -ne 1 ] || [ "$1" != "--prebuilt" ]; then
  echo "usage: sh replay.sh [--prebuilt]" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
echo "Checking the integer part of ../ListEntropy.lean"
# Reuse the exact proofs through count_from_maximum, omitting the final real-valued corollary.
sed -e '/^import Mathlib.Analysis.Asymptotics.Defs$/d' \
    -e '/^\/-- Equivalence for the actual maximum/,$d' ../ListEntropy.lean > "$work/ListEntropy.lean"
printf '\nend Count357\n#print axioms Count357.equivalent\n#print axioms Count357.attained\n' >> "$work/ListEntropy.lean"
lean -j1 -DwarningAsError=true -R "$work" -o "$work/ListEntropy.olean" "$work/ListEntropy.lean"
for name in SuffixCredit CollisionCount Bands Runs Reserve CreditSplit SixFive RepairDef RisingBand WindowCode RepairedRuns RepairedCount Threshold Perturb Greedy SparseTest Reduction Diagonal GrowthBridge WeightedCertificate Blocks Coverage ScaleSize ScaleSum InitialScales ManyScales Reciprocal GeneralRuns RunCount Offset RunSum LongScales ExtendedRuns ExtendedCount Ratios WideArithmetic HighInterval Cubic Progression APLabels CellCount CellArithmetic APMatches APDensity APCubic ProgressionErrors APStretch Stride Slices SpanSum PieceArithmetic Piece Pieces Periodic PeriodicPieces PieceThreshold QFibers QWindows QSelect QSymmetry QDyadic Dilates QSieve QDensity QCenters; do
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done
echo "Lean replay passed"
