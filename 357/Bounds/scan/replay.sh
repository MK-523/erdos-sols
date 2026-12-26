#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B Middle.py
for name in ExactF RunW Triad Strict Bonus;do
  c++ -O3 -std=c++17 "$name.cpp" -o "$work/$name"
done
"$work/ExactF" 0 5
"$work/ExactF" 5 12
"$work/RunW"
"$work/Triad"
for name in Strict Bonus;do
  "$work/$name" 0 3
  "$work/$name" 3 6
  "$work/$name" 6 9
done
c++ -O3 -std=c++17 Joint.cpp -o "$work/Joint"
"$work/Joint" 0 6 2 2 5
"$work/Joint" 6 12 2 2 5
"$work/Joint" 0 12 0 8 25
