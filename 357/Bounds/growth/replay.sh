#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
c++ -O3 -std=c++17 OneStep.cpp -o "$scratch/OneStep"
"$scratch/OneStep" < forms.txt > "$scratch/verified"
cat "$scratch/verified"
python3 -B Integrate.py "$scratch/verified"
