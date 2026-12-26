#!/bin/sh
set -eu
cd "$(dirname "$0")"
node --version
python3 --version
node Rank.js
python3 -B bound.py
python3 -B margins.py

python3 -B refund.py
